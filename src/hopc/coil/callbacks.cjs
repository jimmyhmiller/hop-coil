// Inline small functions and callbacks over the lowered Scheme program. Value flow
// suggests candidates, never proves a call target. Every selected closure
// gets an immutable descriptor at its creation site. Calls check that
// descriptor and keep the original dynamic dispatch on a miss.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const letForms=new Set(['let','let*','letrec','letrec*']);
// Optional parameters are padded exactly like other fixed formals.
// The public JS length ends at the first default.
const fixed=x=>is(x,'%js-function')&&(+x[5]&119)===0;
function bindings(x) {
    if(is(x,'lambda')) return x[1];
    if(is(x,'define')) return Array.isArray(x[1])?x[1]:[x[1]];
    if(is(x,'%block')) return [x[1]];
    if(letForms.has(x[0])) {
        if(Array.isArray(x[1])) return x[1].map(entry=>entry[0]);
        return [x[1],...x[2].map(entry=>entry[0])];
    }
    if(is(x,'do')) return x[1].map(entry=>entry[0]);
    return [];
}
module.exports=function inlineCallbacks(forms,{locals,changed,captured,host,ops,candidates,globalTargets}) {
    const {callbackLoop}=require('./integers.cjs');
    const workers=new Map(), capturable=new Set(), blocks=new Set();
    const edges=new Map(), values=new Map(), calls=new Map(), queue=[];
    const allocations=[],loops=[],sequential=new Set(),factoryWrites=new Map();
    const fieldNames=new Map(),shapes=new Map(),members=new Map(),top=new Set();
    const globalObjects=new Set(), globalFields=new Map();
    function binding(key) {
        if(!globalFields.has(key)) globalFields.set(key,Symbol(key));
        return globalFields.get(key);
    }
    for(const x of forms) {
        if(!is(x,'define')) continue;
        if(Array.isArray(x[1])) top.add(x[1][0]);
        if(globalObjects.has(x[2])||is(x[2],'%host')&&[ops.get('Init'),ops.get('Global')].includes(+x[2][1]>>3))
            globalObjects.add(x[1]);
        if(!is(x[2],'%host')) continue;
        const [,code,...args]=x[2];
        if((+code>>3)===ops.get('Key')) fieldNames.set(x[1],args[0]);
        if((+code>>3)===ops.get('Shape'))
            shapes.set(x[1],(+code&7)===7?args[0].slice(1):args.slice(0,+code&7));
    }
    function register(name,params,body) {
        for(const id of params) capturable.add(id);
        if(workers.has(name)||changed.has(name)) workers.set(name,null);
        else workers.set(name,{params,body,result:body.at(-1)});
    }
    function discover(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'define')&&Array.isArray(x[1]))
            register(x[1][0],x[1].slice(1),x.slice(2));
        if(is(x,'lambda')) x[1].forEach(id=>capturable.add(id));
        if(is(x,'%block')) blocks.add(x[1]);
        if(letForms.has(x[0])&&Array.isArray(x[1])) {
            for(const [id,val] of x[1]) {
                if(x[0]==='let*'&&!changed.has(id)) sequential.add(id);
                if(is(val,'lambda')) register(id,val[1],val.slice(2));
                if(x[0]==='let'||x[0]==='let*') capturable.add(id);
            }
        }
        if(fixed(x)) allocations.push(x);
        x.forEach(discover);
    }
    forms.forEach(discover);
    if(!allocations.length) return forms;
    function put(id,target) {
        if(!values.has(id)) values.set(id,new Set());
        const set=values.get(id);
        // Flow is used only to choose cheap speculation opportunities.
        if(set.size>=12||set.has(target)) return;
        set.add(target);
        queue.push([id,target]);
    }
    function link(src,dst) {
        if(!edges.has(src)) edges.set(src,new Set());
        edges.get(src).add(dst);
        if(values.has(src)) for(const v of values.get(src)) put(dst,v);
    }
    function apply(worker,args,call) {
        if(!worker) return;
        worker.params.forEach((p,i)=>{if(i<args.length) link(args[i],p);});
        link(worker.result,call);
    }
    // A factory may take a callback which publishes a value through
    // one of its arguments. Use such stores to suggest targets at calls
    // of the returned function. Neither the receiver nor the key needs
    // to be inferred here, since all uses still check the actual callee.
    function assign(rhs,id) {
        link(rhs,id);
        if(shapes.has(rhs)&&!changed.has(id)) shapes.set(id,shapes.get(rhs));
        if(!is(rhs,'%js-call')) return;
        function findStore(x,params) {
            if(!Array.isArray(x)||is(x,'lambda')||is(x,'define')) return;
            if(is(x,'%js-put-name')&&params.includes(x[2])) {
                if(!factoryWrites.has(id)) factoryWrites.set(id,new Set());
                factoryWrites.get(id).add(x[4]);
            }
            x.forEach(v=>findStore(v,params));
        }
        function callback(x) {
            if(!Array.isArray(x)||is(x,'lambda')||is(x,'define')||is(x,'%js-call')) return;
            if(fixed(x)) {
                const worker=workers.get(x[2]);
                if(worker) worker.body.forEach(v=>findStore(v,worker.params));
                return;
            }
            x.forEach(callback);
        }
        rhs.slice(4).forEach(callback);
    }
    function scan(x,loop) {
        if(!Array.isArray(x)) return;
        const h=x[0];
        if(h==='lambda'||h==='define') loop=null;
        if(h==='do') {
            loop={node:x,local:new Set(),calls:[]};
            loops.push(loop);
        }
        if(loop) for(const id of bindings(x)) loop.local.add(id);
        if(h==='define'&&!Array.isArray(x[1])||h==='set!') assign(x[2],x[1]);
        if(letForms.has(h)&&Array.isArray(x[1]))
            for(const [id,val] of x[1]) assign(val,id);
        if(h==='begin'||letForms.has(h)||h==='%block') link(x.at(-1),x);
        if(h==='%block') link(x[1],x);
        if(blocks.has(h)) link(x[1],h);
        if(h==='if') {
            link(x[2],x);
            if(x.length===4) link(x[3],x);
        }
        if(h==='and'||h==='or') x.slice(1).forEach(v=>link(v,x));
        // Declared script globals are live object properties. Follow
        // their value flow to suggest callbacks, while retaining every
        // actual read, write and call-site identity check.
        if(h==='%host'&&(Number(x[1])>>3)===ops.get('Property')) {
            link(x[4],x);
            if(globalObjects.has(x[2])&&typeof x[3]==='string') assign(x[4],binding(x[3]));
        }
        if(globalObjects.has(x[2])&&fieldNames.has(x[3])) {
            const field=binding(fieldNames.get(x[3]));
            if(h==='%js-global-read'||h==='%js-get-name') link(field,x);
            if(h==='%js-global-write'||h==='%js-put-name') {
                assign(x[4],field);
                link(x[4],x);
            }
        }
        if(workers.has(h)) apply(workers.get(h),x.slice(1),x);
        // Literal property names predict candidates even if the object
        // itself escapes to a different function. Do not assign their
        // types to later reads without checking the callee.
        if((h==='%js-object'||h==='%js-wide-literal')&&shapes.has(x[2])) {
            const first=h==='%js-object'?3:4;
            for(const [i,name] of shapes.get(x[2]).entries()) {
                if(!members.has(name)) members.set(name,new Set());
                members.get(name).add(x[first+i]);
            }
        }
        if(h==='%js-call') {
            const target=x[2];
            if(!calls.has(target)) calls.set(target,[]);
            calls.get(target).push(x);
            if(loop&&locals.has(target)&&capturable.has(target)&&!changed.has(target))
                loop.calls.push(x);
        }
        for(const v of x) scan(v,loop);
    }
    forms.forEach(x=>scan(x,null));
    for(const [id,writes] of factoryWrites)
        for(const call of calls.get(id)??[]) for(const value of writes) link(value,call);
    for(const x of allocations) if(workers.get(x[2])) put(x,x);
    for(let i=0;i<queue.length;i++) {
        const [id,allocation]=queue[i];
        if(edges.has(id)) for(const other of edges.get(id)) put(other,allocation);
        if(calls.has(id)) for(const call of calls.get(id))
            apply(workers.get(allocation[2]),call.slice(3),call);
    }

    // Free cells copied into a descriptor must be initialized immutable
    // lexical bindings. Never snapshot the contents of a mutable cell.
    const targets=new Map(),descriptors=new Map(),plans=new Map(),entries=new Map();
    function examine(allocation) {
        if(targets.has(allocation)) return targets.get(allocation);
        const {params,body}=workers.get(allocation[2]);
        let cost=0,leaf=true;
        const bound=new Set(params),refs=new Set();
        function walk(x) {
            if(!Array.isArray(x)) {
                if(locals.has(x)) refs.add(x);
                return;
            }
            if(['define','lambda','do','%js-call','%js-function'].includes(x[0])) leaf=false;
            cost++;
            for(const id of bindings(x)) bound.add(id);
            x.forEach(walk);
        }
        body.forEach(walk);
        const captures=[...refs].filter(id=>!bound.has(id));
        const eligible=params.length===Number(allocation[3])+1+(+allocation[5]>>7)&&params.length<=5&&
            captures.length<=3&&captures.every(id=>capturable.has(id)&&!changed.has(id));
        const value=eligible?{params,body,captures,cost,allocation,bound,leaf}:null;
        targets.set(allocation,value);
        return value;
    }
    function descriptor(fn,t) {
        return ['%js-callback-info',fn,t.id,String(t.captures.length+1)];
    }
    let next=0;
    for(const loop of loops) {
        const probes=new Map(),header=[];
        for(const call of loop.calls) {
            const fn=call[2];
            if(loop.local.has(fn)||!values.has(fn)) continue;
            const candidates=[...values.get(fn)].map(examine).filter(Boolean);
            const choices=candidates.filter(t=>t.cost<=(candidates.length===1?70:12));
            if(process.env.HOP_COIL_TRACE)
                console.error('loop callback:',fn,candidates.map(t=>t.cost).join(','),'inline:',choices.length<=4?choices.length:0);
            if(!choices.length||choices.length>4) continue;
            const plan=[];
            for(const t of choices) {
                if(!descriptors.has(t.allocation)) {
                    t.id=String(descriptors.size+1);
                    descriptors.set(t.allocation,t);
                }
                const key=fn+'-'+t.id;
                if(!probes.has(key)) {
                    const id='probe-'+next++;
                    probes.set(key,id);
                    header.push([id,descriptor(fn,t)]);
                }
                plan.push([t,probes.get(key)]);
            }
            plans.set(call,plan);
        }
        if(header.length) entries.set(loop.node,header);
    }
    // A script function is observable through the global object. Pass
    // only hints to the guarded specialization after integer tests have
    // been reduced. A particular site can only nominate one worker.
    for(const fn of values.keys()) {
        if(!is(fn,'%js-global-read')||!globalObjects.has(fn[2])||changed.has(fn[2])) continue;
        if(values.get(fn)?.size!==1) continue;
        const [a]=values.get(fn);
        if(!top.has(a[2])||(+a[5]&~8)!==0) continue;
        const prev=globalTargets.get(fn[3]);
        const match=prev===undefined||prev?.worker===a[2]&&prev.scope===fn[2];
        globalTargets.set(fn[3],match?{worker:a[2],scope:fn[2]}:null);
    }
    const direct=new Set(), saved=new Map();
    for(const [fn,sites] of calls) {
        if(typeof fn!=='string'||!values.has(fn)||values.get(fn).size!==1) continue;
        const t=examine([...values.get(fn)][0]);
        if(!t||!t.leaf||t.cost>24||t.cost*sites.length>160) continue;
        for(const site of sites) {
            if(plans.has(site)) continue;
            if(!descriptors.has(t.allocation)) {
                t.id=String(descriptors.size+1);
                descriptors.set(t.allocation,t);
            }
            // A let* root and its immutable descriptor have identical
            // lifetimes. Mutable variables must be tested at every call.
            if(sequential.has(fn)&&!saved.has(fn))
                saved.set(fn,['probe-'+next++,descriptor(fn,t)]);
            plans.set(site,[[t,saved.get(fn)?.[0]]]);
            direct.add(site);
        }
    }
    if(process.env.HOP_COIL_TRACE&&direct.size)
        console.error('guarded direct calls:',direct.size,'shared checks:',saved.size);
    // Calls of short procedures stored in object literals can have
    // several targets. Test the actual Scheme closure once per call.
    // Closed top-level workers need no descriptor or copied environment.
    const methods=new Map(), byName=new Map();
    for(const [fn,sites] of calls) {
        if(!is(fn,'%js-get-name')) continue;
        const key=fieldNames.get(fn[3]);
        if(!members.has(key)) continue;
        if(!byName.has(key)) byName.set(key,[]);
        byName.get(key).push(...sites);
    }
    for(const [name,sites] of byName) {
        if(sites.length>6) continue;
        const options=new Map(),predicates=new Set();
        for(const v of members.get(name)) for(const a of values.get(v)??[]) {
            const t=examine(a);
            if(!t||!top.has(a[2])||t.captures.length) continue;
            if(t.leaf&&t.cost<=42) options.set(a[2],t);
            if(t.params.length===2&&t.cost<=512) predicates.add(a[2]);
        }
        for(const site of sites) {
            const arity=(Number(site[1])&7)-1;
            const choices=[...options.values()].filter(t=>t.params.length===arity);
            if(site[2][2]!==site[3]||typeof site[3]!=='string') continue;
            if(!choices.length||choices.length>6||choices.reduce((n,t)=>n+t.cost,0)>128) continue;
            if(process.env.HOP_COIL_TRACE)
                console.error('guarded method choices:',choices.length,name);
            if(arity===2&&predicates.size>=2) candidates.set(site[2][3],predicates);
            methods.set(site,choices);
        }
    }
    if(!plans.size&&!methods.size) return forms;
    function specialize(t,ids,probe) {
        const names=new Map();
        for(const original of [...t.bound,...t.captures]) {
            const fresh='inlined-'+next++;
            names.set(original,fresh);
            if(locals.has(original)) locals.set(fresh,locals.get(original));
            if(changed.has(original)) changed.add(fresh);
        }
        const copy=x=>Array.isArray(x)?x.map(copy):names.get(x)??x;
        // The descriptor check dominates this arm and verifies the
        // length once. Only the compiler holds this immutable vector.
        const captures=t.captures.map((id,i)=>[names.get(id),['%vector-ref/u',probe,String(i+1)]]);
        const parameters=t.params.map((id,i)=>[names.get(id),ids[i]]);
        return ['let',[...captures,...parameters],...t.body.map(copy)];
    }
    function emit(x) {
        if(!Array.isArray(x)) return x;
        const result=x.map(emit);
        if(is(x,'let*')&&Array.isArray(x[1])&&saved.size)
            result[1]=result[1].flatMap(b=>saved.has(b[0])?[b,saved.get(b[0])]:[b]);
        if(entries.has(x)) {
            const header=entries.get(x);
            return ['let',header,callbackLoop(result,header,{locals,captured,host},'recurrence-'+next++)];
        }
        if(descriptors.has(x)) {
            const {id,captures}=descriptors.get(x);
            return ['%js-attach-info',result,['vector',id,...captures]];
        }
        if(!plans.has(x)&&!methods.has(x)) return result;
        const args=result.slice(3).map(v=>['actual-value-'+next++,v]);
        const ids=args.map(b=>b[0]);
        const callee='callee-'+next++;
        let body=[result[0],result[1],callee,...ids];
        const bindings=[[callee,result[2]],...args];
        if(methods.has(x)&&!plans.has(x)) {
            const choices=methods.get(x), worker='procedure-'+next++,n=choices[0].params.length-1;
            const read=[...result[2]];
            read[1]=String(ops.get('WarmMethod')*8+3);
            read[4]=String(n);
            body=[worker,...ids.slice(0,n+1)];
            for(const t of choices.slice().reverse())
                body=['if',['eq?',worker,t.allocation[2]],specialize(t,ids),body];
            return ['let',[[worker,['%js-cached-worker',result[3],read[3],String(n)]]],
                ['if',worker,['let*',args,body],[result[0],result[1],read,...result.slice(3)]]];
        }
        for(const [t,shared] of plans.get(x)??[]) {
            const probe=shared??'probe-'+next++;
            if(!shared) bindings.push([probe,descriptor(callee,t)]);
            body=['if',probe,specialize(t,ids,probe),body];
        }
        return ['let*',bindings,body];
    }
    return forms.map(emit);
};
