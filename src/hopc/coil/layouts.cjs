// Predict likely field ordinals from object literals and assignment order.
// These are hints only. The runtime compares every proposed property and
// descriptor with the actual shape, and each access revalidates its tag.
'use strict';
const {metadataOperands}=require('./operands.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
module.exports=function layouts(forms,{ops,host,changed,globalTargets}) {
    const keys=new Map(), plans=[], layouts=[];
    let insert=0;
    const origins=new Map(),capacities=new Map();
    function candidate(names,constructor=false,source) {
        const fields=new Map();
        for(const name of names) {
            if(typeof name!=='string'||name[0]!=='"') return;
            if(!fields.has(name)) fields.set(name,fields.size);
        }
        if(fields.size>=3&&fields.size<=256) {
            layouts.push({fields,constructor});
            if(constructor) origins.set(fields,source);
        }
    }
    for(const [i,x] of forms.entries()) {
        if(!is(x,'define')||!is(x[2],'%host')) continue;
        const op=Number(x[2][1])>>3;
        if(op===ops.get('Key')) {
            keys.set(x[1],x[2][2]);
            insert=i+1;
        } else if(op===ops.get('Shape')) {
            candidate(metadataOperands(x[2]));
        }
    }
    const groups=[];
    function scan(fn) {
        if(!Array.isArray(fn)) return;
        const named=is(fn,'define')&&Array.isArray(fn[1]);
        if(!named&&!is(fn,'lambda')) return fn.forEach(scan);
        const parameters=fn[1].slice(named?1:0);
        const byReceiver=new Map(parameters.map(p=>[p,[]]));
        function collect(x) {
            if(!Array.isArray(x)) return;
            if(is(x,'lambda')||is(x,'define')) return scan(x);
            if((is(x,'%js-get-name')||is(x,'%js-put-name'))&&keys.has(x[3]))
                byReceiver.get(x[2])?.push(x);
            x.forEach(collect);
        }
        fn.slice(2).forEach(collect);
        for(const [param,uses] of byReceiver) {
            const writes=uses.filter(x=>is(x,'%js-put-name'));
            // Assignments to arbitrary arguments usually describe updates
            // to an existing instance. Only constructors can predict an
            // initial field order from assignments to the receiver.
            const receiver=/^hthis-v\d+$/.test(param);
            if(receiver) candidate(writes.map(x=>keys.get(x[3])),true,named?fn[1][0]:fn);
            // A single update can produce three mutually exclusive writes
            // (object, numeric conversion, primitive). Such writes to an
            // argument do not imply that this function creates its shape.
            if(!changed.has(param)&&uses.length-writes.length>=6&&(!receiver||writes.length*2<=uses.length))
                groups.push({fn,param,uses});
        }
    }
    forms.forEach(scan);
    // Hop gives .length a separate opcode. A predicted *ordinary*
    // field with that name has the same data-slot semantics as any
    // other property after validation. Keep array and string sites on
    // their existing specialized path when no such layout is predicted.
    const receivers=new Map();
    for(const {fn,param,uses} of groups) {
        let best, score=0;
        for(const {fields,constructor} of layouts) {
            const hits=uses.filter(x=>fields.has(keys.get(x[3])));
            const distinct=new Set(hits.map(x=>keys.get(x[3]))).size;
            // A few frequently updated fields can occur in unrelated
            // layouts. Prefer evidence from independent property names.
            const rank=distinct*hits.length*(constructor?2:1);
            if(hits.length>=6&&distinct>=3&&rank>score) {
                best=fields;
                score=rank;
            }
        }
        if(!best) continue;
        if(!receivers.has(best)) receivers.set(best,[]);
        receivers.get(best).push({fn,param,uses});
    }
    const scopes=new Map(), rewrites=new Map();
    for(const [base,members] of receivers) {
        const best=extend(base,members,keys,globalTargets);
        // A constructor's own allocation feedback cannot see fields
        // added after it returns. Reserve capacity for a predicted
        // extension without creating any observable property early.
        if(origins.has(base)&&best.size>base.size&&base.size<32)
            capacities.set(origins.get(base),String(Math.min(best.size,32)));
        for(const member of members) plan(best,member);
    }
    function plan(best,{fn,param,uses}) {
        const id='layout-'+plans.length, tag='checked-'+id, spec=[];
        const sites=new Map();
        if(best.has('"length"')) {
            function lengths(x) {
                if(!Array.isArray(x)||is(x,'lambda')||is(x,'define')) return;
                if(is(x,'%js-length')&&x[2]===param) uses.push(x);
                x.forEach(lengths);
            }
            fn.slice(2).forEach(lengths);
        }
        for(const x of uses) {
            const name=is(x,'%js-length')?'"length"':keys.get(x[3]), i=best.get(name);
            if(i===undefined) continue;
            const write=is(x,'%js-put-name');
            const key=x[0]+':'+name;
            if(!sites.has(key)) {
                let site=x[3];
                if(is(x,'%js-length')) {
                    site=id+'-length';
                    plans.push(['define',site,host('Key',name)]);
                }
                sites.set(key,site);
                spec.push(site,String(write?-1-i:i));
            }
            rewrites.set(x,{tag,index:String(i),site:sites.get(key)});
        }
        plans.push(['define',id,host('FieldCache',...spec)]);
        if(!scopes.has(fn)) scopes.set(fn,[]);
        scopes.get(fn).push([tag,['%js-enter-layout',String(ops.get('EnterLayout')*8+2),param,id,'0','0','0','0']]);
    }
    function replace(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'%js-function')&&capacities.has(x[2])&&!(Number(x[5])&127))
            return ['%js-reserve-capacity',x.map(replace),capacities.get(x[2])];
        const probe=scopes.get(x);
        if(probe) return [x[0],x[1],['let',probe,...x.slice(2).map(replace)]];
        const hit=rewrites.get(x);
        if(!hit) {
            // Preserve every named write during prediction. A constructor
            // can have a plain field named length, and omitting it would
            // shift every subsequent slot. Specialize only after planning.
            if(is(x,'%js-put-name')&&keys.get(x[3])==='"length"')
                return ['%js-put-length',...x.slice(1).map(replace)];
            return x.map(replace);
        }
        const {tag,index,site}=hit;
        const op=is(x,'%js-length')?String(ops.get('GetName')*8+2):x[1];
        return !is(x,'%js-put-name')?
            ['%js-field-read',op,x[2],site,index,tag,'0','0']:
            ['%js-field-write',x[1],x[2],site,replace(x[4]),replace(x[5]),index,tag];
    }
    const result=forms.map(replace);
    if(plans.length&&process.env.HOP_COIL_TRACE)
        console.error('shared field layouts:',plans.length,'sites:',rewrites.size);
    result.splice(insert,0,...plans);
    return require('./fields.cjs')(result,ops);
};

// A constructor may initialize only the prefix of a record. Find groups
// of consecutive assignments which extend it, e.g. in initialization
// routines called later. Predict their relative order only for a unique
// chain of direct calls passing the same argument. As for constructors,
// no offsets are trusted until EnterLayout checks the actual descriptors.
function extend(base,members,keys,globalTargets) {
    const groups=[];
    for(const {fn,param} of members) {
        const calls=new Map(),sequences=[],aliases=new Map();
        // For layout prediction alone, follow a closed script procedure
        // through either the small-call or the wide-call protocol. This
        // never replaces a dispatch or assumes that the binding is fixed.
        function target(x) {
            if(is(x,'%js-global-read')) return globalTargets.get(x[3])?.worker;
            if(is(x,'%js-worker')) return target(x[1]);
            return aliases.get(x);
        }
        function visit(x) {
            if(!Array.isArray(x)||is(x,'lambda')||is(x,'define')) return;
            if((is(x,'let')||is(x,'let*'))&&Array.isArray(x[1])) {
                for(const [id,rhs] of x[1]) {
                    const worker=target(rhs);
                    if(worker) aliases.set(id,worker);
                }
            }
            const direct=is(x,'%js-call')?target(x[2]):target(x[0])??x[0];
            const first=is(x,'%js-call')?3:1;
            if(typeof direct==='string') for(let i=first;i<x.length;i++) if(x[i]===param) {
                if(!calls.has(direct)) calls.set(direct,new Set());
                calls.get(direct).add(i-first+1);
            }
            if(['begin','let','let*','letrec','letrec*','%block'].includes(x[0])) {
                let run=[];
                for(const expr of x.slice(x[0]==='begin'?1:2)) {
                    const name=is(expr,'%js-put-name')&&expr[2]===param&&keys.get(expr[3]);
                    if(!name||base.has(name)||run.includes(name)) run=[];
                    else {
                        run.push(name);
                        if(run.length===2) sequences.push(run);
                    }
                }
            }
            x.forEach(visit);
        }
        fn.slice(2).forEach(visit);
        for(const names of sequences) {
            let group=groups.find(g=>g.names.length===names.length&&g.names.every((v,i)=>names[i]===v));
            if(!group) groups.push(group={names,sites:[]});
            group.sites.push({fn,param,calls});
        }
    }
    if(!groups.length||groups.length>32) return base;
    // Smaller updates to a subset of the same slots have no bearing
    // on their insertion order. Treat incompatible orders as ambiguous.
    const pending=groups.filter(({names})=>!groups.some(({names:longer})=>
        longer.length>names.length&&names.every(v=>longer.includes(v))));
    const result=new Map(base);
    const calls=(a,b)=>a!==b&&a.sites.some(src=>b.sites.some(({fn,param})=>
        src.fn!==fn&&is(fn,'define')&&Array.isArray(fn[1])&&
        src.calls.get(fn[1][0])?.has(fn[1].indexOf(param))));
    let previous;
    while(pending.length) {
        const first=pending.filter(b=>!pending.some(a=>calls(a,b)));
        if(first.length!==1||(previous&&!calls(previous,first[0]))) break;
        const group=first[0];
        if(group.names.some(name=>result.has(name))||result.size+group.names.length>256) break;
        for(const name of group.names) result.set(name,result.size);
        previous=group;
        pending.splice(pending.indexOf(group),1);
    }
    if(process.env.HOP_COIL_TRACE&&result.size>base.size)
        console.error('extended layout:',base.size,'to',result.size);
    return result;
}
