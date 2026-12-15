// Partial inlining across a JS method call. A short leading computation
// and a constant exit stay at the call site. An immutable descriptor on
// the actual JS function selects its continuation and carries the original
// lexical environment. No prefix is executed before verifying the callee.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const constant=x=>unit(x)||typeof x==='string'&&
    (x==='#t'||x==='#f'||x==="'()"||x.startsWith('"')||/^-?\d+$/.test(x));
function candidate(value,locals) {
    if(!is(value,'let')||value.length!==3||!Array.isArray(value[1])||value[1].length!==1) return;
    const [[id,worker]]=value[1], make=value[2];
    if(!is(make,'%js-function')||make[2]!==id||(+make[5]&127)!==8||!is(worker,'lambda')||
       worker.length!==3||worker[1].length!==+make[3]+1+(+make[5]>>7)||worker[1].length>4) return;
    const [,params,result]=worker;
    const block=is(result,'%block')&&result.length===3;
    let expr=block?result[2]:result;
    const prefix=is(expr,'begin')?expr.slice(1,-1):[];
    if(is(expr,'begin')) expr=expr.at(-1);
    // Leave unused, uninitialized temporaries in the continuation.
    // movable() rejects a prefix that would need one of these cells.
    const deferred=[];
    while(is(expr,'let*')&&expr.length===3&&Array.isArray(expr[1])&&
          expr[1].every(([,v])=>unit(v))) {
        deferred.push(...expr[1]);
        expr=expr[2];
    }
    if(!is(expr,'let')||!Array.isArray(expr[1])||expr[1].length!==1) return;
    const [[key,init]]=expr[1], branch=expr[2];
    if(!is(branch,'if')||branch.length!==4) return;
    let yes,exit,rest;
    if(expr.length===3) {
        yes=constant(branch[2]);
        if(yes===constant(branch[3])) return;
        exit=branch[yes?2:3];
        rest=branch[yes?3:2];
    } else {
        // A lexical return is terminal. The fallthrough must be empty
        // so skipping it when jumping to the tail has no effects.
        if(!block) return;
        yes=is(branch[2],result[1]);
        const terminal=branch[yes?2:3];
        if(!is(terminal,result[1])||terminal.length!==2||
           !constant(terminal[1])||!unit(branch[yes?3:2])) return;
        exit=terminal[1];
        rest=expr.length===4?expr[3]:['begin',...expr.slice(3)];
    }
    if(deferred.length) rest=['let*',deferred,rest];
    // Only parameter references and local temporaries of the prefix
    // are movable. In particular, leave captured cells in the original
    // closure, even when they appear immutable at the point of use.
    let budget=48;
    const allowed=new Set(params);
    function movable(x) {
        if(!Array.isArray(x)) return !locals.has(x)||allowed.has(x);
        if(is(x,'set!')&&!allowed.has(x[1])) return false;
        if(--budget<0||['lambda','define','do','%block','letrec','letrec*','%host','%js-enter-layout'].includes(x[0]))
            return false;
        if(is(x,'let')||is(x,'let*')) {
            if(!Array.isArray(x[1])) return false;
            for(const [name] of x[1]) allowed.add(name);
        }
        return x.every(movable);
    }
    if(!prefix.every(movable)||!movable(init)) return;
    allowed.add(key);
    if(!movable(branch[1])) return;
    const suffix=['lambda',[...params,key],block?['%block',result[1],rest]:rest];
    return {params,prefix,key,init,condition:branch[1],yes,exit,suffix,make,value};
}
// Identify a method whose miss is a pure, constant exit once all the
// property and built-in guards have been proved. A short-circuit test
// may perform further work on success, never on a rejected input.
function rejection(t) {
    if(t.params.length!==2||t.prefix.length||t.yes||!unit(t.exit)) return;
    const test=is(t.condition,'and')?t.condition[1]:t.condition;
    if(!is(test,'%js-truthy')||test[2]!==t.key) return;
    const init=t.init;
    if(!is(init,'let')||!Array.isArray(init[1])||init[1].length!==1||init.length!==3) return;
    const [[rx,expr]]=init[1], call=init[2];
    if(!is(call,'%js-exec-member')||call[2]!==rx||call[3]!==t.params[1]) return;
    let x=expr;
    const path=[];
    while(is(x,'%js-get-name')) {
        path.unshift(x[3]);
        x=x[2];
    }
    if(x!==t.params[0]||path.length<2||path.length>6) return;
    return {path,guard:call[5]};
}
// A class getter consisting solely of a projection of this needs no
// closure variables or argument adaptation. Inline the original reads,
// including their slow paths, behind the inherited getter's version.
function getterProjection(value,keys) {
    if(!is(value,'let')||value.length!==3||!Array.isArray(value[1])||value[1].length!==1) return;
    const [[id,worker]]=value[1], fn=value[2];
    if(!is(fn,'%js-function')||fn[2]!==id||fn[3]!=='0'||!['0','8'].includes(fn[5])||
       !is(worker,'lambda')||worker[1].length!==1||worker.length!==3) return;
    const self=worker[1][0], body=worker[2];
    let expr=body, n=0;
    while(is(expr,'%js-get-name')||is(expr,'%js-get')) {
        if(++n>4) return;
        if(is(expr,'%js-get-name')?!keys.has(expr[3]):!/^\d+$/.test(expr[3])) return;
        expr=expr[2];
    }
    if(expr!==self||n===0) return;
    return receiver=>{
        const project=x=>x===self?receiver:[x[0],x[1],project(x[2]),...x.slice(3)];
        return project(body);
    };
}
module.exports=function methods(forms,{ops,locals,host:primitive}) {
    const keys=new Map(), functions=new Map(), sites=new Map();
    const getters=new Map(), reads=new Map();
    const host=(x,op)=>is(x,'%host')&&(+x[1]>>3)===ops.get(op);
    function collect(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'define')&&host(x[2],'Key')) keys.set(x[1],x[2][2]);
        if(host(x,'Accessor')&&x[7]==='#t'&&typeof x[3]==='string'&&x[3].startsWith('"')) {
            const project=getterProjection(x[4],keys);
            if(project) getters.set(x[3],getters.has(x[3])?null:{project,value:x[4]});
        }
        if(is(x,'%js-get-name')&&keys.has(x[3])) {
            const name=keys.get(x[3]);
            if(!reads.has(name)) reads.set(name,[]);
            reads.get(name).push(x);
        }
        if(host(x,'Property')&&typeof x[3]==='string'&&x[3].startsWith('"')) {
            const target=candidate(x[4],locals);
            if(target) functions.set(x[3],functions.has(x[3])?null:target);
        }
        if(is(x,'%js-call')&&is(x[2],'%js-get-name')&&keys.has(x[2][3])) {
            const name=keys.get(x[2][3]);
            if(!sites.has(name)) sites.set(name,[]);
            sites.get(name).push(x);
        }
        x.forEach(collect);
    }
    forms.forEach(collect);
    const changes=new Map(), prefixes=new Map();
    let count=0,index=0;
    function inline(t,args,tail) {
        const key='method-result-'+index++;
        const vars=new Map(t.params.map((p,i)=>[p,args[i]]));
        vars.set(t.key,key);
        const copy=x=>Array.isArray(x)?x.map(copy):vars.get(x)??x;
        const invoke=[tail,...args.slice(0,t.params.length),key];
        const body=['let',[[key,copy(t.init)]],
            ['if',copy(t.condition),t.yes?t.exit:invoke,t.yes?invoke:t.exit]];
        return t.prefix.length?['begin',...t.prefix.map(copy),body]:body;
    }
    for(const [name,t] of functions) {
        const calls=sites.get(name);
        if(!t||!calls||calls.length>5) continue;
        // Loop callback descriptors have positive identifiers.
        const id=String(-(++count)), tail='method-tail-'+count;
        const params=t.params.map((_,i)=>tail+'-'+i);
        const wrapper=['lambda',params,inline(t,params,tail)];
        const make=[...t.make];make[2]=wrapper;
        changes.set(t.value,['let',[[tail,t.suffix]],['%js-attach-info',make,['vector',id,tail]]]);
        const filter=rejection(t);
        for(const call of calls) {
            if(filter) prefixes.set(call,{...filter,id});
            const info='method-info-'+index;
            const args=call.slice(3).map((v,i)=>['method-arg-'+index+'-'+i,v]);
            const ids=args.map(b=>b[0]);
            const fast=inline(t,ids,['vector-ref',info,'1']);
            // Save the method before evaluating any argument. A probe hit
            // certifies both the inherited data lookup and the descriptor.
            const object='method-object-'+index;
            const read=[...call[2]];
            const receiver=read[2];
            read[2]=object;
            changes.set(call,['let*',[[object,receiver],[info,['%js-probe-method',object,read[3],id]]],
                ['if',info,['let*',args,fast],[call[0],call[1],read,...call.slice(3)]]]);
        }
    }
    if(count&&process.env.HOP_COIL_TRACE) console.error('method prefixes:',count,'sites:',changes.size-count);
    let projections=0;
    for(const [name,getter] of getters) {
        const uses=reads.get(name);
        if(!getter||!uses) continue;
        const id=String(-(++count));
        // One word distinguishes a getter descriptor from a method
        // descriptor with a continuation. They share the ID namespace.
        changes.set(getter.value,['%js-attach-info',[...getter.value],['vector',id]]);
        for(const read of uses) {
            const self='getter-object-'+index++;
            const fallback=[read[0],read[1],self,...read.slice(3)];
            changes.set(read,['let',[[self,read[2]]],
                ['if',['%js-probe-method',self,read[3],id],getter.project(self),fallback]]);
            ++projections;
        }
    }
    if(!changes.size) return forms;
    if(projections&&process.env.HOP_COIL_TRACE) console.error('inline getters:',projections);
    const plans=[];
    function alternative(x) {
        if(!is(x,'if')||!unit(x[3])||!is(x[1],'%js-truthy')) return;
        const test=x[1][2];
        if(!is(test,'begin')||test.length!==3) return;
        const checked=is(test[1],'begin');
        if(checked&&(!is(test[1][1],'%js-check-let')||test[1].length!==3)) return;
        const set=checked?test[1][2]:test[1];
        if(!is(set,'set!')||!locals.has(set[1])) return;
        const target=set[1];
        if(checked?test[1][1][2]!==target||!is(test[2],'%js-check-let')||test[2][2]!==target:test[2]!==target)
            return;
        let call=set[2], root, receiver, path=[];
        if(is(call,'let')&&Array.isArray(call[1])&&call[1].length===1&&call.length===3) {
            const [[id,get]]=call[1];
            if(!is(get,'%js-get-name')&&!is(get,'%js-field-read')) return;
            root=get[2];
            receiver=id;
            path.push(get[3]);
            call=call[2];
        } else root=receiver=call[3];
        const prefix=prefixes.get(call);
        if(!prefix||call[2][2]!==receiver||call[3]!==receiver||!call.slice(5).every(unit)) return;
        const subject=call[4];
        if(!locals.has(subject)||!locals.has(root)||subject===target||root===target||subject===receiver&&path.length)
            return;
        const at=path.length;
        path.push(...prefix.path.slice(0,-1));
        if(path.length>6||!path.every(k=>keys.has(k))) return;
        const signature=JSON.stringify([checked,target,subject,root,at,prefix.guard,...path.map(k=>keys.get(k))]);
        return {signature,root,subject,path,at,guard:prefix.guard,
            entry:[call[2][3],prefix.id,prefix.path.at(-1)],
            miss:checked?['begin',test[1][1],['set!',target,['if','#f','#f']]]:['set!',target,['if','#f','#f']]};
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(changes.has(x)) return changes.get(x).map(visit);
        if(!prefixes.size||!['begin','%block','let','let*'].includes(x[0])) return x.map(visit);
        const start=x[0]==='begin'?1:2, result=x.slice(0,start).map(visit);
        for(let i=start;i<x.length;) {
            const first=alternative(x[i]);
            const entries=[];
            if(first) for(let j=i;j<Math.min(x.length,i+8);++j) {
                const next=alternative(x[j]);
                if(next?.signature!==first.signature) break;
                entries.push(...next.entry);
            }
            const n=entries.length/3;
            if(n<2) { result.push(visit(x[i++])); continue; }
            // Only leading misses can be skipped. A possible match may
            // execute arbitrary code, so all later calls use fresh reads.
            const id='prefix-plan-'+plans.length, skip='prefix-count-'+plans.length;
            plans.push(['define',id,primitive('PrefixPlan',['vector',...first.path],['vector',...entries])]);
            const count=['%js-reject-prefixes',String(ops.get('RejectPrefixes')*8+6),
                first.root,first.subject,id,first.guard,String(2*first.path.length+first.at),String(n)];
            const u=['if','#f','#f'];
            result.push(['let',[[skip,count]],['if',['>',skip,'0'],first.miss,u],
                ...x.slice(i,i+n).map((v,j)=>['if',['<',skip,String(j+1)],visit(v),u])]);
            i+=n;
        }
        return result;
    }
    const result=forms.map(visit);
    if(plans.length) {
        let pos=0;
        for(const [i,x] of result.entries()) if(is(x,'define')&&keys.has(x[1])) pos=i+1;
        result.splice(pos,0,...plans);
        if(process.env.HOP_COIL_TRACE) console.error('shared method filters:',plans.length);
    }
    return result;
};
