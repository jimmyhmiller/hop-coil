// A fresh layout validates own data fields and inherited getter bodies
// for a pure recursive computation. Only local assignments are allowed.
// Any miss unwinds the calculation and runs the original procedure once
// on the original input. No JS getter, conversion or write is replayed.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const integer=x=>typeof x==='string'&&/^-?\d+$/.test(x)&&Number.isSafeInteger(+x);
const reject=Symbol('observable traversal');
const check=v=>{if(!v) throw reject;};

// Prove the result for an absent input by evaluating just that path in
// the translated worker. Reject every store, guard, escape and call, as
// well as a loop whose termination test does not immediately succeed.
function absentResult(body,cursor) {
    const absent=Symbol('undefined'), env=new Map([[cursor,absent]]);
    function run(x) {
        if(!Array.isArray(x)) {
            if(env.has(x)) return env.get(x);
            check(integer(x)||x==='#t'||x==='#f');
            return x;
        }
        if(unit(x)) return absent;
        switch(x[0]) {
            case 'let': case 'let*':
                for(const [v,e] of x[1]) env.set(v,run(e));
                return x.slice(2).map(run).at(-1);
            case 'begin': return x.slice(1).map(run).at(-1);
            case 'eq?': return run(x[1])===run(x[2])?'#t':'#f';
            case 'not': return run(x[1])==='#f'?'#t':'#f';
            case 'if': return run(x[1])==='#f'?(x.length===4?run(x[3]):absent):run(x[2]);
            case 'do':
                check(!x[1].length&&run(x[2][0])!=='#f');
                return run(x[2][1]);
            default: throw reject;
        }
    }
    try {
        const result=body.map(run).at(-1);
        if(typeof result==='string'&&integer(result)) return result;
    } catch(e) { if(e!==reject) throw e; }
}

function specialize(fn,prefix,{keys,host,changed},method) {
    const [,[name,root],...code]=fn;
    let n=0,budget=200,accesses=0,group;
    const calls=[];
    let methodSite;
    const fresh=()=>prefix+'-'+n++;
    const layout=fresh(),fast=fresh(),slow=fresh(),exit=fresh(),miss=[exit,'#f'];
    const guarded=x=>['or',x,miss];
    const fields=new Map(),getters=new Map(),vars=new Map([[root,fresh()]]),labels=new Map();
    const undef=new Set(),cursor=vars.get(root);
    const sequence=xs=>xs.map(emit);
    function read(obj,site) {
        const key=keys.get(site);
        check(key);
        if(!fields.has(key)) fields.set(key,{site,slot:String(2+fields.size)});
        accesses++;
        const slot=fields.get(key).slot;
        if(!group||obj!==cursor) return guarded(['%js-read-projection',obj,layout,slot]);
        if(!group.fields.has(key))
            group.fields.set(key,[fresh(),['%js-projected-field/u',obj,layout,slot]]);
        return group.fields.get(key)[0];
    }
    function element(obj,i) {
        // A literal index on a projected field can share the same
        // storage and bounds check as its siblings. Never speculate
        // across an arbitrary expression or a mutable local.
        if(group&&integer(i)&&+i>=0&&+i<1024&&
           [...group.fields.values()].some(([id])=>id===obj)) {
            if(!group.elements.has(obj)) group.elements.set(obj,new Map());
            const indices=group.elements.get(obj);
            if(!indices.has(i)) indices.set(i,fresh());
            return indices.get(i);
        }
        return guarded(['%js-read-element',obj,i]);
    }
    function fetchElements(elements,steps) {
        const bindings=[];
        for(const [obj,indices] of elements) {
            if(indices.size===1) {
                const [[i,id]]=indices;
                bindings.push([id,guarded(['%js-read-element',obj,i])]);
                continue;
            }
            const store=fresh(), count=String(1+Math.max(...indices.keys()));
            bindings.push([store,guarded(['%js-dense-prefix',obj,count])]);
            for(const [i,id] of indices) {
                const value=fresh();
                bindings.push([id,['let',[[value,['%vector-ref/u',store,i]]],
                    ['if',['eq?',value,['%js-temporal']],miss,value]]]);
            }
        }
        return bindings.length?[['let*',bindings,...steps]]:steps;
    }
    function undefinedValue(x) {
        return unit(x)||undef.has(x)||is(x,'begin')&&x.slice(1,-1).every(integer)&&undefinedValue(x.at(-1));
    }
    function loop(x) {
        check(!group&&Array.isArray(x[1])&&!x[1].length&&x[2].length===2);
        const end=sequence(x[2]);
        const body=x.slice(3);
        // A cursor can advance at the tail. No other write may
        // invalidate the values prefetched for this iteration.
        function tail(seq) {
            let last=seq.length-1;
            while(last>=0&&seq[last]===root) --last;
            const end=seq[last];
            if(is(end,'let')||is(end,'let*')) return tail(end.slice(2));
            if(is(end,'begin')) return tail(end.slice(1));
            return end;
        }
        group={fields:new Map(),elements:new Map(),advance:tail(body)};
        const steps=fetchElements(group.elements,sequence(body)),loads=[...group.fields.values()];
        group=null;
        return ['do',[],end,loads.length?
            ['if',['%js-projection?',cursor,layout],['let',loads,...steps],miss]:
            ['begin',...steps]];
    }
    function emit(x) {
        if(!Array.isArray(x)) {
            if(vars.has(x)) return vars.get(x);
            check(integer(x)||x==='#t'||x==='#f'||x==="'()");
            return x;
        }
        check(--budget>=0);
        if(unit(x)) return x;
        const h=x[0];
        if(method&&h==='%js-call'&&(+x[1]&7)===2&&is(x[2],'%js-get-name')&&
           x[2][2]===x[3]&&typeof x[3]==='string'&&keys.get(x[2][3])===method) {
            // The plan requires this exact method on the prototype.
            // Every invocation checks the receiver before entering
            // even an early-return branch of the specialized body.
            methodSite=x[2][3];
            const call=guarded([fast,emit(x[3])]);
            calls.push(call);
            return call;
        }
        if(!method&&h===name&&x.length===2) {
            const call=guarded([fast,emit(x[1])]);
            calls.push(call);
            return call;
        }
        if(h==='%block') {
            const label=fresh();
            labels.set(x[1],label);
            return [h,label,...sequence(x.slice(2))];
        }
        if(labels.has(h)&&x.length===2) return [labels.get(h),emit(x[1])];
        if(h==='do') return loop(x);
        if(h==='let'||h==='let*') {
            check(Array.isArray(x[1]));
            // methods.cjs attaches the ID only to the verified class
            // getter. Project the original reads with that proof.
            const test=x[2];
            if(x[1].length===1&&x.length===3&&is(test,'if')&&is(test[1],'%js-probe-method')) {
                const [[self,base]]=x[1];
                const [,obj,site,id]=test[1],key=keys.get(site);
                check(key&&self===obj&&integer(id)&&+id<0&&is(test[3],'%js-get-name')&&
                      test[3][2]===obj&&test[3][3]===site);
                if(getters.has(key)) check(getters.get(key)[1]===id);
                getters.set(key,[site,id]);
                const value=emit(base);
                // The getter was checked on the root shape. Only use
                // that proof for a receiver which must pass this test
                // again, including when a getter starts with an index.
                check(value===cursor);
                let projection=test[2];
                while(is(projection[2],'%js-get-name')||is(projection[2],'%js-get'))
                    projection=projection[2];
                check(is(projection,'%js-get-name')&&projection[2]===self);
                vars.set(self,value);
                return emit(test[2]);
            }
            const bindings=[];
            for(const [id,rhs] of x[1]) {
                const v=emit(rhs),local=fresh();
                if(!changed.has(id)&&undefinedValue(rhs)) undef.add(id);
                vars.set(id,local);
                bindings.push([local,v]);
            }
            return [h,bindings,...sequence(x.slice(2))];
        }
        if(h==='set!') {
            check(vars.has(x[1])&&(x[1]!==root||!group||group.advance===x));
            return [h,vars.get(x[1]),emit(x[2])];
        }
        if(h==='if'&&is(x[1],'and')&&x[1].slice(1).every(v=>is(v,'flonum?'))&&
           is(x[2],'+')&&is(x[3],'%js-add')) {
            // The generic numeric join has a separate floating path.
            // Leave floating arithmetic to the fallback worker.
            return ['if',emit(x[1]),miss,emit(x[3])];
        }
        if(h==='null?'||h==='fixnum?'||h==='flonum?') return [h,emit(x[1])];
        if(h==='if'||h==='not'||h==='begin'||h==='and'||h==='or') return [h,...sequence(x.slice(1))];
        if(h==='%js-get-name') return read(emit(x[2]),x[3]);
        if(h==='%js-get') return element(emit(x[2]),emit(x[3]));
        if(h==='%js-add') return guarded(['%js-safe-sum',emit(x[2]),emit(x[3])]);
        if(h==='%js-to-number') {
            const tmp=fresh();
            return ['let',[[tmp,emit(x[2])]],['if',['fixnum?',tmp],tmp,miss]];
        }
        if(h==='eq?'&&x.length===3&&(x.includes("'()")||undefinedValue(x[1])||undefinedValue(x[2])))
            return [h,emit(x[1]),emit(x[2])];
        if(h==='%js-strict-equal') {
            const a=emit(x[2]),b=emit(x[3]);
            if(x[2]==="'()"||x[3]==="'()"||undefinedValue(x[2])||undefinedValue(x[3])) return ['eq?',a,b];
            const l=fresh(),r=fresh();
            return ['let*',[[l,a],[r,b]],['if',['and',['fixnum?',l],['fixnum?',r]],['eq?',l,r],miss]];
        }
        throw reject;
    }
    const looping=x=>Array.isArray(x)&&(is(x,'do')||x.some(looping));
    if(!looping(code)) group={fields:new Map(),elements:new Map()};
    if(method) check(group);
    let body=sequence(code);
    check(calls.length&&fields.size&&fields.size<=16&&(accesses>=3||accesses>=2&&calls.length>=2)&&getters.size<=8);
    if(method) check(methodSite&&group.fields.size);
    const base=!method?absentResult(body,cursor):undefined;
    if(group&&group.fields.size) {
        const steps=fetchElements(group.elements,body);
        body=[['if',['%js-projection?',cursor,layout],['let',[...group.fields.values()],...steps],miss]];
    }
    if(base!==undefined) for(const call of calls) {
        const arg=call[1][1],id=fresh();
        call.splice(0,call.length,'let',[[id,arg]],
            ['if',['eq?',id,['if','#f','#f']],base,guarded([fast,id])]);
    }
    const plan=host('ReadLayout',root,['vector',...[...fields.values()].map(x=>x.site)],
        ['vector',...[...getters.values()].flat()],...(method?[methodSite,name]:[]));
    const attempt=['let',fast,[[cursor,root]],['%block',exit,...body]];
    // Do not retry the failed traversal at every recursive call.
    const fallback=x=>Array.isArray(x)?x.map(fallback):x===name?slow:x;
    const original=method?['begin',...code]:['let',slow,[[root,root]],...code.map(fallback)];
    if(process.env.HOP_COIL_TRACE)
        console.error('recursive projections:',name,fields.size,'fields,',getters.size,'getters');
    return ['define',fn[1],['let',[[layout,plan]],['or',['and',layout,attempt],original]]];
}

module.exports=function projections(forms,{ops,host,changed}) {
    const keys=new Map();
    for(const form of forms) if(is(form,'define')&&is(form[2],'%host')&&+form[2][1]>>3===ops.get('Key'))
        keys.set(form[1],form[2][2]);
    let id=0;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'%host')&&(+x[1]>>3)===ops.get('Property')&&typeof x[3]==='string'&&
           x[3].startsWith('"')&&is(x[4],'let')&&x[4].length===3&&x[4][1].length===1) {
            const [[worker,fn]]=x[4][1],make=x[4][2];
            if(is(fn,'lambda')&&fn[1].length===1&&is(make,'%js-function')&&make[2]===worker&&
               make[3]==='0'&&make[5]==='8'&&!changed.has(worker)) {
                try {
                    const def=['define',[worker,...fn[1]],...fn.slice(2)];
                    const result=specialize(def,'projection-'+id++,{keys,host,changed},x[3]);
                    // Bind the worker recursively so the guard compares
                    // the actual closure, including its environment.
                    const value=['letrec*',[[worker,['lambda',fn[1],...result.slice(2)]]],make];
                    return [...x.slice(0,4),value,...x.slice(5)];
                } catch(e) { if(e!==reject) throw e; }
            }
        }
        if(is(x,'define')&&Array.isArray(x[1])&&x[1].length===2&&!changed.has(x[1][0])) {
            try { return specialize(x,'projection-'+id++,{keys,host,changed}); }
            catch(e) { if(e!==reject) throw e; }
        }
        return rewriteChildren(x,visit);
    }
    return forms.map(visit);
};
