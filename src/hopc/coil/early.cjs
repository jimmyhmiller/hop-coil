// Split a Scheme worker at a leading return. The expression
// computing the discriminator may call JS. Move it into the caller exactly
// once and pass the computed value to the remainder of the worker.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const constant=x=>unit(x)||typeof x==='string'&&
    (x==='#t'||x==='#f'||x==="'()"||x.startsWith('"')||/^-?\d+$/.test(x));
function prefix(form) {
    const [, [, ...params],outer]=form;
    if(form.length!==3||!is(outer,'%block')||outer.length!==3) return;
    const [,exit,body]=outer;
    if(!(is(body,'let')||is(body,'let*'))||!Array.isArray(body[1])) return;
    const bindings=new Set(body[1].map(([id])=>id));
    const store=body[2];
    if(!is(store,'set!')||!bindings.has(store[1])) return;
    const [,key,init]=store;
    const i=body[3]===key?4:3, branch=body[i];
    if(body.length<=i+1||!is(branch,'if')||branch.length!==4) return;
    let matched=unit(branch[2]), condition=branch[1], tail=body.slice(i+1);
    let ret=branch[matched?3:2];
    if(!unit(branch[matched?2:3])) {
        // A chain of strict numeric comparisons may run arbitrary JS
        // in the selected arm. Test membership here and leave dispatch
        // and all actions in the worker. Only repeat pure comparisons
        // against the saved discriminator.
        let arm=branch;
        const tests=[];
        while(is(arm,'if')&&arm.length===4&&is(arm[1],'%js-number-eq?')&&
              arm[1][1]===key&&/^-?\d+$/.test(arm[1][2])) {
            tests.push(arm[1]);
            arm=arm[3];
        }
        if(!tests.length||tests.length>8) return;
        matched=true;
        condition=tests.length===1?tests[0]:['or',...tests];
        ret=arm;
        tail=body.slice(i);
    }
    // When a guarded action falls through to a constant, failure of
    // its first pure test skips the whole worker. On a hit only the
    // comparison against the saved value is evaluated twice.
    const first=is(branch[1],'and')&&branch[1][1];
    let filter=false;
    if(!is(ret,exit)&&unit(branch[3])&&tail.length===1&&constant(tail[0])&&
       (is(first,'%js-int-set?')||is(first,'%js-number-eq?'))&&
       first[1]===key&&first.slice(2).every(constant)) {
        matched=filter=true;
        condition=first;
        ret=[exit,tail[0]];
        tail=body.slice(i);
    }
    if(!is(ret,exit)||ret.length!==2||!constant(ret[1])) return;
    // All inputs other than parameters must be globals or bindings in
    // the moved subtree. Reject writes, closures and nonlocal control.
    let budget=48;
    function movable(e) {
        if(!Array.isArray(e)) return e!==exit&&!bindings.has(e);
        return --budget>=0&&!['lambda','define','set!','%block','do','letrec','letrec*','%host'].includes(e[0])
            &&!(is(e,'let')&&typeof e[1]==='string')&&e.every(movable);
    }
    // Move effectful initializers as a group, in source order, before
    // reading the discriminator. Pass their values back in on a hit.
    // The independence check rules out references to earlier bindings.
    const saved=body[1].filter(([,v])=>!constant(v));
    if(saved.length>4||!saved.every(([,v])=>movable(v))) return;
    // Earlier named reads have already run when the discriminator
    // executes. Substitute those snapshots in the moved expression.
    for(const [name,v] of saved) if(is(v,'%js-get-name')) bindings.delete(name);
    if(!movable(init)) return;
    bindings.delete(key);
    if(!movable(condition)) return;
    return {params,exit,body,init,key,matched,condition,answer:ret[1],tail,saved,filter};
}
module.exports=function splitReturns(forms,{locals,changed}) {
    const possible=new Map(), rewrites=new Map();
    for(const x of forms) {
        if(!is(x,'define')||!Array.isArray(x[1])||changed.has(x[1][0])) continue;
        const plan=prefix(x);
        if(plan) possible.set(x[1][0],{...plan,form:x,refs:0,calls:[]});
    }
    if(!possible.size) return forms;
    function references(x) {
        if(!Array.isArray(x)) {
            const hit=possible.get(x);
            if(hit) hit.refs++;
            return;
        }
        // Skip the binding occurrence, including its parameter list.
        if(is(x,'define')) return x.slice(2).forEach(references);
        const hit=possible.get(x[0]);
        if(hit&&x.length===1+hit.params.length) hit.calls.push(x);
        x.forEach(references);
    }
    forms.forEach(references);
    // Moving a nested candidate would clone its call before that
    // candidate receives its extra argument. Split only the inner one.
    const nested=x=>Array.isArray(x)?x.some(nested):possible.has(x);
    let index=0;
    for(const [name,p] of possible) {
        if(!p.refs||p.refs!==p.calls.length||p.refs>(p.filter?4:1)||
           nested(p.init)||nested(p.condition)||nested(p.saved)) continue;
        const id=index++, extra='discriminator-'+id;
        const {params,exit,body,init,key,matched,condition,answer,tail}=p;
        const saved=new Map(p.saved.map(([k],i)=>[k,'initial-'+id+'-'+i]));
        const bindings=body[1].map(([k,v])=>[k,saved.get(k)??v]);
        const newBody=[body[0],bindings,['set!',key,extra],...tail];
        rewrites.set(p.form,['define',[name,...params,extra,...saved.values()],['%block',exit,newBody]]);
        for(const [i,site] of p.calls.entries()) {
            const probe=id+'-'+i;
            const args=[],bind=[],subst=new Map();
            for(const [i,param] of params.entries()) {
                const arg=site[1+i];
                let value=arg;
                if(!constant(arg)&&!(locals.has(arg)&&!changed.has(arg))) {
                    value='guard-arg-'+probe+'-'+i;
                    bind.push([value,arg]);
                }
                subst.set(param,value);
                args.push(value);
            }
            const observed='observed-'+probe;
            const move=e=>Array.isArray(e)?e.map(move):subst.get(e)??e;
            const initial=[];
            const values=p.saved.map(([k,v])=>{
                const varName='saved-'+probe+'-'+saved.get(k), value=move(v);
                if(is(v,'%js-get-name')) subst.set(k,varName);
                // No binding in the prefix can depend on another. Delay
                // creating an empty object until the successful branch, but
                // still perform any property lookup and any overridden call
                // at exactly their original points in the evaluation order.
                if(is(value,'%js-create')&&value[4]==="'()"&&value[5]==='native-create'&&
                   typeof value[3]==='string') {
                    const fn=varName+'-fn', native=['eq?',fn,value[5]];
                    const allocate=[value[0],value[1],fn,...value.slice(3)];
                    initial.push([fn,value[2]],[varName,['if',native,['if','#f','#f'],allocate]]);
                    return ['if',native,allocate,varName];
                }
                initial.push([varName,value]);
                return varName;
            });
            const value=move(init);
            subst.set(key,observed);
            const call=[name,...args,observed,...values];
            const test=['if',move(condition),matched?call:answer,matched?answer:call];
            const result=[initial.length?'let*':'let',[...initial,[observed,value]],test];
            rewrites.set(site,bind.length?['let',bind,result]:result);
        }
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        return (rewrites.get(x)??x).map(visit);
    }
    if(index&&process.env.HOP_COIL_TRACE) console.error('split early returns:',index);
    return index?forms.map(visit):forms;
};
