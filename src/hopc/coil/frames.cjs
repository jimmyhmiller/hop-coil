'use strict';
// A large cluster of mutually recursive local procedures makes every
// binding live across almost every allocation. Materialize one shared
// frame for the cluster. This keeps generated code and the GC root map
// linear in the number of definitions, including for mutable captures.
module.exports=function frames(forms) {
    let serial=0;
    const index=x=>Array.isArray(x[1])?x[1][0]:x[1];
    const def=x=>Array.isArray(x)&&x[0]==='define';
    const child=(parent,ids)=>{
        if(!parent) return null;
        const result=Object.create(parent);
        for(const key of ids) result[key]=undefined;
        return result;
    };
    function body(xs,outer,bind) {
        // Only local definitions renamed by flow.cjs are eligible. Leave
        // shared top-level identities and compiler metadata alone.
        const defs=xs.filter(def);
        const scope=child(outer,bind);
        if(defs.length<96||defs.some(x=>!/-v\d+$/.test(index(x)))) {
            const local=child(scope,defs.map(index));
            return xs.map(x=>visit(x,local));
        }
        if(new Set(defs.map(index)).size!==defs.length) throw Error('duplicate local definition');
        const table=Object.create(scope), frame='lexical-frame-'+serial++;
        for(let i=0;i<defs.length;i++) table[index(defs[i])]=[frame,String(i)];
        // Match the Scheme expander's letrec* semantics, including
        // expressions interleaved with definitions. A closure captures
        // the vector and reads a later definition only when called.
        const rest=[];
        for(const x of xs) {
            if(!def(x)) { rest.push(visit(x,table)); continue; }
            const target=x[1],proc=Array.isArray(target);
            const value=proc?['lambda',target.slice(1),...x.slice(2)]:x[2];
            rest.push(['%vector-set!/u',...table[index(x)],visit(value,table)]);
        }
        return [['let',[[frame,['make-vector',String(defs.length),['if','#f','#f']]]],...rest]];
    }
    function visit(x,env) {
        if(!Array.isArray(x)) {
            const access=env&&typeof x==='string'&&env[x];
            return access?['%vector-ref/u',...access]:x;
        }
        const k=x[0];
        if(k==='quote') return x;
        if(k==='begin') return [k,...body(x.slice(1),env,[])];
        if(k==='set!'&&env?.[x[1]]) return ['%vector-set!/u',...env[x[1]],visit(x[2],env)];
        if(k==='lambda'||k==='define'||k==='%block') {
            const bind=k==='lambda'?x[1]:k==='%block'?[x[1]]:Array.isArray(x[1])?x[1].slice(1):[];
            return [k,x[1],...body(x.slice(2),env,bind)];
        }
        if(k==='let'||k==='let*'||k==='letrec*'||k==='letrec') {
            const start=typeof x[1]==='string'?2:1;
            const bindings=x[start];
            // Earlier passes can express a recursive cluster as an
            // explicit letrec* instead of a run of internal definitions.
            // Scope all initializers together, evaluate left to right
            // and leave any body declarations in their own inner scope.
            if(start===1 && bindings.length>=96 &&
               (k==='letrec*'||k==='letrec'&&bindings.every(b=>b[1][0]==='lambda')) &&
               bindings.every(b=>typeof b[0]==='string' && /-v\d+$/.test(b[0]))) {
                const defs=bindings.map(([name,init])=>['define',name,init]);
                return body([...defs,['let',[],...x.slice(2)]],env,[])[0];
            }
            const ids=bindings.map(pair=>pair[0]);
            const local=child(env,k==='let*'?[]:ids);
            const inner=bindings.map(([id,value])=>{
                const init=visit(value,k==='let'?env:local);
                if(k==='let*'&&local) local[id]=undefined;
                return [id,init];
            });
            return [...x.slice(0,start),inner,...body(x.slice(start+1),local,start===2?[x[1]]:[])];
        }
        // A long eager vector application holds all partial results live
        // until the last operand is computed. Write each slot immediately.
        if(k==='vector'&&x.length>65) {
            const v='vector-builder-'+serial++;
            return ['let',[[v,['make-vector',String(x.length-1),'#f']]],
                ...x.slice(1).map((arg,i)=>['%vector-set!/u',v,String(i),visit(arg,env)]),v];
        }
        return x.map(v=>visit(v,env));
    }
    return forms.map(x=>visit(x,null));
};
