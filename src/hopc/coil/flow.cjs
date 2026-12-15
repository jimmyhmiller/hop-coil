// Local dataflow on Hop's Scheme terms. A variable read is movable only
// when the cell itself is immutable. No assumptions about the mutability
// of the JavaScript value in the cell are needed.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const lets=new Set(['let','let*','letrec','letrec*']);
const bool=new Set(['fixnum?','flonum?','number?','pair?','string?','%js-string?','boolean?','null?',
    'eq?','not','=','<','<=','>','>=','%js-array?','%js-function?','%js-symbol?',
    '%js-object?','%js-nonnull-object?','%js-type-object?','%js-reflexive?',
    '%js-in','%js-bigint?','%js-le-nan','%js-ge-nan','%js-equal','%js-strict-equal','%js-has-own','%js-truthy','%js-lt','%js-le','%js-gt','%js-ge']);

module.exports=function propagate(forms,{simplify,block,ops,host}) {
    const locals=new Map(), changed=new Set(), captured=new Set(), procedures=new Map();
    let next=0;
    function declare(env,name,depth) {
        const id=name+'-v'+next++;
        env[name]=id;
        locals.set(id,depth);
        return id;
    }
    // Hop reuses names such as "this", "val" and the identifier of a
    // lexical exit. Give lexical cells distinct names before substituting.
    function body(xs,env,depth) {
        const inner=Object.create(env);
        for(const x of xs) if(is(x,'define')) {
            const name=Array.isArray(x[1])?x[1][0]:x[1];
            declare(inner,name,depth);
        }
        return xs.map(x=>resolve(x,inner,depth));
    }
    function resolve(x,env,depth) {
        if(!Array.isArray(x)) {
            const id=env[x];
            if(!id) return x;
            if(locals.get(id)!==depth) captured.add(id);
            return id;
        }
        const h=x[0];
        if(h==='define'&&!Array.isArray(x[1]))
            return [h,env[x[1]]||x[1],resolve(x[2],env,depth)];
        if(h==='lambda'||h==='define') {
            const inner=Object.create(env);
            const args=x[1].slice(h==='define'?1:0).map(a=>declare(inner,a,depth+1));
            const code=body(x.slice(2),inner,depth+1);
            if(h==='define') {
                const id=env[x[1][0]]||x[1][0];
                args.unshift(id);
                if(locals.has(id)) procedures.set(id,code);
            }
            return [h,args,...code];
        }
        if(h==='%block') {
            const inner=Object.create(env), id=declare(inner,x[1],depth);
            return [h,id,...body(x.slice(2),inner,depth)];
        }
        if(lets.has(h)) {
            const inner=Object.create(env);
            const named=typeof x[1]==='string', index=named?2:1;
            const head=named?[h,declare(inner,x[1],depth)]:[h];
            const nesting=depth+(named?1:0);
            if(h.startsWith('letrec')) for(const [id] of x[index]) declare(inner,id,nesting);
            const bindings=x[index].map(([name,rhs])=>{
                const val=resolve(rhs,h==='let'?env:inner,depth);
                const id=h.startsWith('letrec')?inner[name]:declare(inner,name,nesting);
                if(is(val,'lambda')) procedures.set(id,val.slice(2));
                return [id,val];
            });
            return [...head,bindings,...body(x.slice(index+1),inner,nesting)];
        }
        if(h==='set!') changed.add(env[x[1]]||x[1]);
        if(h==='begin') return [h,...body(x.slice(1),env,depth)];
        return x.map(v=>resolve(v,env,depth));
    }
    // A global lexical cell leaves its temporal dead zone exactly once.
    // Keep all reads inside hoisted procedures guarded. In script code a
    // completed top-level initialization dominates the remaining forms,
    // even if the value of the binding itself can later change.
    const temporal=new Set(),initialized=new Set();
    function afterInitialization(x) {
        if(!Array.isArray(x)||is(x,'define')) return x;
        if(is(x,'%js-check-let')&&initialized.has(x[2])) return x[2];
        return rewriteChildren(x,afterInitialization);
    }
    forms=forms.map(form=>{
        let x=resolve(form,Object.create(null),0);
        if(is(x,'define')&&is(x[2],'%js-temporal')&&typeof x[1]==='string')
            temporal.add(x[1]);
        if(initialized.size) x=afterInitialization(x);
        if(is(x,'set!')&&temporal.has(x[1])&&!is(x[2],'%js-temporal'))
            initialized.add(x[1]);
        return x;
    });
    const returnsBool=new Set();
    function boolean(x) {
        if(!Array.isArray(x)) return x==='#t'||x==='#f';
        const h=x[0];
        if(bool.has(h)||returnsBool.has(h)) return true;
        if(h==='if') return x.length===4&&boolean(x[2])&&boolean(x[3]);
        if(h==='and'||h==='or') return x.slice(1).every(boolean);
        if(h==='begin'||lets.has(h)) return boolean(x.at(-1));
        if(h==='%block') {
            const exit=x[1];
            const exits=v=>!Array.isArray(v)||((v[0]!==exit||boolean(v[1]))&&v.every(exits));
            return boolean(x.at(-1))&&x.slice(2).every(exits);
        }
        return false;
    }
    for(const [id,code] of procedures) if(!changed.has(id)&&boolean(code.at(-1))) returnsBool.add(id);

    const copies=new Map();
    function visit(x) {
        if(!Array.isArray(x)) return copies.get(x)??x;
        const h=x[0];
        if((h==='let'||h==='let*')&&Array.isArray(x[1])) {
            const bindings=[];
            for(const [id,rhs] of x[1]) {
                const val=visit(rhs);
                if(!changed.has(id)&&locals.has(val)&&!changed.has(val)) copies.set(id,val);
                else bindings.push([id,val]);
            }
            const rest=x.slice(2).map(visit);
            // Hop sometimes tests a saved receiver and reads the
            // original local on the non-array path. With only a local
            // index read in between, both accesses are identical even
            // for mutable loop variables. An effectful index could
            // change the binding and must retain both paths.
            if(h==='let'&&bindings.length===2&&rest.length===1&&is(rest[0],'if')) {
                const [[obj,source],[key,index]]=bindings;
                const [,test,a,b]=rest[0];
                if(locals.has(source)&&locals.has(index)&&is(test,'%js-array?')&&test[1]===obj&&
                   is(a,'%js-get')&&is(b,'%js-get')&&a[2]===obj&&b[2]===source&&a[3]===key&&
                   a.length===b.length&&a.every((v,i)=>i===2||v===b[i]))
                    return ['%js-get',a[1],source,index,...a.slice(4)];
            }
            // Preserve the same left-to-right evaluation of object and
            // index while removing Hop's redundant temporary cells.
            if(h==='let'&&bindings.length===2&&rest.length===1&&is(rest[0],'%js-get')&&
               bindings.every(([id],i)=>rest[0][i+2]===id))
                return ['%js-get',rest[0][1],...bindings.map(b=>b[1]),...rest[0].slice(4)];
            if(!bindings.length&&!rest.some(v=>is(v,'define'))) return block(rest);
            return [h,bindings,...rest];
        }
        const result=x.map(visit);
        if(h==='%js-truthy'&&boolean(result[2])) return result[2];
        if((h==='%js-builtin-call'||h==='%js-regexp-search'||h==='%js-regexp-exec')&&
           is(result[2],'%js-method')&&methods.has(result[2][3])) {
            if(h!=='%js-builtin-call') result[5]=['if','#f','#f'];
            result[0]='%js-method-call';
        }
        // Method lookup can run a getter. The argument value survives
        // lookup when its binding is immutable or no other function can
        // access it. On a miss, retain the full lookup and call.
        if(result[0]==='%js-regexp-exec'&&is(result[2],'%js-method')&&result[2][2]===result[3]&&
           locals.has(result[3])&&!changed.has(result[3])&&
           locals.has(result[4])&&(!changed.has(result[4])||!captured.has(result[4])))
            return ['%js-exec-member',String(ops.get('ExecMember')*8+3),result[3],result[4],
                result[2][3],result[5],'0','0'];
        if((h==='%js-char-at'||h==='%js-char-code-at')&&is(result[2],'%js-get-name'))
            result[2]=['%js-string-method',...result[2].slice(1)];
        // If the argument is a stable local, resolving the method
        // cannot affect it. Share the prototype tests with the append.
        // Getter and replacement calls still see the original receiver.
        if(h==='%js-push'&&is(result[2],'%js-get-name')&&result[2][2]===result[3]&&
           locals.has(result[3])&&!changed.has(result[3])&&
           locals.has(result[4])&&!changed.has(result[4]))
            return ['%js-push-one',String(ops.get('PushOne')*8+2),result[3],result[4],result[5],result[6],'0','0'];
        return result;
    }
    // These passes operate on the whole program. Drop previous trees
    // after each pass, including the procedure bodies used to infer
    // boolean returns. Retaining an entire tree per pass exhausts the
    // build host on large CommonJS modules.
    procedures.clear();
    const methods=declaredMethods(forms,ops);
    forms=forms.map(x=>simplify(visit(x)));
    copies.clear();
    forms=lowerTypeTests(forms,ops,changed).map(simplify);
    const exits=require('./exits.cjs')(ops);
    forms=forms.map(foldNumbers).map(exits.prune);
    forms=inlineOnce(forms,changed).map(exits.localize);
    forms=borrowKeys(reuseOwnReads(forms,locals),{locals,captured,ops,host});
    forms=require('./copies.cjs')(forms,{locals,changed,captured,ops,host});
    forms=require('./tuples.cjs')(forms,{locals,ops});
    forms=require('./scalars.cjs')(forms,{locals,ops,host});
    const typedLoops=new WeakMap();
    forms=require('./typed.cjs')(forms,{locals,captured,ops,host,typedLoops});
    forms=require('./lanes.cjs')(forms,{locals,changed,host,ops,typedLoops});
    forms=require('./integers.cjs')(forms,{locals,captured,host});
    forms=cacheCapturedKeys(forms,{locals,changed,captured,ops,host});
    const candidates=new Map(),globalTargets=new Map();
    forms=require('./callbacks.cjs')(forms,{locals,changed,captured,host,ops,candidates,globalTargets});
    forms=inlineBaseCases(forms,changed).map(integerTests);
    forms=require('./globals.cjs').specialize(forms,{globalTargets,locals,changed});
    forms=require('./early.cjs')(forms,{locals,changed});
    forms=require('./layouts.cjs')(forms,{ops,host,changed,globalTargets});
    forms=require('./alternatives.cjs')(forms,{locals,integerMask});
    forms=require('./records.cjs')(forms,{ops,host,changed,locals});
    forms=require('./scans.cjs')(forms,{locals,host,captured});
    forms=require('./string-tests.cjs')(forms.map(comparisons),locals,captured,host);
    forms=require('./predicates.cjs')(forms,{locals,captured,candidates,host});
    forms=require('./string-cursors.cjs')(forms,{ops,locals,host});
    forms=require('./methods.cjs')(forms,{ops,locals,host});
    forms=require('./constructors.cjs')(forms,{ops,host});
    forms=cachePaths(fuseStrings(indexedMethods(forms,ops),ops),ops,host);
    forms=require('./runs.cjs')(forms,{ops,locals,captured});
    forms=require('./captures.cjs')(forms,{locals,changed,captured,ops});
    return require('./projections.cjs')(forms,{ops,host,changed});
};

// Only group additions whose leaves are already strings. In particular,
// preserve each conversion as an operand at the original evaluation
// point. Ordinary + can run valueOf and need not be string addition.
function fuseStrings(forms,ops) {
    let count=0;
    function pieces(x,out) {
        if(out.length>=6) return false;
        if(is(x,'%js-add')) return pieces(x[2],out)&&pieces(x[3],out);
        if(!is(x,'%js-to-string')&&!(typeof x==='string'&&x.startsWith('"'))) return false;
        out.push(x);
        return true;
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'%js-add')) {
            const args=[];
            if(pieces(x,args)&&args.length>=3) {
                count++;
                return ['%js-concat',String(ops.get('ConcatStrings')*8+args.length),
                    ...args.map(visit),...Array(6-args.length).fill('0')];
            }
        }
        return rewriteChildren(x,visit);
    }
    const output=forms.map(visit);
    if(count&&process.env.HOP_COIL_TRACE) console.error('string concatenations:',count);
    return output;
}

// Collapse consecutive named loads into one speculation boundary. The
// receiver expression is evaluated once before the first shape check.
// Neither a computed property nor a call can move across a lookup.
function cachePaths(forms,ops,host) {
    let insert=0;
    const plans=[];
    for(const [i,x] of forms.entries()) if(is(x,'define')&&is(x[2],'%host')&&
        (+x[2][1]>>3)===ops.get('Key')) insert=i+1;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        // Preserve independent polymorphic caches on short paths. Longer
        // paths amortize the shared plan and its single cold exit.
        if(is(x,'%js-get-name')&&is(x[2],'%js-get-name')&&is(x[2][2],'%js-get-name')) {
            const keys=[];
            while(keys.length<6&&is(x,'%js-get-name')) {
                keys.unshift(x[3]);
                x=x[2];
            }
            const id='path-cache-'+plans.length;
            plans.push(['define',id,host('PathCache',...keys)]);
            return ['%js-read-path',String(ops.get('ReadPath')*8+2),visit(x),id,String(keys.length),'0','0','0'];
        }
        return rewriteChildren(x,visit);
    }
    const result=forms.map(visit);
    if(plans.length&&process.env.HOP_COIL_TRACE) console.error('property paths:',plans.length);
    result.splice(insert,0,...plans);
    return result;
}

// Class method definitions and named stores in this compilation unit predict
// where a built-in name might designate a Scheme closure. Both call
// sequences still dispatch on the actual callee and accept either kind.
function declaredMethods(forms,ops) {
    const keys=new Map(), written=new Set();
    const host=(x,name)=>is(x,'%host')&&(Number(x[1])>>3)===ops.get(name);
    for(const x of forms) if(is(x,'define')&&host(x[2],'Key')) keys.set(x[1],x[2][2]);
    function collect(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'%js-put-name')) written.add(keys.get(x[3]));
        if(host(x,'Property')) written.add(x[3]);
        for(const part of x) collect(part);
    }
    forms.forEach(collect);
    return new Set([...keys].filter(([,k])=>written.has(k)).map(([id])=>id));
}

// When all consumers of a typeof result compare it with type names,
// keep the evaluated operand in the lexical cell instead. This handles
// switch lowering without either duplicating a getter or re-reading a
// mutable variable. Other uses still receive an ordinary JS string.
const typeTests=new Map([
    ['"undefined"',v=>['eq?',v,['if','#f','#f']]],
    ['"string"',v=>['%js-string?',v]],
    ['"number"',v=>['number?',v]],
    ['"boolean"',v=>['boolean?',v]],
    ['"function"',v=>['%js-function?',v]],
    ['"object"',v=>['%js-type-object?',v]],
    ['"symbol"',v=>['%js-symbol?',v]],
    ['"bigint"',v=>['%js-bigint?',v]]
]);
function lowerTypeTests(forms,ops,changed) {
    const isType=x=>is(x,'%host')&&Number(x[1])===(ops.get('Typeof')*8+1);
    const comparisons=new Map(), values=new Set();
    function mark(x,consumer) {
        if(!Array.isArray(x)) {
            if(!consumer) values.add(x);
            return;
        }
        if((is(x,'let')||is(x,'let*'))&&Array.isArray(x[1])) {
            for(const [id,rhs] of x[1]) {
                if(isType(rhs)&&!changed.has(id)) comparisons.set(id,rhs);
                mark(rhs);
            }
            for(const v of x.slice(2)) mark(v);
        } else if(is(x,'%js-strict-equal')||is(x,'%js-equal')) {
            mark(x[2],typeTests.has(x[3]));
            mark(x[3],typeTests.has(x[2]));
        } else x.forEach(v=>mark(v));
    }
    forms.forEach(v=>mark(v));
    for(const name of values) comparisons.delete(name);
    function emit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'%js-strict-equal')||is(x,'%js-equal')) {
            for(const i of [2,3]) {
                const test=typeTests.get(x[5-i]);
                if(test&&isType(x[i])) return test(emit(x[i][2]));
                if(test&&comparisons.has(x[i])) return test(x[i]);
            }
        }
        if(x.length===2&&comparisons.get(x[0])===x[1]&&x[1]!==undefined)
            return [x[0],emit(x[1][2])];
        if(isType(x)) {
            return ['let',[['typeof-value',emit(x[2])]],['cond',
                ...[...typeTests].slice(0,-1).map(([s,test])=>[test('typeof-value'),s]),
                ['else','"bigint"']]];
        }
        return rewriteChildren(x,emit);
    }
    return forms.map(emit);
}

// Object.keys returns a fresh dense array. If a lexical cell is used
// solely for length and subscript reads, its initial storage may be
// shared with the enumerator. Preserve the snapshot across mutations of
// the original object. Any subscript outside the dense portion can invoke
// JS (or expose the array as 'this'), so promote to an ordinary, private
// array *before* that read and keep using it thereafter.
function borrowKeys(forms,{locals,captured,ops,host}) {
    const borrowed=new Set(), escaping=new Set(), sources=new Map();
    function guarded(x) {
        return is(x,'let*')&&x.length===3&&is(x[2],'if')&&
               is(x[2][2],'%js-keys')&&is(x[2][3],'%js-call');
    }
    function init(id,x) {
        // A for-in step already owns a private snapshot. The indexed
        // read guards source identity, ordinal, key and current shape
        // even after a reassignment or a transition in user code.
        if(is(x,'%js-for-in-next')&&!captured.has(id)) sources.set(id,x.slice(3,5));
        if((is(x,'%js-keys')||guarded(x))&&locals.has(id)&&!captured.has(id)) borrowed.add(id);
        else if(!(is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f')) escaping.add(id);
        inspect(x);
    }
    function inspect(x) {
        if(!Array.isArray(x)) { escaping.add(x); return; }
        if(is(x,'set!')) return init(x[1],x[2]);
        if(lets.has(x[0])&&Array.isArray(x[1])) {
            for(const [id,rhs] of x[1]) init(id,rhs);
            for(const v of x.slice(2)) inspect(v);
            return;
        }
        if(is(x,'%js-length')&&typeof x[2]==='string') return;
        if(is(x,'%js-get')&&typeof x[2]==='string'&&typeof x[3]==='string') {
            inspect(x[3]);
            return;
        }
        if(is(x,'begin')) {
            // A bare discarded cell read has no observer.
            for(const v of x.slice(1,-1)) if(Array.isArray(v)) inspect(v);
            inspect(x.at(-1));
            return;
        }
        for(const v of x) inspect(v);
    }
    for(const form of forms) inspect(form);
    for(const name of escaping) borrowed.delete(name);
    if(!borrowed.size&&!sources.size) return forms;
    if(borrowed.size&&process.env.HOP_COIL_TRACE) console.error('borrowed key lists:',borrowed.size);
    const ordinal=x=>is(x,'%js-get')&&borrowed.has(x[2])&&
        typeof x[3]==='string'&&locals.has(x[3])?x.slice(2,4):sources.get(x);
    function value(id,rhs) {
        if(borrowed.has(id)&&guarded(rhs)) {
            const [,,branch]=rhs;
            return [rhs[0],rewrite(rhs[1]),['if',rewrite(branch[1]),value(id,branch[2]),rewrite(branch[3])]];
        }
        if(borrowed.has(id)&&is(rhs,'%js-keys'))
            return ['%js-key-vector',String(ops.get('KeyVector')*8+1),...rhs.slice(2).map(rewrite)];
        return rewrite(rhs);
    }
    function rewrite(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'set!')) return ['set!',x[1],value(x[1],x[2])];
        if(lets.has(x[0])&&Array.isArray(x[1])) {
            for(const [id,rhs] of x[1]) {
                const pair=ordinal(rhs);
                if(pair&&!captured.has(id)) sources.set(id,pair);
            }
            return [x[0],x[1].map(([id,rhs])=>[id,value(id,rhs)]),...x.slice(2).map(rewrite)];
        }
        const id=x[2];
        if(borrowed.has(id)) {
            if(is(x,'%js-length')) return ['if',['vector?',id],['vector-length',id],x];
            if(is(x,'%js-get')) return ['let',[['entry',['%js-key-at',id,x[3]]]],
                ['if','entry','entry',['begin',
                    ['if',['vector?',id],['set!',id,host('ArrayFromVector',id)]],x]]];
        }
        if(is(x,'%js-get')||is(x,'%js-has-own')) {
            const pair=ordinal(x[3]);
            if(pair) {
                if(process.env.HOP_COIL_TRACE) console.error('enumerated property:',x[0]);
                return [is(x,'%js-get')?'%js-get-enumerated':'%js-has-enumerated',
                    x[1],rewrite(x[2]),rewrite(x[3]),...pair,'enum-cache','0'];
            }
        }
        return rewriteChildren(x,rewrite);
    }
    return forms.map(rewrite);
}

// Split a small, parameter-only base case out of a recursive procedure.
// At each direct call the arguments still run exactly once and in order.
// A non-leaf call enters the worker past the already-evaluated test.
// The original procedure keeps its identity for all first-class uses.
function inlineBaseCases(forms,changed) {
    const simple=new Set([...bool,'and','or','%js-to-number','%js-length']);
    const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
    function worker(id,fn) {
        if(!is(fn,'lambda')||fn.length!==3||changed.has(id)||fn[1].some(v=>changed.has(v))) return;
        const args=fn[1], outer=fn[2];
        if(!is(outer,'%block')||outer.length!==3) return;
        const block=outer[2];
        const offset=is(block,'begin')?1:is(block,'let')&&Array.isArray(block[1])&&
            block[1].every(([,v])=>unit(v))?2:0;
        if(!offset||block.length<=offset+1) return;
        const test=block[offset];
        if(!is(test,'if')||!is(test[2],outer[1])||test[2].length!==2||!unit(test[3])) return;
        let cost=0;
        function valid(x) {
            if(!Array.isArray(x)) return args.includes(x)||x==='#t'||x==='#f'||/^-?[0-9]+$/.test(x);
            return unit(x)||(++cost<=4&&simple.has(x[0])&&x.slice(1).every(valid));
        }
        if(!valid(test[1])||!valid(test[2][1])) return;
        const target=id+'-recur';
        let count=0;
        const dispatch=['if',test[1],test[2][1],[target,...args]];
        function replace(x) {
            if(!Array.isArray(x)) return x;
            if(x[0]!==id||x.length!==args.length+1) return rewriteChildren(x,replace);
            ++count;
            return ['let',x.slice(1).map((v,i)=>[args[i],replace(v)]),dispatch];
        }
        const rest=[...block.slice(0,offset),...block.slice(offset+1).map(replace)];
        if(!count||count*cost>24) return;
        if(process.env.HOP_COIL_TRACE) console.error('inline recursive base case:',id,count);
        return [[target,['lambda',args,['%block',outer[1],rest]]],[id,['lambda',args,dispatch]]];
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'letrec')||is(x,'letrec*')) {
            const defs=x[1].flatMap(([id,v])=>{
                const rhs=visit(v);
                return worker(id,rhs)||[[id,rhs]];
            });
            return [x[0],defs,...x.slice(2).map(visit)];
        }
        return rewriteChildren(x,visit);
    }
    return forms.map(visit);
}

// Beta-reduce nonescaping lexical procedures with exactly one direct
// call site. This includes loops whose body was factored into a local
// procedure by the frontend. Alpha-renaming has already separated all
// lexical cells. A fresh let frame still binds the arguments on each
// iteration, including arguments captured by inner closures.
function inlineOnce(forms,changed) {
    const functions=new Map(),uses=new Map(),calls=new Map();
    function index(x) {
        if(!Array.isArray(x)) {
            if(typeof x==='string') uses.set(x,1+(uses.get(x)||0));
            return;
        }
        if(lets.has(x[0])&&Array.isArray(x[1])) {
            for(const [id,rhs] of x[1]) {
                if(is(rhs,'lambda')&&!changed.has(id)) functions.set(id,rhs);
                index(rhs);
            }
            for(const stmt of x.slice(2)) index(stmt);
            return;
        }
        if(typeof x[0]==='string') calls.set(x[0],x);
        for(const v of x) index(v);
    }
    forms.forEach(index);
    const targets=new Map();
    for(const [id,fn] of functions) {
        const call=calls.get(id);
        if(uses.get(id)===1&&call&&fn[1].length===call.length-1) targets.set(id,fn);
    }
    if(!targets.size) return forms;
    if(process.env.HOP_COIL_TRACE) console.error('single-use procedures:',targets.size);
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(lets.has(x[0])&&Array.isArray(x[1])) {
            const left=x[1].filter(([id])=>!targets.has(id)).map(([id,rhs])=>[id,visit(rhs)]);
            const rest=x.slice(2).map(visit);
            if(!left.length&&rest.length===1&&!is(rest[0],'define')) return rest[0];
            return [x[0],left,...rest];
        }
        const fn=targets.get(x[0]);
        if(fn) return ['let',fn[1].map((arg,i)=>[arg,visit(x[i+1])]),...fn.slice(2).map(visit)];
        return rewriteChildren(x,visit);
    }
    return forms.map(visit);
}

// Hop emits separate integer and double arms. A JS division already
// converts both integer operands to Number in the Scheme fast path.
// Avoid the redundant boxing, including the common (a / b) | 0 idiom.
function foldNumbers(node) {
    if(!Array.isArray(node)) return node;
    const x=rewriteChildren(node,foldNumbers);
    if(is(x,'if')&&x.length===4) {
        const [,cond,yes,no]=x;
        if((is(cond,'flonum?')||is(cond,'fixnum?'))&&typeof cond[1]==='string'&&
            /^-?[0-9]+$/.test(cond[1])&&Number.isSafeInteger(Number(cond[1])))
            return is(cond,'fixnum?')?yes:no;
        if(is(cond,'fixnum?')&&is(yes,'%js-div')&&is(no,'%js-div')&&
           typeof cond[1]==='string'&&cond[1]===no[2]&&is(yes[2],'exact->inexact')&&
           yes[2][1]===cond[1]&&typeof no[3]==='string'&&/^-?[0-9]+$/.test(no[3])&&
           typeof yes[3]==='string'&&Object.is(Number(yes[3]),Number(no[3]))) return no;
    }
    if((is(x,'let')||is(x,'let*'))&&x.length===3&&Array.isArray(x[1])&&x[1].length===1&&is(x[2],'%js-or')) {
        const [id,rhs]=x[1][0];
        if(is(rhs,'%js-div')&&x[2][2]===id&&x[2][3]==='0'&&
           typeof rhs[2]==='string'&&typeof rhs[3]==='string') {
            if(process.env.HOP_COIL_TRACE) console.error('fused division and ToInt32');
            return ['or',['%js-div-int32',rhs[2],rhs[3]],x];
        }
    }
    return x;
}

// A successful own-data lookup proves both hasOwnProperty and the
// immediately following read. Only look ahead through expressions that
// have no intervening evaluation. In particular, a getter, an object used
// as a key, or a replacement method must go through both original steps.
function reuseOwnReads(forms,locals) {
    let count=0;
    function firstRead(x,obj,key) {
        if(!Array.isArray(x)) return;
        if(is(x,'%js-get')&&x[2]===obj&&x[3]===key) return x;
        if(is(x,'begin')) return firstRead(x[1],obj,key);
        if((is(x,'let')||is(x,'let*'))&&Array.isArray(x[1])&&x[1].length)
            return firstRead(x[1][0][1],obj,key);
        if(is(x,'%js-get-name')||is(x,'%js-length')) return firstRead(x[2],obj,key);
    }
    function rewrite(node) {
        if(!Array.isArray(node)) return node;
        const x=node.map(rewrite);
        if(!is(x,'if')) return x;
        const test=x[1];
        let bindings=[],guard='#t',own=test,condition=test;
        if(is(test,'%js-truthy')&&is(test[2],'let*')&&test[2].length===3&&
           Array.isArray(test[2][1])&&is(test[2][2],'if')) {
            const [,check,hit,miss]=test[2][2];
            if(!is(check,'and')||!is(check[1],'eq?')||check[1][2]!=='native-has-own'||
               !is(check[2],'eq?')||check[2][2]!=='native-function-call') return x;
            bindings=test[2][1]; guard=check; own=hit;
            condition=['if',check,hit,[...test.slice(0,2),miss,...test.slice(3)]];
        }
        if(!is(own,'%js-has-own')) return x;
        const [,,obj,key,cache]=own;
        if(!locals.has(obj)||!locals.has(key)) return x;
        const read=firstRead(x[2],obj,key);
        if(!read) return x;
        const id='own-value-'+count++;
        const sentinel=['%js-temporal'],missing=['eq?',id,sentinel];
        const replace=v=>v===read?['if',missing,read,id]:Array.isArray(v)?v.map(replace):v;
        const lookup=['%js-try-own',obj,key,cache];
        // A negative cache entry answers the own test without a second
        // lookup. Only a true miss may run the generic call and getter.
        const body=['if',['if',missing,condition,['not',['eof-object?',id]]],replace(x[2]),...x.slice(3)];
        const result=['let',[[id,guard==='#t'?lookup:['if',guard,lookup,sentinel]]],body];
        return bindings.length?['let*',bindings,result]:result;
    }
    const result=forms.map(rewrite);
    if(count&&process.env.HOP_COIL_TRACE) console.error('shared own-property reads:',count);
    return result;
}

// A property selected by an immutable closure binding can use a
// monomorphic key/shape pair instead of hashing the string every time.
// The key is still checked, since closures can share a body and capture
// different values or capture an object with an observable conversion.
function cacheCapturedKeys(forms,{locals,changed,captured,ops,host}) {
    const sites=[];
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'%js-get')&&locals.has(x[3])&&captured.has(x[3])&&!changed.has(x[3])) {
            const id='member-cache-'+sites.length;
            sites.push(['define',id,host('MemberCache')]);
            return ['%js-get-member',String(ops.get('GetMember')*8+3),visit(x[2]),x[3],id,x[5],'0','0'];
        }
        return rewriteChildren(x,visit);
    }
    const [init,...body]=forms.map(visit);
    if(sites.length&&process.env.HOP_COIL_TRACE) console.error('lexical property keys:',sites.length);
    return [init,...sites,...body];
}

function integerMask(subject,values) {
    const ordered=[...new Set(values)].sort((a,b)=>a-b);
    const tests=[];
    for(let i=0;i<ordered.length;) {
        const lower=ordered[i];
        let mask=0n;
        while(i<ordered.length&&ordered[i]-lower<62)
            mask|=1n<<BigInt(ordered[i++]-lower);
        tests.push(mask===1n?['%js-number-eq?',subject,String(lower)]:
            ['%js-int-set?',subject,String(lower),String(mask)]);
    }
    return tests.length===1?tests[0]:['or',...tests];
}

// Collapse pure disjunctions of strict numeric comparisons on a single
// lexical cell. No conversions, getters, calls or stores may intervene.
// Keep aliases introduced by Hop's inliner local to their own subtree.
function integerTests(x) {
    if(!Array.isArray(x)) return x;
    const integer=v=>typeof v==='string'&&/^-?\d+$/.test(v)&&Number.isSafeInteger(+v);
    const equality=v=>{
        if(!is(v,'%js-strict-equal')) return;
        if(integer(v[3])) return [v[2],v[3]];
        if(integer(v[2])) return [v[3],v[2]];
    };
    if(is(x,'or')) {
        let subject;
        const values=[];
        function collect(v,env) {
            if(is(v,'or')) return v.slice(1).every(term=>collect(term,env));
            if((is(v,'let')||is(v,'let*'))&&v.length===3&&Array.isArray(v[1])&&v[1].length===1) {
                const [id,value]=v[1][0];
                if(typeof value!=='string') return false;
                const scope=Object.create(env);
                scope[id]=env[value]??value;
                if(!collect(v[2],scope)) return false;
                // A discarded read could have been an unbound global.
                return subject===scope[id];
            }
            const pair=equality(v);
            if(!pair||typeof pair[0]!=='string') return false;
            const id=env[pair[0]]??pair[0];
            subject??=id;
            values.push(Number(pair[1]));
            return id===subject;
        }
        if(collect(x,Object.create(null))&&values.length>=2) {
            return integerMask(subject,values);
        }
    }
    const pair=equality(x);
    return pair?['%js-number-eq?',integerTests(pair[0]),pair[1]]:rewriteChildren(x,integerTests);
}

// Hop emits explicit integer and floating-point arms around some
// comparisons. The generic JS comparison primitive already contains
// both arms, including mixed numbers and a left-to-right coercion
// fallback. Keep the expanded form until after integer-loop analysis.
const numericTests=new Map([['<','%js-lt'],['<=','%js-le'],['>','%js-gt'],['>=','%js-ge']]);
function comparisons(x) {
    if(!Array.isArray(x)) return x;
    if(!is(x,'if')||x.length!==4||!Array.isArray(x[2])||!numericTests.has(x[2][0]))
        return rewriteChildren(x,comparisons);
    const [,check,[op,a,b],other]=x;
    const typed=(v,kind,id)=>is(v,kind)&&v.length===2&&v[1]===id;
    const both=(v,kind)=>is(v,'and')&&v.length===3&&typed(v[1],kind,a)&&typed(v[2],kind,b);
    const integer=id=>/^-?\d+$/.test(id)&&Number.isSafeInteger(Number(id));
    const floats=(v,id)=>v===id||(is(v,'cond')&&v[1]?.length===2&&
        typed(v[1][0],'flonum?',id)&&v[1][1]===id);
    const direct=v=>is(v,numericTests.get(op))&&v[2]===a&&v[3]===b;
    if(typeof a==='string'&&typeof b==='string') {
        if(both(check,'fixnum?')&&is(other,'if')&&both(other[1],'flonum?')&&
           is(other[2],op)&&floats(other[2][1],a)&&floats(other[2][2],b)&&direct(other[3]))
            return other[3];
        if(direct(other)&&(both(check,'fixnum?')||typed(check,'fixnum?',a)&&integer(b)||
                            typed(check,'fixnum?',b)&&integer(a))) return other;
    }
    return rewriteChildren(x,comparisons);
}

// A call through a value obtained by indexing a collection commonly
// has one layout but a different method body per element. Capture the
// actual worker before evaluating arguments. On a miss use the original
// lookup and calling convention, including the original this expression.
function indexedMethods(forms,ops) {
    const indexed=new Set();
    let count=0;
    function element(v) {
        while(is(v,'let')||is(v,'let*')) v=v.at(-1);
        return is(v,'%js-get');
    }
    function find(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'set!')&&element(x[2])) indexed.add(x[1]);
        if(lets.has(x[0])&&Array.isArray(x[1]))
            for(const [id,value] of x[1]) if(element(value)) indexed.add(id);
        x.forEach(find);
    }
    forms.forEach(find);
    function visit(x) {
        if(!Array.isArray(x)) return x;
        const call=x.map(visit);
        const read=call[2],self=call[3];
        if(!is(call,'%js-call')||!indexed.has(self)||!is(read,'%js-get-name')||read[2]!==self||(+read[1]>>3)!==ops.get('GetName')) return call;
        const n=(+call[1]&7)-2;
        if(n<0||n>4) return call;
        const worker='indexed-worker-'+count++;
        const slow=[...read];
        slow[1]=String(ops.get('WarmMethod')*8+3);
        slow[4]=String(n);
        return ['let',[[worker,['%js-cached-worker',self,read[3],String(n)]]],
            ['if',worker,[worker,...call.slice(3,4+n)],[call[0],call[1],slow,...call.slice(3)]]];
    }
    const result=forms.map(visit);
    if(count&&process.env.HOP_COIL_TRACE) console.error('indexed method calls:',count);
    return result;
}
