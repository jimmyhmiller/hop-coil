// Find finite string inputs to Function and direct eval in Hopc's
// Scheme. Compile candidate bodies into ordinary Scheme closures with
// the same frontend. The native builtins perform argument conversions
// and check exact source equality at runtime. No guest code runs here.
'use strict';
const fs=require('node:fs');
const os=require('node:os');
const path=require('node:path');
const {spawnSync}=require('node:child_process');
const root=path.resolve(__dirname,'../../..');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const name=x=>typeof x==='string'?x.replace(/::\w+$/,''):null;
const globalName=x=>is(x,'js-global-object-get-name')&&is(x[2],'&')?x[2][1]?.s:null;

// Keep literal property values separate from their String conversions.
// Keys in an environment are alpha-renamed identifiers or global names.
const table=Symbol('constants'), conversion=Symbol('conversion');
// Bindings are local to a recursive visit. The enclosing scope does not
// change until that visit returns. Copying its whole identifier and literal
// table on each let made source discovery quadratic on large modules.
class Scope {
    constructor(parent) { this.parent=parent; this.locals=new Map(); }
    set(key,value) { this.locals.set(key,value); }
    get(key) {
        let scope=this;
        do {
            if(scope.locals.has(key)) return scope.locals.get(key);
            scope=scope.parent;
        } while(scope instanceof Scope);
        return scope.get(key);
    }
}
function idOf(x) {
    if(is(x,'js-let-ref')) return idOf(x[1]);
    if(typeof x==='string') return name(x);
    const key=globalName(x);
    if(key) return '!'+key;
}
function recordFields(x,env) {
    const id=idOf(x);
    if(id) return env.get('fields:'+id);
    if(!is(x,'let')||x.length!==3||!Array.isArray(x[1])||x[1].length!==1) return;
    const [[,shape]]=x[1];
    if(!is(shape,'js-cnst-table-ref')) return;
    const description=env.get(table)?.[+shape[1].literal]?.v;
    if(!description||![2,10].includes(+description[0].literal)) return;
    const obj=is(x[2],'js-object-literal-init!')?x[2][1]:x[2];
    if(!is(obj,'instantiateJsObject')) return;
    const values=obj.find(c=>is(c,'elements'))?.[1];
    const keys=description[1].v;
    if(!keys.length) return new Map();
    if(!is(values,'subvector')||values.length!==2+keys.length) return;
    const fields=new Map();
    keys.forEach((k,i)=>fields.set((Array.isArray(k)?k[0]:k).s,values[i+2]));
    return fields;
}
function objectString(fields,env) {
    if(!fields.has('toString')) return '[object Object]';
    let method=fields.get('toString');
    if(is(method,'js-host-method-value')) method=method[2];
    if(!is(method,'let')||method[1].length!==1) return;
    const [[,worker]]=method[1];
    if(!Array.isArray(worker)||name(worker[0])!=='lambda'||worker.length!==3) return;
    const result=worker[2];
    const state=env.get(conversion);
    // Propagate primitive expressions within one candidate only. This
    // collects possible strings without running any JS method. Cycles
    // and unknown operations give no candidate.
    if(state&&!state.active.has(fields)&&state.active.size<8) {
        state.active.add(fields);
        const value=string(result,env);
        state.active.delete(fields);
        return value;
    }
    if(is(result,'&')||is(result,'js-null')||is(result,'js-undefined')||
       typeof result==='boolean'||result?.literal!==undefined) return string(result,env);
}
function elements(x,env) {
    if(is(x,'js-vector->jsarray')&&is(x[1],'vector')) return x[1].slice(1);
    const id=idOf(x);
    if(id) return env.get('array:'+id);
}

// Candidate discovery is side-effect free. The constructor or eval
// still evaluates the original expression, including all coercions and
// getters, and dispatches by the exact string it observed.
function pattern(x,env) {
    if(is(x,'js-cnst-table-ref')) return env.get(+x[1]?.literal);
    if(!Array.isArray(x)||typeof x[0]!=='string'||!/^js-(?:new|call)[012]$/.test(x[0])||
       (globalName(x[2])!=='RegExp'&&x[2]!=='!RegExp')) return;
    const args=x.slice(x[0].startsWith('js-call')?4:3);
    const values=args.map(v=>is(v,'js-undefined')?'':string(v,env));
    if(!values.includes(undefined)) return values;
}
function string(x,env) {
    if(typeof x==='boolean') return String(x);
    if(x?.literal!==undefined&&/^-?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?$/i.test(x.literal))
        return String(Number(x.literal));
    const state=env.get(conversion);
    if(state) {
        if(--state.budget<0) return;
        const id=idOf(x);
        if(id) {
            if(state.written.has(id)) return state.written.get(id);
            const fields=env.get('fields:'+id);
            if(fields) return objectString(fields,env);
        }
        if(is(x,'js-tonumeric')||is(x,'js-tonumber')||is(x,'js-host-inc')||is(x,'js-host-dec')) {
            const input=string(x[1],env);
            if(input===undefined) return;
            const delta=is(x,'js-host-inc')?1:is(x,'js-host-dec')?-1:0;
            return String(Number(input)+delta);
        }
    }
    if(typeof x==='string') return env.get(name(x));
    if(is(x,'js-null')) return 'null';
    if(is(x,'js-undefined')) return 'undefined';
    if(is(x,'begin')) {
        if(state) for(const effect of x.slice(1,-1)) {
            if((is(effect,'js-put!')||is(effect,'js-unresolved-put!'))&&effect[1]==='%this'&&is(effect[2],'&'))
                state.written.set('!'+effect[2][1].s,string(effect[3],env));
            else if(is(effect,'set!')||is(effect,'js-let-set!'))
                state.written.set(name(effect[1]),string(effect[2],env));
            else if(string(effect,env)===undefined) return;
        }
        return string(x.at(-1),env);
    }
    if(typeof x?.[0]==='string'&&/^js-(?:new|call)[01]$/.test(x[0])) {
        const builtin=globalName(x[2])??name(x[2])?.replace(/^!/,'');
        const arg=x[x[0].startsWith('js-call')?4:3];
        if(builtin==='Object'&&(arg===undefined||is(arg,'js-null')||is(arg,'js-undefined')))
            return '[object Object]';
        if(builtin==='Object'||builtin==='String') return arg===undefined?'':string(arg,env);
        if(builtin==='Number') {
            const value=arg===undefined?'0':string(arg,env);
            if(value!==undefined) return String(Number(value));
        }
    }
    if(is(x,'js-get')||is(x,'js-get/debug')) {
        const key=string(x[2],env);
        const fields=recordFields(x[1],env);
        if(fields?.has(key)) {
            const expr=fields.get(key);
            if(is(expr,'&')||expr?.literal!==undefined||typeof expr==='boolean') return string(expr,env);
        }
        if(key!=='source'&&key!=='flags') return;
        const args=pattern(x[1],env);
        if(!args) return;
        try { return new RegExp(...args)[key]; }
        catch(e) { if(!(e instanceof SyntaxError)) throw e; return; }
    }
    if((is(x,'let')||is(x,'let*'))&&x.length===3&&Array.isArray(x[1])) {
        const fields=recordFields(x,env);
        if(fields) return objectString(fields,env);
        const inner=new Scope(env);
        for(const [id,value] of x[1]) {
            const binding=name(id);
            // A materialized primitive shadows any earlier object alias.
            const primitive=string(value,is(x,'let')?env:inner);
            inner.set('fields:'+binding,undefined);
            inner.set(binding,primitive);
        }
        return string(x[2],inner);
    }
    if(is(x,'if')&&x.length===4) {
        const first=string(x[2],env);
        if(first!==undefined&&first===string(x[3],env)) return first;
    }
    if(is(x,'js-let-ref')) return string(x[1],env);
    if(globalName(x)) return env.get('!'+globalName(x));
    if(is(x,'&')||is(x,'js-ascii->jsstring')) return x[1]?.s;
    if(is(x,'js-tostring')||is(x,'js-tojsstring')||is(x,'js-toprimitive-for-string')||
       is(x,'js-integer->jsstring')||is(x,'js-real->jsstring')) return string(x[1],env);
    if(typeof x?.[0]==='string'&&(x[0].startsWith('js-jsstring-append')||x[0]==='js-jsstring-concat')) {
        let value='';
        for(const arg of x.slice(1)) {
            const part=string(arg,env);
            if(part===undefined) return;
            value+=part;
            if(value.length>1<<20) return;
        }
        return value;
    }
}

// Infer a dynamic function constructor from the prototype installed
// on a function value. This is candidate discovery only. The native
// constructor checks the exact grammar, parameters and body at runtime.
function sourceKind(expr,types) {
    if(typeof expr==='string') return types.get(name(expr));
    if(!Array.isArray(expr)) return;
    const global=globalName(expr);
    if(global) return types.get('!'+global);
    if(is(expr,'js-let-ref')) return sourceKind(expr[1],types);
    if(is(expr,'begin')) return sourceKind(expr.at(-1),types);
    if((is(expr,'let')||is(expr,'let*')||is(expr,'letrec*'))&&Array.isArray(expr[1])) {
        // Hop's %super and class temporaries are reused across classes.
        // Resolve them at the class expression, in their lexical scope.
        const inner=new Scope(types);
        for(const [key,value] of expr[1])
            inner.set(name(key),sourceKind(value,is(expr,'let')?types:inner));
        return sourceKind(expr.at(-1),inner);
    }
    if(is(expr,'js-make-class')&&expr.includes(':__proto__')) {
        const parent=sourceKind(expr[expr.indexOf(':__proto__')+1],types);
        if(parent?.startsWith('ctor:')) return parent;
    }
    if(is(expr,'js-bind!')&&expr.includes(':value')) return sourceKind(expr[expr.indexOf(':value')+1],types);
    if(is(expr,'js-get')||is(expr,'js-get/debug')) {
        const key=string(expr[2],types);
        // A different global object can supply its own Function
        // constructor. This suggests a source only. The actual callee,
        // arguments and coercions remain observable at runtime.
        if(key==='Function') return 'ctor:function';
        const base=sourceKind(expr[1],types);
        if(key==='constructor'&&base?.startsWith('value:')) return 'ctor:'+base.slice(6);
        if(key==='prototype'&&base?.startsWith('ctor:')) return 'value:'+base.slice(5);
    }
    if(is(expr,'js-call1')&&(is(expr[2],'js-get')||is(expr[2],'js-get/debug'))&&
       string(expr[2][2],types)==='getPrototypeOf') return sourceKind(expr[4],types);
    if(is(expr,'js-host-method')&&expr[2]?.s==='getPrototypeOf') return sourceKind(expr[3],types);
    if(typeof expr[0]!=='string'||!/^js-make-(?:function|procedure)/.test(expr[0])) return;
    const proto=expr.includes(':__proto__')&&expr[expr.indexOf(':__proto__')+1];
    if(is(proto,'js-host-async-generator-function-prototype')) return 'value:async function*';
    if(is(proto,'js-host-async-function-prototype')) return 'value:async function';
    if(is(proto,'with-access::JsGlobalObject')&&proto.at(-1)==='js-generatorfunction-prototype')
        return 'value:function*';
    return 'value:function';
}

function discover(body,constants) {
    const found=new Map(), procedures=new Map(), bindings=new Map();
    const types=new Map([['!Function','ctor:function']]), aliases=[];
    let remaining=1<<20, visits=0;
    function collect(x) {
        if(!Array.isArray(x)||is(x,'quote')) return;
        if(is(x,'js-host-global-var')) aliases.push(['!'+x[1].s,['js-undefined']]);
        if(is(x,'define')&&Array.isArray(x[1])) procedures.set(name(x[1][0]),x);
        if((is(x,'js-put!')||is(x,'js-unresolved-put!'))&&x[1]==='%this'&&is(x[2],'&')) aliases.push(['!'+x[2][1].s,x[3]]);
        if((is(x,'let')||is(x,'let*')||is(x,'letrec*'))&&Array.isArray(x[1]))
            for(const binding of x[1]) if(Array.isArray(binding)) aliases.push(binding);
        if((is(x,'define')||is(x,'set!'))&&typeof x[1]==='string') {
            const value=x[2];
            aliases.push([x[1],value]);
            const fn=is(value,'js-bind!')?value[value.indexOf(':value')+1]:value;
            if(typeof fn?.[0]==='string'&&fn[0].startsWith('js-make-function')&&typeof fn[2]==='string')
                bindings.set(name(x[1]),name(fn[2]));
        }
        for(const v of x) collect(v);
    }
    function record(type,params,body) {
        const key=JSON.stringify([type,params,body]);
        if(found.has(key)||key.length>remaining||found.size>=256) return;
        remaining-=key.length;
        found.set(key,{type,params,body});
    }
    function constructor(fn,inputs,env) {
        const kind=sourceKind(fn,types);
        if(!kind?.startsWith('ctor:')) return;
        // Argument conversions can depend on previous conversions of
        // the same object. Keep any inferred writes local to this call.
        const scope=new Scope(env);
        scope.set(conversion,{written:new Map(),active:new Set(),budget:4096});
        const args=inputs.map(arg=>string(arg,scope));
        if(args.includes(undefined)) return;
        const body=args.pop()??'';
        record(kind.slice(5),args.join(','),body);
    }
    function walk(x,env,depth) {
        if(!Array.isArray(x)||is(x,'quote')||++visits>250000) return;
        if(is(x,'%js-direct-eval')||is(x,'js-host-eval')) {
            const index=is(x,'js-host-eval')?2:1;
            const body=string(x[index],env);
            if(body!==undefined) record(x[3-index]?'strict':'eval','',body);
        } else if(typeof x[0]==='string'&&/^js-(call|new)\d+$/.test(x[0])) {
            constructor(x[2],x.slice(x[0].startsWith('js-call')?4:3),env);
            if((is(x[2],'js-get')||is(x[2],'js-get/debug'))&&x[0].startsWith('js-call')) {
                const method=string(x[2][2],env);
                // Reflect.construct(fn, argv[, target]) and Reflect.apply(fn, self, argv).
                if(method==='construct'||method==='apply') {
                    const args=elements(x[method==='apply'?6:5],env);
                    if(args) constructor(x[4],args,env);
                }
            }
        } else if(is(x,'js-host-method')) {
            if(x[2].s==='call') constructor(x[1],x.slice(4),env);
            if(x[2].s==='apply') {
                const args=elements(x[4],env);
                if(args) constructor(x[1],args,env);
            }
        }
        if(typeof x[0]==='string'&&/^js-array-(?:maybe-)?(?:foreach|map|filter|some|every)-procedure$/.test(x[0])&&
           Array.isArray(x[2])&&name(x[2][0])==='lambda'&&depth<8) {
            const id=name(x[2][1][1]);
            const items=elements(x[1],env);
            if(id&&items) for(const v of items) {
                if(visits>250000||found.size>=256) break;
                const fields=recordFields(v,env);
                const scalar=fields?undefined:string(v,env);
                if(!fields&&scalar===undefined) continue;
                const inner=new Scope(env);
                if(fields) inner.set('fields:'+id,fields);
                inner.set(id,scalar);
                walk(x[2],inner,depth+1);
            }
        }
        if((is(x,'let')||is(x,'let*')||is(x,'letrec*'))&&Array.isArray(x[1])) {
            const inner=new Scope(env);
            for(const binding of x[1]) {
                if(!Array.isArray(binding)) continue;
                const scope=x[0]==='let'?env:inner;
                walk(binding[1],scope,depth);
                bind(inner,name(binding[0]),binding[1],scope,true);
            }
            for(const v of x.slice(2)) walk(v,inner,depth);
            return;
        }
        const indirect=typeof x[0]==='string'&&/^js-call\d+(-jsprocedure)?$/.test(x[0]);
        const id=globalName(x[2]);
        const callee=id===null?name(x[2]):'!'+id;
        const proc=procedures.get(indirect?bindings.get(callee):name(x[0]));
        if(proc&&depth<8) {
            const params=proc[1].slice(1);
            const args=x.slice(indirect?3:1).map(v=>string(v,env));
            if(args.some(v=>v!==undefined)) {
                const inner=new Scope(env);
                params.forEach((p,i)=>inner.set(name(p),args[i]));
                for(const v of proc.slice(2)) walk(v,inner,depth+1);
            }
        }
        for(const v of x) walk(v,env,depth);
    }
    function bind(env,id,expr,scope,shadow) {
        const fields=recordFields(expr,scope),array=elements(expr,scope);
        const value=fields?objectString(fields,scope):string(expr,scope);
        if(fields) env.set('fields:'+id,fields);
        if(array) env.set('array:'+id,array);
        if(shadow||value!==undefined) env.set(id,value);
    }
    collect(body);
    const literals=new Map([['!undefined','undefined'],['!NaN','NaN'],['!Infinity','Infinity']]);
    literals.set(table,constants);
    constants.forEach(({v:[tag,source,flags]},i)=>{
        if([1,3,4,5].includes(+tag.literal)) literals.set(i,[source.s,flags?.s??'']);
    });
    for(let i=0;i<8;i++) {
        const previous=types.size+literals.size;
        for(const [key,expr] of aliases) {
            const id=name(key);
            if(!id) continue;
            const kind=sourceKind(expr,types);
            if(kind) types.set(id,kind);
            bind(literals,id,expr,literals,false);
        }
        if(previous===types.size+literals.size) break;
    }
    walk(body,literals,0);
    return [...found.values()];
}

// Direct eval needs the caller's environment. Only compile expression
// scripts without lexical references or context-sensitive forms.
function closed(node) {
    if(!node||typeof node!=='object') return true;
    if(['Identifier','PrivateIdentifier','ThisExpression','Super','MetaProperty','ImportExpression',
        'FunctionExpression','ArrowFunctionExpression','ClassExpression'].includes(node.type)) return false;
    return Object.values(node).every(closed);
}

const evalPrefix=strict=>strict?'"use strict";\n':'';
function factory(input,parse) {
    const {type,params,body}=input;
    const opts={ecmaVersion:'latest',sourceType:'script'};
    try {
        if(type!=='strict'&&type!=='eval') {
            // Parse the parameters and body separately too. Unmatched
            // delimiters and comments cannot span these boundaries.
            const verify=source=>{
                const nodes=parse(source,opts).body;
                return nodes.length===1&&nodes[0].type==='FunctionDeclaration'&&nodes[0].end===source.length;
            };
            const functionText=(args,code)=>type+' anonymous('+args+'\n) {\n'+code+'\n}';
            const src=functionText(params,body);
            if(!verify(functionText(params,''))||!verify(functionText('',body))||!verify(src))
                return {syntax:true};
            // A named expression would bind its own name in its body.
            return {code:'function(){ return ('+src.replace(type+' anonymous',type)+'); }'};
        }
        const prefix=evalPrefix(type==='strict');
        const code=prefix+body;
        const statements=parse(code,opts).body.slice(prefix?1:0).filter(n=>n.type!=='EmptyStatement');
        if(statements.some(n=>n.type!=='ExpressionStatement'||!closed(n.expression))) return;
        const expressions=statements.map(n=>'('+code.slice(n.expression.start,n.expression.end)+'\n)');
        return {code:'function(){'+prefix+'return '+(expressions.join(',')||'void 0')+';}'};
    } catch(e) {
        if(e instanceof SyntaxError) return {syntax:true};
        throw e;
    }
}

function compile(source,component) {
    const work=fs.mkdtempSync(path.join(os.tmpdir(),'hop-sources-'));
    const hop=path.join(root,'out/js/hop');
    const env={...process.env,DYLD_LIBRARY_PATH:path.join(hop,'lib/hop/3.7.0')+
        (process.env.DYLD_LIBRARY_PATH?':'+process.env.DYLD_LIBRARY_PATH:'')};
    const run=(cmd,args)=>{
        const result=spawnSync(cmd,args,{cwd:work,encoding:'utf8',env,maxBuffer:64*1024*1024});
        if(result.error) throw result.error;
        if(result.status!==0) throw Error('source compilation failed: '+result.stderr.slice(-2000));
        return result.stdout;
    };
    try {
        fs.writeFileSync(path.join(work,'sources.js'),source);
        run(path.join(hop,'bin/hopc'),['-O2','-fno-ccall','-fno-propcache','-fno-pce',
            '--js-option','scheme-host','true',
            ...(component?['--js-option','scheme-component','true','--js-no-commonjs-export']:[]),
            '--safe','-s','-o','sources.scm','sources.js']);
        const forms=run(path.join(root,'build/read-hop'),['sources.scm']).trim().split('\n').map(x=>JSON.parse(x));
        return component?require('./locations.cjs').annotate(forms):forms;
    } finally {
        fs.rmSync(work,{recursive:true,force:true});
    }
}

module.exports=function sources(body,find,input,component) {
    const usesFunction=find(body,x=>globalName(x)==='Function'||x.includes('!Function')||
        (is(x,'&')&&x[1]?.s==='Function'));
    if(!usesFunction&&!find(body,x=>is(x,'%js-direct-eval')||is(x,'js-host-eval')||
        (is(x,'&')&&x[1]?.s==='constructor'))) return;
    const candidates=discover(body,find(input,x=>is(x,'js-constant-init'))?.[2]?.v??[]);
    // A function can return any of the four constructors. Their empty
    // bodies are closed, regardless of how a constructor was obtained.
    if(usesFunction||candidates.some(c=>c.type.includes('function'))) {
        for(const type of ['function','async function','function*','async function*'])
            if(!candidates.some(c=>c.type===type&&!c.body&&!c.params))
                candidates.push({type,params:'',body:''});
    }
    if(!candidates.length) return;
    const {parse}=require(path.join(root,'out/js/apps/node_modules/acorn'));
    const table=[],code=[];
    for(const candidate of candidates) {
        const result=factory(candidate,parse);
        if(!result) continue;
        if(!result.syntax) code.push('__coil_source('+table.length+','+result.code+');');
        table.push({...candidate,syntax:!!result.syntax});
    }
    if(process.env.HOP_COIL_TRACE) console.error('precompiled JS sources:',code.length);
    if(!code.length) return {table};
    const source=code.join('\n');
    const forms=compile(source,component);
    const worker=find(forms,x=>is(x,'js-worker-push!')&&x[2]?.s==='nodejs-toplevel');
    const scope=find(worker,x=>is(x,'letrec*')&&
        x.slice(2).some(d=>is(d,'begin')&&is(d[1],'nodejs-eval')));
    const main=scope?.at(-1);
    if(!is(main,'let')||main[1].length) throw Error('unsupported source prologue');
    // Only take the factory values. No synthetic marker is installed
    // on the global object, and no factory body runs during registration.
    for(const call of main.slice(2)) {
        if(!is(call,'js-call2')||globalName(call[2])!=='__coil_source') continue;
        const row=table[+call[4].literal];
        if(!row||row.syntax||row.expression) throw Error('invalid source factory index');
        row.expression=call[5];
    }
    if(table.some(row=>!row.syntax&&!row.expression)) throw Error('missing source factory');
    return {table,forms,scope,source};
};

module.exports.evalIndex=function evalIndex(body,strict,goal=0,privateContext=false) {
    const {Parser}=require(path.join(root,'out/js/apps/node_modules/acorn'));
    // Eval still uses the Script grammar. Only the immediate enclosing
    // this environment can add permission for new.target, super.x and
    // super(). An ordinary nested function starts a new environment.
    class EvalParser extends Parser {
        constructor(...args) {
            super(...args);
            // Hop already resolved the outer private names by identity.
            // Nested class declarations still use normal syntax checks.
            if(privateContext) this.enterClassBody();
        }
        outerThis() { return this.currentThisScope()===this.scopeStack[0]; }
        get allowNewDotTarget() { return super.allowNewDotTarget||goal>=1&&this.outerThis(); }
        get allowSuper() { return super.allowSuper||goal>=2&&this.outerThis(); }
        get allowDirectSuper() { return super.allowDirectSuper||goal===3&&this.outerThis(); }
    }
    try {
        const prefix=evalPrefix(strict), source=prefix+body;
        const tree=EvalParser.parse(source,{ecmaVersion:'latest',sourceType:'script'});
        const metadata=require('./function-text.cjs');
        // Hop parsed the original body under its caller's strictness.
        // The synthetic strict directive belongs to validation only.
        const ranges=metadata.ranges(tree,source).map(row=>row.map(pos=>pos-prefix.length));
        return metadata.index(body,ranges);
    } catch(e) {
        if(e instanceof SyntaxError) return false;
        throw e;
    }
};
