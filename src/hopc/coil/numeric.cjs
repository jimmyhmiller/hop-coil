// Scalar replacement for counted loops over short arrays of records.
// Work on the lowered Scheme terms. A bounded symbolic evaluation of one
// iteration must account for every read, write and control edge. The only
// effects allowed are updates of locals and numeric own data properties.
// A runtime guard checks the full input layout before the first write.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unknown=Symbol('unknown test');
const reject=Symbol('not a numeric region');
const check=test=>{if(!test) throw reject;};
const numeric=x=>typeof x==='number'||x?.kind==='number';
const key=x=>typeof x==='number'?(Object.is(x,-0)?'-0':String(x)):x.id;
const arithmetic={Increment:'+',Decrement:'-',Add:'+',Sub:'-',Mul:'*',Div:'/',Sqrt:'sqrt',Less:'<',LessEq:'<=',Greater:'>',GreaterEq:'>='};
const compare={'<':(x,y)=>x<y,'<=':(x,y)=>x<=y,'>':(x,y)=>x>y,'>=':(x,y)=>x>=y,'=':(x,y)=>x===y};

function exactDivision(x,names) {
    // Hop lowers division by 2^k to quotient on the exact integer
    // path. The mask proves that truncation discards no bits.
    const [,guard,then,no]=x;
    const yes=is(then,'exact->inexact')&&then.length===2?then[1]:then;
    if(is(yes,'quotient')&&yes.length===3&&typeof yes[1]==='string'&&
       is(guard,'and')&&guard.length===3&&is(guard[1],'fixnum?')&&guard[1][1]===yes[1]&&
       is(guard[2],'=')&&guard[2][2]==='0'&&(is(guard[2][1],'%host')||is(guard[2][1],'%js-bit-and'))&&
       names[Number(guard[2][1][1])>>3]==='And'&&guard[2][1][2]===yes[1]&&
       is(no,'%js-div')&&no[2]===yes[1]&&no[3]===yes[2]) {
        const d=Number(yes[2]);
        if(Number.isInteger(d)&&d>0&&d<=2147483648&&(d&(d-1))===0&&
           Number(guard[2][1][3])===d-1) return no;
    }
}

class Region {
    constructor(context) {
        this.context=context;
        this.fields=new Map();
        this.terms=new Map();
        this.inputs=new Map();
        this.array=null;
        this.steps=0;
        this.pure=0;
        this.depth=0;
    }
    number(op,args) {
        check(args.every(numeric));
        const id=op+':'+args.map(key).join(',');
        if(this.terms.has(id)) return this.terms.get(id);
        check(this.terms.size<768);
        const term={kind:'number',op,args,id:'calculation-'+this.terms.size};
        this.terms.set(id,term);
        return term;
    }
    operand(v) {
        if(typeof v!=='number') return v.id;
        if(Object.is(v,-0)) return '-0.0';
        const s=String(v);
        return /[.e]/.test(s)?s:s+'.0';
    }
    expression({op,args}) {
        const actuals=args.map(this.operand);
        return op==='sqrt'?this.context.host('Sqrt',actuals[0]):[({'+':'%add','-':'%sub','*':'%mul','/':'%div'})[op],...actuals];
    }
    property(row,site) {
        check(row?.kind==='row');
        const name=this.context.keys.get(site);
        check(name);
        const id=row.index+':'+name;
        if(!this.fields.has(id)) {
            check(this.fields.size<96);
            const index=this.fields.size;
            const initial={kind:'number',id:'component-'+index};
            this.fields.set(id,{index,row:row.index,name,value:initial,initial,written:false});
        }
        return this.fields.get(id);
    }
    sequence(xs,env) {
        let result;
        for(const x of xs) result=this.evaluate(x,env);
        return result;
    }
    branch(test,then,other,env) {
        if(test===true) return this.evaluate(then,env);
        if(test===false) return other===undefined?undefined:this.evaluate(other,env);
        // A representation test can be dropped only if both paths compute
        // exactly the same operations, in the same order, on the same inputs.
        check(test===unknown&&other!==undefined);
        this.pure++;
        const left=this.evaluate(then,env);
        const right=this.evaluate(other,env);
        this.pure--;
        check(Object.is(left,right));
        return left;
    }
    compareBound(token,left,right) {
        check(token==='<'&&left===this.counter&&right===this.limit);
        return this.test;
    }
    evaluate(x,env) {
        check(++this.steps<50000);
        if(!Array.isArray(x)) {
            if(x==='#f') return false;
            if(x==='#t') return true;
            if(typeof x==='string'&&/^-?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?$/.test(x)) {
                const v=Number(x);
                check(Number.isFinite(v));
                return v;
            }
            check(env.has(x));
            return env.get(x).value;
        }
        const [head,...args]=x;
        const evaluate=v=>this.evaluate(v,env);
        switch(head) {
        case '%js-check-let': {
            // On the fast path only, region inputs have passed the numeric
            // or array guard. A TDZ marker fails both and takes the original
            // loop, preserving the order of errors even with zero iterations.
            check(this.guardedInputs&&this.guardedInputs.has(args[1]));
            return evaluate(args[1]);
        }
        case '%js-checked-sqrt':
            this.sqrt=true;
            return this.number('sqrt',[evaluate(args[0])]);
        case 'let': case 'let*': case 'letrec': case 'letrec*': {
            check(Array.isArray(args[0]));
            const inner=new Map(env);
            // A read of a recursive binding before it is initialized is
            // not a reference to the outer binding of the same name.
            if(head.startsWith('letrec')) for(const [id] of args[0]) inner.delete(id);
            const initial=head==='letrec'?new Map(inner):head==='let'?env:inner;
            for(const [id,value] of args[0]) {
                inner.set(id,{value:this.evaluate(value,initial)});
            }
            return this.sequence(args.slice(1),inner);
        }
        case 'begin': return this.sequence(args,env);
        case 'set!': {
            check(!this.pure&&env.has(args[0]));
            const cell=env.get(args[0]);
            check(!cell.readonly);
            cell.value=evaluate(args[1]);
            return;
        }
        case 'if': {
            const [guard,yes,no]=args;
            const division=exactDivision(x,this.context.names);
            if(division) return evaluate(division);
            return this.branch(evaluate(guard),yes,no,env);
        }
        case 'cond': {
            const [[condition,expr],...rest]=args;
            check(args[0].length===2);
            if(condition==='else') return evaluate(expr);
            return this.branch(evaluate(condition),expr,rest.length?['cond',...rest]:undefined,env);
        }
        case 'and': {
            let result=true;
            for(const arg of args) {
                const v=evaluate(arg);
                check(v===true||v===false||v===unknown);
                if(v===false) return false;
                if(v===unknown) result=unknown;
            }
            return result;
        }
        case 'not': {
            const t=evaluate(args[0]);
            check(typeof t==='boolean');
            return !t;
        }
        case 'fixnum?': case 'flonum?': {
            const v=evaluate(args[0]);
            check(numeric(v));
            if(typeof args[0]==='string'&&/^-?\d+$/.test(args[0])&&Number.isSafeInteger(v))
                return head==='fixnum?';
            return unknown;
        }
        case 'exact->inexact': {
            const v=evaluate(args[0]); check(numeric(v)); return v;
        }
        case 'do': {
            check(!this.pure&&args[0].length===0);
            for(let count=0;count<=32;count++) {
                const stop=evaluate(args[1][0]);
                check(typeof stop==='boolean');
                if(stop) return this.sequence(args[1].slice(1),env);
                this.sequence(args.slice(2),env);
            }
            throw reject;
        }
        }
        if(this.context.functions.has(head)) {
            check(!this.pure&&this.depth<4);
            const [,params,...body]=this.context.functions.get(head);
            check(params.length===args.length+1);
            const inner=new Map();
            args.forEach((arg,i)=>inner.set(params[i+1],{value:evaluate(arg)}));
            this.depth++;
            const result=this.sequence(body,inner);
            this.depth--;
            return result;
        }
        const host=head==='%host'||typeof head==='string'&&head.startsWith('%js-')&&x.length===8;
        const op=host?this.context.names[Number(x[1])>>3]:head;
        const params=host?x.slice(2,2+(Number(x[1])&7)):args;
        switch(op) {
        case 'Length': {
            const a=evaluate(params[0]);
            check(a?.kind==='array');
            return a.size;
        }
        case 'Get': {
            const a=evaluate(params[0]), i=evaluate(params[1]);
            check(a?.kind==='array'&&Number.isInteger(i)&&i>=0&&i<a.size);
            return {kind:'row',index:i};
        }
        case 'GetName': return this.property(evaluate(params[0]),params[1]).value;
        case 'PutName': {
            check(!this.pure&&(params[3]==='#t'||params[3]==='#f'));
            const field=this.property(evaluate(params[0]),params[1]);
            const v=evaluate(params[2]);
            check(numeric(v));
            field.value=v;
            field.written=true;
            return v;
        }
        case 'ToNumeric': case 'ToNumber': {
            const v=evaluate(params[0]);
            check(numeric(v));
            return v;
        }
        }
        const token=Object.hasOwn(arithmetic,op)?arithmetic[op]:op;
        if(Object.hasOwn(compare,token)) {
            const [l,r]=params.map(evaluate);
            check(numeric(l)&&numeric(r));
            if(typeof l==='number'&&typeof r==='number') return compare[token](l,r);
            return this.compareBound(token,l,r);
        }
        check(['+','-','*','/','sqrt'].includes(token));
        check(params.length===(token==='sqrt'?1:2));
        const values=params.map(evaluate);
        // Fold only bounded integer operations, including induction steps.
        if((token==='+'||token==='-')&&values.every(Number.isSafeInteger)) {
            const v=token==='+'?values[0]+values[1]:values[0]-values[1];
            if(Number.isSafeInteger(v)) return v;
        }
        return this.number(token,values);
    }
    promote(original) {
        const [[counter,init]]=original[1], loop=original[2];
        check(init==='0'&&is(loop,'do')&&loop[1].length===0&&loop[2].length===2&&
            is(loop[2][0],'not')&&loop.length>=5);
        const test=loop[2][0][1];
        const comparison=this.context.find(test,t=>(is(t,'<')||is(t,'%js-lt'))&&
            t[is(t,'<')?1:2]===counter);
        const slot=x=>is(x,'%js-check-let')?x[2]:x;
        let limit=slot(comparison?.at(is(comparison,'%js-lt')?3:2));
        if(is(test,'let')&&test[1].length===1&&test[1][0][0]===limit)
            limit=slot(test[1][0][1]);
        check(typeof limit==='string'&&limit!==counter);
        this.guardedInputs=new Set([limit]);
        this.counter={kind:'number',id:'iteration'};
        this.limit={kind:'number',id:'rounds'};
        this.test=Symbol('loop comparison');
        const env=new Map([[counter,{value:this.counter}],[limit,{value:this.limit,readonly:true}]]);
        if(/^[0-9]+$/.test(limit)) this.limit=Number(limit);
        this.pure++;
        check(this.evaluate(test,env)===this.test);
        check(this.evaluate(loop[2][1],env)===undefined);
        this.pure--;
        this.evaluate(loop.at(-1),env);
        check(env.get(counter).value===this.number('+',[this.counter,1]));
        this.terms.clear();
        const inputs=new Map();
        // Each call must have a unique immutable Scheme definition. All
        // referenced data enters through an explicit formal parameter.
        for(const call of loop.slice(3,-1)) {
            check(Array.isArray(call)&&this.context.functions.has(call[0]));
            for(const actual of call.slice(1)) {
                const arg=slot(actual);
                if(typeof arg!=='string'||!arg.startsWith('h')) continue;
                check(arg!==counter);
                if(inputs.has(arg)) continue;
                let input;
                if(this.context.sizes.has(arg)) {
                    check(this.array===null);
                    this.array=arg;
                    input={kind:'array',size:this.context.sizes.get(arg)};
                    check(input.size>0&&input.size<=32);
                } else {
                    input={kind:'number',id:'input-'+this.inputs.size};
                    this.inputs.set(arg,input);
                }
                inputs.set(arg,{value:input,readonly:true});
                this.guardedInputs.add(arg);
            }
            this.evaluate(call,inputs);
        }
        check(this.array&&this.fields.size>0&&this.terms.size>0);
        return this.emit(original,limit,inputs.get(this.array).value.size);
    }
    emit(original,limit,size) {
        const {host}=this.context;
        const slots=[...this.fields.values()];
        const writes=slots.filter(f=>f.written);
        check(writes.length);
        const plan=['vector',...slots.flatMap(f=>[String(f.row),f.name,f.written?'#t':'#f'])];
        const read=x=>['%flonum-check',['inexact',x]];
        const bindings=slots.map(f=>[f.initial.id,read(['vector-ref','state',String(3*f.index)])]);
        const tests=['and',['fixnum?',limit],['>',limit,'0'],['<=',limit,'9007199254740991']];
        if(this.sqrt) tests.push(host('StandardSqrt'));
        for(const [name,v] of this.inputs) {
            tests.push(['or',['fixnum?',name],['flonum?',name]]);
            bindings.push([v.id,read(name)]);
        }
        const name=this.operand;
        const terms=[...this.terms.values()].map(term=>[term.id,this.expression(term)]);
        const step=['repeat',['%sub','remaining','1'],...writes.map(f=>name(f.value))];
        const done=host('Scatter','state','layout',['vector',...writes.map(f=>f.initial.id)]);
        const loop=['let','repeat',[['remaining',['%fixnum-check',limit]],
            ...writes.map(f=>[f.initial.id,bindings[f.index][1]])],
            ['if',['=','remaining','0'],done,['let*',terms,step]]];
        const constants=bindings.filter((_,i)=>!slots[i]?.written);
        if(process.env.HOP_COIL_TRACE) console.error('numeric loop:',size,'rows,',slots.length,'fields,',terms.length,'operations');
        return ['let*',[['layout',plan],['state',['and',tests,host('Gather',this.array,String(size),'layout')]]],
            ['if','state',['let',constants,loop],original]];
    }
}

module.exports=function promoteLoops(forms,{ops,sites,host,find}) {
    const names=[...ops.keys()];
    const functions=new Map(), sizes=new Map(), bound=new Set(), ambiguous=new Set();
    const keys=new Map(sites.map(([,name,expression])=>[name,expression[2]]));
    function shapeHint(id,init) {
        if(is(init,'%js-array-of')||is(init,'%host')&&names[Number(init[1])>>3]==='ArrayOf') {
            let n=Number(init[1])&7;
            if(n===7&&is(init[2],'vector')) n=init[2].length-1;
            sizes.set(id,n);
        }
    }
    function bind(id,init) {
        if(bound.has(id)) ambiguous.add(id);
        bound.add(id);
        shapeHint(id,init);
        if(is(init,'lambda')) functions.set(id,['define',[id,...init[1]],...init.slice(2)]);
    }
    function collect(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'define')) {
            if(Array.isArray(x[1])) {
                const [id,...params]=x[1];
                bind(id); functions.set(id,x);
                params.forEach(p=>bind(p));
            } else bind(x[1],x[2]);
        } else if(is(x,'lambda')) x[1].forEach(p=>bind(p));
        else if(is(x,'set!')) {
            ambiguous.add(x[1]);
            // Hop initializes module-level variables after binding
            // placeholders. Gather verifies the actual array and all
            // field descriptors before using this size hint.
            shapeHint(x[1],x[2]);
        }
        else if(is(x,'%block')) bind(x[1]);
        else if(['let','let*','letrec','letrec*'].includes(x[0])) {
            const named=typeof x[1]==='string';
            if(named) bind(x[1]);
            for(const [id,value] of x[named?2:1]) bind(id,value);
        }
        x.forEach(collect);
    }
    collect(forms);
    for(const id of ambiguous) functions.delete(id);
    const context={functions,sizes,keys,names,host,find};
    if(!sizes.size||!functions.size) return forms;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if((is(x,'let')||is(x,'letrec'))&&Array.isArray(x[1])&&x[1].length===1&&x.length===3&&is(x[2],'do')) {
            try { return new Region(context).promote(x); }
            catch(e) { if(e!==reject) throw e; }
        }
        return rewriteChildren(x,visit);
    }
    return forms.map(visit);
};

// Shared bounded evaluator for numeric regions over typed views.
// Selectors for the Scheme inexact library's unary operations.
const inexactFunctions=new Map(['exp','log','sin','cos','tan','asin','acos','atan'].map((name,i)=>['"'+name+'"',i]));
module.exports.symbolic={Region,is,key,check,numeric,reject,exactDivision,inexactFunctions};
