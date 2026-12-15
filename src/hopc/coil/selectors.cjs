// Project comparisons onto columns. A loop over a captured selection
// must compare the same field of the left and right items, return on
// either nonzero result and continue on ties. Evaluate the body for
// all three relations. A selector tested against literals partitions
// the possible strings into those literals and one remaining case.
'use strict';
const {Region,is,check,reject}=require('./numeric.cjs').symbolic;
const captured=Symbol('order'), selector=Symbol('selector'), exit=Symbol('exit');
const literal=x=>typeof x==='string'&&x.startsWith('"');
const compare=(op,d)=>({'<':d<0,'>':d>0,'<=':d<=0,'>=':d>=0,'=':d===0})[op];

class Projection extends Region {
    constructor(context,relation,label,strings) {
        super(context);
        this.relation=relation;
        this.label=label;
        this.strings=strings;
        this.items=[{kind:'item',side:1},{kind:'item',side:-1}];
        this.differences=this.items.map(({side})=>({kind:'number',difference:side}));
        this.columns=this.items.map(({side})=>({kind:'number',side}));
    }
    property(item,site) {
        const key=site===selector?'#t':this.context.keys.get(site);
        check(this.active&&item?.kind==='item'&&(literal(key)||key==='#t'));
        if(!this.key) this.key=key;
        check(key===this.key);
        return {value:this.columns[item.side===1?0:1]};
    }
    pair(l,r) {
        check(l?.kind==='number'&&r?.kind==='number'&&l.side&&l.side===-r.side);
        return l.side;
    }
    number(op,args) {
        check(op==='-'&&!this.strings);
        return this.differences[this.pair(...args)===1?0:1];
    }
    compareBound(op,l,r) {
        if(l?.difference&&r===0) return compare(op,l.difference*this.relation);
        if(l===0&&r?.difference) return compare(op,-r.difference*this.relation);
        return compare(op,this.pair(l,r)*this.relation);
    }
    evaluate(x,env) {
        if(literal(x)) return x;
        if(!Array.isArray(x)) return super.evaluate(x,env);
        const h=x[0], ev=v=>this.evaluate(v,env);
        if(h==='%host'&&+x[1]===this.context.iterate) {
            const [, ,source,loop,receiver,close]=x;
            check(!this.loop&&this.pure===1&&ev(source)===captured&&is(loop,'lambda')&&
                loop[1].length===2&&receiver===this.context.globalVar&&close==='#t');
            // Only cells born inside the body may change. With no loop
            // carried state, a single iteration proves the induction.
            const inner=new Map();
            for(const [name,{value}] of env) inner.set(name,{value,readonly:true});
            inner.set(loop[1][0],{value:selector,readonly:true});
            inner.delete(loop[1][1]);
            this.loop=this.active=true;
            this.pure--;
            this.sequence(loop.slice(2),inner);
            this.pure++;
            this.active=false;
            return;
        }
        if(h===this.returnId) {
            check(!this.pure&&this.active&&x.length===2&&
                is(x[1],'%js-close-iterator')&&x[1][3]==='1');
            this.result=ev(x[1][2]);
            throw exit;
        }
        if(h==='%js-array?') {
            // The projection guard accepts only ordinary objects.
            check(ev(x[1])?.kind==='item');
            return false;
        }
        if(h==='%js-get') {
            const item=ev(x[2]);
            check(ev(x[3])===selector);
            return this.property(item,selector).value;
        }
        if(h==='%js-strict-equal') {
            const a=ev(x[2]), b=ev(x[3]);
            if(a===selector||b===selector) {
                const actual=a===selector?b:a;
                check(literal(actual));
                this.context.labels.add(actual);
                return this.label===actual;
            }
            return this.compareBound('=',a,b);
        }
        if(h==='%js-truthy') {
            const v=ev(x[2]);
            if(v?.difference) return this.relation!==0;
            check(typeof v==='number'||typeof v==='boolean');
            return !!v;
        }
        if(this.strings&&(h==='fixnum?'||h==='flonum?')&&typeof x[1]==='string'&&
           env.get(x[1])?.value?.side) return false;
        if(this.strings&&(h==='%js-to-number'||h==='exact->inexact')) throw reject;
        if(h==='do'||h==='%block'||(h==='set!'&&env.get(x[1])?.readonly)) throw reject;
        return super.evaluate(x,env);
    }
    run(worker,order) {
        const [,left,right]=worker[1], block=worker[2];
        check(worker.length===3&&is(block,'%block'));
        this.returnId=block[1];
        const env=new Map([[order,{value:captured}],[left,{value:this.items[0]}],[right,{value:this.items[1]}]]);
        this.pure++;
        try {
            const done=this.sequence(block.slice(2),env);
            check(this.loop&&!this.relation&&done===0);
            return 0;
        } catch(e) {
            if(e!==exit) throw e;
            const result=this.result;
            check(this.relation&&this.key);
            if(result?.difference) return result.difference;
            check(typeof result==='number'&&Number.isFinite(result)&&result!==0);
            return Math.sign(result)*this.relation;
        }
    }
}

function project(worker,order,context) {
    function analyze(label,strings) {
        let key,direction;
        for(const relation of [-1,1,0]) {
            const run=new Projection(context,relation,label,strings);
            const sign=run.run(worker,order);
            key??=run.key;
            direction??=sign;
            check(key===run.key&&(!relation||direction===sign));
        }
        return {key,direction};
    }
    // Analyze the default first. Any other branch may introduce more
    // string comparisons. The set iterator visits these labels too.
    const columns=[];
    for(const label of context.labels) {
        check(context.labels.size<=32);
        const {key,direction}=analyze(label,false);
        let mode=direction;
        try {
            const text=analyze(label,true);
            if(text.key===key&&text.direction===direction) mode*=2;
        } catch(e) {if(e!==reject) throw e;}
        columns.push([label??'#f',key,String(mode)]);
    }
    return ['vector',...columns.reverse().flat()];
}

// Only use a direct, immutable Scheme worker that returns a closure.
// Evaluate the method, receiver and factory argument once, in order.
// Preserve the function object for any guard miss or replaced method.
module.exports=function selectors(forms,{ops,methodsByRead,sites,host,intrinsic,globalVar,lit,find}) {
    const factories=new Map(), keys=new Map(sites.map(([,site,x])=>[site,x[2]]));
    const iterate=ops.get('ForOf')*8+4;
    const procedures=[];
    find(forms,x=>{
        if(is(x,'define')&&x.length===3&&Array.isArray(x[1])&&x[1].length===2)
            procedures.push(x);
        return false;
    });
    for(const form of procedures) {
        const [[id,order],body]=form.slice(1);
        const bound=is(body,'let')&&body.length===3&&body[1].length===1;
        const fn=bound?body[2]:body;
        if(!is(fn,'%js-function')||fn[3]!=='2'||!['0','8'].includes(fn[5])) continue;
        if(bound&&fn[2]!==body[1][0][0]) continue;
        const worker=bound?body[1][0][1]:fn[2];
        if(!is(worker,'lambda')||worker[1].length!==3||!find(worker,x=>is(x,'%host')&&+x[1]===iterate)) continue;
        // A nested worker is just as usable as a top-level one. Refuse
        // ambiguous names until lexical cells have been disambiguated.
        if(find(forms,x=>(is(x,'set!')||is(x,'%block'))&&x[1]===id||is(x,'lambda')&&x[1].includes(id)||
            is(x,'define')&&x!==form&&(Array.isArray(x[1])?x[1].includes(id):x[1]===id)||
            ['let','let*','letrec','letrec*'].includes(x[0])&&
            (x[1]===id||x[typeof x[1]==='string'?2:1].some(([name])=>name===id)))) continue;
        try {
            factories.set(id,project(worker,order,{names:[...ops.keys()],functions:new Map(),keys,
                globalVar,iterate,labels:new Set([null])}));
        } catch(e) {if(e!==reject) throw e;}
    }
    if(!factories.size) return forms;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'%js-call')&&+x[1]===ops.get('Call')*8+3&&methodsByRead.get(x[2])==='"sort"'&&
           Array.isArray(x[4])&&x[4].length===2&&factories.has(x[4][0])) {
            const [id,argument]=x[4];
            const original=intrinsic('native-array-sort',()=>
                host('Get',host('Get',host('Get',globalVar,lit('Array')),lit('prototype')),lit('sort')));
            if(process.env.HOP_COIL_TRACE) console.error('selector sort:',id);
            return ['let*',[['sort-method',visit(x[2])],['sort-self',visit(x[3])],['order',visit(argument)]],
                host('SortBy','sort-method','sort-self',[id,'order'],original,factories.get(id),'order')];
        }
        return x.map(visit);
    }
    return forms.map(visit);
};
