// Numeric loops over fixed-width typed views. Evaluate a single outer
// iteration symbolically, including bounded inner loops. All indices,
// descriptor types, and potential aliases must be proven before any
// visible effect. Other programs keep the original Scheme operations.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const {Region,is,check,numeric,reject}=require('./numeric.cjs').symbolic;
const int=x=>Number.isSafeInteger(x)&&x>=0&&x<=0xffffff;
const literal=x=>typeof x==='string'&&/^\d+(?:\.0+)?$/.test(x)&&int(+x);
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const add=(a,b)=>a==='0'?b:b==='0'?a:literal(a)&&literal(b)?String(+a + +b):['fx+/wraparound',a,b];
const number=x=>['%flonum-check',['inexact',x]];
const knownNumber=x=>['or',['fixnum?',x],['flonum?',x]];
const source=(id,origin)=>({kind:'number',id,origin});

class Views extends Region {
    constructor(context) {
        super(context);
        this.views=new Map();
        this.offsets=new Set();
        this.arrayTests=new Set();
        this.lexicalChecks=new Set();
        this.constants=new Map();
        this.numericInputs=new Set();
        this.reads=0;
        this.writes=0;
    }
    input(id) {
        check(this.context.locals.has(id)||this.context.globals.has(id));
        if(!this.inputs.has(id)) {
            const initial=source('scalar-'+this.inputs.size,id);
            this.inputs.set(id,{value:initial,initial});
        }
        return this.inputs.get(id);
    }
    number(op,args) {
        for(const arg of args) if(arg?.origin) this.numericInputs.add(arg.origin);
        return super.number(op,args);
    }
    external(id) {
        // A constant assignment is a specialization hint only. It need
        // not dominate the loop. Guard its current value at entry and
        // reject all mutations of that cell in the region.
        if(this.context.constants.has(id)&&!this.inputs.has(id)) {
            const value=this.context.constants.get(id);
            this.constants.set(id,value);
            return value;
        }
        return this.input(id).value;
    }
    // Normalize a shifted bound into an exclusive limit. All alternative
    // representations of the test must give the same trip count.
    compareBound(token,left,right) {
        check((token==='<'||token==='<=')&&left===this.counter);
        let shift=token==='<'?0:1;
        if(right!==this.limit) {
            check((right?.op==='+'||right?.op==='-')&&right.args[0]===this.limit&&int(right.args[1]));
            shift+=(right.op==='+'?1:-1)*right.args[1];
        }
        check(this.shift===undefined||this.shift===shift);
        this.shift=shift;
        return this.test;
    }
    // Split a sum into an optional base, induction variable, and
    // constant bias. All three are bounded to 24 bits, so reassociation
    // cannot change a Number result. Other index expressions bail out.
    location(view,index) {
        check(view?.origin!==undefined);
        const name=view.origin;
        if(!this.views.has(name)) {
            const id=this.views.size;
            this.views.set(name,{name,data:'data-'+id,start:'start-'+id,fields:new Map(),written:false});
        }
        const array=this.views.get(name);
        let origin, advances=false, bias=0;
        const split=v=>{
            if(v===this.counter) {
                check(!advances);
                advances=true;
            } else if(v?.op==='+') {
                v.args.forEach(split);
            } else if(v?.op==='-'&&int(v.args[1])) {
                split(v.args[0]);
                bias-=v.args[1];
                check(int(Math.abs(bias)));
            } else if(v?.origin) {
                check(!origin&&this.input(v.origin).initial===v);
                origin=v.origin;
                this.offsets.add(origin);
            } else {
                check(typeof v==='number'&&int(Math.abs(v))&&int(Math.abs(bias+v)));
                bias+=v;
            }
        };
        split(index);
        // Address the first iteration at offset zero. The first access
        // proves the lower bound. The end guards prove the upper bound.
        if(advances) bias+=this.first;
        check(int(bias));
        const id=(advances?'step-':'fixed-')+(origin||'')+':'+bias;
        const base=add(origin||'0',String(bias));
        if(!array.fields.has(id)) {
            const i=this.fields.size;
            check(i<96);
            const initial=source('element-'+i);
            const field={array,initial,value:initial,advances,base,index:'address-'+i,written:false};
            array.fields.set(id,field);
            this.fields.set(i,field);
        }
        return array.fields.get(id);
    }
    evaluate(x,env) {
        if(!Array.isArray(x)) {
            if(!env.has(x)&&(this.context.locals.has(x)||this.context.globals.has(x)))
                return this.external(x);
        } else if(is(x,'%js-check-let')) {
            // Only bypass the temporal-dead-zone check when the guarded
            // fast path proves that exact outer cell has been initialized.
            // A dead expression can still throw, so track every check.
            check(typeof x[2]==='string'&&!env.has(x[2]));
            this.lexicalChecks.add(x[2]);
            return this.external(x[2]);
        } else if(is(x,'set!')&&!env.has(x[1])) {
            check(!this.pure);
            check(!this.constants.has(x[1]));
            const cell=this.input(x[1]);
            const v=this.evaluate(x[2],env);
            check(numeric(v));
            cell.value=v;
            cell.written=true;
            return;
        } else if(is(x,'%js-get')||is(x,'%js-put')) {
            const array=this.evaluate(x[2],env), index=this.evaluate(x[3],env);
            const field=this.location(array,index);
            if(is(x,'%js-get')) {
                this.reads++;
                // Float32 stores can be deferred only when no subsequent
                // read needs the rounded representation.
                if(field.written) this.readAfterWrite=true;
                return field.value;
            }
            check(!this.pure&&x[6]==='array-guard'&&(x[5]==='#t'||x[5]==='#f'));
            const v=this.evaluate(x[4],env);
            check(numeric(v));
            field.array.written=field.written=true;
            this.writes++;
            return field.value=v;
        } else if(is(x,'%js-length')) {
            check(this.lengthView&&x[2]===this.lengthView);
            return this.limit;
        } else if(is(x,'%js-array?')) {
            const a=this.evaluate(x[1],env);
            check(a?.origin);
            this.arrayTests.add(a.origin);
            return false;
        } else if(is(x,'%js-to-number')||is(x,'exact->inexact')) {
            const value=this.evaluate(x[is(x,'%js-to-number')?2:1],env);
            check(numeric(value));
            if(value?.origin) this.numericInputs.add(value.origin);
            return value;
        } else if(is(x,'%js-get-name')||is(x,'%js-put-name')) throw reject;
        return super.evaluate(x,env);
    }
    promote(original) {
        const [[counter,init]]=original[1], loop=original[2];
        check(literal(init)&&!loop[1].length&&loop[2].length===2&&unit(loop[2][1])&&is(loop[2][0],'not'));
        this.first=Number(init);
        const test=loop[2][0][1];
        const count=this.context.find(test,t=>is(t,'%js-length'));
        const comparison=this.context.find(test,t=>((is(t,'<')||is(t,'<='))&&t[1]===counter)||
            ((is(t,'%js-lt')||is(t,'%js-le'))&&t[2]===counter));
        let limit=comparison?.at(comparison[0].startsWith('%')?3:2);
        this.counter=source('iteration-double');
        this.test=Symbol('comparison');
        if(count) {
            this.lengthView=count[2];
            this.input(this.lengthView);
            limit='view-count';
            this.limit=source('view-count-double');
        } else if(typeof limit!=='string'||limit===counter) throw reject;
        else if(literal(limit)) {
            this.limit=Number(limit);
            limit=String(this.limit);
        } else {
            this.limit=this.external(limit);
            if(typeof this.limit==='number') limit=String(this.limit);
            else this.offsets.add(limit);
        }
        const env=new Map([[counter,{value:this.counter}]]);
        this.pure++;
        check(this.evaluate(test,env)===this.test);
        this.pure--;
        this.sequence(loop.slice(3),env);
        const step=env.get(counter).value;
        check(step?.op==='+'&&step.args[0]===this.counter&&int(step.args[1])&&step.args[1]>0);
        this.stride=String(step.args[1]);
        check(this.fields.size&&this.views.size<=16);
        if(this.lengthView) check(this.views.has(this.lengthView));
        check(this.shift!==undefined);
        const done='views-done',adjustment=this.shift-this.first;
        const trips=adjustment?'view-trips':limit;
        const attempt=type=>this.emit(trips,loop[2][1],type,done);
        const variants=[attempt('f64')];
        // No narrowing operation on a loop-carried element. A scalar
        // reduction still uses double precision with Float32 inputs.
        if(!this.readAfterWrite&&this.terms.size<=64&&this.views.size<=6&&
            [...this.fields.values()].every(f=>!f.written||f.advances))
            variants.push(attempt('f32'));
        if(process.env.HOP_COIL_TRACE) console.error('typed loop:',this.views.size,'views,',
            this.reads,'loads,',this.writes,'stores,',this.terms.size,'operations');
        const dispatch=['begin',...variants];
        // ViewLength is guarded before arithmetic. For a dynamic scalar
        // bound, arithmetic also needs its own preflight.
        let fast=dispatch;
        if(adjustment) {
            fast=['let',[[trips,add(limit,String(adjustment))]],dispatch];
            if(!this.lengthView&&!literal(limit)) fast=['if',['%js-small-index?',limit],fast,'#f'];
        }
        const guard=this.lengthView?
            ['let',[[limit,this.context.host('ViewLength',this.lengthView)]],
                ['if',['%js-small-index?',limit],fast,'#f']]:fast;
        return ['%block',done,guard,original];
    }
    // Independent contiguous elements can share a NEON instruction.
    // Express the arithmetic as a postfix tree with one digit per node.
    // Keep operand order (including NaNs and signed zero) and leave
    // reductions, shifted writes and recurrences in their scalar form.
    vectorMap(limit,type,needed) {
        if(this.stride!=='1'||needed.has(this.counter)||!this.writes) return;
        const fields=[...this.fields.values()];
        const outputs=fields.filter(f=>f.written);
        if(outputs.length!==1) return;
        const output=outputs[0];
        if(!output.advances||output.array.fields.size!==1) return;
        const reads=new Map(fields.map(f=>[f.initial,f]));
        const views=[], scalars=[], digits=[];
        const ops={'+':6,'-':7,'*':8,'/':9,'sqrt':10};
        const encode=(node,depth)=>{
            if(depth>=15||digits.length>=15) return false;
            if(node?.op) {
                if(!ops[node.op]) return false;
                for(const arg of node.args) if(!encode(arg,depth+1)) return false;
                digits.push(ops[node.op]);
            } else {
                const field=reads.get(node);
                const input=field?.advances;
                const values=input?views:scalars;
                const value=input?field:this.operand(node);
                let index=values.indexOf(value);
                if(index<0) index=values.push(value)-1;
                if(index>=(input?3:2)) return false;
                digits.push(index+(input?1:4));
            }
            return digits.length<=15;
        };
        if(!encode(output.value,0)) return;
        let plan=type==='f32'?(1n<<60n):0n;
        for(let i=digits.length-1;i>=0;i--) plan|=BigInt(digits[i])<<BigInt(4*i);
        const address=f=>[f.array.data,f.index+'-base'];
        while(views.length<3) views.push(output);
        while(scalars.length<2) scalars.push('0.0');
        return ['%js-vector-map!/u',String(plan),limit,...address(output),
            ...views.flatMap(address),...scalars];
    }
    emit(limit,unit,type,exit) {
        const guards=[],buffers=[],checks=[],invariants=[],loop=[],body=[],commit=[],done=[];
        const args=['repeat',['fx+/wraparound','iteration',this.stride]];
        const needed=new Set(),scalars=new Set();
        const visit=v=>{
            check(numeric(v));
            if(typeof v==='number'||needed.has(v)) return;
            needed.add(v);
            if(v.origin) scalars.add(v.origin);
            if(v.args) v.args.forEach(visit);
        };
        for(const f of this.fields.values()) if(f.written) visit(f.value);
        for(const [name,v] of this.inputs) if(v.written) {
            scalars.add(name);
            visit(v.value);
        }
        check(this.writes||scalars.size);
        for(const name of this.lexicalChecks)
            check(this.constants.has(name)||this.views.has(name)||this.offsets.has(name)||
                  scalars.has(name)||this.numericInputs.has(name));
        for(const name of this.arrayTests) check(this.views.has(name));
        for(const name of this.numericInputs) {
            check(!this.views.has(name));
            if(!scalars.has(name)&&!this.offsets.has(name)) guards.push(knownNumber(name));
        }
        for(const [name,n] of this.constants) guards.push(knownNumber(name),['=',name,String(n)]);
        for(const name of this.offsets) {
            check(!this.inputs.get(name).written&&!this.views.has(name));
            guards.push(['%js-small-index?',name]);
        }
        guards.push(['>',limit,'0']);
        // Bound the last lane by limit - stride. Partial final groups
        // retain the original per-element bounds and conversion behavior.
        if(this.stride!=='1') guards.push(['=', ['remainder',limit,this.stride],'0']);
        if(this.sqrt) guards.push(this.context.host('StandardSqrt'));
        if(this.lengthView&&needed.has(this.limit)) invariants.push([this.limit.id,number('view-count')]);
        for(const name of scalars) {
            check(!this.views.has(name));
            const {initial,value,written}=this.inputs.get(name);
            guards.push(knownNumber(name));
            if(written) {
                loop.push([initial.id,number(name)]);
                args.push(this.operand(value));
                done.push(['set!',name,initial.id]);
            } else invariants.push([initial.id,number(name)]);
        }
        const op=suffix=>'%js-'+type+'-'+suffix;
        const views=[...this.views.values()];
        for(const [i,a] of views.entries()) {
            check(!this.inputs.get(a.name).written);
            // Writes to distinct byte offsets may be deferred together.
            // Distinct views of the same buffer always take the fallback
            // when either is written. Read-only views may alias freely.
            const fields=[...a.fields.values()];
            if(a.written&&fields.length>1)
                check(fields.every(f=>f.advances===fields[0].advances&&literal(f.base)));
            const span=this.stride==='1'?limit:['fx-/wraparound',limit,String(+this.stride-1)];
            const ends=fields.map(f=>add(f.base,f.advances?span:'1'));
            const end=ends.every(literal)?String(Math.max(...ends.map(Number))):ends[0];
            const owner=a.data+'-owner';
            buffers.push([owner,[op('elements'),a.name,end]]);
            checks.push(owner);
            invariants.push([a.data,['%js-view-storage/u',owner]]);
            if(!ends.every(literal)) for(const bound of ends.slice(1))
                checks.push([op('elements'),a.name,bound]);
            for(const b of views.slice(0,i)) if(a.written||b.written)
                checks.push(['not',['eq?',owner,b.data+'-owner']]);
            invariants.push([a.start,[op('start/u'),a.name]]);
            for(const f of fields) {
                const base=add(a.start,f.base);
                if(f.advances) {
                    invariants.push([f.index+'-base',base]);
                    body.push([f.index,add(f.index+'-base','iteration')]);
                } else invariants.push([f.index,base]);
                const read=[op('ref/u'),a.data,f.index];
                const store=v=>[op('set!/u'),a.data,f.index,this.operand(v)];
                if(f.advances) {
                    if(needed.has(f.initial)) {
                        // The address f will read next iteration is the
                        // address at f.base + stride now. Forward its last
                        // write through a loop parameter. The guards above
                        // exclude all buffer aliases and protect the first
                        // read even if the source loop has no iterations.
                        // A Float32 store would require explicit rounding.
                        const prior=type==='f64'&&literal(f.base)&&fields.find(g=>
                            g.written&&g.advances&&literal(g.base)&&+g.base===+f.base + +this.stride);
                        if(prior) {
                            loop.push([f.initial.id,[op('ref/u'),a.data,f.index+'-base']]);
                            args.push(this.operand(prior.value));
                        } else body.push([f.initial.id,read]);
                    }
                    if(f.written) commit.push(store(f.value));
                } else if(f.written) {
                    loop.push([f.initial.id,read]);
                    args.push(this.operand(f.value));
                    done.push(store(f.initial));
                } else if(needed.has(f.initial)) invariants.push([f.initial.id,read]);
            }
        }
        if(needed.has(this.counter)) body.push([this.counter.id,number(['%fixnum/u',add('iteration',String(this.first))])]);
        for(const term of this.terms.values()) if(needed.has(term)) body.push([term.id,this.expression(term)]);
        check(loop.length+commit.length>0);
        const run=['let','repeat',[['iteration','0'],...loop],
            ['if',['<','iteration',limit],['let*',body,...commit,args],['begin',...done,...buffers.map(([id])=>['%keep-live',id]),unit]]];
        const map=loop.length?undefined:this.vectorMap(limit,type,needed);
        const compute=map?['if',map,['begin',...buffers.map(([id])=>['%keep-live',id]),unit],run]:run;
        return ['if',['and',...guards],['let',buffers,
            ['if',['and',...checks],[exit,['let*',invariants,compute]],'#f']],'#f'];

    }
}

module.exports=function typed(forms,{locals,ops,host,typedLoops}) {
    const globals=new Set(forms.filter(x=>is(x,'define')&&typeof x[1]==='string').map(x=>x[1]));
    function find(x,predicate) {
        if(!Array.isArray(x)) return;
        if(predicate(x)) return x;
        for(const item of x) {
            const match=find(item,predicate);
            if(match) return match;
        }
    }
    // Resolve has already made lexical names unique. Assignment hints
    // take precedence over Hop's placeholder let initializers.
    const constants=new Map(),writes=new Map();
    function hints(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'set!')) {
            const old=writes.get(x[1]);
            writes.set(x[1],old===undefined||old===x[2]?x[2]:null);
        } else if((is(x,'let')||is(x,'let*')||is(x,'letrec')||is(x,'letrec*'))&&Array.isArray(x[1])) {
            for(const [id,init] of x[1]) if(literal(init)&&+init>0) constants.set(id,+init);
        }
        for(const v of x) hints(v);
    }
    forms.forEach(hints);
    for(const [id,init] of writes) {
        if(literal(init)&&+init>0) constants.set(id,+init);
        else constants.delete(id);
    }
    const context={locals,globals,constants,names:[...ops.keys()],functions:new Map(),host,find};
    function mentions(x,id) {
        if(!Array.isArray(x)) return x===id;
        for(const item of x) if(mentions(item,id)) return true;
        return false;
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if((is(x,'let')||is(x,'letrec'))&&Array.isArray(x[1])&&x[1].length===1&&x.length>=3&&
           !mentions(x.slice(3),x[1][0][0])&&
           is(x[2],'do')&&find(x[2],v=>is(v,'%js-get')||is(v,'%js-put'))) {
            try {
                // Hop often extends the scope of an induction variable to
                // include later statements. If none uses the cell, keep
                // that continuation outside both loop versions.
                const loop=x.length===3?x:x.slice(0,3);
                const guarded=new Views(context).promote(loop);
                // Outer-loop analysis can still prove facts about this
                // loop without having to analyze the dispatch itself.
                typedLoops.set(guarded,loop);
                return x.length===3?guarded:['begin',guarded,...x.slice(3).map(visit)];
            }
            catch(e) { if(e!==reject) throw e; }
        }
        return rewriteChildren(x,visit);
    }
    return forms.map(visit);
};
