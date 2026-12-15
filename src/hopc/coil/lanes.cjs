// Counted loops and conditional scans on typed arrays, after Hop's Scheme bindings
// have been resolved. Select a representation once for the entire loop.
// Prove every address before entering the loop, then keep reads and
// stores in source order, even for overlapping views of the same buffer.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const {remainder}=require('./division.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=x=>is(x,'if')&&x[1]==='#f'&&x[2]==='#f'&&x.length===3;
const {exactDivision,inexactFunctions}=require('./numeric.cjs').symbolic;
const reject=Symbol('unproven typed loop');
const check=x=>{if(!x) throw reject;};
const skip=['if','#f','#f'];
const bool=id=>({id,boolean:true});
const word=(id,lo,hi,extra)=>({id,lo,hi,...extra});
const literal=n=>word(String(n),n,n);
const real=id=>({id,real:true});
const maxIndex=0xffffffff, initial=2**32, capacity=2**52;
const maxString=2**20; // %js-string-elements?
const abs=v=>Math.max(Math.abs(v.lo),Math.abs(v.hi));
const plus=(a,b)=>a==='0'?b:b==='0'?a:['fx+/wraparound',a,b];
const times=(a,b)=>b===1?a:['fx*/wraparound',a,String(b)];
const int=id=>['%fixnum/u',id];
const asDouble=id=>['%flonum-check',['inexact',id]];
const comparison=new Set(['<','<=','>','>=','=']);
const binary=new Map(Object.entries({
    '%js-add':'+','%js-sub':'-','%js-mul':'*','%js-lt':'<','%js-gt':'>',
    '%js-le':'<=','%js-ge':'>=','%js-strict-equal':'=','%js-equal':'='
}));
const bits=new Set(['%js-bit-xor','%js-bit-and','%js-or','%js-shr','%js-lshr','%js-shl']);
// Total, side-effect-free operations on already guarded operands. No
// memory accesses, method calls, control transfers or trapping arithmetic.
const speculative=new Set(['fx+/wraparound','fx-/wraparound','fx*/wraparound',
    '%fixnum/u','%select','%boolean-and/u','%boolean-or/u','%bit-and','%bit-ior','%bit-xor','%js-int32',
    '+','-','*','%add','%sub','%mul','%div','eq?','not',...comparison]);
const pure=x=>!Array.isArray(x)||(speculative.has(x[0])&&x.slice(1).every(pure));
const lets=new Set(['let','let*','letrec','letrec*']);
const counted=x=>Array.isArray(x)&&lets.has(x[0])&&Array.isArray(x[1])&&x[1].length===1&&
    is(x[2],'do')&&x.slice(3).every(unit);

// The order is Element in js.hh. Hints only control code size. Every
// generated version checks the actual runtime kind of every argument.
const kinds=['Int8','Uint8','Uint8Clamped','Int16','Uint16','Int32','Uint32','Float32','Float64'];
function candidates(forms,locals,changed) {
    const constants=new Map(), declared=new Set();
    const names=new Map(), available=new Set(), types=new Map(), edges=new Map();
    kinds.forEach((k,i)=>{
        names.set('h_21_'+k+'Array',i);
        names.set('"'+k+'Array"',i);
    });
    for(const form of forms) {
        if(is(form,'define')&&typeof form[1]==='string'&&is(form[2],'%host')&&names.has(form[2][2]))
            names.set(form[1],names.get(form[2][2]));
    }
    const parameters=new Map(forms.filter(x=>is(x,'define')&&Array.isArray(x[1]))
        .map(x=>[x[1][0],x[1].slice(1)]));
    function link(id,value) {
        // A successful binding check yields the same object. Record
        // the layout hint without moving or deleting the check itself.
        if(is(value,'%js-check-let')) return link(id,value[2]);
        if(typeof value==='string') {
            if(!edges.has(value)) edges.set(value,new Set());
            edges.get(value).add(id);
        } else if(is(value,'let')&&Array.isArray(value[1])) {
            const target=value[1][0]?.[1];
            // A script can resolve the constructor through its global
            // environment. Like a property read, this is only a hint.
            const named=is(target,'%host')||is(target,'%js-get-name')||is(target,'%js-global-read');
            const k=names.get(named?target[3]:target);
            if(k!==undefined) {
                if(!types.has(id)) types.set(id,new Set());
                types.get(id).add(k);
            }
        }
    }
    function scan(x) {
        if(!Array.isArray(x)) {
            if(names.has(x)) available.add(names.get(x));
            return;
        }
        if(is(x,'set!')||(is(x,'define')&&typeof x[1]==='string')) link(x[1],x[2]);
        if(lets.has(x[0])&&Array.isArray(x[1])) for(const [id,value] of x[1]) {
            link(id,value);
            // Alpha-renamed immutable lexical literals are available
            // throughout a counted loop. A Hop double such as 1e8 is
            // also an exact JS integer. Preserve -0 and avoid letrec
            // references which might run before their initializer.
            if(declared.has(id)) constants.delete(id);
            else if((x[0]==='let'||x[0]==='let*')&&locals.has(id)&&!changed.has(id)&&
                    typeof value==='string'&&/^-?\d+(?:\.0+)?$/.test(value)&&
                    Number.isSafeInteger(+value)&&!Object.is(+value,-0)) constants.set(id,+value);
            declared.add(id);
        }
        const params=parameters.get(x[0]);
        if(params) params.forEach((p,i)=>link(p,x[i+1]));
        x.forEach(scan);
    }
    forms.forEach(scan);
    const queue=[...types.keys()];
    for(const name of queue) for(const next of edges.get(name)||[]) {
        if(!types.has(next)) types.set(next,new Set());
        const dest=types.get(next), size=dest.size;
        for(const k of types.get(name)) dest.add(k);
        if(dest.size!==size) queue.push(next);
    }
    return {available,types,constants};
}

class Lanes {
    constructor(context,kind,prefix,floats,reals,stores=new Map()) {
        this.stores=stores;
        this.blocks=new Map();
        this.reals=reals;
        this.context=context;
        this.kind=kind;
        this.prefix=prefix;
        this.floats=floats;
        this.count=0;
        this.env=new Map();
        this.declarations=new Map();
        this.inputs=new Map();
        this.changed=new Set();
        this.views=new Map();
        this.steps=[];
        this.before=[];
        this.guards=[];
        this.indices=new Map();
        this.indexChecks=[];
        this.wordLimit={size:String(maxIndex+1)};
        this.growth=0;
        this.depth=0;
        this.accesses=0;
        this.writes=0;
        this.calls=0;
        this.exits=new Map();
        this.intrinsics=new Set();
    }
    name() {return this.prefix+'-'+this.count++;}
    bind(expr,steps=this.steps) {
        const id=this.name();
        steps.push([id,expr]);
        return id;
    }
    materialize(v) {
        if(this.testing&&v.affine) return v;
        return Array.isArray(v.id)?{...v,id:this.bind(v.id)}:v;
    }
    value(x,read=true) {
        if(this.env.has(x)) return this.env.get(x);
        if(this.context.layouts.has(x)) return {layout:this.context.layouts.get(x),shape:x};
        if(this.context.constants.has(x)) return literal(this.context.constants.get(x));
        if(x==='#f'||x==='#t') return bool(x);
        if(typeof x==='string'&&/^-?\d+(?:\.0+)?$/.test(x)&&Number.isSafeInteger(+x)&&!Object.is(+x,-0))
            return literal(+x);
        check(this.context.locals.has(x)||this.context.globals.has(x));
        if(!this.inputs.has(x)) this.inputs.set(x,{name:x,id:this.name(),changed:this.changed.has(x)});
        const cell=this.inputs.get(x);
        const id=read&&cell.changed?this.bind(cell.id):cell.id;
        return cell.range?word(id,...cell.range,{cell,origin:cell,raw:cell.raw}):{cell,id};
    }
    expect(cell,type) {
        check(cell&&(!cell.type||cell.type===type));
        cell.type=type;
    }
    numeric(v) {
        if(v.lo!==undefined||v.real) return v;
        const c=v.cell;
        if(c&&(c.type==='real'||this.reals.has(c.name))) {
            this.expect(c,'real');
            return real(v.id);
        }
        this.expect(c,'word');
        if(c.indexBounded) return word(v.id,0,maxIndex,{origin:c});
        const max=c.changed?capacity:initial;
        return word(v.id,-max,max,c.changed?{origin:c,growth:0}:{origin:c,invariant:c});
    }
    boolean(v) {
        if(v.boolean) return v;
        this.expect(v.cell,'bool');
        return bool(v.id);
    }
    view(v) {
        const c=v.cell;
        this.expect(c,'view');
        check(!c.changed);
        if(!this.views.has(c)) {
            const hints=this.context.types.get(c.name);
            const kind=hints?.size===1?hints.values().next().value:this.kind;
            const width=kind<3?8:kind<5?16:kind===8?64:32, signed=kind===0||kind===3||kind===5;
            const owner=this.bind(kind==='dense'?['%js-dense-prefix',c.name,'0']:
                ['%js-view-elements',c.name,String(kind)],this.before);
            const data=kind==='dense'?owner:this.name();
            const a={kind,width,data,owner,signed,real:kind===7||kind===8,
                name:c.name,store:this.stores.get(c.name),
                offset:kind==='dense'?'0':this.name(),size:this.name()};
            this.views.set(c,a);
        }
        return this.views.get(c);
    }
    length(v) {
        if(v.string) return word(v.size,0,maxString);
        if(v.sliceLength) return word(v.sliceLength,0,maxString);
        const a=this.view(v);
        if(!a.length) {
            a.length=this.bind(a.kind==='dense'?['if',a.data,['%js-view-size/u',v.cell.name],'#f']:
                this.context.host('ViewLength',v.cell.name),this.before);
            this.guards.push(['fixnum?',a.length]);
        }
        return word(a.length,0,maxIndex,{length:a});
    }
    // A read may itself become the next index. Check the initial
    // contents of every source against the destination length, then
    // close the proof over *all* assignments to those sources. A cycle
    // of plain copies preserves the invariant. Arithmetic that cannot
    // be bounded independently rejects this version before any store.
    proveIndices() {
        const seen=new Map();
        for(const [origin,target] of this.indexChecks) {
            if(!seen.has(origin)) seen.set(origin,new Set());
            const targets=seen.get(origin);
            if(targets.has(target)) continue;
            targets.add(target);
            if(origin.kind==='dense') {
                check(origin.read&&!origin.numeric&&!origin.copy&&!origin.strings&&
                    (!origin.store||origin.store==='word'));
                if(target!==this.wordLimit) {
                    this.bounds.push(['%js-index-elements?',origin.data,origin.size,target.size]);
                    origin.indices=true;
                }
            } else {
                check(origin.type==='word');
                this.bounds.push(['%js-index-in-range?',origin.name,target.size]);
            }
            for(const v of origin.incoming||[]) this.boundIndex(target,v);
        }
    }
    // A value derived from the induction variable is monotone. The
    // upper bound is exclusive, including the final partial stride.
    boundIndex(a,i) {
        check(!i.real);
        if(i.boundedBy===a) return;
        if(i.origin&&(i.lo<0||i.hi>=maxIndex)) {
            this.indexChecks.push([i.origin,a]);
            // Every guarded value and every future assignment fits an
            // unsigned word. Keep following integer arithmetic exact.
            if(a.kind!=='dense'&&a!==this.wordLimit)
                this.bounds.push(['<=',a.size,this.wordLimit.size]);
            i.origin.indexBounded=true;
            return;
        }
        check(i.lo>=0);
        let end;
        if(i.affine) {
            const {loop,scale,bias}=i.affine;
            check(scale>0&&scale<=65536&&Math.abs(bias)<=maxIndex);
            end=plus(times(loop.limit,scale),String(bias+1-scale));
        } else {
            check(i.hi<=maxIndex);
            end=String(i.hi+1);
        }
        this.bounds.push(['<=',end,a.size]);
    }
    checkedIndex(a,index) {
        const i=this.numeric(index);
        this.boundIndex(a,i);
        this.accesses++;
        return i.id;
    }
    get(a,index,copy=false) {
        const relative=this.checkedIndex(a,index),addr=plus(a.offset,relative);
        const n=2**(a.width-Number(a.signed));
        if(a.kind==='dense') {
            const item=['%vector-ref/u',a.data,addr];
            if(copy) {
                // Only the value copied directly by push may have an
                // arbitrary type. The element guard proves that a hole
                // has no inherited value, even on the first iteration.
                a.copy=true;
                const id=this.bind(item);
                return {element:true,id:['if',['eq?',id,['%js-temporal']],skip,id]};
            }
            a.read=true;
            if(a.store==='boolean') return bool(this.bind(item));
            if(this.text) {
                a.strings=true;
                const id=this.bind(item);
                return {string:true,id,size:this.bind(['string-length',id])};
            }
            if(this.floats) {
                a.numeric=true;
                if(this.depth>1&&!a.store) {
                    a.repeated=true;
                    if(this.pack) {
                        a.packed??=this.name();
                        return real(this.bind(['%js-f64-ref/u',a.packed,addr]));
                    }
                }
                return real(this.bind(asDouble(item)));
            }
            // Subsequent iterations may read our own earlier stores.
            // Use the same loop-carried range as a mutable scalar.
            if(a.store&&!a.indexBounded) return word(this.bind(int(item)),0,capacity,{growth:0,origin:a});
            return word(this.bind(int(item)),0,maxIndex,{origin:a});
        }
        if(a.real) return real(this.bind(['%js-f'+a.width+'-ref/u',a.data,addr]));
        const load=['%js-'+(a.signed?'i':'u')+a.width+'-ref/u',a.data,a.offset,relative];
        return word(this.bind(load),a.signed?-n:0,n-1);
    }
    storeDense(a,index,value) {
        check(!this.text&&!a.copy);
        const type=value.boolean||value.cell?.type==='bool'?'boolean':this.floats?'number':'word';
        if(!a.store) {
            // Revisit any earlier reads with the loop-carried type.
            this.stores.set(a.name,type);
            throw reject;
        }
        check(a.store===type);
        const addr=this.checkedIndex(a,index);
        const v=type==='boolean'?this.boolean(value):this.numeric(value);
        if(type==='word') {
            check(!v.real);
            (a.incoming??=[]).push(v);
            if(v.origin&&(v.lo<0||v.hi>maxIndex)) {
                this.indexChecks.push([v.origin,this.wordLimit]);
            } else if(v.lo<0) throw reject;
            else if(v.hi>maxIndex) {
                // Include all possible stores, even conditional writes.
                // Nested writes require a closed range for every result.
                check(this.depth===1);
                this.growth+=v.growth??(v.hi-maxIndex);
            }
        } else if(type==='number') a.numeric=true;
        a.read=true;
        this.bind([v.real?'%vector-set!/u':'%js-store-immediate!/u',a.data,addr,v.id]);
        this.writes++;
        return v;
    }
    put(a,index,value) {
        if(a.kind==='dense') return this.storeDense(a,index,value);
        const addr=plus(a.offset,this.checkedIndex(a,index)), v=this.numeric(value);
        let id=v.id;
        if(a.real) {
            this.bind(['%js-f'+a.width+'-set!/u',a.data,addr,v.real?id:asDouble(id)]);
            this.writes++;
            return v;
        }
        if(a.kind===2) {
            if(v.real) id=['%js-clamp-f64/u',id];
            else if(v.lo<0||v.hi>255) id=['if',['<',id,'0'],'0',['if',['>',id,'255'],'255',id]];
        } else if(v.real) id=this.context.host('ToInt32',id);
        this.bind(['%js-u'+a.width+'-set!/u',a.data,addr,id]);
        this.writes++;
        return v;
    }
    arithmetic(op,left,right) {
        if(op==='='&&(left.boolean||right.boolean||left.cell?.type==='bool'||right.cell?.type==='bool'))
            return bool(['eq?',this.boolean(left).id,this.boolean(right).id]);
        if(this.floats&&(op==='*'||left.real||right.real)) {
            for(const v of [left,right]) if(v.cell&&!v.cell.changed&&!v.cell.type) this.expect(v.cell,'real');
        }
        const a=this.numeric(left), b=this.numeric(right);
        const floating=()=>{
            const expr=[op,a.real?a.id:asDouble(a.id),b.real?b.id:asDouble(b.id)];
            return comparison.has(op)?bool(expr):real(expr);
        };
        if(a.real||b.real) {
            const v=floating();
            if(op==='*') {
                const [ratio,len]=a.ratio?[a.ratio,b]:[b.ratio,a];
                if(ratio&&len.length) v.scaled={...ratio,len};
            }
            return v;
        }
        if(comparison.has(op)) {
            // Comparing two offsets of the same induction variable
            // cancels the variable. This can prove small bounded helper
            // calls terminate, even when their initial index is dynamic.
            const l=a.affine,r=b.affine;
            if(!this.testing&&((l&&r&&l.loop===r.loop&&l.scale===r.scale)||
                                (a.lo===a.hi&&b.lo===b.hi))) {
                const x=l?l.bias:a.lo, y=r?r.bias:b.lo;
                const result=op==='<'?x<y:op==='>'?x>y:op==='<='?x<=y:op==='>='?x>=y:x===y;
                return bool(result?'#t':'#f');
            }
            return {...bool([op,a.id,b.id]),op,left:a,right:b};
        }
        let lo,hi,affine,growth;
        if(op==='*') {
            if(a.lo<0||b.lo<0) return floating();
            lo=a.lo*b.lo;
            hi=a.hi*b.hi;
            const [v,k]=a.affine?[a,b]:[b,a];
            if(v.affine&&k.lo===k.hi) {
                const {loop,scale,bias}=v.affine;
                affine={loop,scale:scale*k.lo,bias:bias*k.lo};
            }
        } else {
            check(op==='+'||op==='-');
            const sign=op==='+'?1:-1;
            lo=a.lo+sign*(sign===1?b.lo:b.hi);
            hi=a.hi+sign*(sign===1?b.hi:b.lo);
            const [v,k]=op==='+'&&!a.affine?[b,a]:[a,b];
            if(v.affine&&k.lo===k.hi) affine={...v.affine,bias:v.affine.bias+sign*k.lo};
            if(a.growth!==undefined) growth=a.growth+abs(b);
            else if(b.growth!==undefined) growth=b.growth+abs(a);
        }
        if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)) return floating();
        if(a.lo===a.hi&&b.lo===b.hi&&lo===hi) return literal(lo);
        return word(['fx'+op+'/wraparound',int(a.id),int(b.id)],lo,hi,{affine,growth,op,left:a,right:b});
    }
    // Keep a single immutable snapshot of the low bits. A later
    // bitwise operation, unsigned conversion, or imul may consume those
    // bits without first sign extending the value. Numeric uses still
    // see exactly the signed result.
    int32(expr) {
        const raw=this.bind(expr);
        return word(this.context.host('ToInt32',int(raw)),-2147483648,2147483647,{raw:int(raw)});
    }
    bitwise(x) {
        let a=this.numeric(this.evaluate(x[2]));
        const b=this.numeric(this.evaluate(x[3]));
        if(a.real&&x[0]==='%js-bit-and')
            a=word(this.context.host('ToInt32',a.id),-2147483648,2147483647);
        check(!b.real&&(!a.real||x[0]==='%js-or'||x[0]==='%js-lshr'));
        if(!a.real&&a.lo===a.hi&&b.lo===b.hi) {
            if(x[0]==='%js-shl') return literal(a.lo<<b.lo);
            if(x[0]==='%js-shr') return literal(a.lo>>b.lo);
            if(x[0]==='%js-lshr') return literal(a.lo>>>b.lo);
        }
        let lo=-2147483648,hi=2147483647;
        if(x[0]==='%js-bit-and') {
            for(const v of [a,b]) if(v.lo>=0&&v.hi<=hi) {lo=0;hi=v.hi;}
        }
        if(x[0]==='%js-lshr') {
            lo=0; hi=b.lo===b.hi?maxIndex>>>b.lo:maxIndex;
            if(!a.real&&b.lo===b.hi&&(b.lo&31)===0)
                return word(['%bit-and',a.raw||int(a.id),String(maxIndex)],lo,hi);
        }
        const op=x[0]==='%js-bit-and'?'%bit-and':x[0]==='%js-bit-xor'?'%bit-xor':
            x[0]==='%js-or'&&!a.real?'%bit-ior':null;
        if(op) {
            const signed=v=>v.lo>=-2147483648&&v.hi<=2147483647;
            // Masking the sign bit also discards any higher bits. A
            // signed 32-bit result needs no extension if both operands
            // already carry matching high bits.
            const raw=[op,a.raw||int(a.id),b.raw||int(b.id)];
            if(lo===0) return word([op,a.lo>=0&&a.hi<=hi?int(a.id):a.raw||int(a.id),
                b.lo>=0&&b.hi<=hi?int(b.id):b.raw||int(b.id)],lo,hi);
            if(signed(a)&&signed(b)) return word([op,int(a.id),int(b.id)],lo,hi);
            return this.int32(raw);
        }
        return word([x[0],x[1],a.real?a.id:int(a.id),int(b.id),...x.slice(4)],lo,hi);
    }
    assign(id,v) {
        if(this.indices.has(id)) {
            const loop=this.indices.get(id);
            check(loop===this.increment&&!loop.step&&v.op==='+'&&v.left===loop.counter);
            const step=v.right;
            check(step.lo>0&&step.hi<=maxIndex&&(step.lo===step.hi||step.induction));
            loop.step=step;
            return {};
        }
        if(this.env.has(id)) {
            // A lexical temporary in straight-line code can be renamed
            // at its definition. Reject writes across a join or loop edge.
            check(!this.increment&&this.declarations.get(id)===this.steps);
            this.env.set(id,this.materialize(v));
            return {};
        }
        check(!this.increment&&this.changed.has(id)&&this.depth>=1);
        const dest=this.value(id,false).cell;
        // A conditional write kills any fact learned earlier on the
        // straight-line path through this iteration.
        dest.range=null;
        dest.raw=null;
        if(v.boolean||v.cell?.type==='bool') {
            this.expect(dest,'bool');
            this.bind(['set!',dest.id,this.boolean(v).id]);
        } else {
            const n=this.numeric(v);
            if(n.real&&!this.reals.has(id)) {
                // Restart analysis so reads before this assignment and
                // along other branches use the loop-carried double too.
                this.reals.add(id);
                throw reject;
            }
            if(this.reals.has(id)) {
                this.expect(dest,'real');
                this.bind(['set!',dest.id,n.real?n.id:asDouble(n.id)]);
                return {};
            }
            this.expect(dest,'word');
            (dest.incoming??=[]).push(n);
            // A nested loop can execute arbitrarily many times per
            // outer step. Only carry bounded values across that edge.
            if(this.depth>1&&abs(n)>initial) {
                check(n.origin);
                this.indexChecks.push([n.origin,this.wordLimit]);
            }
            if(this.steps===this.body&&abs(n)<=initial) {
                dest.range=[n.lo,n.hi];
                dest.raw=n.raw;
            }
            // At each statement all carried words are bounded by the
            // largest entry value plus the growth of the executed prefix.
            // Include both arms even if only one can run per iteration.
            if(this.depth===1&&abs(n)>initial) this.growth+=n.growth??(abs(n)-initial);
            this.bind(['set!',dest.id,n.id]);
        }
        return {};
    }
    sequence(xs,needed) {
        let result;
        for(let i=0;i<xs.length;i++) result=this.evaluate(xs[i],needed&&i===xs.length-1);
        return result;
    }
    branch(x,needed) {
        const old=this.steps;
        this.steps=[];
        const v=this.evaluate(x,needed);
        const steps=this.steps;
        this.steps=old;
        return {v,steps,emit:id=>steps.length?['let*',steps,id]:id};
    }
    // If both sides consist solely of scalar arithmetic and assignments,
    // compute each arm from the same snapshot. Merge only its final values
    // into the loop state. Nested joins use the same rule from the inside out.
    merge(test,left,right) {
        if(this.depth!==1||this.miss||left.length+right.length>32) return false;
        const safe=([,x])=>pure(is(x,'set!')?x[2]:x);
        if(!left.every(safe)||!right.every(safe)) return false;
        const condition=Array.isArray(test)?this.bind(test):test;
        const arm=steps=>{
            const values=new Map();
            const read=x=>Array.isArray(x)?x.map(read):values.get(x)??x;
            for(const [id,expr] of steps) {
                if(is(expr,'set!')) {
                    const value=read(expr[2]);
                    const literalFlag=value==='#f'||value==='#t';
                    if(!literalFlag) this.steps.push([id,value]);
                    values.set(expr[1],literalFlag?value:id);
                } else this.steps.push([id,read(expr)]);
            }
            return values;
        };
        const a=arm(left),b=arm(right);
        for(const id of new Set([...a.keys(),...b.keys()])) {
            let yes=a.get(id)??id,no=b.get(id)??id;
            // The test is a guarded boolean, including when it also
            // appears as the previous value of a carried flag.
            if(yes===condition) yes='#t';
            if(no===condition) no='#f';
            const value=yes===no?yes:yes==='#t'&&no==='#f'?condition:['%select',condition,yes,no];
            this.bind(['set!',id,value]);
        }
        return true;
    }
    conditional(x,needed) {
        const division=exactDivision(x,this.context.names);
        if(division) return this.evaluate(division);
        const test=this.boolean(this.evaluate(x[1]));
        if(test.id==='#t'||test.id==='#f') return this.evaluate(x[test.id==='#t'?2:3],needed);
        check(!this.increment&&x.length===4);
        const a=this.branch(x[2],needed), b=this.branch(x[3],needed);
        const join=(l,r)=>['if',test.id,a.emit(l),b.emit(r)];
        if(!needed) {
            if(!this.merge(test.id,a.steps,b.steps)) this.bind(join(skip,skip));
            return {};
        }
        if(a.v.boolean||b.v.boolean)
            return bool(join(this.boolean(a.v).id,this.boolean(b.v).id));
        const l=this.numeric(a.v),r=this.numeric(b.v);
        check(!l.real&&!r.real);
        return word(join(l.id,r.id),Math.min(l.lo,r.lo),Math.max(l.hi,r.hi));
    }
    stable(name) {
        return (this.context.locals.has(name)||this.context.globals.has(name))&&
            !this.changed.has(name)&&!this.env.has(name)&&!this.internal?.has(name);
    }
    original(owner,method,fn) {
        check(is(method,'%js-get-name')&&method[2]===owner&&this.stable(owner));
        return ['eq?',this.context.host('TryField',owner,method[3]),fn];
    }
    // Evaluate only invariant Number expressions. An object operand
    // could invoke valueOf on each iteration and must stay in the loop.
    invariantNumber(x,guards) {
        const names=new Set();
        const visit=arg=>{
            if(!Array.isArray(arg)) {
                if(typeof arg==='string'&&/^-?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?$/.test(arg)) return;
                check(this.stable(arg));
                names.add(arg);
                return;
            }
            const [op]=arg;
            if(['%js-add','%js-sub','%js-mul','%js-div'].includes(op)) {
                visit(arg[2]); visit(arg[3]);
            } else if(op==='%js-to-number') visit(arg[2]);
            else {
                check(['if','fixnum?','flonum?','and','+','-','*','%add','%mul','%sub','%div','exact->inexact'].includes(op));
                arg.slice(1).forEach(visit);
            }
        };
        visit(x);
        for(const id of names) guards.push(['or',['fixnum?',id],['flonum?',id]]);
    }
    floorBound(x) {
        check(x[5]==='native-math-floor');
        const guards=[this.original(x[3],x[2],x[5])];
        // For 0 <= a < 2^52, rounding a/b to double cannot cross
        // the next integer. Its distance, if nonzero, is at least 1/b.
        if(!this.testing&&is(x[4],'%js-div')) {
            const a=this.numeric(this.evaluate(x[4][2])),b=this.numeric(this.evaluate(x[4][3]));
            check(a.lo>=0&&a.hi<capacity&&b.lo>0);
            this.guards.push(...guards);
            return word(['quotient',int(a.id),int(b.id)],0,Math.floor(a.hi/b.lo));
        }
        try {
            this.invariantNumber(x[4],guards);
        } catch(e) {
            if(e!==reject||this.testing) throw e;
            // Scaling a fraction with a power-of-two denominator by
            // a length is exact while the numerator product fits in
            // 53 bits. Its floor is an in-bounds integer index.
            const scaled=this.evaluate(x[4]).scaled;
            check(scaled);
            const {numerator,shift,len}=scaled;
            const limit=Math.floor(Number.MAX_SAFE_INTEGER/Math.max(1,numerator.hi));
            this.guards.push(guards[0],['>',len.id,'0']);
            if(limit<maxIndex) this.guards.push(['<=',len.id,String(limit)]);
            const product=['fx*/wraparound',int(numerator.id),int(len.id)];
            return word(['fxsra',product,String(shift)],0,Math.min(limit,maxIndex)-1,{boundedBy:len.length});
        }
        const id=this.bind(['if',['and',...guards],this.context.host('Floor',x[4]),'#f'],this.before);
        this.guards.push(['%js-small-index?',id]);
        return word(id,0,0xffffff,{bound:true});
    }
    // Preserve a slice as an interval when its only observable property
    // is length. Reject all other uses, including escaping and coercion.
    slice(x) {
        const method=x[2];
        check(is(method,'%js-method')&&typeof x[3]==='string'&&method[2]===x[3]&&
            x[6]==='native-string-slice');
        const source=this.evaluate(x[3]);
        check(source.string);
        if(!this.intrinsics.has(x[6])) {
            this.guards.push(this.context.host('CheckStringMethod','""',method[3],x[6]));
            this.intrinsics.add(x[6]);
        }
        const size=this.length(source).id;
        const clamp=(arg,dflt)=>{
            if(unit(arg)) return dflt;
            const n=this.numeric(this.evaluate(arg));
            check(!n.real);
            if(n.lo===0&&n.hi===0) return '0';
            const pos=this.materialize(n).id;
            const upper=['if',['<',pos,size],pos,size];
            if(n.lo>=0) return this.bind(upper);
            const index=plus(size,pos);
            const lower=['if',['>',index,'0'],index,'0'];
            return this.bind(n.hi<0?lower:['if',['<',pos,'0'],lower,upper]);
        };
        const start=clamp(x[4],'0'),end=clamp(x[5],size);
        return {sliceLength:start==='0'?end:this.bind(['if',['>',end,start],['fx-/wraparound',end,start],'0'])};
    }
    // Hop can place a numeric bound (including its representation
    // tests) in a temporary in the loop condition. Only move expressions
    // proven to have primitive operands and no observable effects.
    testOperand(x) {
        if(this.testing&&Array.isArray(x)) {
            const guards=[];
            try { this.invariantNumber(x,guards); }
            catch(e) {
                if(e!==reject) throw e;
                return this.evaluate(x);
            }
            const exact=['%js-loop-index',x];
            const id=this.bind(guards.length?['if',['and',...guards],exact,'#f']:exact,this.before);
            this.guards.push(['fixnum?',id]);
            return word(id,0,maxIndex,{bound:true});
        }
        return this.evaluate(x);
    }
    outputSource(x) {
        while(is(x,'let')||is(x,'let*')||is(x,'begin')) x=x.at(-1);
        return x;
    }
    appendValue(x,needed) {
        // Exactly one unconditional push, on every iteration. Neither
        // the receiver nor its aliases may be read as an input.
        check(!needed&&!this.append&&this.steps===this.body&&this.depth===1&&
            is(x[2],'%js-get-name')&&x[2][2]===x[3]&&x[5]==='native-push'&&x[6]==='array-guard');
        const c=this.evaluate(x[3]).cell;
        this.expect(c,'append');
        check(!c.changed);
        this.copySource=this.outputSource(x[4]);
        const value=this.evaluate(x[4]);
        this.copySource=null;
        const v=value.element||value.boolean||value.string?value:this.numeric(value);
        check(!this.append);
        const data=this.name(),start=this.name();
        this.append={c,data,start,recordWidth:v.recordWidth||0};
        const traced=v.element||v.real||v.string;
        this.bind([traced?'%vector-set!/u':'%js-store-immediate!/u',data,plus(start,this.head),v.id]);
        this.accesses++;
        return {};
    }
    // A fresh record whose only uses are reads of its own data fields
    // need never be allocated. Evaluate all initializers in source order,
    // even unused ones. Any escaping use, mutation or missing field
    // rejects the entire speculative version before we emit it.
    recordLiteral(x) {
        check(x[7]==='object-proto'&&!this.testing&&!this.increment);
        const {layout,shape}=this.evaluate(x[2]);
        check(layout&&layout.length===(+x[1]&7)-1&&layout.length<=4);
        // A directly appended record escapes. Preserve its identity and
        // allocate it once, after computing the field values in order.
        // A plain element copied into a field can have any JS type.
        if(x===this.copySource) {
            const args=[];
            for(const field of x.slice(3,3+layout.length)) {
                this.copySource=this.outputSource(field);
                const value=this.materialize(this.evaluate(field));
                check(value.id!==undefined);
                // Unchanged inputs can be forwarded without assigning
                // them a numeric representation or a private loop cell.
                args.push(value.cell&&!value.cell.changed?value.cell.name:value.id);
            }
            this.copySource=x;
            const values=[...args,...x.slice(3+args.length,7)];
            const ordinary=['%js-object',x[1],shape,...values,x[7]];
            const old=['%js-try-old-literal',this.trips,String(args.length),shape,x[7],...values];
            return {element:true,recordWidth:args.length,id:['or',old,ordinary]};
        }
        const fields=new Map();
        layout.forEach((key,i)=>fields.set(key,this.materialize(this.evaluate(x[i+3]))));
        return {fields};
    }
    evaluate(x,needed=true) {
        if(!Array.isArray(x)) return this.value(x);
        if(unit(x)) return {};
        // Re-prove the source loop under the enclosing guards. Its
        // original typed dispatch is retained in the fallback tree.
        x=this.context.typedLoops.get(x)??x;
        if(counted(x)) {
            check(!this.increment&&!needed);
            this.bind(this.loop(x));
            return {};
        }
        if(is(x,'%block')&&!needed) {
            check(!this.increment&&!this.testing);
            const label=this.name();
            this.blocks.set(x[1],label);
            const old=this.steps;
            this.steps=[];
            this.sequence(x.slice(2),false);
            const group=['%block',label,['let*',this.steps,skip]];
            this.steps=old;
            this.blocks.delete(x[1]);
            this.bind(group);
            return {};
        }
        if(this.blocks.has(x[0])) {
            check(x.length===2&&unit(x[1]));
            this.bind([this.blocks.get(x[0]),skip]);
            return {};
        }
        const h=x[0];
        switch(h) {
        case 'let': case 'let*': {
            check(Array.isArray(x[1]));
            for(const [id,init] of x[1]) {
                this.env.set(id,this.materialize(this.testOperand(init)));
                this.declarations.set(id,this.steps);
            }
            return this.sequence(x.slice(2),needed);
        }
        case 'begin': return this.sequence(x.slice(1),needed);
        case 'set!': return this.assign(x[1],this.evaluate(x[2]));
        case 'if': return this.conditional(x,needed);
        case 'cond': {
            for(const [test,...body] of x.slice(1)) {
                const value=test==='else'?'#t':this.boolean(this.evaluate(test)).id;
                if(value==='#t') return this.sequence(body,needed);
                check(value==='#f');
            }
            throw reject;
        }
        case 'exact->inexact': {
            const n=this.numeric(this.evaluate(x[1]));
            return n.real?n:real(asDouble(n.id));
        }
        case 'null?':
            this.numeric(this.evaluate(x[1]));
            return bool('#f');
        case 'eq?': {
            if(unit(x[2])||unit(x[1])) {
                this.numeric(this.evaluate(unit(x[2])?x[1]:x[2]));
                return bool('#f');
            }
            const a=this.boolean(this.evaluate(x[1])),b=this.boolean(this.evaluate(x[2]));
            return bool(['eq?',a.id,b.id]);
        }
        case 'not': {
            const test=this.boolean(this.evaluate(x[1]));
            return bool(test.id==='#t'?'#f':test.id==='#f'?'#t':['not',test.id]);
        }
        case 'and': case 'or': {
            const identity=h==='and'?'#t':'#f', tests=[];
            for(const expr of x.slice(1)) {
                const {v,emit}=this.branch(expr,true);
                const id=emit(this.boolean(v).id);
                if(this.increment) check(id==='#t'||id==='#f');
                if(id!==identity) tests.push(id);
                if(id===(h==='and'?'#f':'#t')) break;
            }
            if(!this.miss&&tests.length>=2&&tests.length<=4&&tests.every(pure))
                return bool(tests.reduce((l,r)=>['%boolean-'+h+'/u',l,r]));
            return bool(tests.length>1?[h,...tests]:tests[0]||identity);
        }
        case 'fixnum?': case 'flonum?': {
            const v=Array.isArray(x[1])?this.evaluate(x[1]):this.value(x[1],false);
            if(!this.testing&&this.floats&&v.cell&&!v.cell.changed&&!v.cell.type) this.expect(v.cell,'real');
            const numeric=this.numeric(v);
            return bool(!!numeric.real===(h==='flonum?')?'#t':'#f');
        }
        case '%js-truthy': {
            const v=this.evaluate(x[2]);
            if(v.boolean||v.cell?.type==='bool') return this.boolean(v);
            const n=this.numeric(v);
            check(!n.real);
            return bool(['not',['eq?',n.id,'0']]);
        }
        case '%js-array?': return bool(this.view(this.evaluate(x[1])).kind==='dense'?'#t':'#f');
        case '%block': {
            // A direct call can contain an early return. Only follow it
            // when control is known statically and no runtime branch or
            // nested loop has intervened.
            const old=this.exits.get(x[1]), exit={steps:this.steps};
            this.exits.set(x[1],exit);
            try { return this.sequence(x.slice(2),needed); }
            catch(e) {
                if(e!==exit) throw e;
                return exit.value;
            } finally {
                if(old) this.exits.set(x[1],old);
                else this.exits.delete(x[1]);
            }
        }
        case '%js-math-min': case '%js-math-max': {
            const fn=x[6], owner=x[3];
            check(fn==='native-math-'+h.slice(-3));
            const guard=this.original(owner,x[2],fn),key=JSON.stringify(guard);
            if(!this.intrinsics.has(key)) this.guards.push(guard);
            this.intrinsics.add(key);
            const a=this.numeric(this.evaluate(x[4])),b=this.numeric(this.evaluate(x[5]));
            const min=h==='%js-math-min', f=min?Math.min:Math.max;
            if(a.real||b.real)
                return real([min?'%js-fmin/u':'%js-fmax/u',a.real?a.id:asDouble(a.id),b.real?b.id:asDouble(b.id)]);
            return word(['if',[min?'<':'>',a.id,b.id],a.id,b.id],f(a.lo,b.lo),f(a.hi,b.hi));
        }
        case '%js-object': return this.recordLiteral(x);
        case '%js-get-name': {
            const {fields}=this.evaluate(x[2]),key=this.context.columns.keys.get(x[3]);
            check(fields?.has(key));
            return fields.get(key);
        }
        case '%js-checked-sqrt': case '%js-math-sqrt': {
            const direct=h==='%js-checked-sqrt';
            if(direct) this.guards.push(this.context.host('StandardSqrt'));
            else {
                check(x[5]==='native-sqrt');
                this.guards.push(this.original(x[3],x[2],x[5]));
            }
            const v=this.numeric(this.evaluate(direct?x[1]:x[4]));
            return real(this.context.host('Sqrt',v.real?v.id:asDouble(v.id)));
        }
        case '%js-plain-pattern?':
            check(x[1]==='array-guard');
            if(!this.intrinsics.has(h)) {
                this.guards.push(x);
                this.intrinsics.add(h);
            }
            return bool('#t');
        case '%js-string-slice': return this.slice(x);
        case '%js-length': return this.length(this.evaluate(x[2]));
        case '%js-get': return this.get(this.view(this.evaluate(x[2])),this.evaluate(x[3]),x===this.copySource);
        case '%js-put': {
            check((x[5]==='#t'||x[5]==='#f')&&x[6]==='array-guard'&&x[7]==='property-cache');
            const a=this.view(this.evaluate(x[2])),i=this.evaluate(x[3]);
            return this.put(a,i,this.materialize(this.evaluate(x[4])));
        }
        case '%js-check-let': {
            // Even a discarded read throws in the temporal dead zone.
            // Check the cell before entering the loop. The generic copy
            // preserves the exact point of the throw on a failed guard.
            const id=x[2];
            check(this.context.globals.has(id)||this.context.locals.has(id)&&!this.env.has(id));
            this.guards.push(['not',['eq?',id,['%js-temporal']]]);
            return this.value(id);
        }
        case '%js-call': {
            check((+x[1]&7)===3&&is(x[2],'%js-get-name'));
            const name=this.context.columns.keys.get(x[2][3]);
            const selector=inexactFunctions.get(name);
            check(selector!==undefined);
            const native='native-math-'+name.slice(1,-1);
            check(this.context.globals.has(native));
            this.guards.push(this.original(x[3],x[2],native));
            const v=this.numeric(this.evaluate(x[4]));
            return real(['%inexact-fn',String(selector),v.real?v.id:asDouble(v.id)]);
        }
        case '%js-to-number': return this.numeric(this.evaluate(x[2]));
        case '%js-div': {
            const a=this.numeric(this.evaluate(x[2])),b=this.numeric(this.evaluate(x[3]));
            const v=real(['%div',a.real?a.id:asDouble(a.id),b.real?b.id:asDouble(b.id)]);
            if(a.lo>=0&&b.lo===b.hi&&a.hi<b.lo&&b.hi<=initial&&Number.isInteger(Math.log2(b.lo)))
                v.ratio={numerator:a,shift:Math.log2(b.lo)};
            return v;
        }
        case '%js-math-floor': return this.floorBound(x);
        case '%js-push': return this.appendValue(x,needed);
        case '%js-mod': {
            const a=this.numeric(this.evaluate(x[2])),b=this.numeric(this.evaluate(x[3]));
            check(a.lo>=0);
            if(b.length) this.guards.push(['>',b.id,'0']);
            else check(b.lo>0);
            const expr=remainder(a.id,a.hi,b.id)||['remainder',int(a.id),int(b.id)];
            return word(expr,0,Math.min(a.hi,b.hi-1),{boundedBy:b.length});
        }
        case '%js-math-imul': {
            // Reading Math.imul must itself be inert. An accessor, an
            // overridden method or a changing receiver uses the original.
            const method=x[2],owner=x[3];
            check(x[6]==='native-math-imul');
            this.guards.push(this.original(owner,method,x[6]));
            const a=this.numeric(this.evaluate(x[4])),b=this.numeric(this.evaluate(x[5]));
            check(!a.real&&!b.real);
            // The fixnum product modulo 2^63 preserves all 32 result
            // bits. Put a constant in the untagged operand if possible.
            const [l,r]=b.lo===b.hi?[b,a]:[a,b];
            return this.int32(['fx*/wraparound',l.raw||int(l.id),r.raw||int(r.id)]);
        }
        case '%js-int32': {
            const v=this.numeric(this.evaluate(x[2]));
            return word(this.context.host('ToInt32',v.id),-2147483648,2147483647);
        }
        }
        if(this.exits.has(h)) {
            const exit=this.exits.get(h);
            check(exit.steps===this.steps&&x.length===2);
            exit.value=this.evaluate(x[1]);
            throw exit;
        }
        const fn=this.context.helpers.get(h);
        if(fn) {
            // Only direct, immutable Scheme procedures. Evaluate arguments
            // before binding the formals. The usual lane proofs still
            // apply to the whole body, including any captured inputs.
            check(!this.testing&&!this.increment&&x.length===fn.params.length+1&&++this.calls<=32&&this.steps.length<=256);
            const args=x.slice(1).map(v=>this.materialize(this.evaluate(v)));
            const env=this.env,scope=this.declarations;
            this.env=new Map(env);
            this.declarations=new Map();
            args.forEach((v,i)=>this.env.set(fn.params[i],v));
            try { return this.sequence(fn.body,needed); }
            finally { this.env=env; this.declarations=scope; }
        }
        if(h==='%js-neg') {
            const n=this.numeric(this.evaluate(x[2]));
            if(!n.real&&n.lo===n.hi&&n.lo!==0) return literal(-n.lo);
            if(!n.real&&(n.lo>0||n.hi<0)) return this.arithmetic('-',literal(0),n);
            return real(['%mul','-1.0',n.real?n.id:asDouble(n.id)]);
        }
        if(h==='/'&&x.length===3) {
            const a=this.numeric(this.evaluate(x[1])),b=this.numeric(this.evaluate(x[2]));
            check(a.real||b.real);
            return real(['%div',a.real?a.id:asDouble(a.id),b.real?b.id:asDouble(b.id)]);
        }
        if(bits.has(h)) return this.bitwise(x);
        if(binary.has(h)) return this.arithmetic(binary.get(h),this.evaluate(x[2]),this.testOperand(x[3]));
        check(x.length===3&&(comparison.has(h)||h==='+'||h==='-'||h==='*'));
        return this.arithmetic(h,this.evaluate(x[1]),this.testOperand(x[2]));
    }
    loop(x) {
        const [[counter,init]]=x[1], [,bindings,end,...body]=x[2];
        check(!bindings.length&&end.length===2&&is(end[0],'not')&&unit(end[1])&&body.length>=2);
        const start=this.numeric(this.evaluate(init));
        check(start.lo>=0&&start.hi<=2**48);
        const loop={};
        const head=this.name();
        // Keep the product of per-iteration arithmetic bounds and trip
        // counts precise enough for exact integer reductions on strings.
        const upper=this.text||this.narrow?0xffffff:maxIndex;
        check(start.lo<=upper);
        loop.counter=word(head,start.lo,upper,{affine:{loop,scale:1,bias:0},induction:true});
        this.indices.set(counter,loop);
        this.env.set(counter,loop.counter);
        this.depth++;
        const outer=this.steps;
        this.steps=[];
        this.testing=true;
        const test=this.evaluate(end[0][1]);
        this.testing=false;
        check(!this.steps.length&&(test.op==='<'||test.op==='<='));
        const left=test.left.affine;
        check(left?.loop===loop&&left.scale===1&&left.bias>=0&&left.bias<=maxIndex);
        const limit=test.right;
        if(limit.invariant) {
            const c=limit.invariant;
            if(!c.index) {
                c.index=this.bind(['%js-loop-index',c.name],this.before);
                this.guards.push(['fixnum?',c.index]);
            }
        } else check(limit.length||limit.bound||(limit.lo===limit.hi&&limit.lo>=0&&limit.hi<=maxIndex));
        const bound=limit.invariant?.index||limit.id;
        // i + offset < end shortens the exclusive interval by offset.
        // Keep the trip estimate nonnegative for append and reductions.
        if(left.bias) this.guards.push(['>=',bound,String(left.bias)]);
        loop.limit=plus(bound,String((test.op==='<'?0:1)-left.bias));
        if(upper<maxIndex) this.guards.push(['<=',loop.limit,String(upper)]);
        if(this.depth===1) {
            this.trips=loop.limit;
            this.body=this.steps;
            this.head=head;
        }
        this.sequence(body.slice(0,-1),false);
        const steps=this.steps;
        this.steps=[];
        this.increment=loop;
        this.evaluate(body.at(-1),false);
        this.increment=null;
        check(loop.step&&!this.steps.length);
        if(this.depth===1&&this.append) check(start.id==='0'&&loop.step.id==='1');
        this.steps=outer;
        this.depth--;
        this.indices.delete(counter);
        const next=plus(head,loop.step.id);
        const run=['do',[[head,start.id,next]],[['>=',head,loop.limit],skip],['let*',steps,skip]];
        const lowered=this.forwardLoads(run,steps);
        return this.depth?this.reduction(lowered,[],[],true):lowered;
    }
    // Forward a store to a read at the head of the next iteration.
    // Every participating vector has an independent no-alias guard. The
    // index closure proves that even the initial speculative read is safe
    // for a loop that executes zero times. Track copies by value number,
    // so later assignments do not change earlier snapshots.
    forwardLoads(run,steps) {
        if(!this.indexChecks.length||!this.writes) return run;
        const values=new Map(),stores=new Map(),loads=[];
        const value=x=>values.get(x)??x;
        const nested=x=>Array.isArray(x)&&(is(x,'set!')||is(x,'%js-store-immediate!/u')||
            is(x,'%vector-set!/u')||is(x,'do')||x.some(nested));
        for(const step of steps) {
            const [id,e]=step;
            if(typeof e==='string') values.set(id,value(e));
            else if(is(e,'set!')) {
                if(nested(e[2])) return run;
                values.set(e[1],value(e[2]));
            } else if(is(e,'%js-store-immediate!/u')) {
                if(e.slice(1).some(nested)) return run;
                stores.set(e[1],{step,index:value(e[2]),input:e[3]});
            } else if(nested(e)) return run;
            else if(is(e,'%fixnum/u')&&is(e[1],'%vector-ref/u')) {
                const data=e[1][1],index=value(e[1][2]);
                if(stores.has(data)) continue;
                if(this.indexChecks.some(([c,a])=>c.id===index&&c.type==='word'&&
                    a.store==='word'&&a.data===data))
                    loads.push({step,data,index});
            }
        }
        const init=[],shared=new Map();
        for(const {step,data,index} of loads) {
            const store=stores.get(data);
            if(!store||typeof store.input!=='string'||store.index!==value(index)) continue;
            // Two different starting indices may converge after the
            // first iteration. They still need separate initial reads.
            if(!shared.has(store)) shared.set(store,new Map());
            const reads=shared.get(store);
            if(!reads.has(index)) {
                const cache=this.name();
                init.push([cache,['%fixnum/u',['%vector-ref/u',data,index]]]);
                steps.splice(steps.indexOf(store.step)+1,0,[this.name(),['set!',cache,store.input]]);
                reads.set(index,cache);
            }
            step[1]=reads.get(index);
        }
        if(!init.length) return run;
        if(process.env.HOP_COIL_TRACE) console.error('loop-carried loads:',init.length);
        return ['let',init,run];
    }
    // A mutated Scheme local needs a tagged value at every assignment.
    // Carry unconditional reductions as tail-call parameters so the
    // AOT compiler can keep them in registers and drop dead stores. Rename
    // each write in statement order, retaining snapshots of earlier reads.
    reduction(run,inputs,after,inner=false) {
        // An early bailout must remain in the same Scheme procedure
        // as its surrounding %block. Only rename writes that execute
        // unconditionally after merging any pure conditional arms.
        const original=()=>inner?run:['let',inputs,run,...after,'#t'];
        if(this.miss||!is(run,'do')) return original();
        const body=run[3][1],carried=new Set();
        for(const [,expr] of body) if(is(expr,'set!')) carried.add(expr[1]);
        const locals=new Map();
        for(const c of this.inputs.values()) if(c.changed) locals.set(c.id,c.type);
        for(const id of carried) if(!locals.has(id)) carried.delete(id);
        const nested=x=>{
            if(!Array.isArray(x)) return;
            if(is(x,'set!')) carried.delete(x[1]);
            x.forEach(nested);
        };
        for(const [,expr] of body) nested(is(expr,'set!')?expr[2]:expr);
        if(!carried.size) return original();
        const bindings=[],params=[],values=[],steps=[],rename=new Map();
        const sub=x=>Array.isArray(x)?x.map(sub):rename.get(x)??x;
        // Nested loops must start with the current value of each local
        // and publish the final value even on a zero-trip exit. A fresh
        // parameter keeps reads of the outer cell distinct from writes.
        if(inner) for(const id of carried) {
            const param=this.name(),type=locals.get(id);
            params.push([param,type==='real'?asDouble(id):type==='word'?int(id):id]);
            rename.set(id,param);
            after.push(['set!',id,param]);
        }
        for(const [id,expr] of body) {
            if(is(expr,'set!')&&carried.has(expr[1])) {
                steps.push([id,sub(expr[2])]);
                rename.set(expr[1],id);
            } else if(carried.has(expr)) {
                rename.set(id,sub(expr));
            } else steps.push([id,sub(expr)]);
        }
        if(inner) for(const id of carried) values.push(sub(id));
        for(const pair of inputs) {
            if(carried.has(pair[0])) {
                params.push(pair);
                values.push(sub(pair[0]));
            } else bindings.push(pair);
        }
        const repeat=this.name(),[[head,start,next]]=run[1];
        if(!inner) require('./words.cjs')(steps,params,values,run[2][0],next,after,
            this.inputs,this.guards,this.context.host);
        return ['let',bindings,['let',repeat,[[head,start],...params],
            ['if',run[2][0],['begin',...after,inner?run[2][1]:'#t'],['let*',steps,[repeat,next,...values]]]]];
    }
    lower(x) {
        const findWrites=y=>{
            if(!Array.isArray(y)) return;
            y=this.context.typedLoops.get(y)??y;
            if(is(y,'set!')) this.changed.add(y[1]);
            if(is(y,'%js-string-slice')) this.text=true;
            if(y!==x&&counted(y)) this.hasNestedLoop=true;
            y.forEach(findWrites);
        };
        findWrites(x);
        this.bounds=[];
        const run=this.loop(x);
        this.proveIndices();
        check(!this.steps.length&&this.accesses&&this.accesses<=64);
        const inputs=[],after=[],sizes=[],signature=[],packed=[];
        let floating=false;
        for(const [id,c] of this.inputs) {
            if(!c.type) {
                check(!c.changed);
                continue;
            }
            if(c.type==='append') {
                signature.push('append');
                continue;
            }
            if(c.type==='view') {
                const a=this.views.get(c);
                signature.push(a.store?'store-'+a.store:a.copy?'copy':a.strings?'strings':a.kind);
                this.guards.push(a.owner);
                if(a.kind==='dense') {
                    // A store requires ordinary writable elements and
                    // no holes. Reject aliases with independently proven
                    // input ranges, including another writable array.
                    if(a.store) {
                        check(!a.copy);
                        this.guards.push(['%js-elements',id,'array-guard']);
                        for(const other of this.views.values()) if(other!==a&&other.kind==='dense')
                            this.guards.push(['not',['eq?',id,other.name]]);
                    }
                    sizes.push([a.size,a.length||['%js-view-size/u',id]]);
                    if(a.copy) this.guards.push(['%js-elements',id,'array-guard']);
                    if(a.numeric) floating=true;
                    if(a.packed) {
                        check(!a.store&&!a.copy&&!a.indices);
                        packed.push([a.packed,this.context.host('PackNumbers',a.data,a.size)]);
                    } else if(a.read&&!a.indices) this.bounds.push([a.store==='boolean'?'%js-boolean-elements?':
                        a.strings?'%js-string-elements?':
                        a.numeric?'%js-number-elements?':'%js-word-elements?',a.data,a.size]);
                    continue;
                }
                const offset=['%js-view-offset/u',id];
                sizes.push([a.data,['%js-view-storage/u',a.owner]],
                    [a.size,['%js-view-size/u',id]],
                    [a.offset,a.width===8?offset:['fxsra',offset,a.width===16?'1':a.width===32?'2':'3']]);
                continue;
            }
            if(c.type==='word') {
                if(!c.index) this.guards.push(['fixnum?',id],['<=',String(-initial),id],['<=',id,String(initial)]);
                inputs.push([c.id,int(c.index||id)]);
            } else if(c.type==='bool') {
                this.guards.push(['boolean?',id]);
                inputs.push([c.id,id]);
            } else {
                check(c.type==='real');
                floating=true;
                this.guards.push(['or',['flonum?',id],['fixnum?',id]]);
                inputs.push([c.id,asDouble(id)]);
            }
            if(c.changed) after.push(['set!',id,c.id]);
        }
        check(!this.floats||floating);
        if(this.growth) {
            const limit=Math.floor((capacity-initial)/this.growth);
            check(limit>0);
            if(limit<=initial) this.guards.push(['<=',this.trips,String(limit)]);
        }
        let success=this.reduction(run,inputs,after);
        if(this.pack) {
            // Validate and convert once across repeated scans. Keep
            // the tagged version for short runs or large working sets.
            // No writes or callbacks can make a private snapshot stale.
            check(packed.length&&!this.append&&!this.writes&&!this.miss);
            this.guards.push(['>=',this.trips,'4']);
            success=['let',packed,['and',...packed.map(([id])=>id),success]];
        }
        if(this.append) {
            const {c,data,start}=this.append;
            for(const input of this.views.keys()) this.guards.push(['not',['eq?',input.name,c.name]]);
            success=['let',[[data,this.context.host('ReserveAppend',c.name,this.trips,'native-push',String(this.append.recordWidth))]],
                ['and',data,['let',[[start,['%js-view-size/u',c.name]]],
                    success,['%js-commit-output!/u',c.name,plus(start,this.trips)],'#t']]];
        }
        const retain=[];
        for(const a of this.views.values()) if(a.kind!=='dense') retain.push(['%keep-live',a.owner]);
        if(retain.length) {
            const result=this.name();
            success=['let',[[result,success]],...retain,result];
        }
        const fast=['let*',this.before,['and',...this.guards,['let',sizes,['and',...this.bounds,success]]]];
        return {fast:this.miss?['%block',this.miss,fast]:fast,
            signature:signature.join('/')+(floating?'f':'')};
    }
}

// A read-only scan can also have data-dependent cursor advances, nested
// loops and local breaks. There is no store to roll back. Keep all state
// private until success, and restart from the original entry if an address
// or an intermediate scalar leaves its guarded domain.
class Scan extends Lanes {
    loop(x) {
        this.miss=this.name();
        this.internal=new Map();
        return this.nested(x);
    }
    nested(x) {
        const [,vars,end,...body]=x;
        check(!vars.length&&end.length===2&&unit(end[1]));
        const old=this.steps;
        this.steps=[];
        const test=this.boolean(this.evaluate(end[0]));
        const stop=['let*',this.steps,test.id];
        this.steps=[];
        this.sequence(body,false);
        const loop=['do',[],[stop,skip],['let*',this.steps,skip]];
        this.steps=old;
        return loop;
    }
    require(test) {this.bind(['if',test,skip,[this.miss,'#f']]);}
    checkedIndex(a,index) {
        const i=this.numeric(index);
        check(!i.real);
        this.require(['%js-index-in-range?',i.id,a.size]);
        this.accesses++;
        return i.id;
    }
    put() {throw reject;}
    value(name,read=true) {
        const c=this.internal.get(name);
        return c?{cell:c,id:read?this.bind(c.id):c.id}:super.value(name,read);
    }
    numeric(v) {
        const n=super.numeric(v);
        check(!n.real);
        return v.cell?.changed?word(v.id,-initial,initial):n;
    }
    assign(id,v) {
        check(this.changed.has(id)&&!this.env.has(id));
        const dest=this.value(id,false).cell;
        if(v.boolean||v.cell?.type==='bool') this.expect(dest,'bool');
        else {
            this.expect(dest,'word');
            const n=this.numeric(v);
            if(abs(n)>initial) this.require(['and',['<=',String(-initial),v.id],['<=',v.id,String(initial)]]);
        }
        this.bind(['set!',dest.id,v.id]);
        return {};
    }
    evaluate(x,needed=true) {
        if(!Array.isArray(x)) return this.value(x);
        if(is(x,'let')||is(x,'let*')) {
            check(Array.isArray(x[1]));
            for(const [id,init] of x[1]) {
                const v=this.materialize(this.evaluate(init));
                if(this.changed.has(id)) {
                    const type=v.boolean||v.cell?.type==='bool'?'bool':'word';
                    if(type==='word') check(abs(this.numeric(v))<=initial);
                    this.internal.set(id,{id:this.bind(v.id),type,changed:true});
                } else this.env.set(id,v);
            }
            return this.sequence(x.slice(2),needed);
        }
        if(is(x,'set!')) return this.assign(x[1],this.materialize(this.evaluate(x[2])));
        if(is(x,'do')) {
            check(!needed);
            this.bind(this.nested(x));
            return {};
        }
        return super.evaluate(x,needed);
    }
}

const columns=require('./columns.cjs');
const Columns=columns.compiler({Lanes,word,int,real,asDouble,check,skip,unit,capacity});
module.exports=function lowerViews(forms,{locals,changed,host,ops,typedLoops}) {
    const {types,available,constants}=candidates(forms,locals,changed);
    // A loop may combine ordinary arrays with proven typed views.
    // Guessing the layout only selects a candidate for runtime guards.
    available.add('dense');
    const globals=new Set(forms.filter(x=>is(x,'define')&&typeof x[1]==='string').map(x=>x[1]));
    // Flow has given each lexical procedure a distinct binding. A helper
    // at any scope is eligible, including a recursive local function.
    // Prior inlining may have copied a declaration. Never substitute a
    // definition from a different copy, whose captured inputs may differ.
    const helpers=new Map(),seen=new Set();
    function helper(id,params,body) {
        if(seen.has(id)) helpers.delete(id);
        else if(!changed.has(id)) helpers.set(id,{params,body});
        seen.add(id);
    }
    function collect(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'define')&&Array.isArray(x[1]))
            helper(x[1][0],x[1].slice(1),x.slice(2));
        // Do not bypass a possibly uninitialized letrec binding. If
        // all RHSs are lambdas, no call can run until all are bound.
        if((is(x,'let')||is(x,'let*')||is(x,'letrec')||is(x,'letrec*'))&&Array.isArray(x[1])&&
           (!x[0].startsWith('letrec')||x[1].every(b=>is(b[1],'lambda'))))
            for(const [id,rhs] of x[1]) if(is(rhs,'lambda')&&Array.isArray(rhs[1]))
                helper(id,rhs[1],rhs.slice(2));
        x.forEach(collect);
    }
    forms.forEach(collect);
    const layouts=new Map();
    for(const x of forms) {
        if(!is(x,'define')||!is(x[2],'%host')||+x[2][1]>>3!==ops.get('Shape')||changed.has(x[1])) continue;
        const keys=x[2].slice(2,2+(+x[2][1]&7));
        if(keys.every(k=>typeof k==='string'&&k.startsWith('"')&&k!=='"__proto__"')&&
           new Set(keys).size===keys.length) layouts.set(x[1],keys);
    }
    const context={types,typedLoops,locals,globals,host,constants,layouts,helpers,names:[...ops.keys()],columns:columns.prepare(forms,{ops,locals})};
    let serial=0;
    const hasAccess=x=>Array.isArray(x)&&(is(x,'%js-get')||is(x,'%js-put')||is(x,'%js-push')||
        helpers.has(x[0])||x.some(hasAccess));
    const containsLoop=x=>Array.isArray(x)&&(is(x,'do')||x.some(containsLoop));
    function visit(x) {
        if(!Array.isArray(x)) return x;
        const walk=is(x,'do')&&x.slice(3).some(containsLoop);
        // A for-loop at function tail may share its let with the return
        // expression. Keep that expression after both versions, provided
        // it does not refer to the private induction variable.
        let tail=[];
        if(!walk&&x.length>3&&counted(x.slice(0,3))) {
            const id=x[1][0][0];
            function uses(v) { return v===id||Array.isArray(v)&&v.some(uses); }
            if(!x.slice(3).some(uses)&&hasAccess(x[2])) {
                tail=x.slice(3);
                x=x.slice(0,3);
            }
        }
        if((!walk&&!counted(x))||!hasAccess(x)) return rewriteChildren(x,visit);
        const Compiler=walk?Scan:Lanes;
        const versions=new Map();
        for(const kind of available) for(const floats of (walk?[false]:[false,true])) {
            // Try the full index range first. A nested induction such
            // as j = i * i may need a smaller domain to keep every
            // product exact. Restart from fresh assumptions in that case.
            const reals=new Set(),stores=new Map();
            let narrow=false;
            for(;;) {
                const old=reals.size+stores.size;
                const pass=new Compiler(context,kind,'lanes-'+serial++,floats,reals,stores);
                pass.narrow=narrow;
                try {
                    let {fast,signature}=pass.lower(x);
                    if(!walk&&floats&&pass.hasNestedLoop&&!pass.writes&&!pass.append&&!pass.miss&&
                       [...pass.views.values()].some(a=>a.repeated&&!a.copy)) {
                        const packed=new Compiler(context,kind,'lanes-'+serial++,true,new Set(reals),new Map(stores));
                        packed.narrow=narrow;
                        packed.pack=true;
                        try {
                            // An earlier visit can have the same final
                            // signature. Keep the two alternatives together
                            // so a successful tagged probe cannot hide this one.
                            fast=['or',packed.lower(x).fast,fast];
                            if(process.env.HOP_COIL_TRACE) console.error('packed number scan:',signature);
                        }
                        catch(e) { if(e!==reject) throw e; }
                    }
                    versions.set(signature,fast);
                    if(process.env.HOP_COIL_TRACE&&pass.hasNestedLoop)
                        console.error('nested index bits:',pass.text||narrow?24:32);
                    break;
                } catch(e) {
                    if(e!==reject) throw e;
                    if(old!==reals.size+stores.size&&reals.size+stores.size<=12) continue;
                    if(narrow||!pass.hasNestedLoop||pass.text) break;
                    narrow=true;
                    reals.clear();
                    stores.clear();
                }
            }
        }
        if(!walk&&!versions.size) {
            // Prefer the wider integer domain. A smaller one can prove
            // exact multiplication or higher-order arithmetic.
            for(const bound of [0x7fffffff,0x3fff]) {
                const reals=new Set();
                for(;;) {
                    const old=reals.size;
                    try {
                        const pass=new Columns(context,'dense','columns-'+serial++,false,reals);
                        pass.bound=bound;
                        versions.set('columns',pass.lower(x).fast);
                        break;
                    } catch(e) {
                        if(e!==reject) throw e;
                        if(old===reals.size||reals.size>12) break;
                    }
                }
                if(versions.size) break;
            }
        }
        const original=x.map(visit);
        if(!versions.size) return [...original,...tail.map(visit)];
        if(process.env.HOP_COIL_TRACE) console.error(walk?'typed cursor:':'typed scan:',...versions.keys());
        const choice=['if',['or',...versions.values()],skip,original];
        return tail.length?['begin',choice,...tail.map(visit)]:choice;
    }
    const result=forms.map(visit);
    return context.columns.used.size?result.map(context.columns.attach):result;
};
