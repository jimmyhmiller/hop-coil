// Columnar execution of counted loops over records. Numeric slots are
// copied into private vectors. No guest calls or public mutations may
// take place during speculation. The runtime also rejects aliasing and
// verifies every descriptor on every input, including nested objects.
'use strict';
const {remainder}=require('./division.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
// All clients, including string scans over record state, share the
// descriptor consumed by VM::openColumns. Extent zero means one object.
function descriptor(path,bound) {
    const n=typeof path.n==='number'?String(path.n):path.n;
    const methods=path.targets?['vector',...path.targets.map(t=>t.token)]:'#f';
    return ['vector',path.source,n,String(path.mode),String(bound),
        methods,...(path.guard||['#f','#f']),path.unsigned?'0':String(-bound),...path.keys];
}
function prepare(forms,{ops,locals}) {
    const keys=new Map(),methods=new Map(),used=new Map();
    const host=(x,name)=>is(x,'%host')&&+x[1]>>3===ops.get(name);
    function candidate(value) {
        if(!is(value,'let')||value.length!==3||!Array.isArray(value[1])||value[1].length!==1) return;
        const [[id,worker]]=value[1],make=value[2];
        if(!is(worker,'lambda')||worker.length!==3||!is(make,'%js-function')||
           make[2]!==id||+make[5]!==8||worker[1].length!==+make[3]+1) return;
        // A declaration can produce many closures. Only inline a body
        // whose free variables are globals, never another instance's
        // lexical captures. Names have already been alpha-renamed.
        const local=new Set(worker[1]);
        function closed(x) {
            if(!Array.isArray(x)) return !locals.has(x)||local.has(x);
            if((is(x,'let')||is(x,'let*'))&&Array.isArray(x[1]))
                for(const [name] of x[1]) local.add(name);
            return x.every(closed);
        }
        // The declaration's private metadata vector is a heap identity.
        // Numeric site ids would collide when AOT components are linked.
        if(/^function-info-\d+$/.test(make[4])&&closed(worker[2])) return {worker,id,token:make[4]};
    }
    function scan(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'define')&&host(x[2],'Key')) keys.set(x[1],x[2][2]);
        if(host(x,'Property')&&typeof x[3]==='string'&&x[3].startsWith('"')) {
            const t=candidate(x[4]);
            if(t) {
                if(!methods.has(x[3])) methods.set(x[3],[]);
                methods.get(x[3]).push(t);
            }
        }
        x.forEach(scan);
    }
    forms.forEach(scan);
    function attach(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'%js-function')&&used.has(x[2]))
            return ['%js-attach-info',x,['vector','0',used.get(x[2]),'0']];
        return x.map(attach);
    }
    return {keys,methods,used,attach};
}

function compiler({Lanes,word,int,real,asDouble,check,skip,unit,capacity}) {
    return class Columns extends Lanes {
        constructor(...args) {
            super(...args);
            this.paths=new Map();
            this.functions=new Set();
            this.plan=this.name();
        }
        require(test) {
            this.miss??=this.name();
            this.bind(['if',test,skip,[this.miss,'#f']]);
        }
        path(row,key) {
            const keys=key===undefined?row.keys:[...row.keys,key];
            check(keys.length<=5);
            const {guard}=row;
            const name=JSON.stringify([row.source,keys,guard]);
            let path=this.paths.get(name);
            // A path already guarded on every row (including a field
            // updated in the caller) can be reused inside a virtual call.
            if(!path&&guard) {
                const shared=this.paths.get(JSON.stringify([row.source,keys,undefined]));
                if(shared?.mode<0) path=shared;
            }
            if(!path) {
                check(this.paths.size<32);
                path={id:this.name(),index:String(this.paths.size),source:row.source,keys,n:row.n,mode:0,guard};
                this.paths.set(name,path);
            }
            check(!!path.n===!!row.n);
            if(typeof row.n==='number'&&typeof path.n==='number') path.n=Math.max(row.n,path.n);
            else check(path.n===row.n);
            return path;
        }
        record(value) {
            if(value.row) return value.row;
            const c=value.cell;
            check(c&&!c.changed&&!c.type);
            return {source:c.name,n:0,index:'0',keys:[]};
        }
        value(x,read=true) {
            // Constants passed through a direct helper call retain
            // property-key identity. No ToPropertyKey is speculated.
            if(typeof x==='string'&&x.startsWith('"')) return {id:x,property:x};
            if(typeof x==='string'&&/^-?\d+(?:\.\d+)?(?:e[+-]?\d+)?$/i.test(x)&&
                (!Number.isSafeInteger(+x)||Object.is(+x,-0))) return real(x);
            return super.value(x,read);
        }
        field(value,key) {
            check(typeof key==='string'&&key.startsWith('"'));
            const row=this.record(value),path=this.path(row,key);
            check(path.mode<=0);
            // Keep this precise point in the schedule. An assignment may
            // intervene between the property read and its numeric use.
            const step=[this.name(),'0'];
            this.steps.push(step);
            return {id:step[0],row:{...row,keys:path.keys},path,step};
        }
        numeric(v) {
            if(!v.path) {
                check(!v.row&&!v.math);
                return super.numeric(v);
            }
            const {path,step,row}=v;
            if(!path.mode) path.mode=row.global?-3:-1;
            if(path.mode===-3) {
                step[1]=asDouble(['%vector-ref/u',path.id,row.index]);
                return real(step[0]);
            }
            check(path.mode<0);
            step[1]=int(['%vector-ref/u',path.id,row.index]);
            return word(step[0],path.unsigned?0:-this.bound,this.bound,{column:path});
        }
        // Check a lower bound once at entry when all earlier stores
        // preserve it. Later stores must maintain this same invariant.
        unsigned(n) {
            if(n.lo>=0) return true;
            if(n.column&&!n.column.signedStore) return n.column.unsigned=true;
            if(n.op==='+'&&n.right.lo>=0) return this.unsigned(n.left);
            if(n.op==='+'&&n.left.lo>=0) return this.unsigned(n.right);
            return false;
        }
        nonnegative(v) {
            const n=this.numeric(v);
            check(!n.real);
            if(n.lo>=0) return n;
            if(this.unsigned(n)) return {...n,lo:0};
            const x=this.materialize(n);
            this.require(['>=',x.id,'0']);
            return {...x,lo:0};
        }
        arithmetic(op,a,b) {
            if(op==='*') {
                const l=this.numeric(a),r=this.numeric(b);
                if(l.real||r.real) return super.arithmetic(op,l,r);
                return super.arithmetic(op,this.nonnegative(l),this.nonnegative(r));
            }
            return super.arithmetic(op,a,b);
        }
        length(v) {
            const row=this.record(v);
            check(!row.n&&!row.keys.length&&this.testing);
            const size=this.bind(['if',['%js-dense-prefix',row.source,'0'],
                ['%js-view-size/u',row.source],'#f'],this.before);
            this.guards.push(['fixnum?',size]);
            return word(size,0,0xffffffff,{bound:true});
        }
        view() {check(false);}
        appendValue() {check(false);}
        assign(id,v) {
            // A large column bound can make even a modest running sum
            // fail a whole-loop worst-case proof. The speculative state
            // is private, so guard the actual sum before carrying it.
            if(!this.indices.has(id)&&!this.env.has(id)&&v.lo!==undefined&&
                Math.max(-v.lo,v.hi)>capacity) {
                const n=this.materialize(v);
                this.require(['%js-index-in-range?',['fx+/wraparound',n.id,String(capacity)],String(2*capacity)]);
                v=word(n.id,-capacity,capacity-1,{growth:0});
            }
            return super.assign(id,v);
        }
        store(x) {
            check(!this.testing&&!this.increment&&(x[5]==='#f'||x[5]==='#t'));
            const row=this.record(this.evaluate(x[2]));
            const key=x[0]==='%js-put'?this.evaluate(x[3]).property:this.context.columns.keys.get(x[3]);
            check(typeof key==='string'&&key.startsWith('"'));
            const path=this.path(row,key);
            check(path.mode===0||path.mode===-1||path.mode===-2);
            path.mode=-2;
            const v=this.materialize(this.numeric(this.evaluate(x[4])));
            check(!v.real);
            if(v.lo<0) {
                if(path.unsigned) this.require(['>=',v.id,'0']);
                else path.signedStore=true;
            }
            const {bound}=this;
            if(v.lo< -bound||v.hi>bound)
                this.require(['%js-index-in-range?',['fx+/wraparound',v.id,String(bound)],String(2*bound+1)]);
            this.bind(['%js-store-immediate!/u',path.id,row.index,v.id]);
            this.writes++;
            return v;
        }
        call(x) {
            check(!this.testing&&!this.increment&&(is(x[2],'%js-get-name')||is(x[2],'%js-method'))&&x[2][2]===x[3]);
            const value=this.evaluate(x[3]),name=this.context.columns.keys.get(x[2][3]);
            const n=(+x[1]&7)-2;
            if(name==='"abs"'&&(value.math||value.cell&&!value.cell.changed)) {
                check(n===1&&this.context.globals.has('native-math-abs'));
                this.guards.push(['eq?',this.context.host('TryField',value.math||value.cell.name,x[2][3]),'native-math-abs']);
                const v=this.numeric(this.evaluate(x[4]));
                check(!v.real);
                return word(['abs',int(v.id)],0,Math.max(-v.lo,v.hi));
            }
            const targets=this.context.columns.methods.get(name)?.filter(t=>t.worker[1].length===n+1);
            check(targets?.length&&(this.calls+=targets.length)<=12);
            const row=this.record(value),path=this.path(row,name);
            check(!path.mode||(path.mode===targets.length&&path.targets.every((t,i)=>t===targets[i])));
            path.mode=targets.length;
            path.targets=targets;
            const args=x.slice(4,4+n).map(arg=>this.materialize(this.evaluate(arg)));
            const invoke=(t,self)=>{
                this.functions.add(t);
                const env=this.env;
                this.env=new Map(env);
                [self,...args].forEach((v,i)=>this.env.set(t.worker[1][i],v));
                const result=this.evaluate(t.worker[2]);
                this.env=env;
                return result;
            };
            if(targets.length===1) return invoke(targets[0],value);
            // Each branch may need different fields. Predicates are
            // ordinal columns filled by preflight in dependency order.
            // A skipped receiver has no readable entries in that arm.
            const outer=this.steps;
            const arms=targets.map((t,i)=>{
                this.steps=[];
                const self={row:{...row,guard:[path.index,String(i)]}};
                const result=this.numeric(invoke(t,self));
                return {result,steps:this.steps};
            });
            this.steps=outer;
            const tag=this.bind(int(['%vector-ref/u',path.id,row.index]));
            const floating=arms.some(a=>a.result.real);
            let body;
            for(let i=arms.length-1;i>=0;i--) {
                const {steps,result:r}=arms[i];
                const expr=['let*',steps,floating&&!r.real?asDouble(r.id):r.id];
                body=body?['if',['=',tag,String(i)],expr,body]:expr;
            }
            return floating?real(body):word(body,Math.min(...arms.map(a=>a.result.lo)),Math.max(...arms.map(a=>a.result.hi)));
        }
        evaluate(x,needed=true) {
            if(!Array.isArray(x)) return this.value(x);
            switch(x[0]) {
            case '%js-get': {
                check(!this.testing&&!this.increment);
                const value=this.evaluate(x[2]),key=this.evaluate(x[3]);
                if(key.property) return this.field(value,key.property);
                const row=this.record(value);
                check(!row.n&&!row.keys.length);
                const i=this.materialize(this.numeric(key));
                check(i.lo>=0);
                const a=i.affine;
                if(a?.scale===1&&a.bias===0) {
                    row.n=a.loop.limit;
                    this.guards.push(['>',row.n,'0']);
                } else {
                    check(i.hi<0x1000000);
                    row.n=i.hi+1;
                }
                row.index=i.id;
                this.path(row);
                this.accesses++;
                return {row};
            }
            case '%js-global-read': {
                check(!this.testing&&!this.increment);
                const v=this.field(this.evaluate(x[2]),this.context.columns.keys.get(x[3]));
                v.row.global=true;
                return v;
            }
            case '%js-get-name': {
                check(!this.testing&&!this.increment);
                if(x[2]==='h_25_this'&&this.context.columns.keys.get(x[3])==='"Math"') {
                    const math=this.bind(this.context.host('TryField',x[2],x[3]),this.before);
                    this.guards.push(['not',['eq?',math,['%js-temporal']]]);
                    return {math};
                }
                return this.field(this.evaluate(x[2]),this.context.columns.keys.get(x[3]));
            }
            case '%js-put-name': case '%js-put': return this.store(x);
            case '%js-call': case '%js-method-call': return this.call(x);
            case '%js-mod': {
                const a=this.nonnegative(this.evaluate(x[2])),b=this.numeric(this.evaluate(x[3]));
                check(b.lo>0);
                const reduced=b.lo===b.hi&&remainder(int(a.id),a.hi,b.id);
                return word(reduced||['remainder',int(a.id),int(b.id)],0,Math.min(a.hi,b.hi-1));
            }
            case 'set!':
                // Hop may give a loop-local reference a placeholder
                // followed by its single, unconditional initialization.
                if(this.env.has(x[1])&&this.steps===this.body&&this.env.get(x[1]).unset) {
                    const v=this.evaluate(x[2]);
                    check(v.row);
                    this.env.set(x[1],v);
                    return v;
                }
            }
            if(unit(x)) return {unset:true};
            return super.evaluate(x,needed);
        }
        reduction(run,inputs,after,inner=false) {
            if(inner) return super.reduction(run,inputs,after,true);
            check(this.paths.size&&this.accesses&&[...this.paths.values()].some(p=>p.mode<0));
            const spec=['vector'],arrays=[];
            for(const path of this.paths.values()) {
                spec.push(descriptor(path,this.bound));
                if(path.mode<0||path.mode>1) arrays.push([path.id,['%vector-ref/u',this.plan,path.index]]);
            }
            const success=super.reduction(run,inputs,after);
            const commit=this.writes?this.context.host('CommitColumns',this.plan):'#t';
            for(const t of this.functions) this.context.columns.used.set(t.id,t.token);
            return ['let',[[this.plan,this.context.host('OpenColumns',spec)]],
                ['and',this.plan,['let',arrays,success,commit]]];
        }
    };
}
module.exports={compiler,prepare,descriptor};
