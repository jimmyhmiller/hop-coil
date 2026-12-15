// Move allocation into the Scheme worker of an ordinary base class. The
// class plan contains its immutable prototype. A superclass invocation
// with another new.target passes the receiver chosen by the runtime.
// Operate after alpha conversion so every this and lexical exit is unique.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const mentions=(x,id)=>Array.isArray(x)?x.some(y=>mentions(y,id)):x===id;
module.exports=function constructors(forms,{ops,host}) {
    let next=0, delayed=0, derived=0, combined=0, entries=0;
    const layouts=[], sites=new Map(), keys=new Map(), factories=new Map();
    const prefixes=require('./initializers.cjs')(forms,{ops,host},layouts);
    // Metadata allocation must follow VM creation even when no named
    // access site was emitted for the original (computed) stores.
    let insert=1, direct=0;
    for(const [i,form] of forms.entries()) {
        if(is(form,'define')&&is(form[2],'%host')&&(+form[2][1]>>3)===ops.get('Key')) {
            sites.set(form[1],form[2][2]);
            keys.set(form[2][2],form[1]);
            insert=i+1;
        }
    }
    const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
    function initial(body,plan,self,args,slow,origin,mode,guarded=false) {
        if(!is(body,'begin')||body.length<3||body.length>38) return;
        if(!unit(body.at(-1))&&body.at(-1)!==self) return;
        const scalar=x=>unit(x)||args.includes(x)||typeof x==='string'&&
            (x==='#f'||x==='#t'||x==="'()"||x.startsWith('"')||/^-?\d+$/.test(x));
        const plain=x=>scalar(x)||(is(x,'%js-array-of')&&x.slice(2,7).every(scalar));
        // DefineField bypasses inherited setters. Later writes to an
        // already defined own field cannot invoke them either. Retain
        // insertion order, even for repeated fields and overwrites.
        const fields=new Map();
        for(const x of body.slice(1,-1)) {
            if(!Array.isArray(x)||x[2]!==self) return;
            // void applied to constants emits a sequence. Discard only
            // proven inert operands. In particular, keep void calls.
            let value=x[4];
            if(is(value,'begin')&&value.length>1&&value.slice(1,-1).every(scalar)) value=value.at(-1);
            if(!plain(value)) return;
            let key;
            if(is(x,'%js-put-name')&&sites.has(x[3])&&['#t','#f'].includes(x[5])) {
                key=sites.get(x[3]);
                if(!fields.has(key)) guarded=true;
            } else if(is(x,'%host')&&+x[1]===ops.get('ClassField')*8+4&&x[5]==='#f') {
                key=x[3];
            } else return;
            if(typeof key!=='string'||!key.startsWith('"')) return;
            fields.set(key,value);
        }
        if(fields.size>12) return;
        const id=direct++, descriptor='initial-shape-'+id;
        const names=[...fields.keys()];
        if(guarded) {
            const ids=names.map(key=>{
                if(!keys.has(key)) {
                    const site='initial-key-'+keys.size;
                    layouts.push(['define',site,host('Key',key)]);
                    keys.set(key,site);
                }
                return keys.get(key);
            });
            layouts.push(['define',descriptor,host('InitialShape',...ids)]);
        } else layouts.push(['define',descriptor,host('Shape',...names)]);
        const values=[...fields.values()];
        function batch(plan,values,suffix) {
            const tag='initial-tag-'+suffix,proto='initial-proto-'+suffix;
            const make=['%js-wide-literal',String(fields.size),tag,proto,
                ...values,...Array(12-values.length).fill('0')];
            const shape=guarded?['%js-initial-shape',descriptor]:descriptor;
            return ['let',[[proto,['%js-plan-prototype',plan]],[tag,shape]],['and',proto,tag,make]];
        }
        if(mode===32) factories.set(origin,{args,values,names,guarded,batch});
        return ['or',batch(plan,values,id),slow];
    }
    function visit(node) {
        if(!Array.isArray(node)) return node;
        const x=node.map(visit);
        if(!is(x,'%host')||Number(x[1])!==ops.get('Class')*8+4||!is(x[2],'%js-function')) return x;
        const allocation=x[2], worker=allocation[2], mode=Number(allocation[5])&127;
        if(!is(worker,'lambda')||!worker[1].length) return x;
        if(mode===112) {
            // The plan describes the immutable prototype, even though
            // the derived class does not allocate its own receiver.
            ++derived;
            return host('PlannedClass',allocation,...x.slice(3,6),String(next++));
        }
        if(mode!==32&&mode!==34) return x;
        const [self,...args]=worker[1], id=next++;
        const plan='construction-plan-'+id;
        const n=Number(x[5]);
        const capacity=n===1?1:n>16?32:n>8?16:n>4?8:4;
        const create=()=>host('ClassReceiver',plan,String(capacity));
        const body=worker.length===3?worker[2]:['begin',...worker.slice(2)];
        function result(expr,otherwise) {
            const name='constructor-result-'+id;
            return ['let',[[name,expr]],['if',['%js-object?',name],name,otherwise]];
        }
        let code;
        if(!mentions(body,self)) {
            // Includes constructors that return a replacement object and
            // never access the initial receiver at all.
            code=result(body,create());
            delayed++;
        } else if(is(body,'%block')&&body.length===3&&is(body[2],'begin')) {
            const exit=body[1], statements=body[2].slice(1);
            const first=statements.findIndex(v=>mentions(v,self));
            const prefix=statements.slice(0,first);
            if(first>0&&mentions(prefix,exit)&&!statements.some(v=>is(v,'define'))) {
                // Before first use a primitive return still needs a new
                // receiver. After it, every primitive return must expose
                // exactly the receiver that may have escaped the body.
                function early(v) {
                    if(!Array.isArray(v)) return v;
                    if(is(v,exit)) return [exit,result(early(v[1]),create())];
                    return v.map(early);
                }
                const tailExit='constructor-exit-'+id;
                function rename(v) {
                    return Array.isArray(v)?v.map(rename):v===exit?tailExit:v;
                }
                const tail=['%block',tailExit,...statements.slice(first).map(rename)];
                code=['%block',exit,...prefix.map(early),['let',[[self,create()]],result(tail,self)]];
                delayed++;
            }
        }
        if(!code) {
            const slow=['let',[[self,create()]],result(body,self)];
            code=initial(body,plan,self,args,slow,id,mode);
            if(!code) {
                const prefix=prefixes.build(body,plan,self,args,create);
                code=prefix?['let',[[self,prefix.receiver]],result(prefix.rest,self)]:slow;
            }
        }
        const fn=[...allocation];
        fn[2]=['lambda',[plan,...args],code];
        return host('PlannedClass',fn,...x.slice(3,6),String(id));
    }
    // Recognize the result of class evaluation, including local class
    // expressions. A binding can be reassigned or hold different values
    // in different invocations. Never infer identity from the name.
    const origins=new Map();
    function origin(x) {
        if(!Array.isArray(x)) return origins.get(x);
        if(is(x,'%host')&&+x[1]===ops.get('PlannedClass')*8+5&&factories.has(+x[6])) return +x[6];
        if(['letrec*','letrec','let','let*','begin'].includes(x[0])) return origin(x.at(-1));
    }
    function collect(x) {
        if(!Array.isArray(x)) return;
        x.forEach(collect);
        function bind(key,value) {
            const id=origin(value);
            if(id!==undefined&&typeof key==='string') origins.set(key,id);
        }
        if(is(x,'define')||is(x,'set!')) bind(x[1],x[2]);
        if(['letrec*','letrec','let','let*'].includes(x[0])&&Array.isArray(x[1]))
            for(const binding of x[1]) if(Array.isArray(binding)) bind(...binding);
    }
    function instantiate(factory,actual) {
        function substitute(v) {
            if(is(v,'%js-array-of')) return [v[0],v[1],...v.slice(2,7).map(substitute),v[7]];
            const i=factory.args.indexOf(v);
            return i<0?v:actual[i]??['if','#f','#f'];
        }
        return factory.values.map(substitute);
    }
    const operation=(x,op)=>is(x,'%host')&&(+x[1]>>3)===ops.get(op);
    function derivedBody(x) {
        const make=x[2],worker=make[2],result=worker[2];
        if(worker.length!==3||!operation(result,'DerivedResult')||!is(result[2],'begin')) return x;
        const [self,target,...params]=worker[1],body=result[2],set=body[1];
        if(result[3]!==self||!is(set,'set!')||set[1]!==self||!operation(set[2],'InitThis')||
           set[2][3]!==self||!operation(set[2][2],'SuperCall')) return x;
        const call=set[2][2],n=+call[1]&7;
        if(n<2||n>6||!is(call[2],'%js-class-parent')||call[3]!==target||mentions(call,self)) return x;
        const id=origin(x[4]),factory=factories.get(id);
        if(!factory) return x;
        // Read the superclass before the arguments. A getter in an
        // argument can replace it, or run arbitrary code. Neither that
        // lookup nor any argument is repeated on an allocation miss.
        const prefix='super-'+x[6]+'-',parent=prefix+'fn',plan=prefix+'plan';
        const args=call.slice(4,2+n).map((v,i)=>[prefix+'arg-'+i,v]);
        const actual=args.map(b=>b[0]), values=instantiate(factory,actual);
        const fields=factory.names.map((key,i)=>host('ClassField',self,key,values[i],'#f'));
        for(const expr of body.slice(2,-1)) {
            if(expr===self) continue;
            // Initialization has completed on this path.
            if(is(expr,'%js-put-name')&&is(expr[2],'%js-check-let')&&expr[2][2]===self)
                fields.push([...expr.slice(0,2),self,...expr.slice(3)]);
            else fields.push(expr);
        }
        const merged=['begin',...fields,body.at(-1)];
        const fast=initial(merged,plan,self,[...actual,...params],'#f',null,112,factory.guarded);
        if(!fast) return x;
        ++combined;
        const saved=host('SuperCall',parent,target,...actual);
        const slowInit=['set!',self,host('InitThis',saved,self)];
        const slow=host('DerivedResult',['begin',slowInit,...body.slice(2)],self);
        const guard=['%js-plan-origin?',['%js-class-plan',parent],String(id)];
        const code=['let*',[[parent,call[2]],...args,[plan,['%js-class-plan',target]]],
            ['or',['and',guard,fast],slow]];
        const lowered=[...make];
        lowered[2]=['lambda',worker[1],code];
        return [...x.slice(0,2),lowered,...x.slice(3)];
    }
    let inlined=0;
    function specialize(node) {
        if(!Array.isArray(node)) return node;
        const x=node.map(specialize);
        if(operation(x,'PlannedClass')&&(+x[2][5]&127)===112) return derivedBody(x);
        if(!is(x,'let')||x.length!==3||!Array.isArray(x[1])||!x[1].length||
           !is(x[2],'if')||!is(x[2][1],'%js-scheme-function?')) return x;
        const [[target,ctor]]=x[1],branch=x[2];
        if(derived&&operation(branch[3],'Construct')&&branch[3][2]===target) {
            const argv=x[1].slice(1).map(b=>b[0]),fallback=branch[3];
            if((+fallback[1]&7)===argv.length+1&&argv.every((v,i)=>v===fallback[3+i])) {
                const code='derived-call-'+entries++;
                const result=code+'-result';
                const direct=['let',[[result,[code,['%js-temporal'],target,...argv]]],
                    ['if',['%js-object?',result],result,host('CheckDerived',result)]];
                branch[3]=['let',[[code,['%js-derived-worker',target,String(argv.length)]]],
                    ['if',code,direct,fallback]];
            }
        }
        const id=origin(ctor),factory=factories.get(id);
        if(!factory||branch[1][1]!==target||!is(branch[2],'let*')) return x;
        const bindings=branch[2][1];
        if(bindings.length!==3||!is(bindings[0][1],'%js-class-plan')||
           bindings[0][1][1]!==target||!is(bindings[2][1],'%js-initialize')) return x;
        const plan=bindings[0][0],call=bindings[2][1];
        if(call[2]!==target||call[3]!==bindings[1][0]) return x;
        // The target and arguments were evaluated left-to-right by the
        // enclosing let. At this point all arguments are stable aliases.
        const actual=call.slice(4,2+(+call[1]&7));
        if(actual.some((v,i)=>v!==x[1][i+1]?.[0])) return x;
        const values=instantiate(factory,actual);
        const fast=['and',['%js-plan-origin?',plan,String(id)],factory.batch(plan,values,'call-'+inlined++)];
        const slow=['let*',bindings.slice(1),...branch[2].slice(2)];
        branch[2]=['let',[bindings[0]],['or',fast,slow]];
        return x;
    }
    let output=forms.map(visit);
    if(factories.size||derived) {
        output.forEach(collect);
        output=output.map(specialize);
        if(combined&&process.env.HOP_COIL_TRACE) console.error('combined class initializers:',combined);
        if(inlined&&process.env.HOP_COIL_TRACE) console.error('inline class allocations:',inlined);
    }
    prefixes.finish(output);
    output.splice(insert,0,...layouts);
    if(direct&&process.env.HOP_COIL_TRACE)
        console.error('initial class shapes:',direct);
    if(next&&process.env.HOP_COIL_TRACE)
        console.error('class allocation:',next,'workers,',delayed,'delayed');
    return output;
};
