// Promote accessed slots of a record to Scheme locals across a complete
// procedure. Only pure operations are admitted until commit. An unknown
// operation exits to the original procedure, leaving all objects and
// outer bindings untouched. A layout covers the union of the inlined
// workers' reads and writes, including paths which are taken only rarely.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const {metadataOperands}=require('./operands.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const integer=x=>typeof x==='string'&&/^-?\d+$/.test(x)&&Number.isSafeInteger(+x);
const U=['if','#f','#f'];
const reject=Symbol('ineligible record worker');
function worker(form) {
    if(!is(form,'define')||!Array.isArray(form[1])||form.length!==3) return;
    const [, [name,obj,...params],letExpr]=form;
    if(!is(letExpr,'let')||!Array.isArray(letExpr[1])||letExpr[1].length!==1||letExpr.length!==3) return;
    const [[tag,enter]]=letExpr[1];
    if(!is(enter,'%js-enter-layout')||enter[2]!==obj) return;
    return {form,name,obj,params,letExpr,tag,layout:enter[3],body:letExpr[2]};
}
function commitFields(obj,tag,pairs) {
    return ['%js-commit-fields',obj,tag,String(pairs.length),...pairs.flat(),
        ...Array(12-2*pairs.length).fill('0')];
}
// Work only on speculative regions with unique local names and no calls.
// A variable is a fixnum if every definition produces one or leaves the
// region through its retry continuation. Include assignments in nested
// branches and loops before specializing any use.
function narrowTests(code,retry,guarded=[]) {
    const known=new Set(guarded), bound=new Set(), definitions=new Map();
    function add(id,rhs) {
        if(!definitions.has(id)) definitions.set(id,[]);
        definitions.get(id).push(rhs);
    }
    function collect(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'set!')) add(x[1],x[2]);
        if((is(x,'let')||is(x,'let*'))&&Array.isArray(x[1]))
            for(const [id,rhs] of x[1]) { bound.add(id); add(id,rhs); }
        x.forEach(collect);
    }
    collect(code);
    function numeric(x) {
        if(!Array.isArray(x)) return integer(x)||known.has(x);
        if(is(x,'%js-unit/u')||is(x,'%fixnum/u')||is(x,'fx+/wraparound')) return true;
        if(is(x,'let')||is(x,'let*')||is(x,'begin')) return numeric(x.at(-1));
        if(is(x,'if')&&x.length===4) return [x[2],x[3]].every(e=>is(e,retry)||numeric(e));
        return is(x,'or')&&x.length===3&&is(x[1],'%js-safe-offset')&&is(x[2],retry);
    }
    for(let more=true;more;) {
        more=false;
        // An outer cell may be read before its first assignment here.
        // Only a lexical initializer or an explicit entry guard covers it.
        for(const [id,values] of definitions) if(bound.has(id)&&!known.has(id)&&values.every(numeric)) {
            known.add(id);
            more=true;
        }
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'%js-number-eq?')&&numeric(x[1])&&integer(x[2]))
            return ['eq?',visit(x[1]),x[2]];
        if(is(x,'%js-int-set?')&&numeric(x[1]))
            return [x[0],['%fixnum/u',visit(x[1])],...x.slice(2)];
        return rewriteChildren(x,visit);
    }
    return visit(code);
}
function promote(root,id,{host,workers,specs}) {
    let budget=300,serial=0,reads=0,loops=0,helpers=0;
    const fresh=()=> 'record-'+id+'-'+serial++;
    const done=fresh(),retry=fresh(),bail=[retry,U],inputLength=fresh();
    const fields=new Map(), writes=new Map(), layouts=new Set([root.layout]);
    const {obj,tag}=root;
    let source,method;
    function field(i,write=false) {
        if(!fields.has(i)) fields.set(i,fresh());
        if(write) writes.set(i,null);
        return fields.get(i);
    }
    function offset(base,n) {
        if(!integer(n)||Math.abs(+n)>1024) throw reject;
        return ['or',['%js-safe-offset',base,n],bail];
    }
    function load(probe) {
        const [,,,si,pi,at,delta,site,original]=probe;
        if(source&&source!==si) throw reject;
        source=si;
        method??=[site,original];
        reads++;
        const str=field(si),pos=field(pi,delta!=='0'),idx=fresh();
        const get=['%js-unit/u',str,idx];
        const parts=[['if',['%js-index-in-range?',idx,inputLength],U,bail]];
        if(delta!=='0') {
            // The checked index is small and the delta is bounded. Either
            // reuse it for a prefix update or add the postfix displacement.
            if(at!==delta&&(at!=='0'||!integer(delta)||Math.abs(+delta)>1024)) throw reject;
            const next=at===delta?idx:['fx+/wraparound',['%fixnum/u',idx],delta];
            parts.push(['set!',pos,next]);
        }
        return ['let',[[idx,at==='0'?pos:offset(pos,at)]],...parts,get];
    }
    function step(probe) {
        const [,,,slot,n,post]=probe;
        const pos=field(slot,true),v=fresh();
        return ['let',[[v,pos]],['set!',pos,offset(v,n)],post==='#t'?v:pos];
    }
    // A speculative copy owns every variable assigned by set!. Global
    // reads, escaping closures and non-local exits are unsupported.
    function translate(fn) {
        const vars=new Map(fn.params.map(p=>[p,p]));
        const bindings=new Set(), exits=new Map();
        function sequence(xs) {
            const parts=[];
            for(const x of xs) {
                const v=emit(x);
                if(v===bail) return;
                parts.push(v);
            }
            return parts;
        }
        function emit(x) {
            if(!Array.isArray(x)) {
                if(vars.has(x)) return vars.get(x);
                if(integer(x)||x==='#t'||x==='#f'||x==="'()"||x.startsWith('"')) return x;
                return bail;
            }
            if(--budget<0) throw reject;
            const h=x[0];
            if(is(x,'or')&&(is(x[1],'%js-field-unit')||is(x[1],'%js-step-field'))) {
                if(x[1][1]!==fn.obj||x[1][2]!==fn.tag) return bail;
                return is(x[1],'%js-field-unit')?load(x[1]):step(x[1]);
            }
            if(h==='%js-field-read'&&x[2]===fn.obj&&x[5]===fn.tag) return field(x[4]);
            if(h==='%js-field-write'&&x[2]===fn.obj&&x[7]===fn.tag&&(x[5]==='#f'||x[5]==='#t')) {
                const value=emit(x[4]);
                if(value===bail) return bail;
                const cell=field(x[6],true);
                return ['begin',['set!',cell,value],cell];
            }
            if(h==='set!'&&bindings.has(x[1])) {
                const val=emit(x[2]);
                return val===bail?bail:[h,vars.get(x[1]),val];
            }
            if((h==='let'||h==='let*')&&Array.isArray(x[1])) {
                const binds=[];
                for(const [name,rhs] of x[1]) {
                    const val=emit(rhs);
                    if(val===bail) return bail;
                    const id=fresh();
                    bindings.add(name);
                    vars.set(name,id);
                    binds.push([id,val]);
                }
                const body=sequence(x.slice(2));
                return body?[h,binds,...body]:bail;
            }
            if(h==='%block') {
                const label=fresh();
                exits.set(x[1],label);
                const body=sequence(x.slice(2));
                return body?[h,label,...body]:bail;
            }
            if(exits.has(h)&&x.length===2) {
                const value=emit(x[1]);
                return value===bail?bail:[exits.get(h),value];
            }
            if(h==='if') {
                if(is(x[1],'%js-object?')&&x[1][1]===fn.obj) return emit(x[2]);
                const cond=emit(x[1]);
                if(cond===bail) return bail;
                const branches=x.slice(2).map(emit);
                return branches.length===2&&branches.every(e=>e===bail)?bail:[h,cond,...branches];
            }
            if(h==='and'||h==='or') {
                const terms=[];
                for(const part of x.slice(1)) {
                    const v=emit(part);
                    terms.push(v);
                    if(v===bail) break;
                }
                return terms[0]===bail?bail:[h,...terms];
            }
            if(h==='do'&&Array.isArray(x[1])&&!x[1].length) {
                const test=sequence(x[2]),body=sequence(x.slice(3));
                if(!test||!body) return bail;
                loops++;
                return [h,[],test,...body];
            }
            if(h==='begin'||h==='not'||h==='null?'||h==='eq?'||h==='fixnum?'||
               h==='flonum?'||h==='%js-number-eq?'||h==='%js-int-set?') {
                const args=sequence(x.slice(1));
                return args?[h,...args]:bail;
            }
            if(h==='%js-truthy') {
                const val=emit(x[2]);
                return val===bail?bail:[h,x[1],val,...x.slice(3)];
            }
            if((h==='%js-add'||h==='%js-sub')&&integer(x[3])) {
                const val=emit(x[2]);
                return val===bail?bail:offset(val,h==='%js-add'?x[3]:String(-x[3]));
            }
            if(['=','<','>','<=','>='].includes(h)&&x.length===3) {
                const args=sequence(x.slice(1));
                if(!args) return bail;
                const a=fresh(),b=fresh();
                return ['let',[[a,args[0]],[b,args[1]]],
                    ['if',['and',['fixnum?',a],['fixnum?',b]],[h,a,b],bail]];
            }
            const helper=workers.get(h);
            if(fn===root&&helper&&helper!==root&&!helper.params.length&&
               x.length===2&&x[1]===obj) {
                layouts.add(helper.layout);
                helpers++;
                return translate(helper);
            }
            return bail;
        }
        return emit(fn.body);
    }
    const code=translate(root);
    if(code===bail||!loops||reads<2||!writes.size||writes.has(source)||fields.size>12) return;
    const spec=new Map();
    for(const layout of layouts) for(const [site,i] of specs.get(layout)) {
        if(spec.has(site)&&spec.get(site)!==i) return;
        spec.set(site,i);
        const slot=String(-1-i);
        if(+i<0&&writes.has(slot)) writes.set(slot,site);
    }
    if(writes.size>6||[...writes.values()].includes(null)) return;
    const slots=[...writes.keys()].sort((a,b)=>a-b);
    const commit=commitFields(obj,tag,slots.map(slot=>[slot,fields.get(slot)]));
    const str=fields.get(source),value=fresh();
    const init=[...fields.values()].map(name=>[name,U]);
    const readFields=fast=>['begin',...[...fields].map(([slot,name])=>
        ['set!',name,fast?['%js-inline-field/u',obj,slot]:['%js-scan-field',obj,tag,slot]])];
    const fetch=['if',['%js-inline-layout?',obj,tag],readFields(true),readFields(false)];
    const guard=['and',['string?',str],['%js-object?',obj],host('CheckStringMethod',str,...method)];
    const fast=['%block',retry,['let',init,fetch,['if',guard,
        ['let*',[[inputLength,['string-length',str]],[value,narrowTests(code,retry)]],['if',commit,[done,value],U]],U]]];
    return {body:['%block',done,fast,root.body],spec:[...spec].flat(),helpers};
}

// Consecutive stores of constants and local cells have no observable
// operations between them once the layout proves every slot writable.
// The cold branch retains the original order even when a setter changes
// the values of subsequent cells or a strict assignment throws.
function groupStores(forms,locals) {
    let groups=0;
    const value=v=>integer(v)||v==='#t'||v==='#f'||v==="'()"||locals.has(v)||
        (is(v,'if')&&v.length===3&&v[1]==='#f'&&v[2]==='#f');
    const store=x=>is(x,'%js-field-write')&&value(x[4])&&(x[5]==='#t'||x[5]==='#f');
    function visit(x) {
        if(!Array.isArray(x)) return x;
        const parts=x.map(visit);
        const start=is(x,'begin')?1:is(x,'do')?3:
            (is(x,'let')||is(x,'let*'))&&Array.isArray(x[1])||is(x,'%block')?2:x.length;
        if(start+1>=x.length) return parts;
        const out=parts.slice(0,start);
        for(let i=start;i<parts.length;) {
            const first=parts[i++];
            if(!store(first)) {out.push(first);continue;}
            const items=[first];
            while(items.length<6&&store(parts[i])&&parts[i][2]===first[2]&&parts[i][7]===first[7])
                items.push(parts[i++]);
            if(items.length===1) {out.push(first);continue;}
            groups++;
            const test=commitFields(first[2],first[7],items.map(w=>[w[6],w[4]]));
            out.push(['if',test,items.at(-1)[4],['begin',...items]]);
        }
        return out;
    }
    const output=forms.map(visit);
    if(groups&&process.env.HOP_COIL_TRACE) console.error('grouped field writes:',groups);
    return output;
}
module.exports=function records(forms,{ops,host,changed,locals}) {
    const workers=new Map(),specs=new Map(),changes=new Map();
    for(const form of forms) {
        const info=worker(form);
        if(info&&!changed.has(info.name)) workers.set(info.name,info);
        if(is(form,'define')&&is(form[2],'%host')&&(+form[2][1]>>3)===ops.get('FieldCache')) {
            const args=metadataOperands(form[2]);
            const pairs=[];
            for(let i=0;i<args.length;i+=2) pairs.push(args.slice(i,i+2));
            specs.set(form[1],pairs);
        }
    }
    let count=0,inlined=0;
    for(const root of workers.values()) {
        let plan;
        try {plan=promote(root,count,{ops,host,workers,specs});}
        catch(err) {if(err!==reject) throw err;}
        if(!plan) continue;
        count++;
        inlined+=plan.helpers;
        changes.set(root.layout,host('FieldCache',...plan.spec));
        changes.set(root.form,['define',root.form[1],['let',root.letExpr[1],plan.body]]);
    }
    if(count&&process.env.HOP_COIL_TRACE) console.error('promoted records:',count,'inlined workers:',inlined);
    const output=forms.map(x=>changes.get(x)??(is(x,'define')&&changes.has(x[1])?['define',x[1],changes.get(x[1])]:x));
    return groupStores(output,locals);
};
module.exports.narrowTests=narrowTests;
