// Scalar replacement for a local data object updated by object spread.
// A successful analysis proves every read is of a present own property,
// every replacement copies the same set of keys, and no identity escapes.
// Keep getters, dynamic keys, aliases that outlive an update, and ordinary
// mutation on the original object path.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=['if','#f','#f'];
const reject=Symbol('observable record');
const check=ok=>{if(!ok) throw reject;};
const local=x=>(is(x,'let')||is(x,'let*'))&&Array.isArray(x[1]);
const literal=x=>typeof x==='string'&&x.startsWith('"');
const begin=xs=>xs.length===1?xs[0]:['begin',...xs];
const contains=(x,id)=>Array.isArray(x)?x.some(y=>contains(y,id)):x===id;

module.exports=function copies(forms,{locals,changed,captured,ops,host:primitive}) {
    const host=(v,op)=>is(v,'%host')&&(+v[1]>>3)===ops.get(op);
    const shapes=new Map(),sites=new Map(),prototypes=new Set();
    for(const form of forms) {
        if(!is(form,'define')||typeof form[1]!=='string'||changed.has(form[1])) continue;
        const [,id,v]=form;
        if(host(v,'Shape')) {
            const n=+v[1]&7, keys=v.slice(2,2+n);
            if(n>0&&n<=4&&keys.every(literal)&&new Set(keys).size===n) shapes.set(id,keys);
        } else if(host(v,'Key')&&literal(v[2])) sites.set(id,v[2]);
        else if(host(v,'ObjectPrototype')) prototypes.add(id);
    }
    function layout(v) {
        const prefix=[];
        while(local(v)&&v.length===3&&!is(v[2],'%js-object')) {
            prefix.push(...v[1]);
            v=v[2];
        }
        let shape;
        if(local(v)&&v.length===3&&v[1].length===1&&is(v[2],'%js-object')&&v[2][2]===v[1][0][0]) {
            shape=shapes.get(v[1][0][1]);
            v=v[2];
        } else if(is(v,'%js-object')) shape=shapes.get(v[2]);
        if(shape&&shape.length===(+v[1]&7)-1&&prototypes.has(v[7]))
            return {prefix,keys:shape,values:v.slice(3,3+shape.length)};
    }
    let count=0,updates=0,fixed=0;
    function promote(x,id,{prefix,keys,values}) {
        const slots=new Map(keys.map((key,i)=>[key,'copy-'+count+'-slot-'+i]));
        const depth=locals.get(id),temps=[],refs=new Set([id]),exits=new Set();
        let staged,updated,serial=0,writes=0,reads=0;
        function field(key) {
            check(slots.has(key));
            return slots.get(key);
        }
        // Evaluate every RHS against the original record. Store into the
        // live cells only on normal completion, including an inlined
        // helper's lexical return. Duplicate keys keep their side effects.
        function replacement(rhs) {
            check(!staged);
            staged=new Map();
            updated=false;
            const body=walk(rhs,'update');
            check(updated);
            const bindings=[],commit=[];
            for(const [slot,tmp] of staged) {
                bindings.push([tmp,slot]);
                commit.push(['set!',slot,tmp]);
            }
            staged=null;
            return ['let',bindings,body,...commit,unit];
        }
        function spread(v) {
            if(!local(v)||v[1].length!==1||!host(v[1][0][1],'ObjectWithProto')) return;
            const [[target,alloc]]=v[1], copy=v[2];
            check(prototypes.has(alloc[2])&&alloc[3]==='4'&&v.at(-1)===target);
            check(host(copy,'CopyDataProperties')&&copy[2]===target&&refs.has(copy[3]));
            const effects=[];
            for(const prop of v.slice(3,-1)) {
                check(host(prop,'Property')&&(+prop[1]&7)===4&&prop[2]===target&&prop[5]==='0');
                check(!contains(prop[4],target));
                const slot=field(prop[3]);
                if(!staged.has(slot)) {
                    const tmp='copy-'+count+'-next-'+serial++;
                    staged.set(slot,tmp);
                    temps.push(tmp);
                }
                effects.push(['set!',staged.get(slot),walk(prop[4])]);
            }
            updated=true;
            writes++;
            return begin([...effects,unit]);
        }
        function sequence(xs,mode) {
            return xs.map((v,i)=>walk(v,i===xs.length-1?mode:'discard'));
        }
        function walk(v,mode='value') {
            if(!Array.isArray(v)) {
                if(refs.has(v)) {
                    check(mode!=='value');
                    return unit;
                }
                check(mode!=='update'&&!exits.has(v));
                return v;
            }
            if(is(v,'set!')&&v[1]===id) {
                check(mode!=='update');
                return replacement(v[2]);
            }
            if(is(v,'%js-get-name')&&refs.has(v[2])) {
                check(mode!=='update');
                reads++;
                return field(sites.get(v[3]));
            }
            if(is(v,'%js-length')&&refs.has(v[2])) {
                check(mode!=='update');
                reads++;
                return field('"length"');
            }
            if(is(v,'begin')) return begin(sequence(v.slice(1),mode));
            if(is(v,'if')) {
                check(mode!=='update'||v.length===4);
                return ['if',walk(v[1]),...v.slice(2).map(e=>walk(e,mode))];
            }
            if(is(v,'%block')) {
                if(mode==='update') exits.add(v[1]);
                const body=sequence(v.slice(2),mode);
                exits.delete(v[1]);
                return ['%block',v[1],...body];
            }
            if(exits.has(v[0])) {
                check(v.length===2);
                return [v[0],walk(v[1],'update')];
            }
            if(local(v)) {
                if(mode==='update') {
                    const copy=spread(v);
                    if(copy) return copy;
                }
                const args=[],aliases=[];
                for(const [name,init] of v[1]) {
                    if(refs.has(init)) {
                        check(staged&&!changed.has(name)&&!captured.has(name));
                        refs.add(name);
                        aliases.push(name);
                    } else args.push([name,walk(init)]);
                }
                const body=sequence(v.slice(2),mode);
                for(const name of aliases) refs.delete(name);
                return args.length?[v[0],args,...body]:begin(body);
            }
            check(mode!=='update');
            if(is(v,'do')) return ['do',walk(v[1]),[walk(v[2][0]),...sequence(v[2].slice(1),mode)],
                ...v.slice(3).map(e=>walk(e,'discard'))];
            if(is(v,'lambda')||is(v,'define')) {
                for(const ref of refs) check(!contains(v,ref));
                for(const exit of exits) check(!contains(v,exit));
                return v;
            }
            return v.map(e=>walk(e));
        }
        const body=sequence(x.slice(2),'value');
        check(writes||reads);
        for(const name of [...slots.values(),...temps]) {
            locals.set(name,depth);
            if(writes) changed.add(name);
        }
        count++;
        if(!writes) fixed++;
        updates+=writes;
        // Every initializer runs in order, even for an unread property.
        return ['let*',[...prefix,...keys.map((k,i)=>[slots.get(k),values[i]])],...body];
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(local(x)) {
            // Lexical names are unique. Scope later bindings and the
            // remaining body beneath the newly introduced field cells.
            for(let i=0;i<x[1].length;i++) {
                const [id,init]=x[1][i];
                if(!locals.has(id)||captured.has(id)) continue;
                const record=layout(init);
                if(!record) continue;
                const prefix=x[1].slice(0,i), rest=x[1].slice(i+1);
                const body=rest.length?[['let*',rest,...x.slice(2)]]:x.slice(2);
                try {
                    const next=promote(['let',[x[1][i]],...body],id,record);
                    x=prefix.length?['let*',prefix,next]:next;
                    break;
                } catch(e) {if(e!==reject) throw e;}
            }
        }
        return rewriteChildren(x,visit);
    }
    // A fresh spread that escapes still needs its own object. Keep
    // the copy at its original evaluation point and cache the layout
    // only for ordinary objects with exclusively enumerable data.
    const metadata=[];
    let copies=0;
    function materialize(x) {
        if(!Array.isArray(x)) return x;
        const v=x.map(materialize);
        if(!local(v)||v[1].length!==1||!host(v[1][0][1],'ObjectWithProto')) return v;
        const [[target,alloc]]=v[1],copy=v[2];
        if(!prototypes.has(alloc[2])||alloc[3]!=='4'||v.at(-1)!==target||
           !host(copy,'CopyDataProperties')||copy[2]!==target||contains(copy[3],target)) return v;
        const cache='spread-layout-'+copies++;
        metadata.push(['define',cache,primitive('RecordLayout')]);
        const clone=primitive('CopyRecord',copy[3],cache,alloc[2]);
        const body=v.slice(3).map(prop=>{
            if(!host(prop,'Property')||(+prop[1]&7)!==4||prop[2]!==target||
               !literal(prop[3])||prop[5]!=='0') return prop;
            const site='spread-key-'+metadata.length;
            metadata.push(['define',site,primitive('Key',prop[3])]);
            return primitive('DefineName',target,site,prop[4]);
        });
        return [v[0],[[target,clone]],...body];
    }
    const out=forms.map(visit).map(materialize);
    out.splice(1,0,...metadata);
    if(process.env.HOP_COIL_TRACE) {
        if(copies) console.error('cached record spreads:',copies);
        if(fixed) console.error('local literal records:',fixed);
        if(updates) console.error('local spread records:',count-fixed,'updates:',updates);
    }
    return out;
};
