// Hop records UTF-8 byte offsets (usually the open paren of a call).
// Acorn and JS stack traces count UTF-16 code units. Resolve each position
// once at build time and attribute wrappers to their original modules.
'use strict';

function locations(tree, text, parts) {
    const lines=[0], calls=new Map();
    for(const m of text.matchAll(/\r\n|[\r\n\u2028\u2029]/g)) lines.push(m.index+m[0].length);
    function last(list,start,get) {
        let lo=0,hi=list.length;
        while(lo<hi) {
            const mid=(lo+hi)>>>1;
            if(get(list[mid])<=start) lo=mid+1;
            else hi=mid;
        }
        return Math.max(0,lo-1);
    }
    function entry(name,point,enclosing) {
        const l=last(lines,point,x=>x);
        const part=parts[last(parts,l+1,x=>x.start)];
        const key=part.id;
        const file=key.startsWith('app/')?key.slice(4):
            key.startsWith('define/')?'node:'+key.slice(7):'portable:'+key;
        const prologue=part.prefix??(key.startsWith('binding/')?2:
            key==='bootstrap'||key==='boot'||key.startsWith('vm:')?0:1);
        let line=l+2-part.start-prologue,col=point-lines[l]+1;
        // Module linkage rewrites imports and publishes export getters.
        // Undo those edits before Node applies an author-supplied map.
        const offsets=part.offsets;
        if(offsets) {
            let lo=0,hi=offsets.length;
            while(lo<hi) {
                const i=(lo+hi)>>>1,p=offsets[i];
                if(p[0]<line || (p[0]===line && p[1]<=col)) lo=i+1;
                else hi=i;
            }
            if(lo) {
                const p=offsets[lo-1];
                if(line===p[0]) col+=p[3]-p[1];
                line+=p[2]-p[0];
            }
        }
        const frame=[file,line,col,name];
        if(enclosing && key.startsWith('app/')) frame.push(enclosing[1],enclosing[2]);
        return frame;
    }
    function visit(node,parent,name,enclosing) {
        if(!node||typeof node!=='object') return;
        if(/Function(?:Expression|Declaration)$/.test(node.type)) {
            name=node.id?.name??parent.id?.name??parent.key?.name??
                parent.left?.name??parent.left?.property?.name??'';
            if(name==='factory'&&parent.type==='Property') name='';
            enclosing=entry('',node.start);
            if(enclosing[1]<=0) enclosing=undefined;
            if(parent.kind==='get'||parent.kind==='set') name=parent.kind+' '+name;
        }
        if(node.type==='MemberExpression') {
            // Hop's debug read carries the byte position of the dot or
            // opening bracket. The displayed point is the property.
            const delim=node.computed?'[':'.';
            const at=text.indexOf(delim,node.object.end);
            if(at>=0 && at<node.property.start && !calls.has(at))
                calls.set(at,entry(name,node.property.start,enclosing));
        }
        if(parts[0].id.startsWith('vm:') && node.type==='Identifier') {
            const start=parent?.type==='ReturnStatement'?parent.start:node.start;
            if(!calls.has(node.start)) calls.set(node.start,entry(name,start,enclosing));
        }
        if(node.type==='CallExpression'||node.type==='NewExpression') {
            const target=node.callee.type==='MemberExpression'?node.callee.property:node.callee;
            const value=entry(name,node.type==='NewExpression'?node.start:target.start,enclosing);
            const paren=text.indexOf('(', node.callee.end);
            if(paren>=0&&paren<node.end) calls.set(paren,value);
            if(!calls.has(node.start)) calls.set(node.start,value);
            if(!calls.has(node.callee.end)) calls.set(node.callee.end,value);
        }
        for(const prop of Object.values(node)) {
            if(Array.isArray(prop)) { for(const item of prop) visit(item,node,name,enclosing); }
            else if(prop?.type) visit(prop,node,name,enclosing);
        }
    }
    visit(tree,null,'');
    let offset=0,bytes=0;
    const entries=[];
    for(const at of [...calls.keys()].sort((a,b)=>a-b)) {
        bytes+=Buffer.byteLength(text.slice(offset,at));
        offset=at;
        entries.push([bytes,calls.get(at)]);
    }
    return entries;
}

// Preserve the numeric dispatch word through graph rewrites. The compiler
// directive is emitted only when printing the final Scheme IR, after
// specialized loops and inlined expressions have discarded unused calls.
class Opcode extends String {
    constructor(value,origin) {
        super(value);
        this.origin=origin;
    }
}
function annotate(form,points) {
    if(!Array.isArray(form)) return form;
    if(form[0]==='js-host-indirect-source' && points) {
        // Hop reparses the string in a separate source port. Its offsets
        // start at byte zero in the inner script. An embedder can run the
        // same compiled source under multiple filenames and line offsets.
        const text=form[1]?.[1]?.s;
        if(typeof text==='string') {
            const {parse}=require(require('node:path').resolve(__dirname,'../../../out/js/apps/node_modules/acorn'));
            let tree;
            try { tree=parse(text,{ecmaVersion:'latest',allowHashBang:true}); }
            catch(e) { if(!(e instanceof SyntaxError)) throw e; }
            const nested=tree?locations(tree,text,[{start:1,id:'vm:'+text}]):[];
            form[2]=annotate(form[2],new Map(nested));
            return form;
        }
    }
    if(form[0]==='js-get/debug' && form[4]?.[0]==='quote') {
        const value=points?.get(+form[4][1]?.[2]?.literal);
        if(value) form.readOrigin=[value];
    }
    if(form[0]==='js-global-object-get-name' && form[3]?.[0]==='quote') {
        const value=points?.get(+form[3][1]?.[2]?.literal);
        if(value?.[0].startsWith('portable:vm:')) form.origin=[value];
    }
    if(form[0]==='js-host-located') {
        const expr=annotate(form[2],points);
        const loc=points?.get(+form[1].literal);
        if(loc&&Array.isArray(expr)) {
            const chain=[loc];
            for(let i=3;i<form.length;i++) {
                const caller=points.get(+form[i].literal);
                if(caller) chain.push(caller);
            }
            expr.origin=chain;
        }
        return expr;
    }
    for(let i=0;i<form.length;i++) form[i]=annotate(form[i],points);
    return form;
}
module.exports={locations,Opcode,annotate};
