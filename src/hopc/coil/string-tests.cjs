// Strict equality against short string literals. A switch computes a
// prefix key once. A single test checks the length before reading any
// character. Neither operation coerces a non-string or a String wrapper.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
function units(x) {
    if(typeof x!=='string'||!/^"(?:[^"\\]|\\(?:["\\]|x[0-9a-f]{1,4};)){0,15}"$/.test(x)) return;
    const s=x.slice(1,-1).replace(/\\(?:x([0-9a-f]+);|(["\\]))/g,
        (_,hex,quoted)=>hex?String.fromCharCode(parseInt(hex,16)):quoted);
    if(s.length<=15) return Array.from({length:s.length},(_,i)=>s.charCodeAt(i));
}
function equality(x) {
    if(!is(x,'%js-strict-equal')) return;
    for(const i of [2,3]) {
        const chars=units(x[i]);
        if(chars) return [x[5-i],chars];
    }
}
// A local observed only through strict comparisons against one-unit
// strings can hold a UTF-16 code unit. Reserve #f for every other value.
// A discarded read of the local, as in an assignment statement, is safe.
// Never change a value passed to another function or returned to JS.
function unitLocals(forms,locals,captured) {
    const candidates=new Set(), compared=new Set(), invalid=new Set();
    const bindings=x=>(is(x,'let')||is(x,'let*'))&&Array.isArray(x[1]);
    const indexed=x=>is(x,'%js-get')||bindings(x)&&indexed(x.at(-1));
    function note(x,discard=false) {
        if(!Array.isArray(x)) {
            if(!discard&&locals.has(x)) invalid.add(x);
            return;
        }
        const pair=equality(x);
        if(pair&&pair[1].length===1&&locals.has(pair[0])) {
            compared.add(pair[0]);
            return;
        }
        if(is(x,'set!')) {
            if(indexed(x[2])) candidates.add(x[1]);
            note(x[2]);
        } else if(bindings(x)) {
            for(const [id,init] of x[1]) {
                if(indexed(init)) candidates.add(id);
                note(init);
            }
            for(let i=2;i<x.length;i++) note(x[i],discard||i+1<x.length);
        } else if(is(x,'begin')||is(x,'%block')) {
            for(let i=is(x,'begin')?1:2;i<x.length;i++) note(x[i],discard||i+1<x.length);
        } else if(is(x,'do')) {
            note(x[1]); note(x[2]);
            for(let i=3;i<x.length;i++) note(x[i],true);
        } else if(is(x,'if')) {
            note(x[1]); note(x[2],discard); note(x[3],discard);
        } else for(const part of x) note(part);
    }
    forms.forEach(x=>note(x));
    const eligible=new Set([...candidates].filter(id=>compared.has(id)&&!invalid.has(id)&&!captured.has(id)));
    if(!eligible.size) return forms;
    let serial=0;
    function key(x) {
        if(bindings(x)) return [...visit(x.slice(0,-1)),key(x.at(-1))];
        const suffix=serial++,value='unit-value-'+suffix;
        function convert(expr) {
            return ['let',[[value,expr]],['and',['string?',value],
                ['eq?',['string-length',value],'1'],['%js-unit/u',value,'0']]];
        }
        if(!is(x,'%js-get')) {
            if(is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f') return '#f';
            return convert(visit(x));
        }
        // Evaluate the receiver and subscript exactly once and in order.
        // An inherited property, a boxed string, an accessor or a missing
        // character must still go through the full property operation.
        const obj='unit-base-'+suffix,idx='unit-index-'+suffix;
        const get=[x[0],x[1],obj,idx,...x.slice(4)];
        return ['let*',[[obj,visit(x[2])],[idx,visit(x[3])]],
            ['or',['%js-unit-at',obj,idx],convert(get)]];
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(bindings(x)) return [x[0],x[1].map(([id,rhs])=>[id,eligible.has(id)?key(rhs):visit(rhs)]),
            ...x.slice(2).map(visit)];
        if(is(x,'set!')&&eligible.has(x[1])) return ['set!',x[1],key(x[2])];
        const pair=equality(x);
        if(pair&&eligible.has(pair[0])) return ['eq?',pair[0],String(pair[1][0])];
        return rewriteChildren(x,visit);
    }
    if(process.env.HOP_COIL_TRACE) console.error('UTF-16 comparison locals:',eligible.size);
    return forms.map(visit);
}
module.exports=function stringTests(forms,locals,captured,host) {
    forms=require('./string-maps.cjs')(forms,{host,locals,units});
    let switches=0,tests=0;
    function dispatch(clauses) {
        if(clauses.length<3) return;
        const id='switch-key-'+switches;
        let subject;
        const cases=[];
        for(const [test,...body] of clauses) {
            if(test==='else') {
                cases.push(['else',...body]);
                continue;
            }
            const matches=[];
            for(const term of is(test,'or')?test.slice(1):[test]) {
                const pair=equality(term);
                if(!pair) return;
                const [x,chars]=pair;
                if(!locals.has(x)) return;
                subject??=x;
                if(subject!==x) return;
                // Four bits of length and the first three UTF-16 units
                // reject most alternatives with one comparison. Check
                // every remaining unit after the length-matched prefix.
                let key=chars.length;
                chars.slice(0,3).forEach((c,i)=>key+=c*2**(4+i*16));
                const hit=['eq?',id,String(key)];
                const suffix=chars.slice(3).map((c,i)=>
                    ['eq?',['%js-unit/u',subject,String(i+3)],String(c)]);
                matches.push(suffix.length?['and',hit,...suffix]:hit);
            }
            if(!matches.length) return;
            cases.push([matches.length===1?matches[0]:['or',...matches],...body]);
        }
        if(!subject) return;
        switches++;
        return ['let',[[id,['%js-string-key',subject]]],['cond',...cases.map(visit)]];
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'cond')) {
            const select=dispatch(x.slice(1));
            if(select) return select;
        }
        const pair=equality(x);
        if(pair&&pair[1].length<=4) {
            const [expr,chars]=pair;
            const id='string-test-'+tests++;
            return ['let',[[id,visit(expr)]],['and',['string?',id],
                ['eq?',['string-length',id],String(chars.length)],
                ...chars.map((c,i)=>['eq?',['%js-unit/u',id,String(i)],String(c)])]];
        }
        return rewriteChildren(x,visit);
    }
    const result=unitLocals(forms,locals,captured).map(visit);
    if(process.env.HOP_COIL_TRACE&&(switches||tests))
        console.error('short string tests:',switches,'switches,',tests,'comparisons');
    return result;
};
