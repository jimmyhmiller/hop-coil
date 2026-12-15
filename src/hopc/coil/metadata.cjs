'use strict';
// Literal property keys and function descriptions can occupy most of a
// large component's top level. Giving each one a Scheme global creates
// a separate initializer, relocation and per-context cell. Collect them
// after the cache verifier has checked the operation at every use.
const rewriteChildren=require('./rewrite.cjs');
module.exports=function metadata(forms,{primitive,ops}) {
    const accesses=new Map();
    const tables=[], sites=[], indices=[], keys=new Map(), functions=[];
    const first=new Map();
    const string=x=>typeof x==='string' && x.startsWith('"');
    for (const x of forms) {
        if (x[0]!=='define' || typeof x[1]!=='string') continue;
        const name=x[1], value=x[2];
        if (/^site-\d+$/.test(name) && value[0]==='%host' &&
            +value[1]===ops.get('Key')*8+1 && string(value[2])) {
            const key=value[2];
            if (!keys.has(key)) keys.set(key,keys.size);
            indices.push(keys.get(key));
            sites.push(name);
        }
        if (/^function-info-\d+$/.test(name) && value[0]==='vector' &&
            value.length===3 && string(value[1]) && string(value[2])) {
            functions.push(x);
        }
    }
    function bank(table,rows,initializer) {
        first.set(rows[0],['define',table,initializer]);
        for (let i=0;i<rows.length;i++) accesses.set(rows[i],['%vector-ref/u',table,String(i)]);
    }
    if (sites.length>=32) {
        // Intern the spelling once. The VM still creates a distinct,
        // writable inline cache for every site, in declaration order.
        bank('property-sites',sites,primitive('PropertySites',
            '#('+[...keys.keys()].join(' ')+')','#('+indices.join(' ')+')'));
    }
    if (functions.length>=32) {
        const rows=functions.map(x=>'#('+x[2][1]+' '+x[2][2]+')');
        bank('function-info-table',functions.map(x=>x[1]),'#('+rows.join(' ')+')');
    }
    if (!accesses.size) return forms;
    function replace(x) {
        if (!Array.isArray(x)) return accesses.get(x)??x;
        if (x[0]==='quote') return x;
        return rewriteChildren(x,replace);
    }
    for (const x of forms) {
        if (x[0]==='define' && accesses.has(x[1])) {
            const init=first.get(x[1]);
            if (init) tables.push(init);
        } else tables.push(replace(x));
    }
    return tables;
};
