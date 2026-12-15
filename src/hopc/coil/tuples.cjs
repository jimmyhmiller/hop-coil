// Destructure a short, dense array without allocating a cursor. For
// fresh literals we can also avoid the array itself. Evaluate the input
// exactly once before checking the iterator protocol. A failed guard
// takes the original IteratorRecord path with those same values.
'use strict';
const is=(v,op)=>Array.isArray(v)&&v[0]===op;
const unit=['if','#f','#f'];
function occurrences(v,id) {
    if(!Array.isArray(v)) return +(v===id);
    let n=0;
    for(const x of v) n+=occurrences(x,id);
    return n;
}
module.exports=function tuples(forms,{ops,locals}) {
    const host=(v,op)=>is(v,'%host')&&(+v[1]>>3)===ops.get(op);
    const guard=forms.find(v=>is(v,'define')&&host(v[2],'ArrayGuard'))?.[1];
    if(!guard) return forms;
    let count=0;
    function expand(x,i,out) {
        const bindings=x[1],[cursor,open]=bindings[i];
        if(!host(open,'PatternOpen')) return;
        let array=open[2];
        const prefix=[];
        // Hop's inlined functions may bind their parameters around the
        // literal. Alpha conversion made all of these names distinct.
        while((is(array,'let')||is(array,'let*'))&&array.length===3&&Array.isArray(array[1])) {
            prefix.push(...array[1]);
            array=array[2];
        }
        // No intervening calls, defaults, writes or nested patterns can
        // change next or install an observable return during this group.
        let end=i+1;
        for(;end<bindings.length;end++) {
            const op=bindings[end][1];
            if(op[2]!==cursor) return;
            if(host(op,'PatternClose')) break;
            if(!host(op,'PatternNext')&&!host(op,'PatternSkip')) return;
        }
        if(end===bindings.length||occurrences(x,cursor)!==1+end-i) return;
        const bind=(key,v)=>{
            const id='tuple-'+count+'-'+key;
            locals.set(id,locals.get(cursor));
            prefix.push([id,v]);
            return id;
        };
        let fallback,parts,fast=['%js-plain-pattern?',guard];
        if(is(array,'%js-array-of')) {
            const n=+array[1]&7,values=array.slice(2,2+n);
            if(values.some(v=>is(v,'%js-temporal'))) return;
            parts=values.map((v,j)=>bind('part-'+j,v));
            fallback=[...array];
            fallback.splice(2,n,...parts);
        } else {
            // The iterator reads its elements lazily. Require every
            // requested slot (including elisions) to be present so it
            // cannot invoke an indexed accessor between two bindings.
            const n=end-i-1;
            if(n<1||n>8) return;
            prefix.length=0;
            fallback=bind('source',open[2]);
            const data=bind('data',['%js-elements',fallback,guard]);
            parts=Array.from({length:n},(_,j)=>['%vector-ref/u',data,String(j)]);
            fast=['and',data,['>=',['%js-view-size/u',fallback],String(n)],fast,
                ...parts.map(v=>['not',['eq?',v,['%js-temporal']]])];
        }
        out.push(...prefix,[cursor,['if',fast,'#f',
            ['%host',open[1],fallback,...open.slice(3)]]]);
        for(let j=i+1;j<=end;j++) {
            const [id,op]=bindings[j];
            const value=host(op,'PatternNext')?parts[j-i-1]??unit:unit;
            out.push([id,['if',cursor,op,value]]);
        }
        count++;
        return end;
    }
    function visit(x) {
        if(!Array.isArray(x)) return x;
        const v=x.map(visit);
        if(!is(v,'let*')||!Array.isArray(v[1])) return v;
        const bindings=[];
        for(let i=0;i<v[1].length;i++) {
            const end=expand(v,i,bindings);
            if(end===undefined) bindings.push(v[1][i]);
            else i=end;
        }
        v[1]=bindings;
        return v;
    }
    const result=forms.map(visit);
    if(count&&process.env.HOP_COIL_TRACE) console.error('guarded tuple patterns:',count);
    return result;
};
