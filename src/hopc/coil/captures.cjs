// A nonescaping exec result can keep just lengths, or only the capture
// strings read by the program. The two projections share the same IR.
// The probe still produces a JS value on any miss, including custom exec,
// inherited indices and insufficient nursery space. Keep the original
// operations on that path, in particular getters and missing-property
// errors. Only direct local uses with a constant subscript are eligible.
'use strict';
const is=(v,op)=>Array.isArray(v)&&v[0]===op;
const local=x=>(is(x,'let')||is(x,'let*'))&&Array.isArray(x[1]);
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const missing=x=>unit(x)||is(x,'begin')&&x.length===3&&x[1]==='0'&&unit(x[2]);
const escape=Symbol('observable match');
function project(x,i,ops,strings) {
    const [name,init]=x[1][i];
    const compact=['%js-captures?',name];
    let needed=0,mask=0n;
    function index(x) {
        let key;
        if(is(x,'%js-get')&&x[2]===name) key=x[3];
        else if(local(x)&&x.length===3&&x[1].length===1&&is(x[2],'%js-get')&&
                x[2][2]===name&&x[2][3]===x[1][0][0]) key=x[1][0][1];
        if(typeof key==='string'&&/^(0|[1-9][0-9]*)$/.test(key)&&+key<65536) {
            if(strings) {
                if(+key>=61) throw escape;
                mask|=1n<<BigInt(key);
            }
            needed=Math.max(needed,+key+1);
            return ['%js-capture/u',name,key];
        }
    }
    function visit(v) {
        if(v===name) throw escape;
        if(!Array.isArray(v)) return v;
        if(is(v,'null?')&&v[1]===name) return v;
        if(strings) {
            const value=index(v);
            if(value) return ['if',compact,value,v];
        }
        if(is(v,'%js-length')) {
            if(v[2]===name) {
                needed=Math.max(needed,1);
                return ['if',compact,['%js-capture-count/u',name],v];
            }
            if(strings) return v.map(visit);
            const size=index(v[2]);
            if(size) {
                // A nonparticipating group has an own undefined value.
                // Reading its length must still raise a TypeError.
                const absent=[...v];
                absent[2]=['if','#f','#f'];
                return ['if',compact,['if',['fixnum?',size],size,absent],v];
            }
        }
        if(strings) return v.map(visit);
        // A length has the same strict equality to undefined as its
        // corresponding capture. Handle both the direct comparison and
        // Hop's ordered left/right temporaries, with no intervening use.
        if(is(v,'%js-strict-equal')||is(v,'eq?')) {
            const a=is(v,'eq?')?1:2,b=a+1;
            const slot=missing(v[a])?b:missing(v[b])?a:0;
            const size=slot&&index(v[slot]);
            if(size) {
                const expr=[...v];
                expr[slot]=['if',compact,size,v[slot]];
                return expr;
            }
        }
        if(local(v)&&v.length===3&&v[1].length===1) {
            const cmp=is(v[2],'not')?v[2][1]:v[2];
            const [[id,value]]=v[1];
            if(is(cmp,'eq?')&&((cmp[1]===id&&unit(cmp[2]))||(cmp[2]===id&&unit(cmp[1])))) {
                const size=index(value);
                if(size) return [v[0],[[id,['if',compact,size,value]]],v[2]];
            }
        }
        if(local(v)&&v.length===3&&v[1].length===2) {
            const cmp=is(v[2],'not')?v[2][1]:v[2];
            if(is(cmp,'%js-strict-equal')&&cmp[2]===v[1][0][0]&&cmp[3]===v[1][1][0]) {
                const slot=missing(v[1][0][1])?1:missing(v[1][1][1])?0:-1;
                const size=slot>=0&&index(v[1][slot][1]);
                if(size) {
                    const bindings=v[1].slice(),[id,value]=bindings[slot];
                    bindings[slot]=[id,['if',compact,size,value]];
                    return [v[0],bindings,v[2]];
                }
            }
        }
        return v.map(visit);
    }
    const bindings=x[1].map((pair,k)=>k===i?pair:visit(pair));
    const body=x.slice(2).map(visit);
    if(!needed) return x;
    const call=init.slice();
    // With an effectful argument the method has already been read.
    // Preserve this exact callee even if the argument replaces exec.
    if(is(init,'%js-regexp-exec')) call[1]=String(ops.get('ExecCall')*8+3);
    call[6]=String(needed);
    call[7]=String(mask);
    bindings[i]=[name,call];
    return [x[0],bindings,...body];
}
module.exports=function captures(forms,{locals,changed,captured,ops}) {
    const count=[0,0];
    function visit(x) {
        if(!Array.isArray(x)) return x;
        let v=x.map(visit);
        if(!local(v)) return v;
        for(let i=0;i<v[1].length;i++) {
            const [id,call]=v[1][i];
            if(!(is(call,'%js-exec-member')||is(call,'%js-regexp-exec'))||
               !locals.has(id)||changed.has(id)||captured.has(id)) continue;
            for(let mode=0;mode<2;mode++) {
                try {
                    const next=project(v,i,ops,mode===1);
                    if(next!==v) count[mode]++;
                    v=next;
                    break;
                } catch(e) {
                    if(e!==escape) throw e;
                }
            }
        }
        return v;
    }
    const result=forms.map(visit);
    if(process.env.HOP_COIL_TRACE) {
        if(count[0]) console.error('regexp capture lengths:',count[0]);
        if(count[1]) console.error('regexp capture strings:',count[1]);
    }
    return result;
};
