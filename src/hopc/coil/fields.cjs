// Combine small expressions over fields already proved by the same
// layout. These probes never run JS. Any miss resumes at the start of
// the original expression, before an update or getter has taken place.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const binding=x=>(is(x,'let')||is(x,'let*'))&&x.length===3&&Array.isArray(x[1])&&x[1].length===1;
const miss=Symbol('not a field operation');
const requireForm=test=>{if(!test) throw miss;};

// Interpret the selected integer arm as an offset from a single field
// read. Allow one application of +/- a small integer and at most one
// store to that same slot. The result and the store can differ for i++.
function position(x) {
    let field,write=0,adjusted=false;
    const env=new Map();
    function value(e) {
        if(env.has(e)) return env.get(e);
        if(is(e,'%js-field-read')) {
            requireForm(!field);
            field=e;
            return 0;
        }
        if(binding(e)) {
            const [[id,init]]=e[1];
            env.set(id,value(init));
            return value(e[2]);
        }
        if(is(e,'begin')) {
            let result;
            for(const part of e.slice(1)) result=value(part);
            return result;
        }
        if(is(e,'if')&&(is(e[1],'fixnum?')||is(e[1],'flonum?'))) {
            value(e[1][1]);
            return value(e[is(e[1],'fixnum?')?2:3]);
        }
        if(is(e,'%js-to-number')) return value(e[2]);
        if(is(e,'%js-add')||is(e,'%js-sub')) {
            const start=value(e[2]);
            requireForm(!adjusted&&start===0&&/^-?\d+$/.test(e[3])&&Math.abs(+e[3])<=1024);
            adjusted=true;
            return is(e,'%js-add')?+e[3]:-e[3];
        }
        if(is(e,'%js-field-write')) {
            const next=value(e[4]);
            requireForm(!write&&next&&field&&field[2]===e[2]&&field[4]===e[6]&&
                field[5]===e[7]&&(e[5]==='#t'||e[5]==='#f'));
            write=next;
            return next;
        }
        throw miss;
    }
    const offset=value(x);
    requireForm(field&&Number.isInteger(offset)&&(!write||offset===0||offset===write));
    return {field,offset,write};
}
function unit(x) {
    let inner=x, earlier;
    if(binding(x[2])) {
        earlier=x[1][0];
        inner=x[2];
    }
    const [[name,str]]=inner[1], call=inner[2];
    requireForm(is(str,'%js-field-read')&&is(call,'%js-char-code-at')&&call[3]===name&&
        is(call[2],'%js-string-method')&&call[2][2]===name&&call[5]==='native-char-code-at');
    if(earlier) requireForm(call[4]===earlier[0]);
    let arg=earlier?earlier[1]:call[4];
    // Hop can also emit a primitive receiver arm for an update. The
    // property probes below are guarded by a JS object check.
    if(is(arg,'if')&&is(arg[1],'%js-object?')&&arg[1][1]===str[2]) arg=arg[2];
    const {field,offset,write}=position(arg);
    requireForm(str[2]===field[2]&&str[5]===field[5]&&str[4]!==field[4]);
    return ['%js-field-unit',str[2],str[5],str[4],field[4],String(offset),String(write),call[2][3],call[5]];
}
// Match only literal comparisons, optionally through the two single-use
// bindings produced by Hop for a receiver and a comparison operand. Keep
// the original method lookup and evaluate the position exactly once.
function compareUnit(x,ops) {
    let read,expected;
    if(binding(x)&&is(x[2],'%js-strict-equal')) {
        const [[id,expr]]=x[1];
        if(x[2][2]===id) expected=x[2][3];
        else if(x[2][3]===id) expected=x[2][2];
        else return;
        read=expr;
    } else if(is(x,'%js-strict-equal')) {
        const i=Array.isArray(x[2])?2:3;
        read=x[i];
        expected=x[5-i];
    } else return;
    if(typeof expected!=='string') return;
    const call=binding(read)?read[2]:read;
    let code;
    if(is(call,'%js-char-at')) {
        const m=/^"(?:\\x([a-f0-9]+);|([^"\\]))"$/.exec(expected);
        if(!m) return;
        code=m[1]?parseInt(m[1],16):m[2].charCodeAt(0);
    } else if(is(call,'%js-char-code-at')&&/^\d+$/.test(expected)) code=+expected;
    else return;
    if(!Number.isInteger(code)||code<0||code>65535) return;
    const test=['%js-char-equal',String(ops.get('CharEqual')*8+6),...call.slice(2,6),expected,String(code)];
    return call===read?test:[read[0],read[1],test];
}
module.exports=function fields(forms,ops) {
    let units=0,updates=0,comparisons=0;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(binding(x)) {
            if(is(x[2],'%js-char-code-at')||(binding(x[2])&&is(x[2][2],'%js-char-code-at'))) {
                try {
                    const probe=unit(x);
                    units++;
                    return ['or',probe,x];
                } catch(e) {if(e!==miss) throw e;}
            }
            const init=x[1][0][1];
            if(is(init,'%js-field-read')||(is(init,'%js-to-number')&&is(init[2],'%js-field-read'))) {
                try {
                    const {field,write,offset}=position(x);
                    if(write) {
                        updates++;
                        return ['or',['%js-step-field',field[2],field[5],field[4],String(write),offset?'#f':'#t'],x];
                    }
                } catch(e) {if(e!==miss) throw e;}
            }
        }
        const test=compareUnit(x,ops);
        if(test) { comparisons++; return test; }
        return x.map(visit);
    }
    const result=forms.map(visit);
    if(process.env.HOP_COIL_TRACE&&comparisons)
        console.error('character comparisons:',comparisons);
    if(process.env.HOP_COIL_TRACE&&(units||updates))
        console.error('record operations:',units,'code units,',updates,'integer updates');
    return result;
};
