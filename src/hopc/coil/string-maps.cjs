// Prove that one iteration is a pure function of a UTF-16 code unit
// followed by a string append and an increment. Such a function, when
// composed of equality tests and literals, has a finite set of exceptions
// to its default value. Compute those exceptions at compile time.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const empty=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const reject=Symbol('not a string map');
const check=b=>{if(!b) throw reject;};
const unit=Symbol('current code unit'), next=Symbol('index plus one');
const literal=x=>typeof x==='string'&&x.startsWith('"');
const result=x=>x===unit||literal(x)||x?.kind==='choice';

function analyze(loop,{locals,units}) {
    check(!loop[1].length&&loop[2].length===2&&empty(loop[2][1])&&is(loop[2][0],'not'));
    const bindings=new Map(), exceptions=new Set();
    let source, index, output, appendTarget, expression, advanced=false;
    function evaluate(x,statement=false) {
        if(!Array.isArray(x)) {
            if(bindings.has(x)) return bindings.get(x);
            check(locals.has(x)||literal(x)||x==='1');
            return x;
        }
        if(empty(x)) return;
        if((is(x,'let')||is(x,'let*'))&&Array.isArray(x[1])) {
            // Lexicals have distinct identities after flow resolution.
            for(const [name,rhs] of x[1]) bindings.set(name,evaluate(rhs));
            return sequence(x.slice(2),statement);
        }
        if(is(x,'begin')) return sequence(x.slice(1),statement);
        if(is(x,'set!')) {
            check(statement&&!advanced&&!bindings.has(x[1])&&locals.has(x[1]));
            const value=evaluate(x[2]);
            if(value===next) {
                check(output&&x[1]===index);
                advanced=true;
            } else {
                check(!output&&value?.kind==='append'&&x[1]===value.name&&x[1]!==source);
                output=x[1];
                expression=value.value;
            }
            return;
        }
        if(is(x,'%js-length')) {
            const name=evaluate(x[2]);
            check(!index&&locals.has(name)&&(!source||source===name));
            source=name;
            return {kind:'length'};
        }
        if(is(x,'%js-lt')||is(x,'<')) {
            const i=is(x,'<')?1:2;
            const a=evaluate(x[i]), b=evaluate(x[i+1]);
            check(!index&&locals.has(a)&&b?.kind==='length');
            return {kind:'test',name:a};
        }
        if(is(x,'%js-get')) {
            check(index&&!advanced&&evaluate(x[2])===source&&evaluate(x[3])===index);
            return unit;
        }
        if(is(x,'%js-to-number')) {
            check(index&&evaluate(x[2])===index);
            return index;
        }
        if(is(x,'%js-to-string')) {
            const value=evaluate(x[2]);
            check(result(value));
            return value;
        }
        if(is(x,'%js-strict-equal')) {
            const a=evaluate(x[2]), b=evaluate(x[3]);
            const chars=units(a===unit?b:a);
            check((a===unit||b===unit)&&chars?.length===1);
            exceptions.add(chars[0]);
            return {kind:'match',code:chars[0]};
        }
        if(is(x,'not')) {
            const test=evaluate(x[1]);
            check(test?.kind==='match');
            return {...test,negated:!test.negated};
        }
        if(is(x,'if')&&x.length===4) {
            const test=evaluate(x[1]);
            check(test?.kind==='match');
            const yes=evaluate(x[2]), no=evaluate(x[3]);
            check(result(yes)&&result(no));
            return {kind:'choice',code:test.code,yes:test.negated?no:yes,no:test.negated?yes:no};
        }
        if(is(x,'%js-add')||is(x,'+')) {
            const i=is(x,'+')?1:2;
            const a=evaluate(x[i]), b=evaluate(x[i+1]);
            if(a===index&&b==='1') return next;
            // Even a discarded addition can coerce its receiver. Every
            // such receiver must be the guarded string accumulator.
            check(is(x,'%js-add')&&locals.has(a)&&a!==index&&result(b));
            check(!appendTarget||appendTarget===a);
            appendTarget=a;
            return {kind:'append',name:a,value:b};
        }
        throw reject;
    }
    function sequence(body,statement) {
        let value;
        for(const v of body) value=evaluate(v,statement);
        return value;
    }
    const test=evaluate(loop[2][0][1]);
    check(test?.kind==='test'&&source&&test.name!==source);
    index=test.name;
    sequence(loop.slice(3),true);
    check(advanced&&exceptions.size<=128);
    function select(code) {
        let v=expression;
        while(v?.kind==='choice') v=v.code===code?v.yes:v.no;
        return v===unit?'#f':v;
    }
    const entries=[select(-1)];
    for(const code of exceptions) {
        const replacement=select(code);
        if(replacement!==entries[0]) entries.push(String(code),replacement);
    }
    return {source,index,output,entries};
}

module.exports=function stringMaps(forms,context) {
    const {host}=context, plans=new Map(), metadata=[];
    let count=0;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'do')) {
            try {
                const {source,index,output,entries}=analyze(x,context);
                const key=JSON.stringify(entries);
                if(!plans.has(key)) {
                    const name='unit-map-'+plans.size;
                    plans.set(key,name);
                    metadata.push(['define',name,host('UnitMap',...entries)]);
                }
                const value='mapped-string-'+count++;
                const call=host('TranslateUnits',source,index,output,plans.get(key));
                return ['let',[[value,call]],['if',value,
                    ['begin',['set!',output,value],['set!',index,host('Length',source)],x[2][1]],x]];
            } catch(e) { if(e!==reject) throw e; }
        }
        return x.map(visit);
    }
    const out=forms.map(visit);
    out.splice(1,0,...metadata);
    if(count&&process.env.HOP_COIL_TRACE) console.error('string maps:',count);
    return out;
};
