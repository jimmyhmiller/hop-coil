// Run a counted loop while its array elements and operations have
// non-observable fast paths. The only side effect allowed in one step
// is a final checked append. On any miss, the original loop condition
// and body execute once from the first uncommitted position.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const missing=['%js-temporal'];
const pure=new Set(['eq?','and','or','not','fixnum?','null?','string?','eof-object?',
    '%js-truthy','%js-temporal','%js-try-own','%vector-ref/u']);
const inc=(x,i,old)=>is(x,'set!')&&x[1]===i&&is(x[2],'%js-add')&&
    x[2][2]===old&&x[2][3]==='1';
function counted(test,body) {
    if(!is(test,'not')||!is(test[1],'let*')||test[1].length!==3) return;
    const [,bindings,compare]=test[1];
    if(!Array.isArray(bindings)||!bindings.length) return;
    const [[lhs,first]]=bindings;
    if(bindings.length===1&&is(first,'begin')&&first.length===3&&inc(first[1],first[2],first[2])) {
        if(!is(compare,'if')||!is(compare[1],'fixnum?')) return;
        const n=compare[1][1];
        if(!is(compare[2],'<')||compare[2].length!==3||compare[2][1]!==lhs||compare[2][2]!==n) return;
        return {counter:first[2],n,pre:true};
    }
    if(bindings.length!==2||!is(compare,'%js-lt')||compare[2]!==lhs||compare[3]!==bindings[1][0]) return;
    const step=body.at(-1);
    if(!is(step,'let')||!Array.isArray(step[1])||step[1].length!==1||step.length!==3) return;
    const [[old,value]]=step[1], code=step[2];
    if(value!==first||!is(code,'begin')||code.length!==3||code[2]!==old||!inc(code[1],first,old)) return;
    body.pop();
    return {counter:first,n:bindings[1][1],pre:false};
}
function run(loop,serial,{locals,captured,pushSites}) {
    const [,vars,end,...body]=loop;
    if(vars.length||end.length!==2||!unit(end[1])) return;
    const spec=counted(end[0],body);
    if(!spec||!locals.has(spec.counter)||captured.has(spec.counter)) return;
    const {counter,n,pre}=spec;
    if(!(locals.has(n)||is(n,'%js-length')&&locals.has(n[2]))) return;
    const name=x=>'run-'+serial+'-'+x;
    const data=name('items'),index=name('position'),value=name('item'),len=name('size');
    const exit=name('slow'), bail=[exit,'#f'];
    let source,pushes=0,reads=0,cost=0,probes=0;
    function compile(x,env,tail=false) {
        if(!Array.isArray(x)) return env.get(x)??x;
        if(++cost>128) return bail;
        const sub=y=>compile(y,env);
        if(unit(x)) return x;
        if(is(x,'begin')||is(x,'let')||is(x,'let*')) {
            const seq=x.slice(x[0]==='begin'?1:2), inner=new Map(env), bindings=[];
            if(!is(x,'begin')) {
                if(!Array.isArray(x[1])) return bail;
                for(const [id,v] of x[1]) {
                    const rhs=compile(v,x[0]==='let'?env:inner);
                    if(rhs===bail) return bail;
                    if(typeof rhs==='string') inner.set(id,rhs);
                    else bindings.push([id,rhs]);
                }
            }
            while(tail&&seq.length>1&&unit(seq.at(-1))) seq.pop();
            const statements=seq.map((v,i)=>compile(v,inner,tail&&i===seq.length-1));
            if(!statements.length||statements.includes(bail)) return bail;
            if(bindings.length) return [x[0],bindings,...statements];
            return statements.length===1?statements[0]:['begin',...statements];
        }
        if(is(x,'if')&&x.length===4) {
            const condition=sub(x[1]);
            if(condition===bail) return bail;
            const yes=compile(x[2],env,tail), no=compile(x[3],env,tail);
            return yes===bail&&no===bail?bail:['if',condition,yes,no];
        }
        if(is(x,'%js-get')&&locals.has(x[2])&&sub(x[3])===index) {
            if(source&&source!==x[2]) return bail;
            source=x[2];
            reads++;
            return value;
        }
        if(is(x,'%js-global-read')||is(x,'%js-get-name')) {
            const obj=sub(x[2]),id=name('binding-'+probes++);
            if(typeof obj!=='string') return bail;
            const probe=is(x,'%js-global-read')?'%js-probe-global':'%js-probe-name';
            return ['let',[[id,[probe,obj,x[3]]]],
                ['if',['eq?',id,missing],bail,id]];
        }
        if(is(x,'%js-get-member')) {
            const id=name('field-'+probes++);
            return ['let',[[id,['%js-probe-member',sub(x[2]),sub(x[3]),x[4]]]],
                ['if',['eq?',id,missing],bail,id]];
        }
        if(pure.has(x[0])) {
            const args=x.slice(1).map(sub);
            const at=args.indexOf(bail);
            if(at<0) return [x[0],...args];
            if(!at||!(is(x,'and')||is(x,'or'))) return bail;
            return [x[0],...args.slice(0,at+1)];
        }
        if(!tail) return bail;
        const read=x[2],full=is(x,'%js-push');
        if(!is(x,'%js-push-one')&&!(full&&is(read,'%js-get-name')&&
           pushSites.has(read[3])&&read[2]===x[3])) return bail;
        const [obj,v,original,guard]=x.slice(full?3:2);
        const receiver=sub(obj), item=sub(v);
        if(typeof receiver!=='string'||item===bail) return bail;
        pushes++;
        return ['or',['%js-try-push',receiver,item,original,guard],bail];
    }
    const step=compile(['begin',...body],new Map([[counter,index]]),true);
    if(step===bail||!pushes||!reads||cost>128||!source||
        body.some(x=>containsBinding(x,source))||source===counter) return;
    // Appending may grow the source itself. Its previous elements
    // remain valid even in that case. Re-read a dynamic length in
    // the outer test before visiting anything past the original end.
    if(is(n,'%js-length')&&n[2]!==source) return;
    const size=is(n,'%js-length')?['and',['%js-array?',source],n]:n;
    const start=pre?['fx+/wraparound',['%fixnum/u',counter],'1']:['%fixnum/u',counter];
    const next=pre?index:['fx+/wraparound',index,'1'];
    const fast=['let*',[[len,size],[data,['%js-dense-prefix',source,len]]],
        ['and',data,['fixnum?',counter],['%js-small-index?',start],['%js-small-index?',len],
            ['%block',exit,['do',[],[['>=',start,['%fixnum/u',len]],'#t'],
                ['let*',[[index,start],[value,['%vector-ref/u',data,index]]],
                    ['if',['eq?',value,missing],bail],
                    step,['set!',counter,next]]]]]];
    return ['do',[],[['begin',fast,end[0]],end[1]],...loop.slice(3)];
}
function containsBinding(x,id) {
    if(!Array.isArray(x)) return false;
    if((is(x,'let')||is(x,'let*'))&&Array.isArray(x[1])&&x[1].some(b=>b[0]===id)) return true;
    return x.some(y=>containsBinding(y,id));
}
module.exports=function runs(forms,{ops,locals,captured}) {
    const pushSites=new Set();
    for(const form of forms) if(is(form,'define')&&is(form[2],'%host')&&
        (+form[2][1]>>3)===ops.get('Key')&&form[2][2]==='"push"') pushSites.add(form[1]);
    let count=0;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        const code=x.map(visit);
        if(is(x,'do')) {
            const fast=run(code,count,{locals,captured,pushSites});
            if(fast) { count++; return fast; }
        }
        return code;
    }
    const out=forms.map(visit);
    if(count&&process.env.HOP_COIL_TRACE) console.error('array runs:',count);
    return out;
};
