// A loop that tests predicates from an array can consume a run of
// negative answers without re-reading invariant fields. Only evaluate
// pure tests of a primitive string here. Transfer a success directly to
// the original action. Resume before the current item on uncertainty.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const U=['if','#f','#f'];
// The accepted data are primitive constants, one string parameter and
// temporaries derived from these. In particular, no conversion in this
// set can execute user code. Reject references to the method receiver.
const pure=new Set(['and','or','not','if','begin','string?','null?','eq?',
    '%js-strict-equal','%js-number-eq?','%js-truthy','%js-int-set?',
    '%js-le','%js-lt','%js-ge','%js-gt','%js-add','%js-sub']);
function predicate(fn,input,length,bail,fresh,{globals,host}) {
    const [,params,...body]=fn;
    const string=params[2];
    const assigned=new Set(),exits=new Map();
    function writes(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'set!')) assigned.add(x[1]);
        x.forEach(writes);
    }
    body.forEach(writes);
    if(params.length!==3||assigned.has(string)) return;
    // A temporal sentinel cannot pass the RegExp brand guard. On a
    // miss the original predicate runs with its normal binding checks.
    const binding=x=>is(x,'%js-check-let')?x[2]:x;
    let operations=0;
    function translate(x,env) {
        if(!Array.isArray(x)) {
            if(env.has(x)) return env.get(x);
            if(typeof x==='string'&&(x==='#t'||x==='#f'||x==="'()"||x.startsWith('"')||/^-?\d+$/.test(x))) return x;
            throw bail;
        }
        if(++operations>384) throw bail;
        const emit=v=>translate(v,env);
        if(is(x,'let')||is(x,'let*')) {
            if(!Array.isArray(x[1])) throw bail;
            if(is(x,'let')&&x.length===3&&x[1].length===1) {
                const [[id,receiver]]=x[1],op=x[2],rx=binding(receiver);
                if(is(op,'%js-exec-member')&&id===op[2]&&globals.has(rx)&&emit(op[3])===input)
                    return ['if',['%js-reject-pattern',rx,input,op[5],'#f'],"'()",bail];
                if(is(op,'%js-regexp-test')&&id===op[3]&&is(op[2],'%js-method')&&op[2][2]===id&&
                   globals.has(rx)&&emit(op[4])===input)
                    return ['if',['%js-reject-pattern',rx,input,op[5],'#t'],'#f',bail];
            }
            const inner=new Map(env),bind=[];
            for(const [id,v] of x[1]) {
                const value=translate(v,is(x,'let')?env:inner);
                // A reference to a mutable local must be saved at its
                // original evaluation point, even if the alias is const.
                if(assigned.has(id)||Array.isArray(value)||value!==input&&value!==length) {
                    const tmp=fresh(); bind.push([tmp,value]); inner.set(id,tmp);
                } else inner.set(id,value);
            }
            const rest=x.slice(2).map(v=>translate(v,inner));
            if(!bind.length&&rest.length===1) return rest[0];
            return [x[0],bind,...rest];
        }
        if(is(x,'set!')&&env.has(x[1])) return ['set!',env.get(x[1]),emit(x[2])];
        if(is(x,'%block')) {
            const exit=fresh();
            exits.set(x[1],exit);
            const forms=x.slice(2).map(emit);
            exits.delete(x[1]);
            return ['%block',exit,...forms];
        }
        if(exits.has(x[0])&&x.length===2) return [exits.get(x[0]),emit(x[1])];
        if(is(x,'do')&&x[1].length===0) return ['do',[],x[2].map(emit),...x.slice(3).map(emit)];
        if(is(x,'null?')&&emit(x[1])===input) return '#f';
        if(is(x,'string?')&&emit(x[1])===input) return '#t';
        if(is(x,'string-length')&&emit(x[1])===input||is(x,'%js-length')&&emit(x[2])===input) return length;
        if(is(x,'%js-unit/u')&&emit(x[1])===input) return ['%js-unit/u',input,emit(x[2])];
        // The second arm may consult the prototype for a missing unit.
        if(is(x,'or')&&is(x[1],'%js-unit-at')&&emit(x[1][1])===input)
            return ['or',['%js-unit-at',input,emit(x[1][2])],bail];
        if(is(x,'%js-char-code-at')&&is(x[2],'%js-string-method')&&x[2][2]===x[3]&&
           emit(x[3])===input&&x[5]==='native-char-code-at')
            return ['or',['and',host('CheckStringMethod',input,x[2][3],x[5]),['%js-unit-at',input,emit(x[4])]],bail];
        if(is(x,'%js-regexp-test')&&is(x[2],'%js-method')&&globals.has(binding(x[3]))&&
           binding(x[2][2])===binding(x[3])&&emit(x[4])===input)
            return ['if',['%js-reject-pattern',binding(x[3]),input,x[5],'#t'],'#f',bail];
        if(pure.has(x[0])) return [x[0],...x.slice(1).map(emit)];
        throw bail;
    }
    try {
        return translate(['begin',...body],new Map([[string,input]]));
    } catch(e) { if(e!==bail) throw e; }
}
function scan(loop,id,context) {
    const {locals,captured,candidates,workers}=context;
    if(loop.length!==5||loop[1].length||!is(loop[2][0],'not')) return;
    const test=loop[2][0][1],body=loop[3],step=loop[4];
    if(!is(test,'%js-lt')||!is(body,'begin')||body.length!==4||!is(step,'begin')||step.length!==3) return;
    const [, ,index,limit]=test, [,assign,variable,branch]=body,add=step[1]?.[2];
    if(![index,limit,variable].every(v=>locals.has(v)&&!captured.has(v))||
       new Set([index,limit,variable]).size!==3||!is(assign,'set!')||assign[1]!==variable||
       !is(assign[2],'%js-get')||assign[2][3]!==index||!is(step[1],'set!')||step[1][1]!==index||
       step[2]!==index||!is(add,'%js-add')||add[2]!==index||add[3]!=='1'||
       !is(branch,'if')||!unit(branch[3])||!is(branch[1],'%js-truthy')) return;
    const call=branch[1][2];
    if(!is(call,'let')||call.length!==3||call[1].length!==1) return;
    const [[worker,cache]]=call[1],dispatch=call[2];
    if(!is(cache,'%js-cached-worker')||cache[1]!==variable||cache[3]!=='1'||
       !is(dispatch,'if')||dispatch[1]!==worker||!is(dispatch[2],'let*')||dispatch[2].length!==3) return;
    const [,args]=dispatch[2];
    if(args.length!==5||args[0][1]!==variable||!args.slice(2).every(([,v])=>unit(v))) return;
    const collection=assign[2][2],arg=args[1][1];
    const field=v=>is(v,'%js-field-read')&&![variable,index].includes(v[2]);
    if(!field(collection)||!field(arg)) return;
    const read=v=>['%js-scan-field',v[2],v[5],v[4]];
    let serial=0;
    const fresh=()=>'predict-'+id+'-'+serial++;
    const exit=fresh(),data=fresh(),item=fresh(),input=fresh(),length=fresh(),method=fresh();
    const bail=[exit,'#f'],cases=[];
    for(const name of candidates.get(cache[2])??[]) {
        const fn=workers.get(name);
        if(!fn) continue;
        const pred=predicate(fn,input,length,bail,fresh,context);
        if(pred) cases.push([['eq?',method,name],pred]);
    }
    if(process.env.HOP_COIL_TRACE&&cases.length)
        console.error('predicate candidates:',cases.length,'of',candidates.get(cache[2]).size);
    if(cases.length<2) return;
    const result=['cond',[['not',method],bail],...cases,['else',bail]], answer=fresh(), found=fresh();
    const stepFast=['let*',[[item,['%vector-ref/u',data,index]],
        [method,[cache[0],item,...cache.slice(2)]],[answer,result]],
        ['if',['eq?',answer,'#f'],['begin',['set!',variable,item],['set!',index,['fx+/wraparound',index,'1']]],
            ['if',['eq?',answer,'#t'],['begin',['set!',variable,item],[exit,'#t']],bail]]];
    const run=['let',[[data,['%js-dense-prefix',read(collection),limit]],[input,read(arg)]],
        ['if',['and',data,['string?',input],['%js-index-in-range?',index,limit]],
            ['let',[[length,['string-length',input]]],
                ['%block',exit,['do',[],[['eq?',index,limit],'#f'],stepFast]]],'#f']];
    // A positive result can transfer directly to the original action.
    // If the action continues, later iterations use the ordinary test.
    const check=['or',['and',found,['begin',['set!',found,'#f'],'#t']],
        ['begin',assign,branch[1]]];
    return ['let',[[found,run]],['do',[],loop[2],['if',check,...branch.slice(2)],step]];
}
module.exports=function predicates(forms,context) {
    const globals=new Set(),workers=new Map();
    for(const form of forms) if(is(form,'define')) {
        if(Array.isArray(form[1])) workers.set(form[1][0],form);
        else globals.add(form[1]);
    }
    let count=0;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        const expr=x.map(visit);
        if(!is(expr,'do')) return expr;
        const fast=scan(expr,count,{...context,workers,globals});
        if(!fast) return expr;
        count++;
        return fast;
    }
    const output=forms.map(visit);
    if(count&&process.env.HOP_COIL_TRACE) console.error('predicate scans:',count);
    return output;
};
