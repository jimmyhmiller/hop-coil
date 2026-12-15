// Advance a string cursor through runs of side-effect-free iterations.
// Any path we cannot prove safe exits before its first effect. Commit the
// final position, then let the original loop handle that same iteration.
'use strict';
const {narrowTests}=require('./records.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const integer=x=>typeof x==='string'&&/^-?\d+$/.test(x)&&Number.isSafeInteger(+x);
const U=['if','#f','#f'];
function find(x,pred) {
    if(!Array.isArray(x)) return;
    if(pred(x)) return x;
    for(const v of x) {
        const hit=find(v,pred);
        if(hit) return hit;
    }
}
function scan(loop,id,exit,{locals,host,captured}) {
    if(!Array.isArray(loop[1])||loop[1].length) return;
    const done=loop[2][0];
    const body=loop.length===4&&is(loop[3],'%block')?loop[3].slice(2):loop.slice(3);
    if(is(body.at(-2),'set!')&&body.at(-2)[1]===body.at(-1)) body.pop();
    const advance=body.pop();
    if(!is(advance,'set!')||!locals.has(advance[1])||!is(advance[2],'or')||
       !is(advance[2][1],'%js-field-unit')) return;
    const ch=advance[1], [,obj,tag,si,pi,offset,delta,site,original]=advance[2][1];
    if(offset!=='1'||delta!=='1') return;
    const store=find(advance[2][2],e=>is(e,'%js-field-write')&&e[2]===obj&&e[7]===tag&&e[6]===pi);
    if(!store||!['#f','#t'].includes(store[5])) return;
    const stop='end-scan-'+id, input='scan-input-'+id, index='scan-index-'+id;
    const next='scan-next-'+id, end='scan-length-'+id;
    const fields=new Map([[si,input],[pi,index]]);
    const bail=[stop,U];
    // Restrict the repeated termination test to the current character.
    const test=e=>e===ch||integer(e)||e==='#f'||e==='#t'||Array.isArray(e)&&
        ['not','and','or','%js-number-eq?','%js-int-set?'].includes(e[0])&&e.slice(1).every(test);
    if(!test(done)) return;
    // Substitute only side-effect-free values. Every position read is
    // the uncommitted index. Other numeric fields are invariant because
    // the only object write on a successful iteration advances that index.
    let serial=0;
    function value(x,env=new Map()) {
        if(!Array.isArray(x)) {
            if(env.has(x)) return env.get(x);
            if(locals.has(x)||integer(x)||x==='#t'||x==='#f') return x;
            return;
        }
        if(is(x,'%js-field-read')&&x[2]===obj&&x[5]===tag&&x[4]!==si) {
            if(!fields.has(x[4])) fields.set(x[4],'scan-value-'+id+'-'+fields.size);
            return fields.get(x[4]);
        }
        if(is(x,'let')&&x.length===3&&Array.isArray(x[1])&&x[1].length===1&&
           is(x[2],'%js-char-code-at')) {
            const [[receiver,str]]=x[1],call=x[2];
            if(is(str,'%js-field-read')&&str[2]===obj&&str[4]===si&&str[5]===tag&&
               is(call[2],'%js-string-method')&&call[2][2]===receiver&&call[3]===receiver&&
               call[5]===original&&value(call[4],env)===index)
                return ['if',['%js-index-in-range?',index,end],['%js-unit/u',input,index],bail];
            return;
        }
        if((is(x,'let')||is(x,'let*'))&&x.length===3&&Array.isArray(x[1])) {
            const inner=new Map(env), bindings=[];
            for(const [k,expr] of x[1]) {
                const v=value(expr,is(x,'let')?env:inner);
                if(v===undefined) return;
                if(Array.isArray(v)) {
                    const saved='scan-test-'+id+'-'+serial++;
                    bindings.push([saved,v]);
                    inner.set(k,saved);
                } else inner.set(k,v);
            }
            const result=value(x[2],inner);
            if(result!==undefined) return bindings.length?[x[0],bindings,result]:result;
            return;
        }
        if(is(x,'if')&&x.length===4) {
            const cond=value(x[1],env);
            if(cond===undefined) return;
            const yes=value(x[2],env),no=value(x[3],env);
            if(yes!==undefined||no!==undefined) return ['if',cond,yes??bail,no??bail];
            return;
        }
        if(is(x,'or')||is(x,'and')) {
            // Unknown right operands require fallback only if reached.
            const args=x.slice(1).map(e=>value(e,env)??bail);
            return args[0]===bail?undefined:[x[0],...args];
        }
        if(is(x,'not')||is(x,'%js-number-eq?')||is(x,'%js-int-set?')||is(x,'eq?')) {
            const args=x.slice(1).map(e=>value(e,env));
            if(!args.includes(undefined)) return [x[0],...args];
        }
        if(is(x,'%js-strict-equal')) {
            const a=value(x[2],env), b=value(x[3],env);
            const numeric=y=>y===ch||integer(y)||(y!==input&&[...fields.values()].includes(y));
            if(numeric(a)&&numeric(b)) return ['eq?',a,b];
        }
        if(is(x,'%js-add')&&value(x[2],env)===index&&x[3]==='1') return next;
    }
    // The last optional assignment can record the end of a span. Emit
    // it only after all tests that could return to the original loop.
    function marker(x) {
        if(is(x,'begin')&&x.length===3&&is(x[1],'set!')&&x[2]===x[1][1]) x=x[1];
        if(is(x,'set!')&&x[1]!==ch&&locals.has(x[1])&&value(x[2])===next)
            return ['set!',x[1],next];
    }
    const commit=[...store]; commit[4]=index;
    // A lookahead assignment is replayable when no other part of the
    // iteration can observe the temporary before it is overwritten.
    // The previous probes are pure and a retry starts at this position.
    function lookahead(x,last) {
        const [,set,read,rest]=x;
        if(x.length!==4||!is(set,'set!')||set[1]!==read||!locals.has(read)||
           captured.has(read)||read===obj||read===ch||!is(set[2],'or')) return;
        const probe=set[2][1];
        if(!is(probe,'%js-field-unit')||probe[1]!==obj||probe[2]!==tag||
           probe[3]!==si||probe[4]!==pi||probe[6]!=='0'||probe[8]!==original) return;
        const sees=e=>e!==x&&(Array.isArray(e)?e.some(sees):e===read);
        if(sees(loop)||sees(set[2])) return;
        const delta=probe[5];
        if(delta!=='1'&&delta!=='-1') return;
        const tail=control(rest,last);
        if(tail===bail) return;
        const at=delta==='1'?next:['fx+/wraparound',['%fixnum/u',index],'-1'];
        const fetch=['%js-unit/u',input,at];
        const safe=delta==='1'?fetch:['if',['%js-index-in-range?',at,end],fetch,bail];
        return ['begin',['set!',read,safe],tail];
    }
    function control(x,last) {
        if(unit(x)) return U;
        if(exit&&is(x,exit)&&x.length===2&&unit(x[1])) return ['begin',commit,x];
        if(is(x,'begin')) {
            const peek=lookahead(x,last);
            if(peek) return peek;
        }
        if(last) {
            const update=marker(x);
            if(update) return update;
        }
        if(!is(x,'if')||x.length!==4) return bail;
        const cond=value(x[1]);
        if(cond===undefined) return bail;
        const yes=control(x[2],last),no=control(x[3],last);
        return yes===bail&&no===bail?bail:['if',cond,yes,no];
    }
    const checks=body.map((x,i)=>control(x,i===body.length-1));
    if(checks.includes(bail)) return;
    const vars=[],guards=[['string?',input],['fixnum?',ch],['%js-object?',obj]];
    for(const [slot,name] of fields) {
        vars.push([name,['%js-scan-field',obj,tag,slot]]);
        if(slot!==si) guards.push(['fixnum?',name]);
    }
    guards.push(host('CheckStringMethod',input,site,original));
    const inner=['%block',stop,['do',[],[done,U],
        ['let',[[next,['fx+/wraparound',['%fixnum/u',index],'1']]],
            ['if',['%js-index-in-range?',next,end],U,bail],...checks,
            ['set!',ch,['%js-unit/u',input,next]],['set!',index,next]]]];
    const run=['let',vars,['if',['and',...guards],
        ['let',[[end,['string-length',input]]],narrowTests(inner,stop,[ch,index]),commit],U]];
    // If the scan ended because the termination test succeeded, leave
    // the result expression to the outer do. Otherwise resume in place.
    return ['do',[],loop[2],run,['if',done,U,['begin',...loop.slice(3)]]];
}
module.exports=function scans(forms,context) {
    let count=0;
    function visit(x,exit) {
        if(!Array.isArray(x)) return x;
        const expr=x.map(v=>visit(v,is(x,'%block')?x[1]:undefined));
        if(!is(x,'do')) return expr;
        const fast=scan(expr,count,exit,context);
        if(!fast) return expr;
        count++;
        return fast;
    }
    const result=forms.map(x=>visit(x));
    if(count&&process.env.HOP_COIL_TRACE) console.error('string cursor loops:',count);
    return result;
};
