// Summarize an effect-free prefix of a base constructor. Evaluate only
// operations whose results are known on a fresh, unescaped receiver.
// Every other operation terminates the prefix before that statement.
// Membership tests require complete prototype misses. Direct calls
// require identity with the original, closed, fixed-arity function.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const undef=['if','#f','#f'];
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const string=x=>typeof x==='string'&&x.startsWith('"');
const scalar=x=>typeof x==='string'&&(string(x)||x==='#t'||x==='#f'||x==="'()"||/^-?\d+$/.test(x));
const unknown=Symbol();
module.exports=function initializers(forms,{ops,host},layouts) {
    const keys=new Map(), names=new Map(), globals=new Set();
    for(const form of forms) if(is(form,'define')&&typeof form[1]==='string') {
        globals.add(form[1]);
        const value=form[2];
        if(is(value,'%host')&&(+value[1]>>3)===ops.get('Key')&&string(value[2])) {
            names.set(form[1],value[2]);
            keys.set(value[2],form[1]);
        }
    }
    const workers=new Map(),guards=new Map();
    for(const form of forms) {
        if(!(is(form,'set!')||is(form,'define'))||!globals.has(form[1])||workers.has(form[1])) continue;
        const init=form[2];
        if(!is(init,'let')||init.length!==3||init[1].length!==1) continue;
        const [[id,work]]=init[1],make=init[2];
        if(!is(make,'%js-function')||make[2]!==id||!['0','8'].includes(make[5])||
            !is(work,'lambda')||work[1].length!==+make[3]+1||work[1].length>5) continue;
        workers.set(form[1],{work,form});
    }
    function summarize(statements,self,args) {
        // Values are literal Scheme data or aliases of the original
        // arguments. An unknown expression must never be residualized
        // into a different evaluation order.
        const fields=new Map(),absent=new Set(),calls=new Set();
        const outer=new Map([self,...args].map(id=>[id,id]));
        let fuel=256;
        function run(x,env,depth=0) {
            if(--fuel<0||depth>5) throw unknown;
            const evaluate=v=>run(v,env,depth);
            if(scalar(x)||unit(x)) return x;
            if(env.has(x)) return env.get(x);
            if(!Array.isArray(x)) throw unknown;
            switch(x[0]) {
            case 'begin': {
                let result=undef;
                for(const v of x.slice(1)) result=evaluate(v);
                return result;
            }
            case 'let': case 'let*': {
                const inner=new Map(env);
                for(const [id,v] of x[1]) inner.set(id,run(v,x[0]==='let'?env:inner,depth));
                return run(['begin',...x.slice(2)],inner,depth);
            }
            case 'if': {
                const test=evaluate(x[1]);
                if(test==='#t'||test==='#f') return evaluate(test==='#t'?x[2]:x[3]);
                throw unknown;
            }
            case '%js-symbol?': {
                const v=evaluate(x[1]);
                if(scalar(v)||unit(v)||v===self) return '#f';
                throw unknown;
            }
            case '%js-to-key': case '%js-to-string': {
                const v=evaluate(x[2]);
                if(string(v)) return v;
                throw unknown;
            }
            case '%host': {
                if(+x[1]!==ops.get('ClassField')*8+4||x[5]!=='#f'||evaluate(x[2])!==self||!string(x[3]))
                    throw unknown;
                const value=evaluate(x[4]);
                if(value===self) throw unknown;
                fields.set(x[3],value);
                return undef;
            }
            case '%js-in': case '%js-put': case '%js-put-name': {
                if(evaluate(x[2])!==self) throw unknown;
                const k=x[0]==='%js-put-name'?names.get(x[3]):evaluate(x[3]);
                if(!string(k)) throw unknown;
                if(x[0]==='%js-in') {
                    if(fields.has(k)) return '#t';
                    absent.add(k);
                    return '#f';
                }
                const value=evaluate(x[4]);
                if(value===self||!['#f','#t'].includes(x[5])) throw unknown;
                fields.set(k,value);
                return value;
            }
            case '%js-call': {
                const fn=x[2],worker=workers.get(fn);
                if(!worker) throw unknown;
                const passed=x.slice(3,2+(+x[1]&7)).map(evaluate);
                const [,params,...body]=worker.work;
                calls.add(fn);
                const inner=new Map(params.map((p,i)=>[p,passed[i]??undef]));
                return run(['begin',...body],inner,depth+1);
            }
            default: throw unknown;
            }
        }
        let best;
        for(const [i,statement] of statements.entries()) {
            try { run(statement,outer); }
            catch(e) { if(e!==unknown) throw e; break; }
            if(fields.size>12) break;
            if(!fields.size||[...absent].some(k=>!fields.has(k))) continue;
            best={count:i+1,entries:[...fields],calls:[...calls]};
        }
        return best;
    }
    let next=0;
    function build(body,plan,self,args,create) {
        // EnterLayout is an internal speculative probe. It can recheck
        // the actual layout at the start of the residual body.
        const probe=is(body,'let')&&body.length===3&&body[1].length===1&&
            is(body[1][0][1],'%js-enter-layout')&&body[1][0][1][2]===self;
        const block=probe?body[2]:body;
        if(!is(block,'begin')||block.length<3) return;
        const prefix=summarize(block.slice(1,-1),self,args);
        if(!prefix) return;
        const {count,entries,calls}=prefix;
        if(!calls.length&&count<2) return;
        const id=next++, descriptor='prefix-shape-'+id;
        const sites=entries.map(([k])=>{
            if(!keys.has(k)) {
                const site='prefix-key-'+keys.size;
                layouts.push(['define',site,host('Key',k)]);
                keys.set(k,site);
            }
            return keys.get(k);
        });
        layouts.push(['define',descriptor,host('PrefixShape',...sites)]);
        const checks=calls.map(fn=>{
            if(!guards.has(fn)) {
                const cell='initial-function-'+guards.size;
                layouts.push(['define',cell,'#f']);
                guards.set(fn,cell);
            }
            const cell=guards.get(fn);
            return ['and',cell,['eq?',fn,cell]];
        });
        const proto='prefix-prototype-'+id,shape='prefix-tag-'+id;
        const make=['%js-wide-literal',String(entries.length),shape,proto,
            ...entries.map(([,value])=>value),...Array(12-entries.length).fill('0')];
        const fast=['and',...checks,['let*',[[proto,['%js-plan-prototype',plan]],
            [shape,['and',proto,host('ProbeShape',proto,descriptor)]]],['and',shape,make]]];
        const temp='prefix-self-'+id;
        const rename=x=>Array.isArray(x)?x.map(rename):x===self?temp:x;
        const slow=['let',[[temp,create()]],...block.slice(1,1+count).map(rename),temp];
        const rest=['begin',...block.slice(1+count)];
        return {receiver:['or',fast,slow],rest:probe?['let',body[1],rest]:rest};
    }
    function finish(output) {
        for(const [fn,cell] of guards) {
            const i=forms.indexOf(workers.get(fn).form),assign=output[i];
            const value=cell+'-value';
            output[i]=[assign[0],fn,['let',[[value,assign[2]]],['set!',cell,value],value]];
        }
        if(next&&process.env.HOP_COIL_TRACE) console.error('constructor prefixes:',next,'guarded functions:',guards.size);
    }
    return {build,finish};
};
