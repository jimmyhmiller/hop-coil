// Inline short predicates called through a script binding. Reading the
// global may throw or run a getter, and writing through globalThis can
// replace the callee at any point. A probe of an own data property and
// the exact closed Scheme worker is sufficient for a single call.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const integer=x=>typeof x==='string'&&/^-?\d+$/.test(x)&&Number.isSafeInteger(+x);
const primitive=new Set(['and','or','not','eq?','fixnum?','flonum?','null?',
    '%js-number-eq?','%js-int-set?','%js-array?','%js-string?','%js-object?',
    '%js-symbol?','%js-function?','%js-type-object?','%js-reflexive?']);

function specialize(forms,{globalTargets,locals,changed}) {
    if(!globalTargets.size) return forms;
    const targets=new Map(),names=new Set([...globalTargets.values()].map(v=>v?.worker));
    for(const x of forms) {
        if(!is(x,'define')||!Array.isArray(x[1])||x.length!==3) continue;
        const [id,self,arg]=x[1];
        if(!names.has(id)||changed.has(id)||x[1].length!==3) continue;
        // Require a Boolean result, with no free operands, side effects
        // or references to the receiver. A single local argument can be
        // substituted at each use because the body cannot change it.
        let budget=12;
        function test(e) {
            if(!Array.isArray(e)) return e===arg||integer(e)||e==='#f'||e==='#t';
            if(!budget--||!primitive.has(e[0])) return false;
            if((is(e,'and')||is(e,'or'))&&e.slice(1).some(term=>!Array.isArray(term))) return false;
            return e.slice(1).every(test);
        }
        if(self!==arg&&Array.isArray(x[2])&&test(x[2])) targets.set(id,{arg,body:x[2]});
    }
    if(!targets.size) return forms;
    let count=0;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        const check=is(x,'%js-truthy'),call=check?x[2]:x;
        if(!is(call,'%js-call')||(+call[1]&7)!==3||!is(call[2],'%js-global-read')) return x.map(visit);
        const [,,scope,site]=call[2],target=globalTargets.get(site);
        if(!target||target.scope!==scope) return x.map(visit);
        const {worker}=target;
        const actual=call[4],self=call[3];
        if(!targets.has(worker)||!(locals.has(actual)||integer(actual))||
           !is(self,'if')||self.length!==3||self[1]!=='#f'||self[2]!=='#f') return x.map(visit);
        const {arg,body}=targets.get(worker);
        const copy=e=>Array.isArray(e)?e.map(copy):e===arg?actual:e;
        const guard=['eq?',['%js-worker',['%js-probe-global',scope,site],'1'],worker];
        ++count;
        return ['if',guard,copy(body),x];
    }
    const result=forms.map(visit);
    if(process.env.HOP_COIL_TRACE&&count) console.error('guarded script predicates:',count);
    return result;
}

module.exports={specialize};
