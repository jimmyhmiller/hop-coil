// Inline small callback bodies on the original Array or TypedArray
// methods. A direct lambda has no observable creation effects. The
// fallback still constructs and passes the original function object.
'use strict';
const kinds=new Set(['map','filter','forEach','every','some','find','findIndex']);
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
function small(body) {
    let budget=240;
    function check(x) {return --budget>=0&&(!Array.isArray(x)||x.every(check));}
    return check(body);
}
// Typed methods use the internal length, visit every element even on
// detachment, and create the species result before the first map call.
// A counted Scheme loop lets the usual numeric and indexed passes prove
// eligibility. Their fallback still executes the same inlined callback.
function typedVisit(kind,worker,context) {
    const {host,assign,U}=context;
    const reduce=kind==='reduce';
    const params=reduce?[U,'result','item','index','source']:['callback-this','item','index','source'];
    const invoke=['let',worker[1].map((id,i)=>[id,params[i]??U]),...worker.slice(2)];
    const vars=[['count',host('TypedCount','source')]];
    let done,step;
    if(kind==='map') {
        vars.push(['result',host('TypedSpecies','source','count')]);
        step=assign('result','index',invoke,'#t');
        done='result';
    } else if(reduce) {
        vars.push(['result','callback-this']);
        step=['set!','result',invoke];
        done='result';
    } else if(kind==='forEach') {
        step=invoke;
        done=U;
    } else {
        const predicate=host('Truthy',invoke);
        const found={some:'#t',every:'#f',find:'item',findIndex:'index'}[kind];
        step=['if',kind==='every'?['not',predicate]:predicate,['completed',found],U];
        done={some:'#f',every:'#t',find:U,findIndex:'-1'}[kind];
    }
    const loop=['let',[['index','0']],['do',[],[['not',['<','index','count']],U],
        ['let',[['item',host('Get','source','index')]],step],
        ['set!','index',host('Add','index','1')]]];
    if(reduce||kind==='map'||kind==='forEach') return ['let*',vars,loop,done];
    return ['let*',vars,['%block','completed',loop,done]];
}

module.exports=function visit(name,args,{host,assign,intrinsic,lit,globalVar,U,ops,methodsByRead}) {
    if((args.length!==3&&args.length!==4)||typeof name!=='string') return;
    const kind=name.slice(1,-1);
    const reduce=kind==='reduce'&&args.length===4;
    const sort=kind==='sort'&&args.length===3;
    if(!kinds.has(kind)&&!reduce&&!sort) return;
    const [read,receiver,fn,thisArg=U]=args;
    // Hop also emits (let ((id (lambda ...))) (%js-function ... id ...)).
    // Only an ordinary let puts the worker body outside id's scope.
    const bound=is(fn,'let')&&fn.length===3&&Array.isArray(fn[1])&&fn[1].length===1;
    const allocation=bound?fn[2]:fn;
    if(!is(allocation,'%js-function')||(bound&&allocation[2]!==fn[1][0][0])) return;
    const worker=bound?fn[1][0][1]:allocation[2];
    const protocol=Number(allocation[5])&127;
    if(!is(worker,'lambda')||(protocol!==0&&protocol!==8)||(!sort&&!small(worker))) return;
    if(sort) {
        if(Number(allocation[5])!==protocol||allocation[3]!=='2') return;
        const plan=require('./comparators.cjs')(worker,{ops,methodsByRead});
        if(!plan) return;
        const original=intrinsic('native-array-sort',()=>
            host('Get',host('Get',host('Get',globalVar,lit('Array')),lit('prototype')),name));
        if(process.env.HOP_COIL_TRACE) console.error('numeric sort:',plan.key,plan.direction);
        return host('Sort',read,receiver,fn,original,plan.key,plan.direction);
    }
    const slow=host('Call','visit-method','source',fn,...(args.length===4?['callback-this']:[]));
    const inputs=[['visit-method',['%js-method',...read.slice(1)]],['source',receiver],['callback-this',thisArg]];
    let alternative=slow;
    if(kind!=='filter') {
        const typed=intrinsic('native-typed-'+kind.toLowerCase(),()=>
            host('Get',host('Get',host('Get',globalVar,lit('Uint8Array')),lit('prototype')),name));
        alternative=['if',['eq?','visit-method',typed],typedVisit(kind,worker,{host,assign,U}),slow];
        if(process.env.HOP_COIL_TRACE) console.error('inline typed callback:',kind);
    }
    if(reduce) return ['let',inputs,alternative];
    const original=intrinsic('native-array-'+kind.toLowerCase(),()=>
        host('Get',host('Get',host('Get',globalVar,lit('Array')),lit('prototype')),name));
    const output=kind==='map'||kind==='filter';
    const mustGet=kind==='find'||kind==='findIndex';
    const check=output?['%js-default-species?','source',intrinsic('array-guard',()=>host('ArrayGuard'))]:
        ['%js-array?','source'];
    const params=['callback-this','item','index','source'];
    // A new set of lexical cells on each call preserves closures over
    // arguments. A missing parameter is JavaScript undefined.
    const invoke=['let',worker[1].map((id,i)=>[id,params[i]??U]),...worker.slice(2)];
    const init=[['index','0']];
    let done,step;
    if(output) init.push(['out',host('Array','count')]);
    if(kind==='map') {
        step=host('VisitStore','out','index',invoke);
        done='out';
    } else if(kind==='filter') {
        init.push(['written','0']);
        step=['if',host('Truthy',invoke),['begin',host('VisitStore','out','written','item'),
            ['set!','written',['+','written','1']]],U];
        done=['begin',assign('out',lit('length'),'written','#t'),'out'];
    } else if(kind==='forEach') {
        step=invoke;
        done=U;
    } else {
        const predicate=host('Truthy',invoke);
        const found={some:'#t',every:'#f',find:'item',findIndex:'index'}[kind];
        step=['if',kind==='every'?['not',predicate]:predicate,['finished',found],U];
        done={some:'#f',every:'#t',find:U,findIndex:'-1'}[kind];
    }
    // Snapshot length once. Look up each element in the current source
    // after the previous callback, including inherited indexed properties.
    const each=['let',[['item',host(mustGet?'Get':'VisitGet','source','index')]],
        mustGet?step:['if',['eq?','item',['%js-temporal']],U,step]];
    const loop=['do',[],[['eq?','index','count'],done],each,['set!','index',['+','index','1']]];
    const fast=['let',[['count',host('Length','source')]],
        ['let',init,output||kind==='forEach'?loop:['%block','finished',loop]]];
    if(process.env.HOP_COIL_TRACE) console.error('inline array callback:',kind);
    return ['let',inputs,['if',['and',['eq?','visit-method',original],check],fast,alternative]];
};
