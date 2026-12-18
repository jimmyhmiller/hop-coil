// Read *only* Hopc's Scheme output. Normalize the Bigloo-specific worker
// prologue, typed names, constant tables and primitive calls into the
// dialect compiled by scheme-aot. Procedure bodies stay Scheme.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const fs = require('node:fs');
const path = require('node:path');
const runtime = process.env.COIL_JS || path.resolve(__dirname, '../../../../coil-js');
const ops = new Map([...fs.readFileSync(path.join(runtime, 'src/runtime/ops.def'), 'utf8')
    .matchAll(/^OP\((\w+)\)/gm)].map((m,i) => [m[1], i]));
// In a static bundle the first unit installs the JS realm. Later units
// only register code in that realm. Do not drain jobs between components.
const component = /^--component=(base|part|last)$/.exec(process.argv.at(-1))?.[1];
if (component) process.argv.pop();
let unit;
function sym(s) {
    const id=s.replace(/::\w+$/,'');
    const prefix=unit?.names.has(id)?'hmodule'+unit.id+'-':'h';
    return prefix+id.replace(/[^a-zA-Z0-9]/gu,c=>'_'+c.codePointAt(0).toString(16)+'_');
}
const lit = s => '"' + s.replace(/[\x00-\x1f"\\\x7f-\u{10ffff}]/gu, c => {
    if (c === '"' || c === '\\') return '\\'+c;
    // JS indexes strings in UTF-16 units.
    return Array.from({length:c.length}, (_,i) => '\\x' + c.charCodeAt(i).toString(16) + ';').join('');
}) + '"';
const {annotate,Opcode}=require('./locations.cjs');
let origin;
const invokes=new Set(['Call','Construct','Initialize','Apply','SuperCall','SuperApply','SpreadApply','SpreadConstruct','ExecCall']);
const word=(op,code)=>origin&&invokes.has(op)?new Opcode(code,origin):String(code);
function locationVector(chain) {
    return '#('+chain.map(([file,line,col,fn,scopeLine,scopeColumn])=>
        lit(file)+' '+line+' '+col+' '+lit(fn)+
        (scopeLine===undefined?'':' '+scopeLine+' '+scopeColumn)).join(' ')+')';
}
function raw(x) {
    if(!Array.isArray(x)) return String(x);
    const form='('+x.map(raw).join(' ')+')';
    if(!(x[1] instanceof Opcode)) return form;
    return '(%source-at '+locationVector(x[1].origin)+' '+form+')';
}
const is = (x,h) => Array.isArray(x) && x[0]===h;
const U=['if','#f','#f'], N="'()";
const inlineOp={
    Yield:'yield',CopyRecord:'copy-record',DefineName:'define-name',
    Increment:'add', Decrement:'sub',
    ClassParent:'class-parent',ClassReceiver:'class-receiver',ProbeShape:'probe-shape',RegExpLiteral:'regexp-literal',VisitGet:'visit-get',VisitStore:'visit-store',
    TryField:'try-field',ParseInt:'parse-int',CheckStringMethod:'check-string-method',
    ToObject:'to-object',ToPropertyKey:'to-key',In:'in',LessEqNan:'le-nan',GreaterEqNan:'ge-nan',
    Neg:'neg', And:'bit-and', Xor:'bit-xor', Shl:'shl', Shr:'shr', LShr:'lshr',
    BitNot:'bit-not', ToInt32:'int32', Receiver:'receiver', Inherits:'inherits', Add:'add', Sub:'sub', Mul:'mul', Div:'div', Mod:'mod', Sqrt:'sqrt',
    Less:'lt', LessEq:'le', Greater:'gt', GreaterEq:'ge',
    Equal:'equal', HasOwn:'has-own', OwnKeys:'keys', OwnKeyCount:'key-count', Or:'or', CheckLet:'check-let', Put:'put', Delete:'delete', Get:'get', GetName:'get-name', PutName:'put-name', Length:'length',
    StrictEqual:'strict-equal', ToNumber:'to-number',ToNumeric:'to-number', ToString:'to-string', StringOperand:'to-string', Truthy:'truthy'
};
const predicates={IsArray:'array?',IsFunction:'function?',IsObject:'object?',IsSymbol:'symbol?',IsNumber:'number?'};
// A direct primitive is legal only if the value read at this site is
// still the standard function. Keep the original call as the slow path.
const inlineVisit=require('./visits.cjs');
const methodsByRead=new WeakMap();
const intrinsics=new Map();
function intrinsic(id,make) {
    if(!intrinsics.has(id)) intrinsics.set(id,make());
    return id;
}
const {inexactFunctions}=require('./numeric.cjs').symbolic;
const probedMethods=new Set(['join','pop','shift','get','has','set','add','delete','exec','test','search','match','split','replace','repeat',
    'trim','trimStart','trimEnd','padStart','padEnd','toLowerCase','toUpperCase',
    'startsWith','endsWith','lastIndexOf'].map(lit));
for(const part of ['FullYear','Month','Date','Day','Hours','Minutes','Seconds','Milliseconds']) {
    probedMethods.add(lit('get'+part));
    probedMethods.add(lit('getUTC'+part));
}
probedMethods.add(lit('getTime'));
const singleUnitLiteral=x=>typeof x==='string'&&/^"(?:\\x[a-f0-9]+;|\\["\\]|[^"\\])"$/.test(x);
function intrinsicCall(args) {
    const name=methodsByRead.get(args[0]);
    if(name) {
        const loop=inlineVisit(name,args,{host,assign,intrinsic,lit,globalVar,U,ops,methodsByRead});
        if(loop) return loop;
    }
    if(name==='"getOwnPropertyDescriptor"'&&args.length===4) {
        return ['%js-descriptor',String(ops.get('Call')*8+4),...args,
            intrinsic('property-cache',()=>primitive('LookupCache')),
            intrinsic('descriptor-layout',()=>primitive('DescriptorLayout'))];
    }
    if((name==='"abs"'||inexactFunctions.has(name))&&args.length===3)
        intrinsic('native-math-'+name.slice(1,-1),()=>host('Get',host('Get',globalVar,lit('Math')),name));
    if(args.length===3&&(args[0]===sym('!String')||name==='"String"')) {
        const original=intrinsic('native-string',()=>host('Get',globalVar,lit('String')));
        return ['%js-string-call',String(ops.get('Call')*8+3),...args,original,
            intrinsic('code-units',()=>host('CodeUnits')),'0'];
    }
    if(name==='"replace"'&&args.length===4&&singleUnitLiteral(args[2])&&
       (args[3]==='""'||singleUnitLiteral(args[3]))) {
        const original=intrinsic('native-string-replace',()=>
            host('Get',host('Get',host('Get',globalVar,lit('String')),lit('prototype')),name));
        return ['%js-replace-unit',String(ops.get('Call')*8+4),['%js-string-method',...args[0].slice(1)],
            ...args.slice(1),original,'0'];
    }
    if(args.length===3&&(name==='"test"'||name==='"search"'||name==='"exec"')) {
        const [read,...rest]=args;
        const guard=intrinsic('regexp-guard',()=>host('RegExpGuard'));
        return ['%js-regexp-'+name.slice(1,-1),String(ops.get('Call')*8+3),
            ['%js-method',...read.slice(1)],...rest,guard,U,U];
    }
    if(args.length<=4&&(name==='"slice"'||name==='"substring"'||name==='"substr"')) {
        const method='string-'+name.slice(1,-1);
        const original=intrinsic('native-'+method,()=>
            host('Get',host('Get',host('Get',globalVar,lit('String')),lit('prototype')),name));
        const [read,receiver,a=U,b=U]=args;
        return ['%js-'+method,String(ops.get('Call')*8+args.length),
            ['%js-method',...read.slice(1)],receiver,a,b,original,'""'];
    }
    if((args.length===3&&(name==='"get"'||name==='"has"'||name==='"add"'))||(args.length===4&&name==='"set"')) {
        const op=name.slice(1,-1);
        const original=t=>intrinsic('native-'+t.toLowerCase()+'-'+op,()=>
            host('Get',host('Get',host('Get',globalVar,lit(t)),lit('prototype')),name));
        const [read,self,key,value=U]=args;
        const aux=op==='has'?original('Set'):op==='get'?'0':
            intrinsic('collection-hashes',()=>host('HashCounter'));
        return ['%js-map-'+op,String(ops.get('Call')*8+args.length),
            ['%js-method',...read.slice(1)],self,key,value,original(op==='add'?'Set':'Map'),aux];
    }
    if(args.length<=4&&probedMethods.has(name)) {
        const [read,...rest]=args;
        return ['%js-builtin-call',String(ops.get('Call')*8+args.length),
            ['%js-method',...read.slice(1)],...rest,...Array(6-args.length).fill(U)];
    }
    if(args.length===4&&(name==='"max"'||name==='"min"'||name==='"imul"')) {
        const op=name.slice(1,-1);
        const original=intrinsic('native-math-'+op,()=>host('Get',host('Get',globalVar,lit('Math')),name));
        return ['%js-math-'+op,String(ops.get('Call')*8+4),...args,original,'0'];
    }
    if(args.length!==3) return;
    if(name==='"floor"'||name==='"sqrt"') {
        const op=name.slice(1,-1);
        const original=intrinsic(op==='sqrt'?'native-sqrt':'native-math-floor',
            ()=>host('Get',host('Get',globalVar,lit('Math')),name));
        return ['%js-math-'+op,String(ops.get('Call')*8+3),...args,original,'0','0'];
    }
    if(name==='"indexOf"'||name==='"includes"') {
        const op=name==='"indexOf"'?'index-of':'includes';
        const original=type=>intrinsic('native-'+type.toLowerCase()+'-'+op,()=>
            host('Get',host('Get',host('Get',globalVar,lit(type)),lit('prototype')),name));
        return ['%js-'+op,String(ops.get('Call')*8+3),['%js-method',...args[0].slice(1)],
            ...args.slice(1),original('Array'),original('String'),'0'];
    }
    if(name==='"stringify"') {
        const original=intrinsic('native-json-stringify',()=>host('Get',host('Get',globalVar,lit('JSON')),name));
        return ['%js-stringify',String(ops.get('Call')*8+3),...args,original,'0','0'];
    }
    const op={'"charAt"':'char-at','"charCodeAt"':'char-code-at','"codePointAt"':'code-point-at','"isArray"':'is-array','"push"':'push','"create"':'create','"isNaN"':'number-nan','"isInteger"':'number-integer'}[name];
    if(!op) return;
    const original=intrinsic('native-'+op,()=>{
        const ctor=host('Get',globalVar,lit(op.startsWith('number-')?'Number':op==='create'?'Object':op==='is-array'||op==='push'?'Array':'String'));
        return host('Get',op==='is-array'||op==='create'||op.startsWith('number-')?ctor:host('Get',ctor,lit('prototype')),name);
    });
    if(op==='char-at'||op==='char-code-at'||op==='code-point-at')
        intrinsic('string-guard',()=>host('StringGuard'));
    const chars=op==='char-at'?intrinsic('code-units',()=>host('CodeUnits')):
        op==='push'?intrinsic('array-guard',()=>host('ArrayGuard')):'0';
    return ['%js-'+op,String(ops.get('Call')*8+3),...args,original,chars,'0'];
}
function host(op,...args) {
    if(op==='SourceFactory') args.push(args[3]==='#f'?'#f':realmFactory(args[3]));
    if((op==='GlobalRead'||op==='GlobalWrite')&&typeof args[1]==='string'&&args[1].startsWith('"')) {
        const id=ops.get(op)*8+args.length;
        const code=op==='GlobalRead'&&origin?.[0][0].startsWith('portable:vm:')?
            new Opcode(id,origin):String(id);
        // Script references to the same name normally use the same
        // receiver. Share monomorphic sites across functions, keeping
        // reads separate from writes that must also prove writability.
        const table=op==='GlobalRead'?globalReads:globalWrites;
        if(!table.has(args[1])) table.set(args[1],nameSite(args[1]));
        args[1]=table.get(args[1]);
        while(args.length<6) args.push('0');
        return [op==='GlobalRead'?'%js-global-read':'%js-global-write',code,...args];
    }
    if(op==='ObjectPrototype') return intrinsic('object-proto',()=>primitive(op));
    if(op==='Call'&&args.length>6&&args.length<=16) {
        // A fixed matching arity can use Scheme's ordinary stack ABI.
        // Evaluate the callee, receiver and every argument exactly once
        // before selecting between the closure and the vector protocol.
        const ids=args.map((_,i)=>'actual-'+i);
        return ['let',ids.map((id,i)=>[id,args[i]]),
            ['let',[['code',['%js-worker',ids[0],String(args.length-2)]]],
                ['if','code',['code',...ids.slice(1)],primitive(op,...ids)]]];
    }
    if((op==='Call'||op==='Initialize')&&args.length<=6) {
        const builtin=op==='Call'&&intrinsicCall(args);
        if(builtin) return builtin;
        const code=ops.get(op)*8+args.length;
        while(args.length<6) args.push(U);
        return [op==='Call'?'%js-call':'%js-initialize',word(op,code),...args];
    }
    return primitive(op,...args);
}
const {argumentVector,metadataOperands}=require('./operands.cjs');
function primitive(op,...args) {
    if(predicates[op]) return [op==='IsNumber'?'number?':'%js-'+predicates[op],...args];
    if(!ops.has(op)) throw Error('unknown host operation '+op);
    const code=ops.get(op)*8+Math.min(args.length,7);
    if(op==='Mod'&&typeof args[1]==='string'&&/^\d+\.0+$/.test(args[1])&&Number.isSafeInteger(+args[1]))
        args[1]=String(+args[1]);
    if(op==='ForOf'&&is(args[1],'lambda')) {
        intrinsic('array-guard',()=>host('ArrayGuard'));
        intrinsic('iteration-stack',()=>host('IterationStack'));
        intrinsic('code-units',()=>host('CodeUnits'));
    }
    if(op==='CloseIterations'&&args[1]==='1') {
        const guard=intrinsic('array-guard',()=>host('ArrayGuard'));
        const stack=intrinsic('iteration-stack',()=>host('IterationStack'));
        return ['%js-close-iterator',String(code),...args,stack,guard,'0','0'];
    }
    if(op==='IteratorToArray'&&args[1]===U) {
        const guard=intrinsic('array-guard',()=>host('ArrayGuard'));
        return ['%js-iterator-array',String(code),...args,guard,'0','0','0'];
    }
    if(op==='Length'&&is(args[0],'%js-call')&&+args[0][1]===ops.get('Call')*8+3&&
       methodsByRead.get(args[0][2])==='"from"') {
        // The fresh result cannot escape this length read. Preserve
        // method lookup, receiver and argument order. Only the original
        // constructor, method and iterator pair can omit the copy.
        const [call,tag,fn,ctor,value,...pad]=args[0];
        const array=intrinsic('native-array',()=>host('Get',globalVar,lit('Array')));
        const from=intrinsic('native-array-from',()=>host('Get',array,lit('from')));
        const guard=intrinsic('array-guard',()=>host('ArrayGuard'));
        const slow=primitive(op,[call,tag,'from-fn','from-ctor','from-value',...pad],...args.slice(1));
        if(process.env.HOP_COIL_TRACE) console.error('iterator length: Array.from');
        return ['let',[['from-fn',fn],['from-ctor',ctor],['from-value',value]],
            ['or',['and',['eq?','from-ctor',array],['eq?','from-fn',from],
                ['%js-spread-length','from-value',guard]],slow]];
    }
    if((op==='Length'||(op==='Get'&&args[1]==='0'))&&is(args[0],'%js-iterator-array')) {
        // Bind the source once, preserving the full iterator protocol
        // on a miss. Both successful probes return truthy Scheme values.
        const [iter,tag,input,limit,guard,...tail]=args[0];
        const fast=op==='Length'?['%js-spread-length','spread-value',guard]:
            ['%js-spread-first','spread-value',guard,intrinsic('code-units',()=>host('CodeUnits'))];
        const slow=primitive(op,'spread-value',...args.slice(1));
        slow[2]=[iter,tag,'spread-value',limit,guard,...tail];
        return ['let',[['spread-value',input]],['or',fast,slow]];
    }
    if(op==='Array') {
        const proto=intrinsic('array-proto',()=>host('Get',host('Get',globalVar,lit('Array')),lit('prototype')));
        return ['%js-new-array',String(code),args[0],proto,'0','0','0','0'];
    }
    if((op==='Object'||op==='ArrayOf')&&args.length<=(op==='Object'?5:4)) {
        const proto=op==='Object'?host('ObjectPrototype'):
            intrinsic('array-proto',()=>host('Get',host('Get',globalVar,lit('Array')),lit('prototype')));
        while(args.length<5) args.push('0');
        return [op==='ArrayOf'?'%js-array-of':'%js-object',String(code),...args,proto];
    }
    if(op==='Object'&&args.length<=13) {
        // Keep operand evaluation outside the allocation retry path.
        const ids=args.map((_,i)=>'field-'+i);
        const fields=ids.slice(1);
        const fast=['%js-wide-literal',String(fields.length),ids[0],host('ObjectPrototype'),
            ...fields,...Array(12-fields.length).fill('0')];
        const slow=ids.length>6?[['vector',...ids]]:ids.slice();
        while(slow.length<6) slow.push('0');
        return ['let',ids.map((id,i)=>[id,args[i]]),['or',fast,['%host',String(code),...slow]]];
    }
    if(op==='Function') {
        const proto=intrinsic('function-proto',()=>host('Get',host('Get',globalVar,lit('Function')),lit('prototype')));
        return ['%js-function',String(code),...args,proto,intrinsic('function-shape',()=>host('FunctionShape'))];
    }
    if(args.length>6) args=[argumentVector(args)];
    if(op==='OwnKeys'||op==='OwnKeyCount') {
        args.push(intrinsic('enum-cache',()=>primitive('EnumCache')));
        if(op==='OwnKeys') args.push(intrinsic('array-proto',()=>host('Get',host('Get',globalVar,lit('Array')),lit('prototype'))));
    }
    if(op==='ToString'||op==='StringOperand') args.push(intrinsic('code-units',()=>host('CodeUnits')));
    if(op==='Put') args.push(intrinsic('array-guard',()=>host('ArrayGuard')));
    if(op==='Get'||op==='HasOwn'||op==='Put'||op==='In'||op==='Delete') args.push(intrinsic('property-cache',()=>primitive('LookupCache')));
    if(op==='Get') args.push(intrinsic('code-units',()=>host('CodeUnits')),
                            intrinsic('array-guard',()=>host('ArrayGuard')));
    while(args.length<6) args.push('0');
    return [inlineOp[op]?'%js-'+inlineOp[op]:'%host',word(op,code),...args];
}
function find(x,pred) {
    if(Array.isArray(x)) {
        if(pred(x)) return x;
        for(const v of x) {
            const found=find(v,pred);
            if(found) return found;
        }
    }
}
function literal(x) {
    if(typeof x==='boolean') return x?'#t':'#f';
    if('s' in x) return lit(x.s);
    if('c' in x) return String(x.c);
    if('literal' in x) {
        if(/^#z-?\d+$/.test(x.literal)) return host('BigInt',x.literal.slice(2));
        if(x.literal==='#unspecified') return U;
        return x.literal.replace(/^#[us]\d+:/,'');
    }
    throw Error('unhandled Hop constant '+JSON.stringify(x).slice(0,200));
}
function block(xs) {
    if(!xs.length) return U;
    // CPS can put a block of local definitions after a resumed value
    // in an expression context. Give those definitions their own body,
    // keeping the preceding expressions outside the new lexical scope.
    const start=xs.findIndex(x=>is(x,'define'));
    if(start!==-1) {
        let end=start;
        while(is(xs[end],'define')) end++;
        const decls=xs.slice(start,end).map(([,id,...init])=>Array.isArray(id)?
            [id[0],['lambda',id.slice(1),...init]]:[id,block(init)]);
        const tail=['letrec*',decls,block(xs.slice(end))];
        return start?['begin',...xs.slice(0,start),tail]:tail;
    }
    if(xs.length===1) return xs[0];
    return ['begin',...xs];
}
const numeric = new Map();
for(const [op,token] of Object.entries({Add:'+',Sub:'-',Mul:'*',Div:'/',Less:'<',LessEq:'<=',Greater:'>',GreaterEq:'>='})) {
    for(const suffix of ['fx','fl','fx/overflow','/overflowfl']) numeric.set(token+suffix,token);
}
for(const sign of ['<','>','<=','>=','=','+','-','*']) numeric.set(sign,sign);
numeric.set('=fx','='); numeric.set('=fl','=');
const binary = {
  '+bxjs':'Add','+jsbx':'Add','-bxjs':'Sub','-jsbx':'Sub','*bxjs':'Mul','*jsbx':'Mul',
  '/bxjs':'Div','/jsbx':'Div','**bxjs':'Pow','**jsbx':'Pow',
  '+js':'Add','js+':'Add','+/overflow':'Add','-js':'Sub','js-':'Sub','-/overflow':'Sub','*js':'Mul','js*':'Mul','/js':'Div','js/':'Div','/jsfl':'Div','/integer':'Div',
  '<js':'Less','<=js':'LessEq','>js':'Greater','>=js':'GreaterEq',
  'js-strict-equal?':'StrictEqual','js-strict-equal-no-string?':'StrictEqual','js-jsstring=?':'StrictEqual',
  'js-eqstring?':'StrictEqual','js-equal?':'Equal','js-equal-string?':'Equal',
  'js-equal-sans-flonum?':'Equal','js-equal-fixnum?':'Equal','js-equality?':'Equal'
};
const unary = {
  'js-totest-inline':'Truthy','js-totest':'Truthy','js-toboolean':'Truthy','js-jsstring-toboolean':'Truthy',
  'js-tonumeric':'ToNumeric','js-tonumber':'ToNumber','js-tonumeric-for-fixnum':'ToNumeric',
  'js-tonumber-for-flonum':'ToNumber','js-array?':'IsArray','js-proxy-array?':'ProxyArray',
  'js-object?':'IsObject','js-procedure-proxy?':'IsFunction','js-typeof':'Typeof',
  'js-tostring':'ToString','js-real->jsstring':'ToString','js-integer->jsstring':'ToString','js-tojsstring':'ToString',
  'js-toprimitive-for-string':'StringOperand','js-integer-name->jsstring':'ToString',
  'js-array-length':'Length','js-get-length':'Length','js-array-construct-alloc':'Array',
  'js-jsstring-length':'Length','js-jsstring-codeunit-length':'Length','js-jsstring-lengthfx':'Length',
  'js-arguments-length':'Length','negjs':'Neg','negfl':'Neg','negfx':'Neg','--js':'Neg','js-parseint-any':'ParseInt',
};
// The suffixes select operand representations in Hop's backend. JS
// remainder has one coercion and signed-zero policy across these forms.
for(const pair of ['II','NN','NZ','FF','NF','FN','NX','XN','__']) binary['%$$'+pair]='Mod';
const globalVar=sym('%this');
// Each static property site owns an inline cache. Key is interned
// once; shape and displacement are written by the ordinary lookup path.
const sites=[], globalReads=new Map(), globalWrites=new Map();
function nameSite(key) {
    const name='site-'+sites.length;
    sites.push(['define',name,host('Key',key)]);
    return name;
}
function cached(op,obj,key,...params) {
    const name=nameSite(key);
    const expr=host(op,obj,name,...params);
    if(op==='GetName') methodsByRead.set(expr,key);
    return expr;
}
function lookup(obj,key) {
    if(typeof key==='string'&&key[0]==='"'&&!/^"(?:0|[1-9][0-9]*)"$/.test(key))
        return cached('GetName',obj,key);
    return host('Get',obj,key);
}
function assign(obj,key,value,strict) {
    if(typeof key==='string'&&key[0]==='"'&&!/^"(?:0|[1-9][0-9]*)"$/.test(key))
        return cached('PutName',obj,key,value,strict);
    return host('Put',obj,key,value,strict);
}
const get=(obj,k)=>lookup(obj,lit(k));
function method(obj,k,...args) {
    if(k==='call'&&args.length===2) {
        // Even a builtin function can have its own "call" property.
        // Resolve it before evaluating thisArg and the property key.
        const call=intrinsic('native-function-call',()=>
            host('Get',host('Get',host('Get',globalVar,lit('Function')),lit('prototype')),lit('call')));
        const own=intrinsic('native-has-own',()=>host('Get',host('ObjectPrototype'),lit('hasOwnProperty')));
        return ['let*',[['operator',obj],['invoke',get('operator','call')],['receiver',args[0]],['key',args[1]]],
            ['if',['and',['eq?','operator',own],['eq?','invoke',call]],
                host('HasOwn','receiver','key'),host('Call','invoke','operator','receiver','key')]];
    }
    return ['let',[['receiver',obj]],host('Call',get('receiver',k),'receiver',...args)];
}
const globalCall=(name,...args)=>host('Call',get(globalVar,name),U,...args);
// A template object belongs to a source site, even if the worker is
// cloned. A new evaluation of dynamic source has its own set of sites.
// The arrays contain only compiler literals and use the realm intrinsics.
let templateSites=new Map(), nextTemplate=0;
function templateObject([cooked,raw,site]) {
    const id=lower(site);
    if(typeof id!=='string'||!id.startsWith('"')) throw Error('missing template site');
    if(!templateSites.has(id)) {
        const name='template-'+nextTemplate++;
        templateSites.set(id,[name,host('TemplateObject',lower(cooked),lower(raw))]);
    }
    return templateSites.get(id)[0];
}
// Function and indirect eval have a lexical global environment. A
// second realm instantiates the same compiled code over its own global.
// Keep allocation and call operations on the realm-aware host ABI in
// this version. The primary version still uses the normal fast paths.
function realmFactory(expression) {
    const global='source-global',importer='source-importer';
    const aliases=new Set([globalVar,sym('%scope'),sym('global')]);
    const dependent=new Set(['Function','Object','Array','ArrayOf','Call','Initialize',
        'RegExpLiteral','NewRegExp','GetName','PutName','OwnKeys','Get','Put'].map(x=>ops.get(x)));
    function bind(v,locals=new Set()) {
        if(!Array.isArray(v)) {
            if(locals.has(v)) return v;
            if(aliases.has(v)) return global;
            if(v==='object-proto') return primitive('ObjectPrototype');
            if(typeof v==='string'&&v.startsWith('h_21_')) {
                const name=v.slice(5).replace(/_([0-9a-f]+)_/g,(_,s)=>String.fromCodePoint(parseInt(s,16)));
                return host('GlobalRead',global,lit(name));
            }
            return v;
        }
        // Hop also uses ! for generated worker identifiers. Respect
        // lexical bindings, even when a worker has the same prefix as a
        // pre-bound global (e.g. an indirect script starting with !).
        const head=v[0];
        if(head==='lambda') {
            const nested=new Set([...locals,...v[1]]);
            return [head,v[1],...v.slice(2).map(x=>bind(x,nested))];
        }
        if(['let','let*','letrec','letrec*'].includes(head)&&Array.isArray(v[1])) {
            const nested=new Set(locals);
            if(head.startsWith('letrec')) for(const [id] of v[1]) nested.add(id);
            const values=v[1].map(([id,value])=>{
                const expr=bind(value,head==='let'?locals:nested);
                nested.add(id);
                return [id,expr];
            });
            return [head,values,...v.slice(2).map(x=>bind(x,nested))];
        }
        if(v[0]==='%host' && +v[1]===ops.get('DynamicImport')*8+3) {
            // A VM script owns its import callback. Bind it lexically so
            // functions escaping the evaluation retain their referrer.
            return ['if',['eq?',importer,U],v.map(x=>bind(x,locals)),
                ['%host',String(ops.get('Call')*8+4),importer,U,bind(v[3],locals),bind(v[4],locals),'0','0']];
        }
        if(v.length===8&&typeof v[0]==='string'&&v[0].startsWith('%js-')&&
           (typeof v[1]==='string'||v[1] instanceof Opcode)&&/^\d+$/.test(v[1])&&dependent.has(+v[1]>>3)) {
            const count=+v[1]&7;
            if(count!==7) {
                const args=v.slice(2,2+count).map(x=>bind(x,locals));
                if((+v[1]>>3)===ops.get('GetName')) {
                    // A primitive receiver has no prototype field.
                    // Do not populate the enclosing realm's string IC.
                    const site=sites.find(s=>s[1]===args[1]);
                    if(site) return ['%host',String(ops.get('Get')*8+2),args[0],site[2][2],'0','0','0','0'];
                }
                return ['%host',v[1],...args,...Array(6-count).fill('0')];
            }
        }
        return v.map(x=>bind(x,locals));
    }
    return ['lambda',[global,importer],bind(expression)];
}
function scopedTemplates(x,factory,index=sourceFor) {
    const outer=templateSites,original=sourceFor;
    sourceFor=index;
    templateSites=new Map();
    try {
        const value=lower(x);
        if(!templateSites.size) return value;
        const bindings=[...templateSites.values()];
        if(!factory) return ['let',bindings,value];
        // The registered source factory runs once per Function()
        // construction. Its result may be called arbitrarily often.
        const worker=is(value,'let')?value[1][0][1]:value[2];
        if(!is(worker,'lambda')) throw Error('invalid template source factory');
        worker.splice(2,worker.length-2,['let',bindings,...worker.slice(2)]);
        return value;
    } finally {templateSites=outer;sourceFor=original;}
}
let constantPrefix='constant-';
const constantName=i=>constantPrefix+i;
// A Hop constant table contains compiled patterns. Each evaluation
// still has its own RegExp identity, properties and lastIndex.
const regexpTemplates=new Set();
let regexpSite=0;
function constantRef(i) {
    const id=constantName(i);
    return regexpTemplates.has(id)?host('RegExpLiteral',id):id;
}
function constant({v:[tag,value,extra]}) {
    switch(+tag.literal) {
    case 0: case 6: case 7: case 9: return literal(value);
    case 1: case 3: case 4: case 5:
        return host('Construct',get(globalVar,'RegExp'),literal(value),extra?literal(extra):U);
    case 2: case 10: return host('Shape',...value.v.map(k=>literal(Array.isArray(k)?k[0]:k)));
    case 8: return host('Object',constantName(value.literal),...extra.v.map(({v:[type,val]})=>{
        switch(+type.literal) {
        case 0: return constantRef(val.literal);
        case 1: case 2: case 3: return literal(val);
        default: throw Error('invalid constant property');
        }
    }));
    default: throw Error('unsupported constant type '+tag.literal);
    }
}
// Evaluate the target and all arguments before consulting its prototype.
// Native and bound functions keep their own construction conventions.
// Each iterable is exhausted at its place in the argument list, before
// any following expression can mutate it. The resulting segments are
// fresh arrays. No user-visible concat, slice or apply method is involved.
function spreadParts(form) {
    return form.slice(1).map(part=>{
        if(is(part,'js-host-spread')) {
            // A spread preceding a yield has already been exhausted.
            if(is(part[1],'js-host-saved-spread')) return lower(part[1][1]);
            return host('IteratorToArray',lower(part[1]),U);
        }
        if(!is(part,'js-host-elements')) throw Error('invalid spread segment '+raw(part));
        return host('ArrayOf',...part.slice(1).map(v=>is(v,'js-absent')?['%js-temporal']:lower(v)));
    });
}
// An ordinary array iterator has no observable effects. A second
// argument may be probed early only if the probe itself is effect-free.
// Keep both expressions on the original path for accessors and custom
// iterators, which may mutate the source or the remaining arguments.
function spreadCall(fn,receiver,parts) {
    const first=parts[0], second=parts[1];
    const generic=()=>host('SpreadApply',fn,receiver,...parts);
    if(!is(first,'%js-iterator-array')||parts.length>2) return generic();
    let probe='0', op='append-spread';
    if(second) {
        if(is(second,'%js-array-of')&&(Number(second[1])&7)===1) op='append-item';
        else if(is(second,'%js-iterator-array')) op='append-pair';
        else return generic();
        const tail=second[2];
        if(is(tail,'%js-get-name')&&typeof tail[2]==='string')
            probe=host('TryField',tail[2],tail[3]);
        else if(typeof tail==='string') probe=tail;
        else return generic();
    }
    const original=intrinsic('native-push',()=>host('Get',
        host('Get',host('Get',globalVar,lit('Array')),lit('prototype')),lit('push')));
    const fallback=host('SpreadApply','spread-fn','spread-self',
        [first[0],first[1],'spread-input',...first.slice(3)],...parts.slice(1));
    return ['let',[['spread-fn',fn],['spread-self',receiver],['spread-input',first[2]]],
        ['or',['%js-'+op,'spread-fn','spread-self','spread-input',probe,original,first[4]],fallback]];
}
function construct(target,...values) {
    const args=values.map((_,i)=>'argument-'+i);
    const bindings=[['target',target],...values.map((v,i)=>[args[i],v])];
    return ['let',bindings,
        ['if',['%js-scheme-function?','target'],
            ['let*',[
                ['plan',['%js-class-plan','target']],
                ['self',['if','plan','plan',
                    host('Receiver',get('target','prototype'),host('ObjectPrototype'),'target')]],
                ['result',host('Initialize','target','self',...args)]],
                ['if','plan','result',
                    ['begin',['%js-note-capacity','self','target'],
                        ['if',['%js-object?','result'],'result','self']]]],
            host('Construct','target',...args)]];
}
function instanceOf(value,constructor) {
    const guard=intrinsic('instance-guard',()=>host('InstanceGuard'));
    return ['let',[['value',value],['constructor',constructor]],
        ['if',['%js-default-instance?','constructor',guard],
            ['and',['%js-object?','value'],host('Inherits','value','constructor',nameSite(lit('prototype')))],
            host('InstanceOf','value','constructor')]];
}
// Low bits encode Hop's actual argument convention. Keep optional
// parameters separate from the length exposed to the JS program.
const functionText=require('./function-text.cjs');
let sourceFor, functionSite=0;
function functionInfo(name,info) {
    const text=sourceFor?.(info);
    if(unit?.defaultName&&name===lit(unit.defaultName)) name=lit('default');
    return intrinsic('function-info-'+functionSite++,()=>['vector',name,text===undefined?U:lit(text)]);
}
function makeFunction(args,arrow=false,clazz=false) {
    const [,fn,arity,info]=args;
    const kind=is(arity,'js-function-arity') ? arity[3]?.[1] : 'arguments';
    const modes={'arguments-object':1,arguments:1,'arguments-eager':1,'arguments-stack':1,'arguments-lazy':1,
        'arguments-lonly':2,rest:5,'rest-stack':6,'rest-lazy':6,optional:0,fix:0};
    if(kind&&!Object.hasOwn(modes,kind)) throw Error('unsupported arity '+raw(arity));
    const protocol=modes[kind]??0;
    const optional=Number(arity[2]?.literal??0);
    if(optional<0||optional>65535) throw Error('bad optional argument count');
    // :prototype #f denotes lazy allocation for ordinary functions.
    const nonConstructor=arrow||args.includes('js-not-a-constructor-alloc')||
        args.some(x=>is(x,'js-host-async-function-prototype'))||
        (!clazz&&args.includes(':prototype')&&args[args.indexOf(':prototype')+1]!==false);
    const option=key=>args.includes(key)?args[args.indexOf(key)+1]:false;
    const proto=option(':prototype'), base=option(':__proto__');
    const needsTarget=option(':alloc')==='js-object-alloc/new-target'||
        !arrow&&info.includes(':new-target')&&info[info.indexOf(':new-target')+1]===true;
    if(option(':constructor')) throw Error('class requires Hopc --js-option scheme-host true');
    const mode=protocol+(nonConstructor?8:0)+(needsTarget?16:0)+(clazz?32:0)+
        (option(':derived')?64:0)+(optional<<7);
    const params=Number(arity[1]?.literal??0)-(protocol===5||protocol===6?1:0);
    // An unnamed function expression has an empty JS name. Hop
    // synthesizes a binding containing its file and byte offset.
    const label=info?.[info.indexOf(':name')+1];
    const name=arrow?lit(typeof fn==='string'&&!fn.includes(':')?fn.replace(/^@/,'').split('.').at(-1):''):
        (/^fun@.*:\d+$/.test(label?.s)?lit(''):literal(label));
    // Eager sloppy functions keep the original function in a lexical
    // self binding for arguments.callee, including direct calls.
    const value=kind==='arguments-object'?lower(fn):
        host('Function',lower(fn),String(params),functionInfo(name,info),String(mode));
    if(proto||base) {
        const size=option(':constrsize');
        return host(clazz?'Class':'FunctionPrototype',value,proto?lower(proto):U,base?lower(base):U,size?lower(size):'0');
    }
    return value;
}
function procedure([h,formals,...body]) {
    if(!h.startsWith('lambda')) throw Error('expected Scheme lambda');
    if(sym(formals.at(-1))===globalVar) formals=formals.slice(0,-1);
    return host('Function',lower([h,formals,...body]),String(formals.length-1),functionInfo(lit('')),'0');
}
// Hop quotes large constant object trees as association lists. read-hop
// emits a dotted tail for scalars and vectors, and flattens a nested
// object's list into the rest of its pair. Keep the original key order.
function constantTree(data) {
    if(data?.v) return host('ArrayFromVector',argumentVector(data.v.map(constantTree)));
    if(!Array.isArray(data)) return literal(data);
    const keys=[],values=[];
    for(const pair of data) {
        if(typeof pair?.[0]?.s!=='string') throw Error('invalid large object entry');
        keys.push(lit(pair[0].s));
        values.push(constantTree(pair[1]==='.'?pair[2]:pair.slice(1)));
    }
    return host('ComputedObject',argumentVector(values),argumentVector(keys));
}
function objectLiteral(clauses) {
    const {cmap, __proto__:proto, elements}=Object.fromEntries(clauses);
    if(is(elements,'$create-vector')&&((!cmap&&proto==='js-generator-prototype')||
        (cmap==='js-initial-cmap'&&is(proto,'js-object-proto'))))
        return host('ObjectWithProto',lower(proto),lower(elements[1]));
    const shape=is(cmap,'car') ? cmap[1] : is(cmap,'if') && cmap[3];
    if(!shape || !(is(elements,'subvector')||is(elements,'make-vector')) || !is(proto,'js-object-proto'))
        throw Error('unsupported literal '+JSON.stringify(clauses).slice(0,220));
    return host('Object',lower(shape),...elements.slice(2).map(lower));
}
function bind([,object,key,...opts]) {
    const values=new Map();
    for(let i=0;i<opts.length;i+=2) values.set(opts[i],opts[i+1]);
    const flags=(values.get(':writable')===false?1:0) | (values.get(':enumerable')===false?2:0)
        | (values.get(':configurable')===false?4:0);
    if(values.has(':value')) return host('Property',lower(object),lower(key),lower(values.get(':value')),String(flags));
    return host('Accessor',lower(object),lower(key),lower(values.get(':get')),lower(values.get(':set')),String(flags),'#t');
}
const methods = {
    push:'push',pop:'pop',join:'join',shift0:'shift',reverse:'reverse',sort:'sort',
    indexof:'indexOf',indexof0:'indexOf',slice0:'slice',slice1:'slice',slice2:'slice',
    fill1:'fill',copywithin:'copyWithin','copywithin-fixnum':'copyWithin',
    flatmap:'flatMap',splice2:'splice','splice2-sans-result':'splice',concat0:'concat',concat1:'concat',some:'some',foreach:'forEach',
    map:'map',filter:'filter',reduce:'reduce',charat:'charAt',charcodeat:'charCodeAt',
    match:'match',split:'split',substring:'substring',substring1:'substring',substr:'substr',trim:'trim',
    touppercase:'toUpperCase',tolowercase:'toLowerCase'
};
Object.assign(binary,{
    '+bx':'Add','-bx':'Sub','*bx':'Mul','/bx':'Div',remainderbx:'Mod',exptbx:'Pow',
    'bit-andjs':'And','bit-xorjs':'Xor','bit-lshjs':'Shl','bit-rshjs':'Shr','bit-urshjs':'LShr',
    'js-eqil?':'StrictEqual','js-eqir?':'StrictEqual','bit-and':'And','bit-ands32':'And','bit-orjs':'Or','bit-ors32':'Or',
    'bit-xors32':'Xor','bit-lshs32':'Shl','bit-rshs32':'Shr','bit-urshu32':'LShr',
    '<<=':'LessEqNan','<<=fl':'LessEqNan','<<=js':'LessEqNan','>>=':'GreaterEqNan','>>=fl':'GreaterEqNan',
    '>>=js':'GreaterEqNan','js-has-own-property':'HasOwn','js-in?':'In','js-math-pow':'Pow','**js':'Pow',
    'js-setprototypeof':'SetPrototype','js-jsstring-concat':'Add'
});
Object.assign(unary,{
    'js-number?':'IsNumber','js-symbol?':'IsSymbol','js-isnan?':'IsNaN','js-number-isnan?':'IsNaN','nanfl?':'IsNaN',
    'js-bigint->number':'NumberValue','js-host-number':'NumberValue','js-ownkeys':'OwnKeys',
    'js-toint32':'ToInt32','fixnum->int32':'ToInt32','js-number-toint32':'ToInt32',
    'js-math-sqrt':'Sqrt','js-math-sqrtfl':'Sqrt','js-math-floor':'Floor','js-math-floorfl':'Floor',
    'flonum->bignum':'ToBigInt','fixnum->bignum':'ToBigInt','js-any-tobigint':'ToBigInt','js-let-ref':'CheckLet'
});
for(const type of ['s32','u32'])
    for(const relation of ['=','>','<','>=','<=']) numeric.set(relation+type,relation);
// Hop encodes a loop as a nullary procedure and a tail call. Keeping the
// back edge in the current procedure also lets Scheme compile a surrounding
// escape-only call/cc as a branch. Require a single, terminal self reference.
function loop(name,body) {
    const branch=body.at(-1);
    if(!is(branch,'if')||branch.length!==4) return;
    let then=branch[2];
    const commands=[];
    while(is(then,'begin')) {
        commands.push(...then.slice(1,-1));
        then=then.at(-1);
    }
    if(!is(then,name)||then.length!==1) return;
    const test=[...body.slice(0,-1),branch[1]];
    function contains(x) { return x===name || Array.isArray(x)&&x.some(contains); }
    if(contains(test)||contains(commands)||contains(branch[3])) return;
    return ['do',[],[['not',block(test.map(lower))],lower(branch[3])],...commands.map(lower)];
}
// A lexical %block stays in the enclosing Scheme procedure, including
// nested exits. An exit crossing a closure needs a dynamic target, but
// never a resumable continuation. Hop reserves the exit identifiers and
// may reuse them in nested blocks.
function escapeBlock(id,body) {
    let uses=0, captured=false;
    function visit(x,inside,rewrite,depth=0) {
        if(!Array.isArray(x)) {
            if(x===id) throw Error('non-call use of bind-exit '+id);
            return x;
        }
        if(is(x,'lambda') && x[1].includes(id)) return x;
        if(is(x,'%block') && x[1]===id) return x;
        if(inlineIteration(x)) {
            // The generated callback becomes a do body in this very
            // procedure. Only exits from the body cross the iterator.
            return x.map((v,i)=>i!==3?visit(v,inside,rewrite,depth):
                v[1].includes(id)?v:['lambda',v[1],...v.slice(2).map(y=>visit(y,inside,rewrite,depth+1))]);
        }
        if(is(x,id)) {
            if(x.length>2) throw Error('invalid bind-exit arity');
            uses++;
            captured ||= inside;
            const arg=x.length===1?U:visit(x[1],inside,rewrite,depth);
            if(rewrite) return host('Escape',id,arg);
            return [id,depth?host('CloseIterations',arg,String(depth)):arg];
        }
        const scope=inside||is(x,'lambda')||is(x,'let')&&typeof x[1]==='string';
        return x.map(v=>visit(v,scope,rewrite,depth));
    }
    const local=body.map(x=>visit(x,false,false));
    if(!uses) return block(body);
    if(!captured) return ['%block',id,...local];
    return host('Block',['lambda',[id],...body.map(x=>visit(x,false,true))]);
}
function protect(body,cleanup) {
    const handler=is(body,'with-handler')||is(body,'js-with-handler-no-unwind');
    const thunk=['lambda',[],...(handler?body.slice(2):[body]).map(lower)];
    const catcher=handler?lower(body[1]):'#f';
    if(!cleanup.length&&is(catcher,'lambda')&&catcher[1].length===1) {
        // The handler runs outside the protected extent. Keep it in
        // the caller so a lexical return there needs no dynamic target.
        return ['let',[['attempt',host('Attempt',thunk)]],
            ['if',['%js-exception?','attempt'],
                ['let',[[catcher[1][0],['%js-caught','attempt']]],...catcher.slice(2)],
                'attempt']];
    }
    return host('Protect',thunk,catcher,
        cleanup.length?['lambda',[],...cleanup.map(lower)]:'#f');
}
function globalField(owner,name) {
    if(name==='js-generator-prototype') return host('GeneratorPrototype');
    if(name==='js-generatorfunction-prototype') return host('GeneratorFunctionPrototype');
    if(name==='js-symbol-iterator') return host('IteratorSymbol');
    return get(lower(owner),name.slice(3).replace(/(?:^|-)(.)/g,(_,c)=>c.toUpperCase()));
}
// Keep receiver lookup before argument evaluation. The specialized
// operation is legal only if the actual method is still Object.keys.
function ownKeys([,owner,arg],count=false) {
    const original=intrinsic('native-keys',()=>host('Get',host('Get',globalVar,lit('Object')),lit('keys')));
    const fallback=host('Call','key-method','key-owner','key-arg');
    return ['let*',[['key-owner',lower(owner)],['key-method',get('key-owner','keys')],['key-arg',lower(arg)]],
        ['if',['eq?','key-method',original],host(count?'OwnKeyCount':'OwnKeys','key-arg'),
            count?host('Length',fallback):fallback]];
}
// Keep the guarded operation intact through symbolic loop analysis.
// An unpromoted call reads Math and sqrt before evaluating its argument.
let sqrtSites;
function sqrtCall(arg) {
    if(!sqrtSites) {
        const math=host('GlobalRead',globalVar,lit('Math')), fn=get('sqrt-owner','sqrt');
        const original=intrinsic('native-sqrt',()=>host('Get',host('Get',globalVar,lit('Math')),lit('sqrt')));
        sqrtSites={math,fn,original};
    }
    return ['%js-checked-sqrt',arg];
}
function expandSqrt(x) {
    if(!Array.isArray(x)) return x;
    if(!is(x,'%js-checked-sqrt')) return rewriteChildren(x,expandSqrt);
    const {math,fn,original}=sqrtSites;
    return ['let*',[['sqrt-owner',math],['sqrt-function',fn],['sqrt-argument',expandSqrt(x[1])]],
        ['if',['eq?','sqrt-function',original],host('Sqrt','sqrt-argument'),
            host('Call','sqrt-function','sqrt-owner','sqrt-argument')]];
}
// Hop emits a fresh lexical callback for every for-in. Bind its two
// formals inside the do so each iteration still gets distinct captured
// cells. Unlike for-of, for-in has no IteratorClose on abrupt exits.
function forIn(source,callback) {
    if(!is(callback,'lambda')||callback[1].length!==2)
        throw Error('invalid for-in body '+raw(callback).slice(0,120));
    const [,[item,global],...body]=callback;
    const table=intrinsic('enum-cache',()=>primitive('EnumCache'));
    const guard=intrinsic('array-guard',()=>host('ArrayGuard'));
    const keys=['%js-for-in-keys',String(ops.get('ForInKeys')*8+1),
        'enum-object',table,guard,'0','0','0'];
    const step=['%js-for-in-next',String(ops.get('ForInNext')*8+3),
        'enum-object','enum-source','enum-index','enum-tag','0','0'];
    return ['let*',[['enum-object',source],['enum-source',keys],
            ['enum-tag',['%js-for-in-tag','enum-object']],['enum-global',globalVar],
            ['enum-index','0'],['enum-name','#f']],
        ['do',[],[['begin',['set!','enum-name',step],['eq?','enum-name','#f']],U],
            ['if',['not',['eq?','enum-name',['%js-temporal']]],
                ['let',[[item,'enum-name'],[global,'enum-global']],...body]],
            ['set!','enum-index',['+','enum-index','1']]]];
}
function lower(x) {
    if(!x?.origin) return expression(x);
    const previous=origin;
    origin=x.origin;
    try { return expression(x); }
    finally { origin=previous; }
}
function expression(x) {
    if(typeof x==='string') return sym(x);
    if(!Array.isArray(x)) return literal(x);
    const [h,...a]=x;
    if(Array.isArray(h)) return x.map(lower);
    if(typeof h!=='string') throw Error('bad application '+JSON.stringify(x).slice(0,240));
    const head=h.replace(/::\w+$/,'');
    if(/^[*+-](?:fx|s32|u32)\/overflow$/.test(h))
        return host(({'+':'Add','-':'Sub','*':'Mul'})[h[0]],...a.map(lower));
    // Scheme's unary minus on exact zero has an exact zero result.
    // A JavaScript Number retains a zero sign even when it was stored
    // as a fixnum by Math.floor or another integer-producing operation.
    if(numeric.get(h)==='-'&&a.length===1) return host('Neg',lower(a[0]));
    if(numeric.has(h)) return [numeric.get(h),...a.map(lower)];
    if(Object.hasOwn(binary,h)) return host(binary[h],lower(a[0]),lower(a[1]));
    if(h==='js-host-method') return method(lower(a[0]),a[1].s,...a.slice(2).map(lower));
    if(h==='js-host-keys') return ownKeys(x);
    if((h==='js-array-length'||h==='js-get-length')&&is(a[0],'js-host-keys'))
        return ownKeys(a[0],true);
    if((h==='js-array-length'||h==='js-get-length')&&is(a[0],'js-ownkeys'))
        return host('OwnKeyCount',lower(a[0][1]));
    if(Object.hasOwn(unary,h)) return host(unary[h],lower(a[h==='js-array-construct-alloc'?1:0]));
    if(/^js-call\d+(-jsprocedure)?$/.test(h)) return host('Call',...a.slice(1).map(lower));
    if(/^js-new\d+$/.test(h)) return construct(...a.slice(1).map(lower));
    if(h.startsWith('js-jsstring-append')) return a.map(lower).reduce((l,r)=>host('Add',l,r));
    if(/^js-function-maybe-call\d+$/.test(h)) return method(lower(a[1]),'call',...a.slice(2,-1).map(lower));
    const m=/^js-(?:array|jsstring)-(?:maybe-)?(.+?)(-procedure)?$/.exec(h);
    if(m && Object.hasOwn(methods,m[1]) && a.at(-2)==='%this') {
        const params=a.slice(1,-2).map((v,i)=>i===0&&m[2]?procedure(v):lower(v));
        return method(lower(a[0]),methods[m[1]],...params);
    }
    switch(head) {
    case 'sin': case 'cos': case 'tan': case 'exp': case 'log':
        return method(get(globalVar,'Math'),head,lower(a[0]));
    case 'js-host-sqrt': return sqrtCall(lower(a[0]));
    case 'js-math-abs': case 'js-math-absfl':
        return method(get(globalVar,'Math'),'abs',lower(a[0]));
    case 'js-math-round': case 'js-math-roundfl':
        return method(get(globalVar,'Math'),'round',lower(a[0]));
    case 'js-math-ceil': case 'js-math-ceil-as-integer':
        return method(get(globalVar,'Math'),'ceil',lower(a[0]));
    case '/pow2fx': return ['quotient',lower(a[0]),String(2**Number(a[1].literal))];
    case 'js-cnst-table-ref': return constantRef(a[0].literal);
    case 'js-host-literal-object': return host('ObjectWithProto',host('ObjectPrototype'),'4');
    case 'js-host-null-object': return host('ObjectWithProto',N,'4');
    case 'js-object-literal-init!': return lower(a[0]);
    case 'js-object-literal-spread-assign!':
        return host('CopyDataProperties',lower(a[0]),lower(a[1]));
    case 'js-host-literal-prototype':
        return ['let',[['target',lower(a[0])],['prototype',lower(a[1])]],
            ['if',['or',['null?','prototype'],['%js-object?','prototype']],
                host('SetPrototype','target','prototype'),U]];
    case 'instantiateJsObject': return objectLiteral(a);
    case 'nodejs-module-namespace': return lower(a[0]);
    case 'js-host-dynamic-import':
        if(unit) unit.dynamic=true;
        return host('DynamicImport',String(unit?.id??0),lower(a[0]),lower(a[1]));
    case 'js-host-module-read': {
        const name=a[0][1]?.s;
        if(!unit?.imports.has(name)) throw Error('unresolved module reference '+name);
        return ['%module-read',unit.id,name];
    }
    case 'js-host-import': return host('ImportBinding',lower(a[0]),lower(a[1]));
    case 'js-host-descriptor': return method(lower(a[0]),'getOwnPropertyDescriptor',...a.slice(1).map(lower));
    case 'js-host-isfrozen': return method(lower(a[0]),'isFrozen',...a.slice(1).map(lower));
    case 'js-getprototypeof': return get(lower(a[0]),'__proto__');
    case 'js-object-proto': return host('ObjectPrototype');
    case 'js-host-with-get': return host('WithGet',...a.map(lower));
    case 'js-host-with-set': return host('WithSet',...a.map(lower));
    case 'js-host-with-has': return host('WithHas',lower(a[0]),lower(a[1]));
    case 'js-host-reference': {
        // Evaluate the key expression first, then require an object-
        // coercible base before invoking a user key conversion. Keep the
        // converted string or symbol in the reference for both operations.
        const base=lower(a[0]),key=lower(a[1]);
        return ['let',[['raw-key',key]],['if',['%js-object?','raw-key'],
            ['begin',host('ToObject',base),host('ToPropertyKey','raw-key')],'raw-key']];
    }
    case 'js-host-pattern-open':
        intrinsic('array-guard',()=>host('ArrayGuard'));
        return host('PatternOpen',lower(a[0]));
    case 'js-host-pattern-next': return host('PatternNext',lower(a[0]));
    case 'js-host-pattern-skip': return host('PatternSkip',lower(a[0]));
    case 'js-host-pattern-rest': return host('PatternRest',lower(a[0]));
    case 'js-host-pattern-close': return host('PatternClose',lower(a[0]));
    case 'js-host-pattern-key': return host('ToPropertyKey',lower(a[0]));
    case 'js-host-object-rest': return host('ObjectRest',lower(a[0]),argumentVector(a.slice(1).map(lower)));
    case 'js-host-require-object':
        // RequireObjectCoercible rejects null and undefined. Retain
        // primitives for accessors and the assignment expression result.
        return ['let',[['pattern-input',lower(a[0])]],['if',
            ['or',['eq?','pattern-input',U],['null?','pattern-input']],
            host('ToObject','pattern-input'),'pattern-input']];
    case 'js-bigint->jsbigint': return host('ToObject',lower(a[0]));
    case 'js-toobject': return host('ToObject',lower(a[1]));
    case 'js-toname': return host('ToPropertyKey',lower(a[0]));
    case 'js-resource-start': return host('ResourceStart');
    case 'js-resource-use': return host('ResourceUse',lower(a[0]),lower(a[1]),lower(a[2]));
    case 'js-resource-fail': return host('ResourceFail',lower(a[0]),lower(a[1]));
    case 'js-resource-step': return host('ResourceStep',lower(a[0]));
    case 'js-resource-pending': return host('ResourcePending',lower(a[0]));
    case 'js-resource-finish': return host('ResourceFinish',lower(a[0]));
    case 'js-host-infer-name': return host('InferName',lower(a[0]),lower(a[1]));
    case 'js-host-method-value': return host('MethodValue',lower(a[0]),lower(a[1]));
    case 'js-large-literal->jsobject': return constantTree(a[0][1]);
    case 'js-literal->jsobject': return host('ComputedObject',lower(a[0]),lower(a[1]));
    case 'cond-expand':
        if(a.length===2&&is(a[0],'bigloo-c')&&is(a[1],'else')) return block(a[1].slice(1).map(lower));
        break;
    // Both Hop representations use Scheme strings in the Coil ABI.
    case 'js-jsstring->string':
    case 'js-jsstring-toname-unsafe': case 'js-int32-tointeger': return lower(a[0]);
    case 'js-template-raw': return templateObject(a);
    case 'js-host-indirect-source': {
        const source=a[0]?.[1]?.s;
        if(typeof source!=='string') throw Error('invalid indirect eval source');
        const index=require('./sources.cjs').evalIndex(source,false);
        if(index&&a[1]===false) return U;
        return host('SourceFactory',lit('indirect'),lit(''),lit(source),index?scopedTemplates(a[1],true,index):'#f');
    }
    case 'js-host-eval-script': return host('EvalScript',lower(a[0]));
    case 'js-host-eval-source': return lower(a[1]);
    case 'js-host-eval-locals':
        return ['vector',...a.map(lower)];
    case 'js-host-eval-body':
        if(a.length>1&&typeof a[1]!=='boolean') throw Error('missing eval environment metadata');
        return ['vector',...a.slice(a.length===1?0:2).map(lower)];
    case 'js-host-eval-ref':
    case 'js-host-eval': {
        const ref=head==='js-host-eval-ref';
        const callee=ref?lower(a[1]):host('GlobalRead',globalVar,lit('eval'));
        const receiver=ref?lower(a[2]):U;
        const params=a.slice(ref?3:1);
        let env=params.at(-1);
        while(is(env,'let')||is(env,'let*')||is(env,'begin')) env=env.at(-1);
        const captures=is(env,'js-host-eval-locals')?params.pop():null;
        const fallback=(target,self,values)=>captures?
            host('EvalCaptured',target,self,lower(a[0]),lower(captures),...values):
            host('DirectEval',target,self,lower(a[0]),...values);
        let packet=params.at(-1);
        while(is(packet,'let')||is(packet,'let*')||is(packet,'begin')) packet=packet.at(-1);
        if(is(packet,'js-host-eval-source')) {
            const source=packet[1]?.[1]?.s;
            const body=packet[2];
            if(typeof source!=='string'||!is(body,'js-host-eval-body')) throw Error('invalid eval source guard');
            const index=require('./sources.cjs').evalIndex(source,a[0],+body[1]?.literal||0,body[2]);
            const marker=params.pop();
            const closure=index?scopedTemplates(marker,false,index):['vector','#f'];
            // Preserve the actual reads (including TDZ checks) and evaluate
            // every argument once, even when the callee has been replaced.
            const ids=params.map((_,i)=>'eval-input-'+i);
            const bindings=[['eval-target',callee],['eval-self',receiver],...params.map((x,i)=>[ids[i],lower(x)])];
            return ['let',bindings,
                ['if',host('StrictEqual',ids[0],lit(source)),
                    host('EvalAt','eval-target','eval-self',...ids,closure),
                    fallback('eval-target','eval-self',ids)]];
        }
        if(is(packet,'js-host-eval-body')) {
            const source=params[0]?.[1]?.s;
            if(typeof source!=='string') throw Error('non-literal direct eval source');
            // A parser extension must not turn a JS syntax error into
            // executable code. The ordinary registry defers that throw.
            const index=require('./sources.cjs').evalIndex(source,a[0],+packet[1]?.literal||0,packet[2]);
            if(index) {
                if(process.env.HOP_COIL_TRACE) console.error('lexical eval:',Math.max(0,packet.length-6),'variable declarations');
                return host('EvalAt',callee,receiver,...params.slice(0,-1).map(lower),scopedTemplates(params.at(-1),false,index));
            }
            params.pop();
        }
        return fallback(callee,receiver,params.map(lower));
    }
    case '%js-direct-eval':
        return host('DirectEval',host('GlobalRead',globalVar,lit('eval')),U,lower(a[1]),lower(a[0]));
    case 'js-new-target-pop!': return host('PopTarget');
    case 'js-new-target-push!': return host('PushTarget',lower(a[1]));
    case 'js-raise-type-error/loc': return host('TypeError',lower(a[2]),lower(a[3]));
    case 'js-function-maybe-prototype-get':
        if(same(a[0],a[1])) return get(lower(a[0]),'prototype');
        break;
    case 'js-host-subclass-prototype': return host('SubclassPrototype',lower(a[0]));
    case 'js-new-sans-construct-unsealed': return host('SubclassPrototype',lower(a[1]));
    case 'js-object-proto-set!': return host('SetPrototype',...a.map(lower));
    case 'js-make-class': return makeFunction(a,false,true);
    case 'js-host-super-get': return host('SuperGet',...a.map(lower));
    case 'js-host-super-put': return host('SuperPut',...a.map(lower));
    case 'js-class-parent': return host('ClassParent',lower(a[0]));
    case 'js-super-call': return host('SuperCall',...a.map(lower));
    case 'js-super-apply': return host('SuperApply',...a.map(lower));
    case 'js-init-this': return host('InitThis',...a.map(lower));
    case 'js-derived-result': return host('DerivedResult',...a.map(lower));
    case 'js-make-procedure': return makeFunction(a,true);
    case 'js-make-function': case 'js-make-function-strict': case 'js-make-function-strict-lazy':
        return makeFunction(a);
    case 'js-function-prototype-get': return get(lower(a[0]),'prototype');
    case 'js-object-function-instanceof?': case 'js-function-instanceof?': case 'js-instanceof?': return instanceOf(lower(a[1]),lower(a[2]));
    case 'js-function-maybe-apply': return host('Apply',...a.slice(1,4).map(lower));
    case 'js-function-maybe-apply-arguments': return host('Apply',lower(a[1]),lower(a[2]),lower(a[3]),lower(a[4]));
    case 'js-host-global-var':
        return host('DeclareVar',globalVar,lower(a[0]),'#f');
    case 'js-host-global-function':
        return host('Property',globalVar,lower(a[0]),lower(a[1]),'4');
    case 'js-define':
        // Lexical declarations live in the script's declarative record.
        // Only var and function declarations belong on the global object.
        if(a[1]==='global'&&is(a[3],'lambda')&&typeof a[3][2]==='string'&&a[3][2].startsWith('^')) return U;
        return host('Accessor',lower(a[1]),lower(a[2]),procedure(a[3]),procedure(a[4]),'4');
    case 'js-host-private-defaults': return host('PrivateDefaults',...a.map(lower));
    case 'js-host-private-ref': {
        // A lexical name has a fixed slot in the vector shared by this
        // evaluation of the class. Materialize its identity on first use.
        const [env,index,label,owner,isStatic]=a.map(lower);
        return ['or',['%vector-ref/u',env,index],host('PrivateName',env,index,label,owner,isStatic)];
    }
    case 'js-host-private-method': return host('PrivateMethod',...a.map(lower));
    case 'js-host-private-add': return host('PrivateAdd',...a.map(lower));
    case 'js-host-class-method':
        return host('Property',...a.map(lower),'2','#t');
    case 'js-host-class-field': return host('ClassField',...a.map(lower));
    case 'js-host-initialize': {
        const body=lower(a[0]), receiver=lower(a[1]);
        if(!is(body,'lambda')||body[1].length!==1)
            throw Error('invalid class initializer procedure');
        return ['let',[[body[1][0],receiver]],...body.slice(2)];
    }
    case 'js-bind!': return bind(a);
    case 'js-host-rest-vector': return host('ArrayFromVector',lower(a[0]),lower(a[1]));
    case 'js-arguments-vector-slice':
        return method(host('ArrayFromVector',lower(a[0])),'slice',lower(a[1]),lower(a[2]));
    case 'js-strict-arguments': return host('StrictArguments',lower(a[1]));
    case 'js-host-arguments-call': return host('Call',...a.map(lower));
    case 'js-sloppy-arguments': return host('Arguments',lower(a[1]));
    case 'js-arguments-define-own-property': {
        const fields=Object.fromEntries(a[2].slice(1));
        if(!fields.configurable||!fields.enumerable||!fields.get||!fields.set)
            throw Error('invalid argument map descriptor');
        return host('MapArgument',lower(a[0]),lower(a[1]),lower(fields.get),lower(fields.set));
    }
    case 'js-for-of': case 'js-array-for-of':
        return host('ForOf',lower(a[0]),lower(a[1]),globalVar,lower(a[2]));
    case 'js-jsobject->jsarray': return host('IteratorToArray',lower(a[0]),U);
    case 'js-array-concat0-empty': case 'js-array-maybe-concat0-empty': return method(host('ArrayOf'),'concat');
    case 'js-array-concat0-create': case 'js-array-maybe-concat0-create': return method(host('ArrayOf',lower(a[0])),'concat');
    case 'js-array-concat1-empty':
    case 'js-array-maybe-concat1-empty': return method(host('ArrayOf'),'concat',lower(a[0]));
    case 'js-array-concat1-create': case 'js-array-maybe-concat1-create': return method(host('ArrayOf',lower(a[0])),'concat',lower(a[1]));
    case 'js-ascii->jsstring': return lower(a[0]);
    case 'integer->string': case 'number->string':
        return a.length>1?method(lower(a[0]),'toString',lower(a[1])):host('ToString',lower(a[0]));
    case 'string-length': return host('Length',lower(a[0]));
    case 'string-ref': return ['char->integer',['%js-string-ref',...a.map(lower)]];
    case 'js-iterator-to-array': return host('IteratorToArray',lower(a[0]),lower(a[1]));
    case 'js-host-array-spread': {
        const parts=spreadParts(x);
        return parts.length===1?parts[0]:host('SpreadArray',...parts);
    }
    case 'js-host-construct-spread': return host('SpreadConstruct',lower(a[0]),...spreadParts(a[1]));
    case 'js-apply-array':
        if(is(a[3],'js-host-array-spread'))
            return spreadCall(lower(a[1]),lower(a[2]),spreadParts(a[3]));
        return host('Apply',lower(a[1]),lower(a[2]),lower(a[3]));
    case 'js-for-in': return forIn(lower(a[0]),lower(a[1]));
    case 'js-delete!': return host('Delete',...a.slice(0,3).map(lower));
    case 'js-make-let': return ['%js-temporal'];
    case 'js-host-const-write': return host('ConstWrite',lower(a[0]),lower(a[1]));
    case 'js-let-set!':
        return ['let',[['val',lower(a[1])]],host('CheckLet',lower(a[0])),['set!',lower(a[0]),'val']];
    case 'js-call-with-stack-vector': {
        const vector=lower(a[0]), body=lower(a[1]);
        if(is(body,'lambda')&&body[1].length===1)
            return ['let',[[body[1][0],vector]],...body.slice(2)];
        return [body,vector];
    }
    case 'js-call-with-stack-list': {
        const call=a[1][2];
        if(is(a[0],'list')&&is(call,'js-array-maybe-concat')&&call[2]===a[1][1][0])
            return method(lower(call[1]),'concat',...a[0].slice(1).map(lower));
        break;
    }
    case 'js-array-filter-map2-procedure': {
        const filter=method(lower(a[0]),'filter',procedure(a[1]),lower(a[3]));
        return method(filter,'map',procedure(a[2]),lower(a[3]));
    }
    case 'js-array-maybe-map-join':
        return method(method(lower(a[0]),'map',procedure(a[1]),lower(a[2])),'join',lower(a[3]));
    case 'js-array-prototype-maybe-slice1':
        return host('Call',get(get(get(globalVar,'Array'),'prototype'),'slice'),lower(a[0]),lower(a[1]));
    case 'js-host-stringify': return method(lower(a[0]),'stringify',...a.slice(1).map(lower));
    case 'js-json-stringify': return method(lower(a[0]),'stringify',...a.slice(1,4).map(lower));
    case 'js-object-prototype-tostring': return host('Call',get(host('ObjectPrototype'),'toString'),lower(a[0]));
    case 'js-date-utc0': case 'js-date-utc1': case 'js-date-utc2': case 'js-date-utc3':
    case 'js-date-utc4': case 'js-date-utc5': case 'js-date-utc6': case 'js-date-utc7':
        return method(get(globalVar,'Date'),'UTC',...a.slice(1).map(lower));
    case 'js-toflonum': return ['exact->inexact',host('ToNumber',lower(a[0]))];
    case 'js-new-proxy': case 'js-new-proxy/caches':
        return construct(get(globalVar,'Proxy'),...a.slice(1).filter(e=>!is(e,'js-pcache-ref')).map(lower));
    case 'js-new-promise': return construct(get(globalVar,'Promise'),lower(a[1]));
    case 'js-new-promise/procedure': return host('Construct',get(globalVar,'Promise'),procedure(a[1]));
    case 'js-new-date0': case 'js-new-date1': case 'js-new-date2': case 'js-new-date3':
    case 'js-new-date4': case 'js-new-date5': case 'js-new-date6': case 'js-new-date7':
        return construct(get(globalVar,'Date'),...a.slice(1).map(lower));
    case 'js-date-gettime': case 'js-date-maybe-gettime': return method(lower(a[0]),'getTime');
    case 'js-new-regexp1/cache': {
        const site=intrinsic('regexp-site-'+regexpSite++,()=>host('RegExpSite'));
        return ['%js-new-regexp',String(ops.get('NewRegExp')*8+3),get(globalVar,'RegExp'),lower(a[1]),site,'0','0','0'];
    }
    case 'js-regexp-prototype-exec': case 'js-regexp-prototype-maybe-exec':
        return method(lower(a[0]),'exec',lower(a[1]));
    case 'js-regexp-prototype-exec-as-bool': case 'js-regexp-prototype-maybe-exec-as-bool':
        return host('Truthy',method(lower(a[0]),'exec',lower(a[1])));
    case 'js-regexp-last-match': return get(get(globalVar,'RegExp'),'lastMatch');
    case 'js-regexp-left-context': return get(get(globalVar,'RegExp'),'leftContext');
    case 'js-regexp-right-context': return get(get(globalVar,'RegExp'),'rightContext');
    case 'js-regexp-test': case 'js-regexp-literal-test': return method(lower(a[0]),'test',lower(a[1]));
    case 'js-jsstring-replace-string': case 'js-jsstring-replace':
    case 'js-jsstring-maybe-replace': return method(lower(a[0]),'replace',lower(a[2]),lower(a[3]));
    case 'js-jsstring-replace-regexp': case 'js-jsstring-replace-regexp-string': return method(lower(a[0]),'replace',lower(a[1]),lower(a[4]));
    case 'js-jsstring-charat': return method(lower(a[0]),'charAt',lower(a[1]));
    case 'js-jsstring-codepointatu32': case 'js-jsstring-codepointat':
        return method(lower(a[0]),'codePointAt',lower(a[1]));
    case 'js-jsstring-charcodeatu32': case 'js-jsstring-charcodeat':
        return method(lower(a[0]),'charCodeAt',lower(a[1]));
    case 'fixnum->uint32':
        return a[0].literal ? String(Number(a[0].literal)>>>0) : ['modulo',lower(a[0]),'4294967296'];
    case 'js-jsstring-split': return method(lower(a[0]),'split',lower(a[1]),lower(a[2]));
    case 'js-jsstring-substring1': return method(lower(a[0]),'substring',lower(a[1]));
    case 'js-jsstring-substring': return method(lower(a[0]),'substring',lower(a[1]),lower(a[2]));
    case 'js-jsstring-substr': return method(lower(a[0]),'substr',...a.slice(1,-1).map(lower));
    case 'js-jsstring-slice': return method(lower(a[0]),'slice',lower(a[1]),lower(a[2]));
    case 'js-jsstring-trim': return method(lower(a[0]),'trim');
    case 'js-jsstring-touppercase': case 'js-jsstring-touppercase!':
        return method(lower(a[0]),'toUpperCase');
    case 'js-jsstring-tolowercase': case 'js-jsstring-tolowercase!':
        return method(lower(a[0]),'toLowerCase');
    case 'js-jsstring-fromcharcode': return method(get(globalVar,'String'),'fromCharCode',lower(a[0]));
    case 'js-jsstring-encodeuri': case 'js-jsstring-maybe-encodeuri':
        return globalCall('encodeURI',lower(a[0]));
    case 'js-jsstring-encodeuricomponent': case 'js-jsstring-maybe-encodeuricomponent':
        return globalCall('encodeURIComponent',lower(a[0]));
    case 'js-maybe-tofixed': return method(lower(a[0]),'toFixed',lower(a[1]));
    case 'js-map-has': return method(lower(a[0]),'has',lower(a[1]));
    case 'js-map-set': return method(lower(a[0]),'set',lower(a[1]),lower(a[2]));
    case 'js-host-async-function-prototype': return host('AsyncFunctionPrototype');
    case 'js-host-async-generator-function-prototype': return host('AsyncGeneratorFunctionPrototype');
    case 'js-host-async-generator-prototype': return host('ObjectWithProto',host('AsyncGeneratorPrototype'),'1');
    case 'js-make-generator': case 'js-host-async-generator': {
        const [slots,entry,proto]=a.slice(0,3).map(lower);
        const async=h==='js-host-async-generator';
        // Delegation and pending binding patterns need the runtime
        // resume path. A nested function owns its own entry marker.
        const direct=!find(a[1],x=>is(x,'js-generator-yield*')||is(x,'js-host-resume-patterns'));
        const create=body=>async?host('AsyncGenerator',slots,body,proto):
            host('Generator',slots,body,proto,direct?'#t':'#f');
        if(!find(entry,x=>is(x,'generator-entry'))) return create(entry);
        if(!is(entry,'lambda')||entry[1].length!==5||slots!=='0')
            throw Error('invalid generator parameter continuation');
        // Hop's CPS transform owns the lexical join between a default,
        // its skipped branch and the following parameters. Keep those
        // joins and allocate the generator only at the end of the
        // prologue. No JS iteration result or extra resume is involved.
        function start(x) {
            if(!Array.isArray(x)) return x;
            if(is(x,'generator-entry')) return create(x[1]);
            return x.map(start);
        }
        return ['let',entry[1].map((id,i)=>[id,i===4?globalVar:i===1?'#f':U]),
            ...entry.slice(2).map(start)];
    }
    case 'js-host-async-open': return host('AsyncIterOpen',lower(a[0]));
    case 'js-host-async-step': return host('AsyncIterStep',lower(a[0]));
    case 'js-host-async-read': return host('AsyncIterRead',lower(a[0]),lower(a[1]));
    case 'js-host-async-close': return host('AsyncIterClose',lower(a[0]));
    case 'js-host-check-step': return host('CheckIterResult',lower(a[0]));
    case 'js-host-resume-patterns': return host('ResumePatterns',lower(a[0]),lower(a[1]));
    case 'js-host-enumerate': return host('ForInCursor',lower(a[0]));
    case 'js-host-enumerate-step': return host('ForInNext',U,lower(a[0]),'0');
    case 'js-host-enumerate-more?': return ['not',['eq?',lower(a[0]),'#f']];
    case 'js-host-suspended-iterator': return host('SuspendedIterator',...a.map(lower));
    case 'js-host-suspended-step':
        intrinsic('iteration-stack',()=>host('IterationStack'));
        return host('SuspendedStep',lower(a[0]));
    case 'js-host-suspended-more?': return ['not',['eq?',lower(a[0]),['%js-temporal']]];
    case 'js-host-suspended-close': return host('SuspendedClose',...a.map(lower));
    case 'js-host-generator-return?': return ['eq?',lower(a[0]),'1'];
    case 'js-generator-yield': case 'js-generator-yield*': case 'js-host-generator-await':
        if(h==='js-generator-yield'&&is(a[2],'js-host-generator-entry'))
            return ['generator-entry',lower(a[4])];
        return host(h==='js-generator-yield'?'Yield':h==='js-generator-yield*'?'Delegate':'Await',
            ...a.slice(0,4).map(lower),a[4]==='js-generator-done'?U:lower(a[4]));
    case 'js-spawn': return host('Spawn',lower(a[0]),lower(a[1]));
    case 'js-generator-maybe-next': return method(lower(a[0]),'next',lower(a[1]));
    case 'js-generator-maybe-next0': return method(lower(a[0]),'next');
    case 'js-get-string': case 'js-string-ref': return lookup(lower(a[0]),lower(a[1]));
    case 'js-type-error1': case 'js-type-error2': case 'js-type-error':
        return host('Construct',get(globalVar,'TypeError'),...a.slice(0,-1).map(lower));
    case 'js-new': return construct(...a.slice(1).map(lower));
    case 'js-raise': case 'js-throw': return host('Throw',lower(a[0]));
    case 'with-handler': case 'js-with-handler-no-unwind': return protect(x,[]);
    case 'unwind-protect': return protect(a[0],a.slice(1));
    case 'bind-exit': return escapeBlock(sym(a[0][0]),a.slice(1).map(lower));
    case 'with-access':
        if(h==='with-access::JsGlobalObject')
            return ['let',a[1].map(k=>[sym(k),globalField(a[0],k)]),...a.slice(2).map(lower)];
        break;
    case 'copy-vector':
        if(is(a[0],'quote')&&a[0][1].v && a[0][1].v.length===+a[1].literal)
            return ['vector',...a[0][1].v.map(lower)];
        throw Error('unsupported copy-vector '+JSON.stringify(x).slice(0,160));
    case 'if':
        // Hop's two-entry instanceof cache guards a semantic fallback. Use
        // that fallback with our own shape system and prototype chain.
        if(is(a[0],'eq?')&&is(a[0][1],'js-pcache-cmap')&&a[1]===true&&
           is(a[2],'if')&&is(a[2][1],'eq?')&&is(a[2][1][1],'js-pcache-xmap')&&
           a[2][2]===false&&is(a[2][3],'if')) {
            const test=a[2][3][1];
            if(is(test,'js-object?')) return instanceOf(lower(test[1]),get(globalVar,'Object'));
            if(find(test,t=>is(t,'js-instanceof?')||is(t,'js-function-instanceof?')||
                is(t,'js-object-function-instanceof?'))) return lower(test);
        }
        return ['if',...a.map(lower)];
    case 'eq?':
        if(a.some(v=>is(v,'&'))) return host('StrictEqual',...a.map(lower));
        return ['eq?',...a.map(lower)];
    case 'define': return ['define',Array.isArray(a[0])?a[0].map(sym):sym(a[0]),...a.slice(1).map(lower)];
    case 'lambda': return ['lambda',a[0].map(sym),...a.slice(1).map(lower)];
    case 'labels': return ['letrec',a[0].map(([name,formals,...body])=>
        [sym(name),['lambda',formals.map(sym),...body.map(lower)]]),...a.slice(1).map(lower)];
    case 'let': case 'let*': case 'letrec': case 'letrec*': {
        const named=typeof a[0]==='string';
        // Hop can keep a receiver temporary around an inline sqrt. The
        // checked call already performs GetBindingValue(Math), so retain
        // exactly one read (observable for global accessors).
        if(h==='let'&&!named&&a.length===2&&a[0].length===1&&is(a[1],'js-host-sqrt')) {
            const [[id,value]]=a[0];
            if(is(value,'js-global-object-get-name')&&value[1]==='%scope'&&
               is(value[2],'&')&&value[2][1]?.s==='Math'&&
               !find(a[1],x=>x.includes(id))) return lower(a[1]);
        }
        if(named && !a[1].length) {
            const direct=loop(a[0],a.slice(2));
            if(direct) return direct;
        }
        const bindings=a[+named].map(([name,init])=>[sym(name),lower(init)]);
        return [h,...(named?[sym(a[0])]:[]),bindings,...a.slice(+named+1).map(lower)];
    }
    case 'when': case 'and': case 'or': case 'not': case 'set!':
    case 'null?': case 'pair?': case 'car': case 'cdr': case 'boolean?':
    case 'fixnum?': case 'flonum?': case 'exact->inexact': case 'vector': case 'vector-set!':
    case 'vector-length': case 'vector-ref': case 'make-vector': case 'list':
        return [h,...a.map(lower)];
    case 'case':
        // Hop lowers character switches to a Bigloo case. In our IR a
        // character literal and string-ref both denote a numeric code unit.
        return ['let',[['selector',lower(a[0])]],['cond',...a.slice(1).map(([keys,...body])=>[
            keys==='else'?'else':['or',...keys.map(v=>['eq?', 'selector',literal(v)])],...body.map(lower)])]];
    case 'cond': return ['cond',...a.map(([test,...body])=>[test==='else'?'else':lower(test),...body.map(lower)])];
    case 'begin': return block(a.map(lower));
    case 'fixnums?': return ['and',...a.map(v=>['fixnum?',lower(v)])];
    case 'uint32->fixnum': case 'int32->fixnum': return lower(a[0]);
    case 'fixnum->flonum': return ['exact->inexact',lower(a[0])];
    case 'flonum->fixnum': return ['exact',['truncate',lower(a[0])]];
    case 'js-undefined': return U;
    case 'js-null': return N;
    case 'js-undefined?': return ['eq?',lower(a[0]),U];
    case 'js-nullish':
        return ['let',[['val',lower(a[0])]],
            ['if',['or',['eq?','val',U],['null?','val']],lower(a[1]),'val']];
    case 'js-null-or-undefined?': return ['let',[['val',lower(a[0])]],['or',['eq?','val',U],['null?','val']]];
    case 'js-object-or-null?': return ['%js-type-object?',lower(a[0])];
    case '&': return lower(a[0]);
    case 'js-bigint-asintn': case 'js-bigint-asuintn':
        return method(get(globalVar,'BigInt'),h==='js-bigint-asintn'?'asIntN':'asUintN',lower(a[0]),lower(a[1]));
    case 'js-number-touint32': case 'js-touint32': return host('LShr',lower(a[0]),'0');
    case 'negs32': return host('ToInt32',host('Neg',lower(a[0])));
    case 'uint32->int32': return host('ToInt32',lower(a[0]));
    case 'bit-nots32': case 'bit-notjs': return host('BitNot',lower(a[0]));
    // Hop also emits js++ for ordinary + 1. Only a JS update
    // expression may choose a BigInt unit from the runtime operand.
    case 'js-host-inc': return host('Increment',lower(a[0]),'1');
    case 'js-host-dec': return host('Decrement',lower(a[0]),'1');
    case 'js-int53-inc': case 'js++': return host('Add',lower(a[0]),'1');
    case 'js-int53-dec': case 'js--': return host('Sub',lower(a[0]),'1');
    case 'bignum?': return ['%js-bigint?',lower(a[0])];
    case 'js-jsstring?': return ['%js-string?',lower(a[0])];
    case 'js-get/debug': case 'js-get': case 'js-array-ref': case 'js-array-noindex-ref':
    case 'js-array-fixnum-ref': case 'js-array-index-ref': case 'js-arguments-ref': case 'js-arguments-index-ref':
    {
        const read=lookup(lower(a[0]),lower(a[1]));
        if(x.readOrigin) read[1]=new Opcode(read[1],x.readOrigin);
        return read;
    }
    case 'js-global-object-get-name':
        // Hop passes #f for typeof on an unresolvable identifier.
        return a[2]===false?lookup(lower(a[0]),lower(a[1])):host('GlobalRead',lower(a[0]),lower(a[1]));
    case 'js-unresolved-put!':
        return host('GlobalWrite',...a.slice(0,4).map(lower));
    case 'js-array-length-set!': return assign(lower(a[0]),lit('length'),lower(a[1]),lower(a[2]));
    case 'js-array-index-set!': case 'js-array-fixnum-set!': case 'js-array-noindex-set!':
    case 'js-put!': case 'js-array-string-set!': case 'js-array-set!':
        return assign(...a.slice(0,4).map(lower));
    case 'js-array-reverse': return method(lower(a[0]),'reverse');
    case 'js-new-uint8array':
        return construct(get(globalVar,'Uint8Array'),lower(a[0]));
    case 'js-array-construct-alloc-init/length':
        return method(construct(get(globalVar,'Array'),lower(a[1])),'fill',lower(a[2]));
    case 'js-date-now': return host('Clock');
    case 'js-parsefloat': return globalCall('parseFloat',lower(a[0]));
    case 'js-parseint-string': return host('ParseInt',lower(a[0]),U);
    case 'js-parseint-string-uint32':
    case 'js-parseint': return host('ParseInt',lower(a[0]),lower(a[1]));
    case 'js-empty-vector->jsarray': return host('ArrayOf');
    case 'js-vector->sparse-jsarray':
        if(!is(a[0],'vector')) throw Error('expected an explicit sparse vector');
        // Array storage uses the private DEFAULT value as the hole marker.
        return host('ArrayOf',...a[0].slice(1).map(v=>is(v,'js-absent')?['%js-temporal']:lower(v)));
    case 'js-vector->jsarray':
        if(is(a[0],'vector')) return host('ArrayOf',...a[0].slice(1).map(lower));
        return host('ArrayFromVector',lower(a[0]));
    }
    if(h.startsWith('js-') || h.startsWith('instantiate') || h.startsWith('with-access'))
        throw Error('unsupported Hop Scheme expression '+JSON.stringify(x).slice(0,235));
    // Hop can call a lexically bound Scheme worker directly. Such a
    // call never passes through a JavaScript host opcode.
    const call=x.map(lower);
    return x.origin?['%source-at',locationVector(x.origin),call]:call;
}

// BigInt arithmetic uses the Scheme numeric tower. The host implements
// JS coercions and exceptions before entering this ordinary AOT procedure.
function integerProcedure() {
    const binary={Add:'+',Sub:'-',Mul:'*',Div:'quotient',Mod:'remainder',Pow:'expt',
        And:'%bit-and',Or:'%bit-ior',Xor:'%bit-xor',Shl:'%ash',Less:'<',LessEq:'<=',
        Greater:'>',GreaterEq:'>=',Equal:'=',ToString:'%number->string',ToBigInt:'%string->number'};
    const cases=Object.entries(binary).map(([key,fn])=>[key,[fn,'left','right']]);
    cases.push(['Neg',['-','0','left']],['BitNot',['%bit-not','left']],
        ['ToNumber',['inexact','left']],['BigInt',['exact','left']],
        ['Shr',['%ash','left',['-','0','right']]]);
    return ['lambda',['operation','left','right'],['cond',
        ...cases.map(([key,expr])=>[['=','operation',String(ops.get(key))],expr]),
        ['else',['error','"invalid integer operation"','operation']]]];
}
function program(forms,linked) {
    const worker=find(forms,x=>is(x,'js-worker-push!') && x[2]?.s==='nodejs-toplevel');
    // Components have neither a static require nor an export
    // vector. The bootstrap's nodejs-eval identifies the worker scope
    // independently of which extern declarations survive tree shaking.
    const scope=find(worker,x=>is(x,'letrec*')&&
        x.slice(2).some(d=>is(d,'begin')&&is(d[1],'nodejs-eval')));
    const body=scope?.at(-1);
    if(!is(body,'let') || body[1].length) throw Error('unsupported Hop worker prologue');
    const statements=body.slice(2);
    const marker=statements.findIndex(x=>is(x,'js-host-module-environment'));
    if(linked&&!linked.script&&marker<0) throw Error('missing Hopc module environment in '+linked.url);
    if(linked) {
        const names=new Set(['%import-meta']);
        for(const stmt of statements) if(is(stmt,'define')) {
            const id=Array.isArray(stmt[1])?stmt[1][0]:stmt[1];
            names.add(id.replace(/::\w+$/,''));
        }
        unit=Object.assign(linked,{names,imports:new Map(linked.bindings)});
        templateSites=new Map();
    }
    const prefix=unit?'m'+unit.id+'-':'';
    constantPrefix=prefix+'constant-';
    const realm=component && component!=='base' ? host('Global') :
        host('Init',['list->vector',['command-line']],integerProcedure());
    const out=[['define',globalVar,realm],
        ['define',sym('%scope'),globalVar],['define',sym('global'),globalVar],
        ['define',sym('this'),host('Object','0')],['define',sym('%evars'),['vector',U]]];
    for(const form of forms) if(is(form,'declare-tls')&&form[1].startsWith('!')&&!unit?.names.has(form[1]))
        out.push(['define',sym(form[1]),get(globalVar,form[1].slice(1))]);
    for (const [name] of scope[1]) {
        if(name.startsWith('!')&&!unit?.names.has(name)) out.push(['define',sym(name),name==='!exports'?
            get(get(globalVar,'module'),'exports'):get(globalVar,name.slice(1))]);
    }
    // Static imports are evaluated once, in module order, before any
    // user statements. Keep the worker's module variables for namespace
    // imports and validate every named binding at linkage.
    for(const form of scope.slice(2)) {
        if(!is(form,'define')||!is(form[2],'nodejs-import-module')) continue;
        const source=form[2][4];
        if(!source?.s) throw Error('bundle relative imports before AOT compilation');
        out.push(['define',sym(form[1]),host('ImportModule',lit(source.s))]);
    }
    if(find(body,x=>x.includes('%require'))) out.push(['define',sym('%require'),get(globalVar,'require')]);
    if(find(body,x=>x.includes('%import-meta'))) {
        const url=unit?.url??require('node:url').pathToFileURL(process.argv[3]||'main.js').href;
        out.push(['define',sym('%import-meta'),host('ImportMeta',lit(url))]);
    }
    function addConstants(input) {
        const constants=find(input,x=>is(x,'js-constant-init'))?.[2]?.v ?? [];
        constants.forEach((entry,i)=>{
            if([1,3,4,5].includes(+entry.v[0].literal)) regexpTemplates.add(constantName(i));
        });
        // Hop computes shapes before emitting Scheme. A shape can become
        // dead when a literal takes a different path (e.g. private slots).
        // Only referenced entries and their transitive dependencies need
        // native storage. Preserve the original initialization order.
        const live=new Set();
        find(input,node=>{
            if(is(node,'js-cnst-table-ref')) live.add(+node[1].literal);
            return false;
        });
        for(const i of live) {
            const [tag,shape,values]=constants[i].v;
            if(+tag.literal!==8) continue;
            live.add(+shape.literal);
            for(const {v:[type,value]} of values.v)
                if(+type.literal===0) live.add(+value.literal);
        }
        constants.forEach((entry,i)=>{
            if(live.has(i)) out.push(['define',constantName(i),constant(entry)]);
        });
    }
    const dynamic=require('./sources.cjs')(body,find,forms,component);
    if(dynamic) {
        constantPrefix=prefix+'source-constant-';
        if(dynamic.forms) {
            sourceFor=functionText.index(dynamic.source);
            // The generated module can use builtins absent from the
            // enclosing program. Its constant indices are local too.
            const names=new Set(out.map(x=>x[1]));
            const globals=dynamic.scope[1].map(x=>x[0]).concat(dynamic.forms
                .filter(x=>is(x,'declare-tls')).map(x=>x[1]));
            for(const id of globals) if(id.startsWith('!')&&!names.has(sym(id))) {
                names.add(sym(id));
                out.push(['define',sym(id),get(globalVar,id.slice(1))]);
            }
            addConstants(dynamic.forms);
        }
        for(const {type,params,body,syntax,expression} of dynamic.table) {
            out.push(host('SourceFactory',lit(type),lit(params),lit(body),syntax?'#f':scopedTemplates(expression,true)));
        }
        constantPrefix=prefix+'constant-';
    }
    sourceFor=unit?functionText.index(fs.readFileSync(unit.file,'utf8'),unit.ranges):process.argv[3]?functionText.index(fs.readFileSync(process.argv[3],'utf8'),
        process.argv[4]?JSON.parse(fs.readFileSync(process.argv[4],'utf8')):undefined):undefined;
    addConstants(forms);
    function translate(forms) {
        return require('./selectors.cjs')(forms.map(lower),
            {ops,methodsByRead,sites,host,intrinsic,globalVar,lit,find});
    }
    if(linked?.script) {
        linked.body=translate(statements);
    } else if(linked) {
        linked.declarations=translate(statements.slice(0,marker));
        const reads=statements[marker].slice(1).map(lower);
        if(reads.length!==linked.locals.length) throw Error('invalid module binding count');
        linked.reads=new Map(linked.locals.map((name,i)=>[name,reads[i]]));
        linked.body=translate(statements.slice(marker+1));
    }
    const main=linked?[]:translate(statements);
    const templates=[...templateSites.values()].map(([name,value])=>['define',name,value]);
    unit=undefined;
    return {out:[...out,...templates],main};
}
function assemble({out,main}) {
    const originals=[...intrinsics].map(([id,value])=>['define',id,value]);
    const forms=[out[0],...originals,...sites,...out.slice(1),...main];
    if(!component || component==='last') forms.push(host('DrainJobs'));
    return forms;
}
function readForms(file) {
    const meta=process.argv[4]+'.locations';
    const points=component&&fs.existsSync(meta)?new Map(JSON.parse(fs.readFileSync(meta,'utf8'))):null;
    return fs.readFileSync(file,'utf8').trim().split('\n').map(s=>{
        const form=JSON.parse(s);
        return component?annotate(form,points):form;
    });
}
function linkModules(graph) {
    const out=[],seen=new Set(),main=[],hosts=new Map();
    const byId=new Map(graph.map(m=>[m.id,m]));
    const namespace=i=>'module-namespace-'+i;
    for(const m of graph) {
        if(m.host) continue;
        if(m.data!==undefined) {
            const id='module-value-'+m.id;
            const source=lit(m.data);
            m.reads=new Map([['default',id]]);
            m.declarations=[['define',id,m.kind==='json'?host('ParseJsonModule',source):source]];
            m.body=[];
            continue;
        }
        for(const form of program(readForms(m.forms),m).out) {
            if(is(form,'define')) {
                if(seen.has(form[1])) continue;
                seen.add(form[1]);
            }
            out.push(form);
        }
    }
    // Import reads are the exporting Scheme expression, including its
    // temporal check. This preserves the same binding through alias chains.
    function binding({module:i,name}) {
        if(name===null) return namespace(i);
        const m=byId.get(i);
        if(m.host) {
            const key=JSON.stringify([i,name]);
            if(!hosts.has(key)) {
                const id='host-export-'+hosts.size;
                hosts.set(key,id);
                main.push(['define',id,host('ImportBinding',namespace(i),lit(name))]);
            }
            return hosts.get(key);
        }
        if(!m.reads.has(name)) throw Error('missing linked binding '+name+' in '+m.url);
        return m.reads.get(name);
    }
    function substitute(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'%module-read')) return binding(byId.get(x[1]).imports.get(x[2]));
        return x.map(substitute);
    }
    for(const m of graph) if(!m.script) main.push(['define',namespace(m.id),m.host?
        host('ImportModule',lit(m.url)):host('ModuleNamespace',String(m.namespace.length))]);
    for(const m of graph) {
        if(m.host||m.script) continue;
        for(const [,target] of m.bindings) binding(target);
        main.push(...m.declarations.map(substitute));
        for(const [key,target] of m.namespace) {
            const getter=host('Function',['lambda',['receiver'],binding(target)],'0',functionInfo(lit('')),'8');
            main.push(host('ModuleExport',namespace(m.id),lit(key),getter));
        }
        main.push(host('ModuleSeal',namespace(m.id)));
    }
    if(graph.some(m=>m.async||m.dynamic||m.requests?.length)) {
        // Without suspension the postorder is fixed. Otherwise register
        // bodies independently so awaiting one subtree does not stall its
        // siblings, and a repeated import shares the original completion.
        for(const m of graph) {
            if(m.host||m.prelude) continue;
            const body=m.body.map(substitute);
            if(!m.async) body.push(U);
            const run=m.script?U:host('Function',['lambda',['receiver'],...body],'0',functionInfo(lit('')),'8');
            main.push(host('ModuleRecord',String(m.id),m.script?U:namespace(m.id),run,m.async?'#t':'#f',
                ['vector',...m.deps.filter(id=>!byId.get(id).host).map(String)],
                ['vector',...m.requests.flatMap(([key,target])=>[lit(key),typeof target==='number'?
                    String(target):['vector',lit(target.kind),lit(target.message)]])]));

        }
        for(const m of graph) if(m.script) main.push(...m.body);
        if(!graph[0].script) main.push(host('EvaluateModule','0'));
        return {out,main};
    }
    const evaluated=new Set();
    function visit(m) {
        if(m.host||evaluated.has(m)) return;
        evaluated.add(m);
        for(const dep of m.deps) visit(byId.get(dep));
        main.push(...m.body.map(substitute));
    }
    for(const m of graph) if(m.script) main.push(...m.body);
    visit(graph[0]);
    return {out,main};
}

function inlineIteration(p) {
    return is(p,'%host')&&+p[1]===ops.get('ForOf')*8+4&&is(p[3],'lambda')&&p[3][1].length===2;
}
// Inline the Scheme callback after classifying lexical exits. The depth
// of each exit across a loop body is recorded by escapeBlock above.
function expandIteration(x) {
    if(!Array.isArray(x)) return x;
    const p=rewriteChildren(x,expandIteration);
    if(!inlineIteration(p)) return p;
    const [, ,items,[, [item,global], ...body],thisArg,close]=p;
    const open=['%js-open-iterator',String(ops.get('OpenIterator')*8+2),
        items,close,'array-guard','iteration-stack','0','0'];
    const step=['%js-iterator-step',String(ops.get('IteratorStep')*8+1),
        'cursor','iteration-stack','code-units','0','0','0'];
    return ['let',[['cursor',open],['loop-this',thisArg],['current-item','#f']],
        ['if','cursor',
            ['do',[],[['begin',['set!','current-item',step],
                ['eq?','current-item',['%js-temporal']]],U],
                ['let',[[item,'current-item'],[global,'loop-this']],...body]],U]];
}

// A private cursor owns the result of a captured built-in next. The
// first step enters the runtime normally. A matching suspended Scheme
// continuation then uses the usual closure ABI, including its fifth
// global-object argument. Keep the ordinary step on every failed guard.
function directResumes(forms) {
    if(!find(forms,x=>is(x,'%host')&&+x[1]===ops.get('Generator')*8+4&&x[5]==='#t')) return forms;
    let count=0;
    function expand(x) {
        if(!Array.isArray(x)) return x;
        const p=rewriteChildren(x,expand);
        const suspended=is(p,'%host')&&+p[1]===ops.get('SuspendedStep')*8+1;
        if(!suspended&&!is(p,'%js-iterator-step')) return p;
        ++count;
        const cursor='resume-cursor',step='resume-step',stack='iteration-stack';
        return ['let',[[cursor,p[2]]],
            ['let',[[step,['%js-generator-enter',cursor,stack]]],
                ['if',step,
                    ['begin',[step,U,'#f',['%js-generator-object',cursor],
                        ['%js-generator-result',cursor],globalVar],
                        ['%js-generator-leave',cursor,stack,suspended?'#t':'#f']],
                    [p[0],p[1],cursor,...p.slice(3)]]]];
    }
    const result=forms.map(expand);
    if(count&&process.env.HOP_COIL_TRACE) console.error('direct generator resumes:',count);
    return result;
}

// Reject unbound Hop names even when they occur on cold or unreachable paths.
// All user bindings have the h prefix. Hygienic temporaries never do.
function validate(forms) {
    const free=new Set();
    function body(xs,parent,bind=[]) {
        const env=Object.create(parent);
        for(const id of bind) env[id]=true;
        for(const x of xs) if(is(x,'define')) env[Array.isArray(x[1])?x[1][0]:x[1]]=true;
        for(const x of xs) visit(x,env);
    }
    function visit(x,env) {
        if(!Array.isArray(x)) {
            if(typeof x==='string' && x.startsWith('h') && !env[x]) free.add(x);
            return;
        }
        if(is(x,'define')) return body(x.slice(2),env,Array.isArray(x[1])?x[1].slice(1):[]);
        if(is(x,'lambda')) return body(x.slice(2),env,x[1]);
        if(is(x,'%block')) return body(x.slice(2),env,[x[1]]);
        if(['let','let*','letrec','letrec*'].includes(x[0])) {
            const n=typeof x[1]==='string'?2:1;
            const inner=Object.create(env);
            if(x[0].startsWith('letrec')) for(const [id] of x[n]) inner[id]=true;
            for(const [id,init] of x[n]) {
                visit(init,x[0]==='let'?env:inner);
                inner[id]=true;
            }
            if(n===2) inner[x[1]]=true;
            return body(x.slice(n+1),inner);
        }
        for(const v of x) visit(v,env);
    }
    body(forms,null);
    const unescape=id=>id.slice(1).replace(/_([\da-f]+)_/g,(_,n)=>String.fromCodePoint(parseInt(n,16)));
    if(free.size) throw Error('unbound Hop bindings '+[...free].map(unescape).join(', '));
}

// Bigloo has separate array and generic reads, and separate typed and
// untyped arithmetic. Once lowered, some of these alternatives are the
// same Scheme expression. Share them without duplicating any effects.
function same(x,y) {
    return x===y||Array.isArray(x)&&Array.isArray(y)&&x.length===y.length&&x.every((v,i)=>same(v,y[i]));
}
const simplePredicates=new Set(['fixnum?','flonum?','number?','string?','%js-string?','boolean?','null?','pair?',
    '%js-nonnull-object?','%js-type-object?','%js-array?','%js-object?','%js-function?','%js-symbol?']);
function pure(x) {
    if(!Array.isArray(x)) return true;
    if(is(x,'and')||is(x,'or')||is(x,'not')) return x.slice(1).every(pure);
    if(simplePredicates.has(x[0])) return pure(x[1]);
    return is(x,'%js-truthy') && pure(x[2]);
}
function simplify(node) {
    if(!Array.isArray(node)||node===U) return node;
    const x=rewriteChildren(node,simplify);
    if(is(x,'%js-strict-equal')&&typeof x[2]==='string'&&x[2]===x[3])
        return ['%js-reflexive?',x[2]];
    if(is(x,'if')&&x.length===4) {
        if(same(x[2],x[3])) return pure(x[1])?x[2]:block([x[1],x[2]]);
        if(is(x[1],'not')) return ['if',x[1][1],x[3],x[2]];
    }
    if((is(x,'or')||is(x,'and'))&&x.length===3&&same(x[1],x[2])&&pure(x[1])) return x[1];
    if(is(x,'and')) {
        const all=x.slice(1).flatMap(v=>is(v,'and')?v.slice(1):[v]);
        if(all.every(pure)) {
            const objects=new Set(all.filter(v=>is(v,'%js-type-object?')&&typeof v[1]==='string').map(v=>v[1]));
            const nonNull=new Set(all.filter(v=>is(v,'%js-truthy')&&objects.has(v[2])).map(v=>v[2]));
            if(nonNull.size) return ['and',...all.filter(v=>!is(v,'%js-truthy')||!nonNull.has(v[2]))
                .map(v=>is(v,'%js-type-object?')&&nonNull.has(v[1])?['%js-nonnull-object?',v[1]]:v)];
        }
        return ['and',...all];
    }
    return x;
}

// Scheme primitives with an internal metadata operand can omit its
// dynamic type check. Enforce the layout and dominance contract here,
// after all rewrites. No such operand can come from a JS expression.
function verifyCaches(forms) {
    const contracts=new Map([
        ['%js-descriptor',[7,'DescriptorLayout']],['%js-copy-record',[3,'RecordLayout']],['%js-define-name',[3,'Key']],
        ['%js-global-read',[3,'Key']],['%js-global-write',[3,'Key']],['%js-probe-global',[2,'Key']],['%js-probe-name',[2,'Key']],
        ['%js-initial-shape',[1,'InitialShape']],['%js-probe-method',[2,'Key']],['%js-cached-worker',[2,'Key']],
        ['%js-new-regexp',[4,'RegExpSite']],['%js-reject-pattern',[3,'RegExpGuard']],['%js-reject-prefixes',[4,'PrefixPlan']],
        ['%js-default-species?',[2,'ArrayGuard']],
        ['%js-default-instance?',[2,'InstanceGuard']],['%js-inherits',[4,'Key']],
        ['%js-exec-member',[5,'RegExpGuard']],['%js-regexp-exec',[5,'RegExpGuard']],['%js-regexp-test',[5,'RegExpGuard']],['%js-regexp-search',[5,'RegExpGuard']],
        ['%js-original-string-method',[5,'StringGuard']],['%js-field-unit',[7,'StringGuard']],
        ['%js-enter-layout',[3,'FieldCache']],['%js-field-read',[3,'Key']],['%js-field-write',[3,'Key']],
        ['%js-try-field',[3,'Key']],['%js-check-string-method',[3,'Key']],
        ['%js-probe-member',[3,'MemberCache']],['%js-try-push',[4,'ArrayGuard']],
        ['%js-get-member',[4,'MemberCache']],['%js-string-method',[3,'Key']],
        ['%js-read-path',[3,'PathCache']],['%js-put-length',[3,'Key']],['%js-put-name',[3,'Key']],['%js-get-name',[3,'Key']],['%js-method',[3,'Key']],
        ['%js-get-enumerated',[6,'EnumCache']],['%js-has-enumerated',[6,'EnumCache']],
        ['%js-for-in-keys',[3,'EnumCache']],
        ['%js-key-vector',[3,'EnumCache']],['%js-keys',[3,'EnumCache']],['%js-key-count',[3,'EnumCache']],
        ['%js-delete',[5,'LookupCache']],['%js-try-own',[3,'LookupCache']],['%js-in',[4,'LookupCache']],['%js-has-own',[4,'LookupCache']],['%js-get',[4,'LookupCache']],
        ['%js-append-spread',[6,'ArrayGuard']],['%js-append-item',[6,'ArrayGuard']],['%js-append-pair',[6,'ArrayGuard']],
        ['%js-generator-enter',[2,'IterationStack']],['%js-generator-leave',[2,'IterationStack']],
        ['%js-plain-pattern?',[1,'ArrayGuard']],
        ['%js-open-iterator',[4,'ArrayGuard']],['%js-iterator-step',[3,'IterationStack']],
        ['%js-close-iterator',[4,'IterationStack']],
        ['%js-iterator-array',[4,'ArrayGuard']],['%js-spread-length',[2,'ArrayGuard']],
        ['%js-spread-first',[2,'ArrayGuard']],['%js-probe-shape',[3,'PrefixShape']],
        ['%js-filled-array',[4,'ArrayGuard']],['%js-output',[4,'ArrayGuard']],['%js-elements',[2,'ArrayGuard']],['%js-push-one',[5,'ArrayGuard']],['%js-push',[6,'ArrayGuard']],['%js-put',[6,'ArrayGuard']]
    ]);
    const metadata=new Map(), layouts=new Map(), prefixPlans=new Map(), active=new Map(), assigned=new Set();
    function writes(x) {
        if(!Array.isArray(x)) return;
        if(is(x,'set!')) assigned.add(x[1]);
        x.forEach(writes);
    }
    forms.forEach(writes);
    const projections=new Map();
    const readLayout=v=>is(v,'%host')&&(+v[1]>>3)===ops.get('ReadLayout');
    const readSlot=(plan,i)=>typeof i==='string'&&Number.isInteger(+i)&&+i>=2&&+i<projections.get(plan);
    function check(x) {
        if(!Array.isArray(x)) return;
        // Only the successful arm of an immutable ReadLayout binding
        // can use its slot map. No metadata is ever supplied by JS.
        if(is(x,'let')&&Array.isArray(x[1])&&x[1].length===1&&readLayout(x[1][0][1])) {
            const [[id,init]]=x[1], fields=init[3], getters=init[4], choice=x[2];
            const attempt=choice?.[1];
            if(x.length!==3||assigned.has(id)||projections.has(id)||!is(fields,'vector')||
               fields.length<2||fields.length>33||!fields.slice(1).every(k=>metadata.get(k)==='Key')||
               !is(getters,'vector')||getters.length%2!==1||
               !getters.slice(1).every((v,i)=>i%2?typeof v==='string'&&/^-\d+$/.test(v):metadata.get(v)==='Key')||
               !is(choice,'or')||choice.length!==3||!is(attempt,'and')||attempt.length!==3||attempt[1]!==id)
                throw Error('invalid recursive read layout');
            const n=+init[1]&7;
            if(n!==3&&(n!==5||metadata.get(init[5])!=='Key'||typeof init[6]!=='string'))
                throw Error('invalid recursive method identity');
            check(init[2]);
            projections.set(id,fields.length+1);
            check(attempt[2]);
            projections.delete(id);
            check(choice[2]);
            return;
        }
        if(is(x,'if')&&is(x[1],'%js-projection?')) {
            const [,receiver,plan]=x[1], group=x[2];
            if(x.length!==4||typeof receiver!=='string'||!is(group,'let')||!Array.isArray(group[1]))
                throw Error('invalid projection test');
            // Parallel let initializers read only the checked receiver.
            // Nothing may call, rebind or store between this test and
            // the last unchecked field read.
            for(const [,load] of group[1])
                if(!is(load,'%js-projected-field/u')||load.length!==4||load[1]!==receiver||
                   load[2]!==plan||!readSlot(plan,load[3])) throw Error('invalid field projection');
            group.slice(2).forEach(check);
            check(x[3]);
            return;
        }
        if(is(x,'%js-projection?')||is(x,'%js-projected-field/u')||readLayout(x)||
           (is(x,'%js-read-projection')&&!readSlot(x[2],x[3])))
            throw Error('unverified field projection');
        // Field offsets are safe only under the corresponding lexical
        // receiver test. Its result must dominate each use of the slot.
        if(is(x,'let')&&Array.isArray(x[1])&&x[1].some(b=>is(b[1],'%js-enter-layout'))) {
            check(x[1]);
            for(const [id,probe] of x[1]) {
                if(!is(probe,'%js-enter-layout')||active.has(id)||assigned.has(id)||
                   typeof probe[2]!=='string'||assigned.has(probe[2])) throw Error('invalid layout probe');
                active.set(id,probe);
            }
            x.slice(2).forEach(check);
            for(const [id] of x[1]) active.delete(id);
            return;
        }
        if(is(x,'%js-field-read')||is(x,'%js-field-write')) {
            const write=is(x,'%js-field-write');
            const probe=active.get(x[write?7:5]), spec=probe&&layouts.get(probe[3]);
            const i=Number(x[write?6:4]);
            if(!probe||probe[2]!==x[2]||!spec||!Number.isInteger(i)||i<0||
               spec.get(x[3])!==(write?-1-i:i))
                throw Error('invalid shared field access '+raw(x).slice(0,150));
        }
        if(is(x,'%js-commit-fields')) {
            const probe=active.get(x[2]), spec=probe&&layouts.get(probe[3]), count=+x[3];
            const slots=new Set(spec?.values());
            if(!probe||probe[2]!==x[1]||!spec||!Number.isInteger(count)||count<1||count>6||
               x.length!==16||typeof x[3]!=='string') throw Error('invalid field group');
            for(let j=0;j<count;j++) {
                const index=x[4+2*j];
                if(typeof index!=='string'||!Number.isInteger(+index)||+index<0||!slots.has(-1-index))
                    throw Error('invalid committed offset '+index);
            }
        }
        // There must be no intervening call, store to the receiver, or
        // lexical rebinding between this test and the raw inline reads.
        if(is(x,'if')&&is(x[1],'%js-inline-layout?')) {
            const [,receiver,tag]=x[1], probe=active.get(tag);
            const slots=new Set(layouts.get(probe?.[3])?.values());
            if(!probe||probe[2]!==receiver||x.length!==4||!is(x[2],'begin'))
                throw Error('invalid inline layout check');
            for(const assign of x[2].slice(1)) {
                const read=assign[2], i=+read?.[2];
                if(!is(assign,'set!')||assign.length!==3||typeof assign[1]!=='string'||
                   metadata.has(assign[1])||!is(read,'%js-inline-field/u')||
                   read.length!==3||read[1]!==receiver||typeof read[2]!=='string'||
                   !Number.isInteger(i)||i<0||(!slots.has(i)&&!slots.has(-1-i)))
                    throw Error('invalid inline field batch');
            }
            check(x[3]);
            return;
        }
        if(is(x,'%js-inline-field/u')||is(x,'%js-inline-layout?'))
            throw Error('unguarded inline field load');
        if(is(x,'%js-scan-field')) {
            const probe=active.get(x[2]), spec=probe&&layouts.get(probe[3]), i=+x[3];
            if(!probe||probe[2]!==x[1]||!spec||!Number.isInteger(i)||i<0||
               ![...spec.values()].some(v=>v===i||v===-1-i))
                throw Error('invalid scan field '+raw(x));
        }
        if(is(x,'%js-step-field')||is(x,'%js-field-unit')) {
            const unit=is(x,'%js-field-unit'), probe=active.get(x[2]);
            const spec=probe&&layouts.get(probe[3]);
            const offsets=new Set(spec?.values());
            const valid=(n,write)=>Number.isInteger(n)&&n>=0&&
                (offsets.has(-1-n)||(!write&&offsets.has(n)));
            const delta=+x[unit?6:4];
            if(!probe||probe[2]!==x[1]||!spec||!Number.isInteger(delta)||Math.abs(delta)>1024||
               !valid(+x[3],!unit)||(unit&&(!valid(+x[4],delta!==0)||!Number.isInteger(+x[5])||
               Math.abs(+x[5])>1024||x.length!==8)))
                throw Error('invalid combined field operation '+raw(x));
        }
        const contract=contracts.get(x[0]);
        if(contract) {
            const [index,kind]=contract;
            if(metadata.get(x[index])!==kind) throw Error('bad '+kind+' operand in '+raw(x).slice(0,160));
        }
        if(is(x,'%js-original-string-method')&&metadata.get(x[3])!=='Key') throw Error('missing string method key');
        if(is(x,'%js-for-in-keys')&&metadata.get(x[4])!=='ArrayGuard') throw Error('missing array guard');
        if(is(x,'%js-exec-member')&&metadata.get(x[4])!=='Key') throw Error('missing exec method key');
        if(is(x,'%js-reject-prefixes')) {
            const [depth,count]=prefixPlans.get(x[4]);
            const layout=Number(x[6]);
            if(metadata.get(x[5])!=='RegExpGuard'||!Number.isInteger(layout)||
               Math.floor(layout/2)!==depth||depth<=layout%2||Number(x[7])!==count)
                throw Error('invalid method filter');
        }
        if(is(x,'%js-iterator-step')&&metadata.get(x[4])!=='CodeUnits') throw Error('missing iterator unit table');
        if(is(x,'%js-open-iterator')&&metadata.get(x[5])!=='IterationStack') throw Error('invalid iteration stack');
        if(is(x,'%js-close-iterator')&&metadata.get(x[5])!=='ArrayGuard') throw Error('invalid iterator exit guard');
        if((is(x,'%js-get')||is(x,'%js-get-member'))&&metadata.get(x[5])!=='CodeUnits')
            throw Error('missing string index cache');
        if(is(x,'%js-spread-first')&&metadata.get(x[3])!=='CodeUnits') throw Error('missing spread unit table');
        if(is(x,'%js-descriptor')&&metadata.get(x[6])!=='LookupCache') throw Error('missing descriptor cache');
        if(is(x,'%js-get')&&metadata.get(x[6])!=='ArrayGuard') throw Error('missing index guard');
        if(is(x,'%js-put')&&metadata.get(x[7])!=='LookupCache') throw Error('missing write cache');
        if(is(x,'set!')&&metadata.has(x[1])) throw Error('assignment to compiler cache');
        x.forEach(check);
    }
    const kinds=[...ops.keys()], constructors=new Set([...contracts.values()].map(([,kind])=>kind));
    constructors.add('CodeUnits');
    for(const x of forms) {
        check(x);
        if(!is(x,'define')||typeof x[1]!=='string') continue;
        if(metadata.has(x[1])) throw Error('redefinition of compiler cache');
        if(is(x[2],'%host')) {
            const kind=kinds[Number(x[2][1])>>3];
            if(kind==='PrefixPlan') {
                const path=x[2][2], entries=x[2][3];
                if(!is(path,'vector')||path.length<2||path.length>7||path.slice(1).some(k=>metadata.get(k)!=='Key')||
                   !is(entries,'vector')||entries.length<7||entries.length>25||entries.length%3!==1||
                   entries.slice(1).some((v,i)=>i%3===1?!/^-[1-9][0-9]*$/.test(v):metadata.get(v)!=='Key'))
                    throw Error('invalid method filter path');
                prefixPlans.set(x[1],[path.length-1,(entries.length-1)/3]);
            }
            if(kind==='PathCache') {
                const n=Number(x[2][1])&7;
                if(n<2||n>6||x[2].slice(2,2+n).some(k=>metadata.get(k)!=='Key'))
                    throw Error('invalid path cache');
            }
            if(kind==='InitialShape'||kind==='PrefixShape') {
                const args=metadataOperands(x[2]);
                if(!args.length||args.length>12||args.some(k=>metadata.get(k)!=='Key'))
                    throw Error('invalid initial shape');
            }
            if(kind==='FieldCache') {
                const args=metadataOperands(x[2]);
                const spec=new Map();
                for(let i=0;i<args.length;i+=2) {
                    const n=Number(args[i+1]);
                    if(!Number.isInteger(n)||n<-65536||n>=65536||metadata.get(args[i])!=='Key')
                        throw Error('invalid layout descriptor');
                    spec.set(args[i],n);
                }
                layouts.set(x[1],spec);
            }
            if(constructors.has(kind)) metadata.set(x[1],kind);
        }
    }
}

// Do this after loop specialization. Those passes use the original
// method read to generate a full fallback when the prototype changes.
function guardStringReads(x) {
    if(!Array.isArray(x)) return x;
    if(is(x,'%js-field-unit')) {
        if(x[8]!=='native-char-code-at') throw Error('unexpected field method');
        return [...x.slice(0,7),'string-guard'];
    }
    const result=x.map(guardStringReads);
    if((is(x,'%js-char-at')||is(x,'%js-char-code-at')||is(x,'%js-code-point-at'))&&
       (is(x[2],'%js-string-method')||is(x[2],'%js-get-name'))&&x[5]==='native-'+x[0].slice(4))
        result[2]=['%js-original-string-method',...result[2].slice(1,4),x[5],'string-guard','0','0'];
    return result;
}
// Keep a single live root between whole-program transformations. In
// particular, do not retain the unoptimized AST while rebuilding frames.
function compile() {
    let code=assemble(process.argv[2]==='--graph'?
        linkModules(JSON.parse(fs.readFileSync(process.argv[3],'utf8'))):program(readForms(process.argv[2])));
    sourceFor=undefined;
    code=code.map(expandIteration);
    validate(code);
    code=code.map(simplify);
    code=require('./numeric.cjs')(code,{ops,sites,host,find});
    code=require('./flow.cjs')(code,{simplify,block,ops,host});
    if(intrinsics.has('string-guard')) code=code.map(guardStringReads);
    if(sqrtSites) code=code.map(expandSqrt);
    code=directResumes(code);
    validate(code);
    verifyCaches(code);
    code=require('./metadata.cjs')(code,{primitive,ops});
    code=require('./frames.cjs')(code);
    code=require('./outline.cjs')(code);
    validate(code);
    for(const form of code) process.stdout.write(raw(form)+'\n');
}
compile();
