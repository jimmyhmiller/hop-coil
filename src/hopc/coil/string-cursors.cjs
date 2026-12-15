// Speculate on a whole nest of string scans. All loop-carried state is
// private until commit. A failed bound, numeric guard or method check
// can therefore restart the unmodified loop, even after a nested scan.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const {descriptor}=require('./columns.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const skip=['if','#f','#f'];
const reject=Symbol('unproven string cursor');
const check=x=>{if(!x) throw reject;};
const word=(expr,lo,hi)=>({expr,lo,hi});
const truth=expr=>({expr,boolean:true});
const statement=expr=>({expr});
const bound=2**48;
const signed=id=>word(id,-bound,bound);
// Mutable Scheme bindings and nonlocal exits obscure range facts.
// Export the proof only for values validated by this version.
const fixed=x=>typeof x==='string'&&/^-?\d+$/.test(x)?x:['%fixnum/u',x];
const int=v=>{check(v.lo!==undefined);return {...v,expr:fixed(v.expr)};};
const condition=v=>{check(v.boolean);return v.expr;};
const comparisons=new Map([['%js-lt','<'],['%js-le','<='],['%js-gt','>'],['%js-ge','>='],
    ['%js-strict-equal','='],['%js-equal','=']]);
const plus=(a,b)=>['fx+/wraparound',fixed(a),fixed(b)];

class Cursor {
    constructor(context,prefix) {
        this.context=context;
        this.prefix=prefix;
        this.serial=0;
        this.writes=new Set();
        this.bindings=new Set();
        this.scalars=new Map();
        this.fields=new Map();
        this.strings=new Map();
        this.plan=this.name();
        this.exit=this.name();
        this.bail=[this.exit,'#f'];
        this.loads=0;
        this.loops=0;
    }
    name() {return this.prefix+'-'+this.serial++;}
    stable(id) {check(this.context.locals.has(id)&&!this.writes.has(id)&&!this.bindings.has(id));}
    string(id) {
        this.stable(id);
        if(!this.strings.has(id)) this.strings.set(id,{size:this.name()});
        return this.strings.get(id);
    }
    field(x,write) {
        const owner=x[2], key=this.context.keys.get(x[3]);
        this.stable(owner);
        check(key);
        const path=JSON.stringify([owner,key]);
        if(!this.fields.has(path)) {
            check(this.fields.size<64);
            this.fields.set(path,{owner,key,id:this.name(),index:String(this.fields.size)});
        }
        const field=this.fields.get(path);
        if(write) field.write=true;
        return field;
    }
    scalar(id) {
        check(this.context.locals.has(id));
        if(!this.scalars.has(id)) this.scalars.set(id,this.writes.has(id)?this.name():id);
        return this.scalars.get(id);
    }
    assign(id,value) {
        const v=int(value);
        if(v.lo>=-bound&&v.hi<=bound) return statement(['set!',id,v.expr]);
        const tmp=this.name();
        return statement(['let',[[tmp,v.expr]],
            ['if',['and',['<=',String(-bound),fixed(tmp)],['<=',fixed(tmp),String(bound)]],
                ['set!',id,tmp],this.bail]]);
    }
    sequence(body,env,needed) {
        check(body.length);
        const values=body.map((x,i)=>this.value(x,env,needed&&i===body.length-1));
        const last=values.at(-1);
        if(values.length===1) return last;
        return {...last,expr:['begin',...values.map(v=>v.expr)]};
    }
    // All appended values are immediate integers. Grow a private vector
    // with the number of matches, not with the length of the input.
    append(x,env) {
        check(is(x[2],'%js-get-name')&&x[2][2]===x[3]&&
            x[5]==='native-push'&&x[6]==='array-guard');
        this.stable(x[3]);
        if(!this.output) this.output={array:x[3],data:this.name(),used:this.name()};
        const {array,data,used}=this.output;
        check(array===x[3]);
        const item=int(this.value(x[4],env,true)).expr;
        const next=this.name();
        return statement(['begin',
            ['if',['=',fixed(used),['vector-length',data]],
                ['if',['<',fixed(used),'16777216'],
                    ['let',[[next,['make-vector',plus(used,used),'#f']]],
                        ['%vector-copy!',next,'0',data,'0',used],['set!',data,next]],
                    this.bail]],
            ['%js-store-immediate!/u',data,used,item],['set!',used,plus(used,'1')]]);
    }
    value(x,env,needed) {
        if(!Array.isArray(x)) {
            if(env.has(x)) return env.get(x);
            if(x==='#t'||x==='#f') return truth(x);
            if(typeof x==='string'&&/^-?\d+$/.test(x)&&Number.isSafeInteger(+x)&&!Object.is(+x,-0))
                return word(x,+x,+x);
            return signed(this.scalar(x));
        }
        const h=x[0], read=y=>this.value(y,env,true), number=y=>int(read(y));
        if(unit(x)) return statement(skip);
        switch(h) {
        case 'do': {
            check(!needed&&Array.isArray(x[1])&&!x[1].length&&x[2].length===2&&unit(x[2][1]));
            this.loops++;
            const test=condition(read(x[2][0]));
            return statement(['do',[],[test,skip],this.sequence(x.slice(3),env,false).expr]);
        }
        case 'begin': return this.sequence(x.slice(1),env,needed);
        case 'let': case 'let*': {
            check(Array.isArray(x[1]));
            const inner=new Map(env),bindings=[];
            for(const [name,expr] of x[1]) {
                check(!this.writes.has(name));
                const v=this.value(expr,h==='let'?env:inner,true);
                check(v.boolean||v.lo!==undefined);
                bindings.push([name,v.expr]);
                inner.set(name,{...v,expr:name});
            }
            const result=this.sequence(x.slice(2),inner,needed);
            return {...result,expr:[h,bindings,result.expr]};
        }
        case 'set!':
            check(!needed&&!env.has(x[1]));
            return this.assign(this.scalar(x[1]),read(x[2]));
        case 'if': {
            const test=condition(read(x[1]));
            if(test==='#t'||test==='#f') return this.value(test==='#t'?x[2]:x[3],env,needed);
            const a=this.value(x[2],env,needed), b=this.value(x[3]??skip,env,needed);
            const result=['if',test,a.expr,b.expr];
            if(!needed) return statement(result);
            if(a.boolean&&b.boolean) return truth(result);
            return word(result,Math.min(int(a).lo,int(b).lo),Math.max(a.hi,b.hi));
        }
        case 'not': return truth(['not',condition(read(x[1]))]);
        case 'and': case 'or': {
            const args=x.slice(1).map(y=>condition(read(y)));
            if(args.every(y=>y==='#t'||y==='#f'))
                return truth((h==='and'?args.every(y=>y==='#t'):args.includes('#t'))?'#t':'#f');
            return truth([h,...args]);
        }
        case 'fixnum?': case 'flonum?':
            check(!Array.isArray(x[1]));
            number(x[1]);
            return truth(h==='fixnum?'?'#t':'#f');
        case '%js-length': return word(this.string(x[2]).size,0,0xffffffff);
        case '%js-char-code-at': {
            const method=x[2],id=x[3],s=this.string(id);
            check(is(method,'%js-string-method')&&method[2]===id&&
                this.context.keys.get(method[3])==='"charCodeAt"'&&x[5]==='native-char-code-at');
            s.site=method[3];
            this.loads++;
            const i=this.name();
            return word(['let',[[i,number(x[4]).expr]],
                ['if',['%js-index-in-range?',fixed(i),fixed(s.size)],['%js-unit/u',id,i],this.bail]],0,65535);
        }
        case '%js-to-number': return number(x[2]);
        case '%js-get-name': return signed(this.field(x,false).id);
        case '%js-put-name':
            check(!needed&&(x[5]==='#f'||x[5]==='#t'));
            return this.assign(this.field(x,true).id,read(x[4]));
        case '%js-push':
            check(!needed);
            return this.append(x,env);
        case '%js-int-set?':
            check(x.slice(2).every(y=>typeof y==='string'&&/^\d+$/.test(y)));
            return truth([h,number(x[1]).expr,...x.slice(2)]);
        case '%js-number-eq?': return truth(['=',number(x[1]).expr,number(x[2]).expr]);
        case '%js-add': case '%js-sub': {
            const a=number(x[2]),b=number(x[3]),add=h==='%js-add';
            const lo=a.lo+(add?b.lo:-b.hi),hi=a.hi+(add?b.hi:-b.lo);
            check(Number.isSafeInteger(lo)&&Number.isSafeInteger(hi));
            return word([add?'fx+/wraparound':'fx-/wraparound',a.expr,b.expr],lo,hi);
        }
        }
        if(comparisons.has(h)) return truth([comparisons.get(h),number(x[2]).expr,number(x[3]).expr]);
        if(['=','<','>','<=','>='].includes(h)&&x.length===3)
            return truth([h,number(x[1]).expr,number(x[2]).expr]);
        throw reject;
    }
    lower(loop) {
        const findWrites=x=>{
            if(!Array.isArray(x)) return;
            if(is(x,'set!')) this.writes.add(x[1]);
            if((is(x,'let')||is(x,'let*'))&&Array.isArray(x[1]))
                for(const [id] of x[1]) this.bindings.add(id);
            x.forEach(findWrites);
        };
        findWrites(loop);
        const run=this.value(loop,new Map(),false).expr;
        check(this.loads&&this.writes.size);
        const {host}=this.context,guards=[],bindings=[],commit=[];
        for(const [id,s] of this.strings) {
            guards.push(['string?',id]);
            if(s.site) guards.push(host('CheckStringMethod',id,s.site,'native-char-code-at'));
            bindings.push([s.size,['string-length',id]]);
        }
        for(const [id,local] of this.scalars) {
            guards.push(['fixnum?',id],['<=',String(-bound),id],['<=',id,String(bound)]);
            if(local!==id) {
                bindings.push([local,['%fixnum/u',id]]);
                commit.push(['set!',id,local]);
            }
        }
        if(this.fields.size) {
            const specs=['vector'];
            for(const {owner,key,index,id,write} of this.fields.values()) {
                specs.push(descriptor({source:owner,n:0,mode:write?-2:-1,keys:[key]},bound));
                const column=['%vector-ref/u',this.plan,index];
                bindings.push([id,['%fixnum/u',['%vector-ref/u',column,'0']]]);
                if(write) commit.push(['%js-store-immediate!/u',column,'0',id]);
            }
            if(commit.length) commit.push(host('CommitColumns',this.plan));
            bindings.unshift([this.plan,host('OpenColumns',specs)],[this.name(),['if',this.plan,skip,this.bail]]);
        }
        if(this.output) {
            const {array,data,used}=this.output;
            guards.push(host('ReserveAppend',array,'1','native-push'));
            bindings.push([data,['make-vector','64','#f']],[used,'0']);
            const dest=this.name(),start=this.name();
            // Reserve before publishing any other updates. All failure
            // exits precede the copy and the single visible length write.
            commit.unshift(['if',['>',fixed(used),'0'],
                ['let',[[dest,host('ReserveAppend',array,used,'native-push')]],
                    ['if',dest,['let',[[start,['%js-view-size/u',array]]],
                        ['%vector-copy!',dest,start,data,'0',used],
                        ['%js-commit-output!/u',array,plus(start,used)]],this.bail]]]);
        }
        if(process.env.HOP_COIL_TRACE)
            console.error('string cursor:',this.loops,'loops,',this.fields.size,'fields,',!!this.output,'append');
        return ['%block',this.exit,['and',...guards,['let*',bindings,run,...commit,'#t']]];
    }
}

module.exports=function stringCursors(forms,{locals,ops,host}) {
    const keys=new Map();
    for(const x of forms) if(is(x,'define')&&is(x[2],'%host')&&+x[2][1]>>3===ops.get('Key'))
        keys.set(x[1],x[2][2]);
    const hasLoad=x=>Array.isArray(x)&&(is(x,'%js-char-code-at')||x.some(hasLoad));
    let serial=0;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'do')&&hasLoad(x)) {
            try {
                const cursor=new Cursor({locals,keys,host},'string-cursor-'+serial++);
                return ['if',cursor.lower(x),skip,x];
            } catch(e) {if(e!==reject) throw e;}
        }
        return rewriteChildren(x,visit);
    }
    return forms.map(visit);
};
