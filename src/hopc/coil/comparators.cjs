// Prove a numeric comparison or a lexicographic chain of them. Every
// property used by the comparator must be checked on every item before
// we can skip the original JS calls, including reads on a tie path.
'use strict';
const {Region,is,check,reject}=require('./numeric.cjs').symbolic;

class Comparator extends Region {
    property(item,site) {
        check(item?.kind==='item');
        const key=this.context.keys.get(site);
        check(typeof key==='string'&&key.startsWith('"'));
        const id=item.id+':'+key;
        if(!this.fields.has(id)) {
            const value={kind:'number',id:'field-'+this.fields.size,item,key};
            this.fields.set(id,{value});
        }
        return this.fields.get(id);
    }
    evaluate(x,env) {
        // A direct ?? evaluates its left operand once. Under the
        // numeric guard that value can be neither undefined nor null.
        if(is(x,'or')&&x.length===3&&is(x[1],'eq?')&&is(x[2],'null?')&&
           typeof x[1][1]==='string'&&x[1][1]===x[2][1]&&is(x[1][2],'if')&&
           x[1][2].length===3&&x[1][2][1]==='#f') {
            check(this.evaluate(x[1][1],env)?.kind==='number');
            return false;
        }
        // A subtraction used as the condition of || compares the next
        // key on a tie. With numeric inputs excluding NaN, the only NaN
        // result is an equal pair of infinities, also a tie.
        if(is(x,'if')&&is(x[1],'%js-truthy')&&x[1][2]===x[2]&&typeof x[2]==='string') {
            const first=this.evaluate(x[2],env);
            const next=this.evaluate(x[3],env);
            return {chain:[first,...(next?.chain??[next])]};
        }
        // Hop expands a nullish default into a local temporary and a
        // pair of tests. Under the own-number guard the fallback is
        // unreachable. Require the temporary to have no other use.
        if(is(x,'if')&&is(x[1],'not')&&is(x[1][1],'let')) {
            const [,bindings,test]=x[1][1], tmp=x[2];
            check(x[1][1].length===3&&bindings.length===1);
            const [[id,value]]=bindings;
            check(is(test,'or')&&test.length===3&&is(test[1],'eq?')&&test[1][1]===id&&
                is(test[1][2],'if')&&test[1][2].length===3&&test[1][2][1]==='#f'&&
                is(test[2],'null?')&&test[2][1]===id);
            check(is(value,'begin')&&value.length===3&&value[2]===tmp&&
                is(value[1],'set!')&&value[1][1]===tmp&&env.has(tmp)&&
                env.get(tmp).value===undefined&&this.context.counts.get(tmp)===4);
            const field=this.evaluate(value[1][2],env);
            check(field?.kind==='number'&&field.item);
            return field;
        }
        return super.evaluate(x,env);
    }
    analyze(worker,records) {
        const [,left,right]=worker[1];
        const kind=records?'item':'number';
        const a={kind,id:'left'}, b={kind,id:'right'};
        const env=new Map([[left,{value:a}],[right,{value:b}]]);
        this.pure++;
        const result=this.sequence(worker.slice(2),env);
        const chain=result?.chain??[result];
        check(chain.length===this.terms.size&&chain.length<=32&&
            (!records||this.fields.size===2*chain.length));
        const keys=chain.map(term=>{
            check(term?.op==='-');
            const [x,y]=term.args;
            const first=records?x.item:x, second=records?y.item:y;
            check(first===a&&second===b||first===b&&second===a);
            if(records) check(x.key===y.key);
            return {key:records?x.key:'#f',direction:first===a?'1':'-1'};
        });
        if(keys.length===1) return keys[0];
        check(records&&new Set(keys.map(k=>k.key)).size===keys.length);
        return {key:['vector',...keys.flatMap(k=>[k.key,k.direction])],direction:'1'};
    }
}

module.exports=function comparator(worker,{ops,methodsByRead}) {
    if(worker[1].length!==3) return;
    const keys=new Map(), counts=new Map();
    function collect(x) {
        if(!Array.isArray(x)) {
            counts.set(x,(counts.get(x)??0)+1);
            return;
        }
        if(is(x,'%js-get-name')) keys.set(x[3],methodsByRead.get(x));
        x.forEach(collect);
    }
    collect(worker);
    const context={names:[...ops.keys()],functions:new Map(),keys,counts};
    for(const records of [false,true]) {
        try {return new Comparator(context).analyze(worker,records);}
        catch(e) {if(e!==reject) throw e;}
    }
};
