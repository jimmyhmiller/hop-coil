// Source text is metadata only. Hopc provides the executable bodies and
// byte offsets. Match the ranges from the syntax pass to include leading
// async tokens, computed keys and trivia that Hopc omits from some spans.
'use strict';

function ranges(tree,text) {
    const records=[],points=new Set();
    function add(start,end,head) {
        records.push([start,end,head]);
        points.add(start); points.add(end); points.add(head);
    }
    function visit(x,parent) {
        if(!x||typeof x!=='object') return;
        if(x.type==='ClassExpression'||x.type==='ClassDeclaration')
            add(x.start,x.end,x.body.start);
        else if(/^(?:ArrowFunctionExpression|FunctionExpression|FunctionDeclaration)$/.test(x.type)) {
            let start=x.start;
            if(parent.value===x&&(parent.type==='MethodDefinition'||parent.method||
               parent.kind==='get'||parent.kind==='set')) {
                start=parent.start;
                if(parent.static) {
                    // Static is a class element modifier, outside the
                    // MethodDefinition represented by the function.
                    const prefix=/^static(?:\s|\/\*[^]*?\*\/|\/\/[^\n\r\u2028\u2029]*)*/.exec(text.slice(start,x.start));
                    if(prefix) start+=prefix[0].length;
                }
            }
            add(start,x.end,x.body.start);
        }
        for(const node of Object.values(x)) visit(node,x);
    }
    visit(tree,null);
    const offsets=new Map();
    let last=0,bytes=0;
    for(const i of [...points].sort((a,b)=>a-b)) {
        bytes+=Buffer.byteLength(text.slice(last,i));
        offsets.set(i,bytes);
        last=i;
    }
    return records.map(row=>row.map(i=>offsets.get(i)));
}

function index(text,records) {
    if(!records) {
        const {parse}=require(require('node:path').resolve(__dirname,'../../../out/js/apps/node_modules/acorn'));
        const parseAs=sourceType=>parse(text,{ecmaVersion:'latest',sourceType});
        let tree;
        try { tree=parseAs('script'); }
        catch(e) { if(!(e instanceof SyntaxError)) throw e; tree=parseAs('module'); }
        records=ranges(tree,text);
    }
    const byStart=new Map(),byEnd=new Map();
    const bytes=Buffer.from(text);
    for(const row of records) {
        const [start,end]=row;
        byStart.set(start,row);
        if(!byEnd.has(end)) byEnd.set(end,[]);
        byEnd.get(end).push(row);
    }
    return info=>{
        if(!Array.isArray(info)||!info.includes(':start')||!info.includes(':end')) return;
        const start=+info[info.indexOf(':start')+1].literal;
        const end=+info[info.indexOf(':end')+1].literal;
        let range=byStart.get(start);
        if(!range) {
            for(const candidate of byEnd.get(end)??[]) {
                const [from,,head]=candidate;
                if(from<=start&&start<head&&(!range||from>range[0])) range=candidate;
            }
        }
        return range&&bytes.toString('utf8',range[3]??range[0],range[4]??range[1]);
    };
}
module.exports={index,ranges};
