// Module linking for the Scheme host. Acorn supplies the module requests,
// binding names and source ranges. Hopc compiles every executable statement
// in its original lexical scope. No guest module is executed by the build.
'use strict';
const fs=require('node:fs');
const path=require('node:path');
const {pathToFileURL,fileURLToPath}=require('node:url');
const {spawnSync}=require('node:child_process');
const root=path.resolve(__dirname,'../../..');
const {parse,tokenizer}=require(path.join(root,'out/js/apps/node_modules/acorn'));
const {ranges}=require('./function-text.cjs');
const name=node=>node.type==='Identifier'?node.name:node.value;
function bound(pattern,declare) {
    switch(pattern.type) {
    case 'Identifier': return declare(pattern.name);
    case 'ArrayPattern': return pattern.elements.forEach(x=>{if(x) bound(x,declare);});
    case 'ObjectPattern': return pattern.properties.forEach(x=>bound(x.type==='Property'?x.value:x,declare));
    case 'RestElement': return bound(pattern.argument,declare);
    case 'AssignmentPattern': return bound(pattern.left,declare);
    default: throw Error('unexpected binding '+pattern.type);
    }
}
function declaration(node,declare) {
    if(node.type==='VariableDeclaration') {
        for(const {id} of node.declarations) bound(id,declare);
    } else declare(node.id.name);
}

function moduleSource(record,tree,source,request) {
    const edits=[],identifiers=new Set();
    function walk(node,nested) {
        if(!node||typeof node!=='object') return;
        if(node.type==='Identifier') identifiers.add(node.name);
        if(!nested&&(node.type==='AwaitExpression'||node.type==='ForOfStatement'&&node.await)) record.async=true;
        const child=nested||/Function(Declaration|Expression)$/.test(node.type);
        for(const item of Object.values(node)) walk(item,child);
    }
    walk(tree,false);
    function replace(begin,end,text='') {
        edits.push({begin,end,text});
    }
    const local=(key,id=key)=>record.explicit.set(key,{id});
    const external=(node,key)=>({source:request(node.source.value,node.attributes),key});
    for(const node of tree.body) {
        const d=node.declaration;
        switch(node.type) {
        case 'ImportDeclaration': {
            const dep=request(node.source.value,node.attributes);
            for(const item of node.specifiers) {
                const key=item.type==='ImportNamespaceSpecifier'?null:
                    item.type==='ImportDefaultSpecifier'?'default':name(item.imported);
                record.imports.set(item.local.name,{source:dep,key});
            }
            replace(node.start,node.end,';');
            break;
        }
        case 'ExportAllDeclaration': {
            const entry=external(node,null);
            if(node.exported) record.explicit.set(name(node.exported),entry);
            else record.stars.push(entry.source);
            replace(node.start,node.end,';');
            break;
        }
        case 'ExportNamedDeclaration':
            if(d) {
                declaration(d,local);
                replace(node.start,d.start);
            } else {
                if(node.source) request(node.source.value,node.attributes);
                for(const s of node.specifiers) {
                    const key=name(s.exported),id=name(s.local);
                    if(node.source) record.explicit.set(key,external(node,id));
                    else local(key,id);
                }
                replace(node.start,node.end,';');
            }
            break;
        case 'ExportDefaultDeclaration': {
            const decl=d.type==='ClassDeclaration'||d.type==='FunctionDeclaration';
            if(decl&&d.id) {
                local('default',d.id.name);
                replace(node.start,d.start);
                break;
            }
            let id='$default';
            while(identifiers.has(id)) id+='$';
            local('default',id);
            record.defaultName=id;
            if(d.type==='FunctionDeclaration') {
                // Anonymous default functions are instantiated with other
                // hoisted functions. Keep the original function source span.
                replace(node.start,d.start);
                const params=parameterStart(source,d);
                replace(params,params,' '+id);
            } else {
                // A default assignment expression captures a value, including
                // when the expression is a reference to a mutable local.
                replace(node.start,record.defaults.get(node.start),'const '+id+' = ');
                if(decl) replace(d.end,d.end,';');
            }
            break;
        }
        }
    }
    // Translate byte offsets for Function.prototype.toString. In particular
    // synthetic identifiers must never appear in the reported source text.
    let text='',last=0,offset=0,delta=0;
    for(const edit of edits) {
        text+=source.slice(last,edit.begin)+edit.text;
        offset+=Buffer.byteLength(source.slice(last,edit.end));
        delta+=Buffer.byteLength(edit.text)-Buffer.byteLength(source.slice(edit.begin,edit.end));
        last=edit.end;
        edit.offset=offset;
        edit.delta=delta;
    }
    function translate(offset) {
        let lo=0,hi=edits.length;
        while(lo<hi) {
            const mid=lo+((hi-lo)>>1);
            if(edits[mid].offset<=offset) lo=mid+1;
            else hi=mid;
        }
        return offset+(lo?edits[lo-1].delta:0);
    }
    record.ranges=ranges(tree,source).map(row=>[...row.map(translate),row[0],row[1]]);
    return text+source.slice(last);
}
function parameterStart(source,decl) {
    const tokens=tokenizer(
        source.slice(decl.start,decl.body.start),{ecmaVersion:'latest',sourceType:'module'});
    for(const token of tokens) if(token.type.label==='(') return decl.start+token.start;
    throw Error('missing function parameter list');
}

function resolution(message) {
    const error=new SyntaxError(message);
    error.resolution=true;
    throw error;
}
// Dynamic requests are evaluated by the guest. Collect literal module
// specifiers here so a computed request can also select one of the same
// compiled files. Do not execute a user conversion during compilation.
function findRequests(tree) {
    const requests=[],inputs=new Map(),literals=new Set(),sources=new Set();
    let dynamicCode=false;
    function record(id,expr) {
        if(id.type!=='Identifier'||!expr) return;
        if(!inputs.has(id.name)) inputs.set(id.name,[]);
        inputs.get(id.name).push(expr);
    }
    function visit(node) {
        if(!node||typeof node!=='object') return;
        if(node.type==='ImportExpression') requests.push(node);
        if(node.type==='VariableDeclarator') record(node.id,node.init);
        if(node.type==='AssignmentExpression'&&node.operator==='=') record(node.left,node.right);
        const value=node.type==='TemplateElement'?node.value.cooked:node.value;
        if(node.type==='Identifier'&&(node.name==='eval'||node.name==='Function')||
           value==='eval'||value==='Function') dynamicCode=true;
        if(typeof value==='string') {
            if(/^\.\.?\/[^\0]+\.(?:m?js|json|txt)(?:[?#].*)?$/.test(value)) literals.add(value);
            if(/\bimport\b/.test(value)) sources.add(value);
        }
        for(const child of Object.values(node)) visit(child);
    }
    visit(tree);
    // Compiled eval and Function bodies resolve their requests relative
    // to the containing unit. Include literals even through indirect
    // calls. Invalid code in a string is only an error when executed.
    if(dynamicCode) for(const source of sources) {
        let body;
        try { body=parse(source,{ecmaVersion:'latest',sourceType:'script',allowReturnOutsideFunction:true}); }
        catch(e) {
            if(!(e instanceof SyntaxError)) throw e;
            continue;
        }
        visit(body);
    }
    return {requests,inputs,literals};
}
module.exports.hasDynamicImport=tree=>findRequests(tree).requests.length>0;

// A final data property in an object literal takes precedence over
// inherited properties and preceding spreads. Other cases (including
// accessors and proxies) must allow all supported attribute types.
function possibleKinds(options) {
    if(!options) return [''];
    function data(node,key) {
        if(node?.type!=='ObjectExpression') return;
        for(let i=node.properties.length-1;i>=0;i--) {
            const p=node.properties[i];
            if(p.type!=='Property'||p.computed) return;
            if(name(p.key)===key) return p.kind==='init'?p.value:undefined;
        }
    }
    const type=data(data(options,'with'),'type');
    if(type?.type==='Literal') return ['json','text'].includes(type.value)?[type.value]:[];
    return ['','json','text'];
}
function candidates(tree) {
    const {requests,inputs,literals}=findRequests(tree);
    const names=new Map();
    function combine(left,right) {
        const result=new Set();
        for(const x of left) for(const y of right) {
            if(x.length+y.length<=4096) result.add(x+y);
            if(result.size>=64) return [...result];
        }
        return [...result];
    }
    // Compute a bounded set of possible names without invoking coercion
    // hooks. Every request still evaluates the guest expression once.
    // Bound total work as well as depth for cyclic and branching aliases.
    let budget;
    function values(node,active=new Set(),interpolate=false) {
        if(!node||active.has(node)||active.size>32||--budget<0) return [];
        if(node.type==='Literal') {
            if(typeof node.value==='string') return [node.value];
            if(interpolate&&(node.value===null||typeof node.value!=='object')) return [String(node.value)];
            return [];
        }
        active.add(node);
        let result=[];
        if(node.type==='Identifier') {
            for(const expr of inputs.get(node.name)??[]) {
                result.push(...values(expr,active,interpolate));
                if(result.length>=64||budget<0) break;
            }
        } else if(node.type==='TemplateLiteral') {
            result=[node.quasis[0].value.cooked];
            for(let i=0;i<node.expressions.length&&result.length;i++) {
                result=combine(result,values(node.expressions[i],active,true));
                result=combine(result,[node.quasis[i+1].value.cooked]);
            }
        } else if(node.type==='BinaryExpression'&&node.operator==='+'||
                  node.type==='AssignmentExpression'&&node.operator==='+=') {
            result=combine(values(node.left,active),values(node.right,active));
        } else if(node.type==='ConditionalExpression') {
            result=[...values(node.consequent,active,interpolate),...values(node.alternate,active,interpolate)];
        } else if(node.type==='SequenceExpression') result=values(node.expressions.at(-1),active,interpolate);
        else if(node.type==='AssignmentExpression'&&node.operator==='=') result=values(node.right,active,interpolate);
        active.delete(node);
        return [...new Set(result)].slice(0,64);
    }
    for(const {source,options} of requests) {
        budget=4096;
        const found=values(source);
        if(source.type!=='Literal') found.push(...literals);
        const kinds=possibleKinds(options);
        for(const specifier of found) {
            if(!names.has(specifier)) names.set(specifier,new Set());
            for(const kind of kinds) names.get(specifier).add(kind);
        }
    }
    return names;
}
const relative=name=>/^(?:\.\.?\/|\/|file:)/.test(name);

function graph(entry,prelude,script) {
    const records=new Map(),list=[];
    function load(url,kind='') {
        const key=kind?kind+':'+url:url;
        const isScript=kind==='script';
        if(records.has(key)) return records.get(key);
        const record={id:list.length,url,kind,imports:new Map(),explicit:new Map(),stars:[],
                      deps:new Set(),defaults:new Map(),async:false,script:isScript};
        list.push(record);
        records.set(key,record);
        try { read(record); }
        catch(e) {
            if(!(e instanceof SyntaxError||e instanceof TypeError)) throw e;
            if(record.id!==0) e.resolution=true;
            record.failure=e;
        }
        return record;
    }
    function read(record) {
        const {url}=record;
        if(!url.startsWith('file:')) {
            record.host=true;
            return;
        }
        record.file=record.script?path.resolve(entry):fileURLToPath(url);
        try { record.source=fs.readFileSync(record.file,'utf8'); }
        catch(e) {
            if(!['ENOENT','ENOTDIR','EISDIR','EACCES'].includes(e.code)) throw e;
            throw new TypeError(e.message);
        }
        if(record.kind==='json'||record.kind==='text') {
            // Check grammar during resolution. Runtime materialization
            // uses the executable's intrinsic parser exactly once.
            record.data=record.source.replace(/^\uFEFF/,'');
            if(record.kind==='json') JSON.parse(record.data);
            record.explicit.set('default',{id:'default'});
            return;
        }
        if(!record.script&&record.file.endsWith('.json'))
            throw new TypeError('JSON module requires a type attribute: '+record.url);
        let tree;
        const tokens=[];
        try {
            tree=parse(record.source,{ecmaVersion:'latest',sourceType:record.script?'script':'module',
                onToken:tokens});
        } catch(e) {
            if(e instanceof SyntaxError) {
                e.message=record.file+': '+e.message;
                if(record.id!==0) e.resolution=true;
            }
            throw e;
        }
        record.candidates=candidates(tree);
        if(record.script) {
            record.input=record.source;
            record.ranges=ranges(tree,record.source);
            return;
        }
        for(let i=0;i<tokens.length-1;i++) {
            if(tokens[i].type.label==='export'&&tokens[i+1].type.label==='default')
                record.defaults.set(tokens[i].start,tokens[i+1].end);
        }
        function request(specifier,attributes) {
            let kind='';
            for(const item of attributes??[]) {
                if(name(item.key)!=='type'||!['json','text'].includes(item.value.value))
                    resolution('unsupported import attribute '+name(item.key));
                kind=item.value.value;
            }
            const dep=load(relative(specifier)?new URL(specifier,url).href:specifier,kind);
            record.deps.add(dep);
            return dep;
        }
        record.input=moduleSource(record,tree,record.source,request);
    }
    const units=new Map();
    function include(root) {
        const reachable=new Set();
        function visit(record) {
            if(record.failure) throw record.failure;
            if(reachable.has(record)||units.has(record.id)) return;
            reachable.add(record);
            for(const dep of record.deps) visit(dep);
        }
        visit(root);
        const linked=[...reachable].map(link);
        for(const unit of linked) units.set(unit.id,unit);
    }
    const origin=script&&process.env.HOP_COIL_SOURCE_URL||pathToFileURL(entry).href;
    include(load(origin,script?'script':''));
    // A failed dynamic load is observed only if its import expression runs.
    // Compilation failures in a valid dependency always abort the build.
    for(const unit of units.values()) {
        unit.requests=[];
        for(const [name,kinds] of list[unit.id].candidates??[]) {
            if(!relative(name)) continue;
            for(const kind of kinds) {
                const key=kind?kind+':'+name:name;
                try {
                    const dep=load(new URL(name,unit.url).href,kind);
                    include(dep);
                    unit.requests.push([key,dep.id]);
                } catch(e) {
                    if(!(e instanceof SyntaxError||e instanceof TypeError)) throw e;
                    unit.requests.push([key,{kind:e.name,message:e.message}]);
                }
            }
        }
    }
    if(prelude) {
        // Initialize host-provided globals in their own script environment.
        const input=fs.readFileSync(prelude,'utf8');
        const tree=parse(input,{ecmaVersion:'latest',sourceType:'script'});
        const record={script:true,prelude:true,id:list.length,url:pathToFileURL(prelude).href,
            file:path.resolve(prelude),ranges:ranges(tree,input),input,bindings:[],deps:[],namespace:[],locals:[]};
        list.push(record);
        units.set(record.id,record);
    }
    return {records:list,units:[...units.values()]};
}

// Resolve to a particular declarative binding, not a copy of its value.
// Multiple star paths leading to that same binding are unambiguous.
const ambiguous=Symbol('ambiguous');
function resolve(record,key,seen=new Map()) {
    if(key===null||record.host) return {module:record.id,name:key};
    if(!seen.has(record)) seen.set(record,new Set());
    if(seen.get(record).has(key)) return null;
    seen.get(record).add(key);
    let entry=record.explicit.get(key);
    if(entry) {
        if(entry.id!==undefined) {
            if(!record.imports.has(entry.id)) return {module:record.id,name:entry.id};
            entry=record.imports.get(entry.id);
        }
        return resolve(entry.source,entry.key,seen);
    }
    if(key==='default') return null;
    let match=null;
    for(const dep of record.stars) {
        const next=resolve(dep,key,seen);
        if(next===ambiguous||match&&next&&(next.module!==match.module||next.name!==match.name))
            return ambiguous;
        if(next) match=next;
    }
    return match;
}
function exported(record,seen=new Set()) {
    if(seen.has(record)) return [];
    seen.add(record);
    const names=new Set(record.explicit.keys());
    for(const dep of record.stars) {
        for(const key of exported(dep,seen)) if(key!=='default') names.add(key);
    }
    return [...names];
}
function link(record) {
    const bindings=[],namespace=[],locals=new Set();
    function required(source,key) {
        const binding=resolve(source,key);
        if(!binding||binding===ambiguous)
            resolution((binding?'ambiguous':'missing')+' export '+JSON.stringify(key)+' in '+source.url);
        return binding;
    }
    for(const [id,{source,key}] of record.imports) bindings.push([id,required(source,key)]);
    for(const [key,{id}] of record.explicit) {
        required(record,key);
        if(id!==undefined&&!record.imports.has(id)) locals.add(id);
    }
    for(const key of exported(record).sort()) {
        const binding=resolve(record,key);
        if(binding&&binding!==ambiguous) namespace.push([key,binding]);
    }
    const {id,url,host,file,ranges,async,defaultName,script}=record;
    return {id,url,host,file,ranges,async,defaultName,script,bindings,namespace,
        kind:record.kind,data:record.data,
        locals:[...locals],deps:[...record.deps].map(x=>x.id)};
}

function run(file,args,options) {
    const result=spawnSync(file,args,{stdio:'inherit',...options});
    if(result.error) throw result.error;
    if(result.status!==0) {
        if(result.signal) console.error(file+' terminated with '+result.signal);
        process.exit(result.status||1);
    }
}
function compile(records,units,dir) {
    const hop=path.join(root,'out/js/hop');
    const env={...process.env,DYLD_LIBRARY_PATH:[path.join(hop,'lib/hop/3.7.0'),
        process.env.DYLD_LIBRARY_PATH].filter(Boolean).join(':')};
    for(const unit of units) {
        if(unit.host||unit.data!==undefined) continue;
        const base=path.join(dir,unit.id?'module-'+unit.id:'hop');
        const source=base+'.js',output=base+'.scm';
        fs.writeFileSync(source,records[unit.id].input);
        const names=items=>'('+items.map(x=>JSON.stringify(x)).join(' ')+')';
        const config='(:scheme-linked #t :scheme-imports '+names(unit.bindings.map(([id])=>id))+
            ' :scheme-exports '+names(unit.locals)+')';
        run(path.join(hop,'bin/hopc'),['-O2','-fno-ccall','-fno-propcache','-fno-pce',
            '--js-option','scheme-host','true','--js-no-commonjs-export',
            ...(unit.script?['--js-option','scheme-globals','true']:
                ['--js-option','scheme-module','true','--js-config',config]),
            '--safe','-s','-o',output,source],{env});
        unit.forms=base+'.jsonl';
        const fd=fs.openSync(unit.forms,'w');
        try { run(path.join(root,'build/read-hop'),[output],{stdio:['ignore',fd,'inherit']}); }
        finally { fs.closeSync(fd); }
    }
    fs.writeFileSync(path.join(dir,'graph.json'),JSON.stringify(units));
}
if(require.main===module) {
    try {
        const {records,units}=graph(process.argv[2],process.argv[4],process.argv[5]==='dynamic-script');
        compile(records,units,process.argv[3]);
    } catch(e) {
        if(!(e instanceof SyntaxError)&&!e.resolution) throw e;
        console.error('hop-coil: '+(e.resolution?'resolution ':'')+e.name+': '+e.message);
        process.exitCode=1;
    }
}
