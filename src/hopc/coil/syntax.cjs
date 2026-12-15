// Validate early errors that Hop's extended grammar can accept or defer
// until code generation. Select the script or module compilation path.
'use strict';
const fs=require('node:fs');
const path=require('node:path');
const {parse}=require(path.resolve(__dirname,'../../../out/js/apps/node_modules/acorn'));
// A closed AOT script can keep its top-level bindings private when
// there is no way to reach the global object. A sloppy ordinary call
// may supply that object as this. Arrow functions inherit this, even
// when the surrounding script has a strict directive.
function exposesGlobals(tree) {
    function visit(node,receiver,strict) {
        if(!node||typeof node!=='object') return false;
        if(node.type==='ThisExpression') return receiver;
        if(node.type==='Identifier'&&['globalThis','global','eval','Function'].includes(node.name)) return true;
        if(node.type==='Program'||/Function(?:Declaration|Expression)$/.test(node.type)) {
            const body=node.type==='Program'?node.body:node.body.body;
            if(Array.isArray(body)) for(const item of body) {
                if(!item.directive) break;
                if(item.directive==='use strict') strict=true;
            }
            if(node.type!=='Program'&&node.type!=='ArrowFunctionExpression') receiver=!strict;
        }
        if(node.type==='ClassBody') strict=true;
        return Object.values(node).some(x=>visit(x,receiver,strict));
    }
    return visit(tree,true,false);
}
const {hasDynamicImport}=require('./modules.cjs');
const file=process.argv[2];
const code=fs.readFileSync(file,'utf8');
let tree;
function validate(sourceType) {
    return tree=parse(code,{ecmaVersion:'latest',sourceType});
}
try {
    let script;
    const goal=process.argv[4]||'auto';
    if(goal==='script') script=validate('script');
    else if(goal==='module'||file.endsWith('.mjs')) validate('module');
    else {
        try { script=validate('script'); }
        catch(e) {
            if(!(e instanceof SyntaxError)||file.endsWith('.cjs')) throw e;
            // Bundled .js modules may include static imports, import.meta
            // or top-level await. Keep the script diagnostic for scripts.
            try { validate('module'); }
            catch(moduleError) {
                if(!(moduleError instanceof SyntaxError)) throw moduleError;
                throw e;
            }
        }
    }
    if(process.argv[5]) fs.writeFileSync(process.argv[5],JSON.stringify(require('./function-text.cjs').ranges(tree,code)));
    if(process.argv[5] && process.argv[6]==='--locations') {
        const parts=JSON.parse(fs.readFileSync(process.argv[7],'utf8'));
        const map=require('./locations.cjs').locations(tree,code,parts);
        fs.writeFileSync(process.argv[5]+'.locations',JSON.stringify(map));
    }
    if(!script&&process.argv[3]==='--source-type') console.log('module');
    else if(script&&hasDynamicImport(script)) console.log('dynamic-script');
    else console.log(!!script&&(goal==='script'||!file.endsWith('.cjs'))&&exposesGlobals(script));
} catch(e) {
    if(!(e instanceof SyntaxError)) throw e;
    console.error('hop-coil: SyntaxError: '+file+': '+e.message);
    process.exitCode=1;
}
