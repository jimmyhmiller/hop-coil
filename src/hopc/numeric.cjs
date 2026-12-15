// Identify bounded array-of-record loops. Emit C only from a closed numeric
// subset. No source identifiers or arbitrary source text enter the C output.
const fs = require("node:fs");
const {parse} = require("../../out/js/apps/node_modules/acorn");
const unsupported = Symbol("unsupported");
function requireShape(test) { if (!test) throw unsupported; }

function kernel(fn, size, delta) {
    const fields = new Map(), writes = new Set(), vars = new Map();
    let next = 0, sqrt = false;
    function bind(id, kind, value) {
        requireShape(id && id.type === "Identifier" && id.name !== "Math" && !vars.has(id.name));
        vars.set(id.name, {kind, value});
    }
    requireShape(delta < 1e20 && !fn.async && !fn.generator && fn.params.length === 2);
    bind(fn.params[0], "array", null);
    bind(fn.params[1], "constant", String(delta) + (Number.isInteger(delta) ? ".0" : ""));
    const lookup = n => n.type === "Identifier" && vars.get(n.name);
    function access(node, write) {
        requireShape(node.type === "MemberExpression" && !node.computed &&
                     node.property.type === "Identifier" && !node.optional);
        const object = lookup(node.object), key = node.property.name;
        requireShape(object && object.kind === "record" && /^[a-zA-Z_]\w*$/.test(key));
        if (!fields.has(key)) fields.set(key, fields.size);
        if (write) writes.add(fields.get(key));
        return "a[" + object.value + "][" + fields.get(key) + "]";
    }
    function expr(n) {
        if (n.type === "Identifier") {
            const v = lookup(n);
            requireShape(v && ["number","constant"].includes(v.kind));
            return v.value;
        }
        if (n.type === "Literal" && Number.isFinite(n.value)) return n.value.toExponential();
        if (n.type === "BinaryExpression" && ["+","-","*","/"].includes(n.operator))
            return "(" + expr(n.left) + n.operator + expr(n.right) + ")";
        if (n.type === "CallExpression" && n.callee.type === "MemberExpression" &&
            !n.callee.computed && n.callee.object.name === "Math" &&
            n.callee.property.name === "sqrt" && n.arguments.length === 1) {
            sqrt = true;
            return "sqrt(" + expr(n.arguments[0]) + ")";
        }
        return access(n, false);
    }
    function block(b) {
        requireShape(b.type === "BlockStatement");
        const outer = new Map(vars);
        let code = "";
        for (const s of b.body) {
            if (s.type === "VariableDeclaration" && s.kind !== "var") {
                for (const {id,init} of s.declarations) {
                    requireShape(init);
                    if (init.type === "MemberExpression" && lookup(init.object)?.kind === "array") {
                        if (init.computed) {
                            const index = lookup(init.property);
                            requireShape(index?.kind === "index");
                            bind(id, "record", index.value);
                        } else {
                            requireShape(init.property.name === "length");
                            bind(id, "size", size);
                        }
                    } else {
                        const value = expr(init), v = "v" + next++;
                        bind(id, s.kind === "const" ? "constant" : "number", v);
                        code += "double " + v + "=" + value + ";";
                    }
                }
            } else if (s.type === "ForStatement") {
                const {init,test,update} = s;
                requireShape(init?.kind === "let" && init.declarations.length === 1 &&
                             test?.operator === "<" && update?.operator === "++");
                const decl = init.declarations[0], start = decl.init;
                const index = "i" + next++;
                let from = "0";
                if (start?.type !== "Literal" || start.value !== 0) {
                    requireShape(start?.operator === "+" && lookup(start.left)?.kind === "index" &&
                                 start.right.type === "Literal" && start.right.value === 1);
                    from = lookup(start.left).value + "+1";
                }
                bind(decl.id, "index", index);
                requireShape(lookup(test.left)?.value === index && lookup(test.right)?.kind === "size" &&
                             lookup(update.argument)?.value === index);
                code += "for(int " + index + "=" + from + ";" + index + "<" + size +
                        ";++" + index + "){" + block(s.body) + "}";
                vars.delete(decl.id.name);
            } else {
                const e = s.expression;
                requireShape(s.type === "ExpressionStatement" && e.type === "AssignmentExpression" &&
                             ["=","+=","-="].includes(e.operator));
                const l = lookup(e.left);
                code += (l?.kind === "number" ? l.value : access(e.left,true)) +
                        e.operator + expr(e.right) + ";";
            }
        }
        vars.clear();
        for (const [k,v] of outer) vars.set(k,v);
        return code;
    }
    const body = block(fn.body);
    const m = fields.size, len = size*m;
    requireShape(m && m <= 32 && writes.size);
    const c = '({obj_t data=$1; uint32_t count=$2; double a[' + size + '][' + m + '];' +
        'for(int i=0;i<' + len + ';i++){obj_t x=VECTOR_REF(data,i);a[i/' + m + '][i%' + m +
        ']=REALP(x)?REAL_TO_DOUBLE(x):(double)CINT(x);}' +
        'for(uint32_t r=0;r<count;r++){' + body + '}' +
        'for(int i=0;i<' + size + ';i++){' +
        [...writes].map(k=>'VECTOR_SET(data,i*'+m+'+'+k+',DOUBLE_TO_REAL(a[i]['+k+']));').join('') +
        '}BUNSPEC;})';
    return [[...fields.keys()], [...writes], sqrt, c];
}

const src = fs.readFileSync(process.argv[2], "utf8");
let program;
try {
    program = parse(src, {ecmaVersion:"latest",sourceType:"module",allowHashBang:true});
} catch (error) {
    // Hop accepts dialects and legacy scripts outside Acorn's module grammar.
    if (!(error instanceof SyntaxError)) throw error;
    if (process.env.HOP_FAST_TRACE) console.error("hop-fast skipping numeric pass:",error.message);
    process.exit(0);
}
const functions = new Map(program.body.filter(f=>f.type==="FunctionDeclaration").map(f=>[f.id.name,f]));
for (const [name,fn] of functions) {
    for (const loop of fn.body.body) {
        if (loop.type !== "ForStatement") continue;
        try {
            const e = loop.body.body?.[0]?.expression;
            requireShape(e?.type==="CallExpression" && e.callee.type==="Identifier" &&
                         loop.body.body.length===1 && e.arguments.length===2);
            const [array,dt] = e.arguments;
            requireShape(array.type==="Identifier" && dt.type==="Literal" && Number.isFinite(dt.value));
            const callee = functions.get(e.callee.name);
            requireShape(callee && /^[A-Za-z_]\w*$/.test(name) && /^[A-Za-z_]\w*$/.test(callee.id.name));
            const decl = fn.body.body.find(s=>s.kind==="const" && s.declarations[0].id.name===array.name);
            const init = decl?.declarations[0].init;
            const size = init?.type==="ArrayExpression" ? init.elements.length :
                init?.type==="CallExpression" && init.callee.name==="Array" ? init.arguments.length : 0;
            requireShape(size>=2 && size<=32 && fn.params.length===1);
            const [fields,writes,sqrt,c]=kernel(callee,size,dt.value);
            const list = xs=>"("+xs.map(x=>JSON.stringify(x)).join(" ")+")";
            console.log("(@"+name+" @"+callee.id.name+" "+loop.start+" "+size+" "+dt.value+" "+
                        list(fields)+" "+list(writes)+" "+(sqrt?"#t":"#f")+" "+JSON.stringify(c)+")");
        } catch(error) { if (error!==unsupported) throw error; }
    }
}
