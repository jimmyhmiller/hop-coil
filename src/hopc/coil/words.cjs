// A signed Int32Array read only needs sign extension when a consumer
// can observe bits above bit 31. Track that demand backwards across a
// straight-line reduction, including its loop-carried words. This keeps
// a load followed by word operations in a single 32-bit representation.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const mask=x=>typeof x==='string'&&/^\d+$/.test(x)&&+x<=0xffffffff;
const lowInputs=new Set(['%js-int32','%js-lshr','%js-shr','%js-shl']);
const bitwise=new Set(['%bit-xor','%bit-ior','%bit-and']);
module.exports=function words(steps,params,values,test,next,after,inputs,guards,host) {
    if(!steps.some(([,v])=>is(v,'%js-i32-ref/u'))) return;
    const carried=new Map();
    for(const cell of inputs.values()) {
        if(cell.type==='word'&&!cell.index&&cell.incoming?.length&&
           cell.incoming.every(v=>v.lo>=-2147483648&&v.hi<=2147483647)&&
           params.some(([p])=>p===cell.id)) carried.set(cell.id,cell);
    }
    const exact=new Set();
    function need(x,low=false) {
        if(!Array.isArray(x)) {
            if(!low) exact.add(x);
            return;
        }
        if(is(x,'%fixnum/u')) return need(x[1],low);
        if(bitwise.has(x[0])) {
            if(is(x,'%bit-and')&&x.slice(1).some(v=>mask(is(v,'%fixnum/u')?v[1]:v))) low=true;
            need(x[1],low);
            need(x[2],low);
        } else if(lowInputs.has(x[0])) {
            need(x[2],true);
            if(x[0]!=='%js-int32') need(x[3],true);
        } else {
            // Control flow, addresses, arithmetic, storage and unknown
            // forms are observation points. Treat their inputs as exact.
            for(const operand of x) need(operand);
        }
    }
    need(test);
    need(next);
    // If the next iteration needs a full value, its producer needs
    // one too. Iterate until no requirement crosses another backedge.
    let changed;
    do {
        values.forEach((v,i)=>need(v,carried.has(params[i][0])));
        for(let i=steps.length-1;i>=0;i--) need(steps[i][1],!exact.has(steps[i][0]));
        changed=false;
        for(const id of carried.keys()) if(exact.has(id)) {
            carried.delete(id);
            changed=true;
        }
    } while(changed);
    const loads=new Set();
    for(const pair of steps) {
        const [id,x]=pair;
        if(!exact.has(id)&&is(x,'%js-i32-ref/u')) {
            pair[1]=['%js-u32-ref/u',...x.slice(1)];
            loads.add(id);
        } else if(bitwise.has(x?.[0])&&is(x[1],'%fixnum/u')&&loads.has(x[1][1])&&
                  is(x[2],'%fixnum/u')&&typeof x[2][1]==='string') {
            // The second operand of a logical instruction can absorb
            // the tag shift. Both operands have already been evaluated.
            pair[1]=[x[0],x[2],x[1]];
        }
    }
    if(!loads.size) return;
    // A zero-trip exit must keep the initial value too. Refuse to
    // truncate an initial word outside the signed range.
    for(const [id,c] of carried) {
        guards.push(['<=','-2147483648',c.name],['<=',c.name,'2147483647']);
        for(const write of after) if(write[2]===id)
            write[2]=host('ToInt32',['%fixnum/u',id]);
    }
    if(process.env.HOP_COIL_TRACE) console.error('low word loads:',loads.size,'reductions:',carried.size);
    if(carried.size&&steps.some(([id,x])=>loads.has(id)&&is(x[3],'%bit-and')))
        scaleOffsets(steps,params,values,after,carried,exact);
};

// Scheme tags an integer n as 2*n. Holding 2*n in the payload
// therefore gives the exact byte displacement 4*n in the register.
// For a masked lookup we can keep that extra shift across the whole
// bitwise chain. Its operands have at most 32 significant low bits,
// leaving room for both shifts. Undo the scale at *every* ordinary
// use, including a loop argument whose next value is also observed.
function scaleOffsets(steps,params,values,after,carried,exact) {
    const scaled=new Set(carried.keys());
    const indexed=x=>is(x,'%js-u32-ref/u')&&is(x[3],'%bit-and');
    const shift=x=>is(x,'%js-lshr')&&is(x[2],'%fixnum/u')&&is(x[3],'%fixnum/u')&&mask(x[3][1]);
    for(const [id,x] of steps) {
        if(indexed(x)||shift(x)||!exact.has(id)&&bitwise.has(x?.[0])) scaled.add(id);
    }
    const int=x=>['%fixnum/u',x];
    function normal(x) {
        if(!Array.isArray(x)) return scaled.has(x)?['fxsra',int(x),'1']:x;
        return x.map(normal);
    }
    function scale(x) {
        if(scaled.has(x)) return x;
        if(is(x,'%fixnum/u')) return scale(x[1]);
        if(mask(x)) return String(+x*2);
        if(indexed(x)) return ['%js-u32-offset/u',x[1],x[2],scale(x[3])];
        if(shift(x)) {
            // The mask removes bits above 31 and any bit shifted
            // into the new low position. JS masks shift counts too.
            const bits=+x[3][1]&31;
            return ['%bit-and',['fxsrl',int(scale(x[2])),String(bits)],String(2*(0xffffffff>>>bits))];
        }
        if(bitwise.has(x?.[0])) return [x[0],int(scale(x[1])),int(scale(x[2]))];
        return ['fxsll/wraparound',int(normal(x)),'1'];
    }
    for(const pair of steps) pair[1]=scaled.has(pair[0])?scale(pair[1]):normal(pair[1]);
    params.forEach(([id,init],i)=>{
        if(!carried.has(id)) {
            values[i]=normal(values[i]);
            return;
        }
        params[i][1]=scale(init);
        values[i]=scale(values[i]);
    });
    for(const write of after) write[2]=normal(write[2]);
    if(process.env.HOP_COIL_TRACE) console.error('scaled intermediates:',scaled.size);
}
