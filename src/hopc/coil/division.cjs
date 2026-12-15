'use strict';

// For a bounded nonnegative numerator, round the reciprocal upward.
// If n*(m*d-2^k) < 2^k then n*m/2^k cannot cross the next integer.
// Check both the proof and fixnum capacity in exact arithmetic.
function reciprocal(upper,d) {
    if(!Number.isSafeInteger(upper)||upper<0||!Number.isSafeInteger(d)||d<=0) return;
    const limit=BigInt(upper),divisor=BigInt(d);
    for(let k=0;k<=62;k++) {
        const unit=1n<<BigInt(k),m=(unit+divisor-1n)/divisor;
        if(limit*m>=(1n<<62n)||m>=(1n<<62n)) return;
        if(limit*(m*divisor-unit)<unit) return {m:String(m),shift:String(k)};
    }
}

// Only emit the unchecked product when the preceding range analysis
// covers every iteration and the divisor is an exact positive constant.
function remainder(x,upper,d) {
    if(typeof d!=='string'||!/^[1-9]\d*$/.test(d)) return;
    const plan=reciprocal(upper,Number(d));
    if(plan) return ['%fx-remainder/u',x,plan.m,plan.shift,d];
}

module.exports={reciprocal,remainder};
