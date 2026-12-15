function read(object, key) {
    console.log(Object.prototype.hasOwnProperty.call(object,key) + " " + object[key]);
}
const entry = {price: 2, qty: 3, missing: undefined};
const keys = Object.keys(entry);
for (const key of keys) read(entry, key);
Object.defineProperty(entry, "price", {get: function() { return this.qty * 10; }});
read(entry, keys[0]);
entry.qty = 7;
read(entry, keys[0]);
delete entry.qty;
read(entry, keys[1]);
const child = Object.create(entry);
child.qty = 8;
read(child, keys[0]);
read(child, keys[1]);
const large = {a:1,b:2,c:3,d:4,e:5,f:6,g:7,h:8,i:9};
for (const key of Object.keys(large)) read(large,key);
