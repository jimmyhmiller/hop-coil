"use strict";
const handled=Promise.reject("handled later");
Promise.resolve().then(()=>handled.catch(()=>{}));
Promise.reject("unhandled");
