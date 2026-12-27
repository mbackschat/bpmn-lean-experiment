// The named programs, one at a time: node merge-statement/named.mjs <name> [orders] [plant]
import * as X from './libmain.mjs';import {explore,js,conditions} from './statement.mjs';import {models as named} from './models.mjs';import {kinds} from './kinds.mjs';const models={...named,...kinds};
const [,,names,orders='40',plant,brief]=process.argv;for(const name of names.split(',')){const m=models[name]();
const refused=[...new Set(m.refusals.filter(r=>r.code).map(r=>r.code+'@'+r.element))];
const e=explore(m,m.stimuli,Number(orders),{plant:plant||undefined,ms:15000});
console.log('##',name,refused.length?'REFUSED '+refused.join(' '):'accepted','| results',e.outs.length,'in',e.runs,'orders',plant?'| PLANTED '+plant:'');
const {cases,...rest}=e.stats;if(!brief)console.log(js(rest));if(brief)console.log('  ',Object.keys(rest.kinds).join(' '),'| unnamed',js(rest.unnamed),'| untold',js(rest.untold));if(!brief)for(const c of conditions)if(cases[c])console.log('  ',c.padEnd(10),Object.entries(cases[c]).map(([k,v])=>(k||'-')+' '+v).join(', '));
console.log('   violations',e.violations.length,js(Object.entries(Object.groupBy(e.violations,v=>v.condition)).map(([k,v])=>[k,v.length])));
const seen=new Set();for(const v of e.violations.sort((a,b)=>a.trace.length-b.trace.length)){if(seen.has(v.condition)&&seen.size>5)continue;const k=v.condition+(v.n??v.x??v.by??'').replace(/\d/g,'');if(seen.has(k))continue;seen.add(k);if(seen.size>4)break;console.log('  V',js(v).slice(0,900))}
if(e.outs.length>1)for(const [o,c] of e.outs.slice(0,3))console.log('  R',c,o.slice(0,300));}
