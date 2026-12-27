// One generated model by its number: node merge-statement/one-family.mjs <seed> <orders>
import {explore,js} from './statement.mjs';import {family} from './models.mjs';
const m=family(Number(process.argv[2]));console.log(m.refusals.length?'REFUSED '+js(m.refusals.map(r=>r.code)):'accepted',m.program.elements.map(e=>js(e).slice(0,60)).length,'elements');
const e=explore(m,m.stimuli,Number(process.argv[3]),{ms:15000});console.log('results',e.outs.length,'in',e.runs,'runs',js(Object.entries(Object.groupBy(e.violations,v=>v.condition)).map(([k,v])=>[k,v.length])));
for(const v of e.violations.slice(0,2))console.log(js(v).slice(0,900));
console.log(m.program.elements.map(x=>js(x.header??x).slice(0,120)).join('\n').slice(0,2500));
