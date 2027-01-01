// Draws the generators' models again and compares the results of ten orders by content: node seated/two.mjs <first seed> <seeds> <seconds>
// `raw` counts the models that the comparison of the raw maps reports, which is what the first search did.
import * as X from './libmain.mjs';import {family,gapRun,rng} from './models.mjs';import {cycle} from './cycle.mjs';import {wide} from './wide.mjs';import {contentOf} from './content.mjs';
const {js}=X,[first,count,seconds]=process.argv.slice(2).map(Number),until=performance.now()+seconds*1000,raw=[],real=[],tot={};let i=first,steps=0;const add=k=>{tot[k]=(tot[k]??0)+1};
for(;i<first+count&&performance.now()<until;i++)for(const [name,draw] of Object.entries({family,cycle,gap:gapRun,wide})){globalThis.seatedStep=undefined;let m;try{m=draw(i)}catch(e){if(!(/^\{|codec|refusal|not strictly/.test(String(e.message))||e.code==='ERR_ASSERTION'))throw e;add('not built');continue}
 if(!m||m.refusals.length){add('refused');continue}
 const a=new Set(),b=new Set();let long=false;globalThis.seatedStep=()=>{if(++steps>600)throw Error('endless')};
 for(let o=0;o<10;o++){const r=rng(o*97+i*31+5);r();steps=0;let t;try{t=X.run(m.program,m.stimuli,n=>o===0?0:o===1?n-1:Math.floor(r()*n)%n)}catch(e){if(e.message!=='endless')throw e;long=true;break}
  a.add(js([t.out,t.state?.variables,t.state?.status,t.state&&X.entries(t.state.openItems).map(([,q])=>q.element).sort()]));b.add(contentOf(m.program,t))}
 if(long){add('endless');continue}add('accepted');if(a.size>1)raw.push(name+' '+i);if(b.size>1)real.push(name+' '+i)}
console.log('READING seeds',first,'to',i-1,js(tot),'| by raw maps',raw.length,raw.join('; '),'| BY CONTENT',real.length,real.join('; '));
