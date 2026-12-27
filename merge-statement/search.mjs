// A bounded search over generated models: node merge-statement/search.mjs <seconds> [first] [step] [family|gap|cycle|all]
import * as X from './libmain.mjs';import {explore,js,conditions,rng} from './statement.mjs';import {family,gapRun} from './models.mjs';import {cycle} from './cycle.mjs';import {wide} from './wide.mjs';
const [,,secs='15',first='1',step='1',which='all']=process.argv,T0=Date.now(),lim=Number(secs)*1000;
const built=new Map(),tot={},cases={},bad=new Map(),refusedWhy=new Map(),exercised={};let programs=0,endless=0,ended=0,refused=0,two=0,runs=0;
const add=(label,m,orders)=>{if(!m)return;if(m.refusals.length){refused++;for(const c of new Set(m.refusals.map(r=>r.code).filter(Boolean)))refusedWhy.set(c,(refusedWhy.get(c)??0)+1);return}
 // A closure that keeps throwing at itself has no end; the kernel ends it by its fuel, and it is no case here.
 let steps=0;try{const t=X.run(m.program,m.stimuli,()=>0,()=>{},()=>{if(++steps>250)throw Error('endless')});if(t.out.at(-1)!=='ok'){ended++;return}}catch(e){if(e.message!=='endless')throw e;endless++;return}
 programs++;const e=explore(m,m.stimuli,orders,{ms:Math.max(500,lim-(Date.now()-T0))});runs+=e.runs;if(e.outs.length>1){two++;console.log('TWO RESULTS',label)}
 for(const [k,v] of Object.entries(e.stats))if(typeof v==='number')tot[k]=(tot[k]??0)+v;else if(k==='kinds'||k==='selfQueue'||k==='selfLast'||k==='untold'||k==='unnamed')for(const [q,n] of Object.entries(v))tot[k+' '+q]=(tot[k+' '+q]??0)+n;
 for(const [c,o] of Object.entries(e.stats.cases)){exercised[c]=(exercised[c]??0)+1;for(const [k,n] of Object.entries(o)){const q=(cases[c]??={});q[k]=(q[k]??0)+n}}
 for(const v of e.violations){const k=v.condition+'|'+String(v.why??'').slice(0,40)+'|'+String(v.n??v.x??v.by??'').replace(/\d+/g,'#').replace(/@.*/,'')+'|'+String(v.a??'').replace(/\d+/g,'#');const o=bad.get(k);if(!o)bad.set(k,[1,label,v,m.size??99]);else{o[0]++;if((m.size??99)<o[3])bad.set(k,[o[0],label,v,m.size??99])}}};
const tryIt=f=>{try{return f()}catch(e){built.set(String(e.message).slice(0,60),(built.get(String(e.message).slice(0,60))??0)+1);if(/^\{|codec|refusal|not strictly|AssertionError/.test(String(e.message))||e.code==='ERR_ASSERTION')return null;throw e}};
for(let i=Number(first);Date.now()-T0<lim;i+=Number(step)){
 if(which==='all'||which==='wide')add('wide '+i,tryIt(()=>wide(i)),6);
 if(Date.now()-T0<lim&&(which==='all'||which==='family'))add('family '+i,tryIt(()=>family(i)),6);
 if(Date.now()-T0<lim&&(which==='all'||which==='cycle'))add('cycle '+i,tryIt(()=>cycle(i)),6);
 if(Date.now()-T0<lim&&(which==='all'||which==='gap'))add('gap '+i,tryIt(()=>gapRun(i)),4);
}
console.log('accepted',programs,'refused',refused,'runs',runs,'two results',two,'endless',endless,'input not committed',ended);console.log(js(tot));console.log('refusals',js([...refusedWhy].sort((a,b)=>b[1]-a[1]).slice(0,8)),built.size?'not built '+js([...built].slice(0,5)):'');
for(const c of conditions)console.log(c.padEnd(10),'programs',exercised[c]??0,'|',Object.entries(cases[c]??{}).sort((a,b)=>b[1]-a[1]).slice(0,14).map(([k,v])=>(k||'-')+' '+v).join(', ')||'UNTESTED');
console.log('violations of',bad.size,'kinds');for(const [k,[n,l,v]] of [...bad].sort((a,b)=>b[1][0]-a[1][0]).slice(0,8))console.log(n,l,k,js(v).slice(0,700));
if(bad.size||two||!programs)process.exitCode=1;
