// The named models under many orders: node seated/named.mjs <orders> [name...]
import * as X from './libmain.mjs';import {models,family,gap,gapRun,own,set,rng} from './models.mjs';import {watcher,show} from './watch.mjs';import {shapes} from './shapes.mjs';import {movingOf} from './moving.mjs';
const {H,js}=X,[,,orders='40',...only]=process.argv;
const all={...models,...shapes,family20137:()=>family(20137),gap5801:()=>gapRun(5801)};
const w=watcher({frozen:{carried:'host'}},{moving:true,origin:{frozen:{carried:'host'}}});
const add=(m,k,n=1)=>m.set(k,(m.get(k)??0)+n);let bad=0;
for(const [name,f] of Object.entries(all)){if(only.length&&!only.includes(name))continue;let m;try{m=f()}catch(e){console.log('##',name,'NOT BUILT',String(e.message).slice(0,200));continue}
 const refused=[...new Set((m.refusals??[]).map(r=>r.code??js(r).slice(0,80)))];w.label=name;w.size=m.program.elements.length;w.on=refused.length===0;
 const before=[w.states,w.pairs,w.menus,new Map([...w.found].map(([k,v])=>[k,v.n]))],outs=new Map();
 for(let o=0;o<Number(orders);o++){const r=rng(o*97+5);r();const picks=[];w.picks=()=>picks.slice();const t=X.run(m.program,m.stimuli,n=>{const p=o===0?0:o===1?n-1:Math.floor(r()*n)%n;picks.push(p);return p});
  const k=js([t.out,t.state?.variables,t.state?.status,X.entries(t.state?.openItems??null).map(([,i])=>i.element).sort()]);add(outs,k)}
 const fell=[...w.found].filter(([k,v])=>v.n!==(before[3].get(k)??0)).map(([k,v])=>k+' '+(v.n-(before[3].get(k)??0)));if(fell.length)bad++;
 let cov='';if(!refused.length){const q=movingOf(m.program);cov=`| moving ${q.pairs.length} pairs, ${q.conflicts.length?'NOT covered: '+js(q.conflicts[0]):'covered'}`}
 console.log('##',name,refused.length?'refused '+refused:'ACCEPTED','| results',outs.size,'| last input',[...outs.keys()][0].slice(0,60),'| states',w.states-before[0],'pairs',w.pairs-before[1],'menus',w.menus-before[2],'|',fell.join('; ')||'holds',cov);}
console.log('READING GATE G2 named models: claim 1 broken in',w.found.size,'ways, claim 2 in',w.origins.size,', claim 3 in',w.untold.size);console.log('violations\n'+show(w.found));console.log('due together, not in Moving\n'+show(w.untold));console.log('due together and in conflict by one step\n'+show(w.clash));console.log('new without a step from what stood\n'+show(w.origins,12,0));console.log('units without an element',js([...w.skipped]));
