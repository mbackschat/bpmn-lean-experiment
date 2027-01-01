// The wide search: node seated/search.mjs <seconds> <seed> <generators|oracle>
// generators: the four drawings of the merge attempts; oracle: the families of the project's own schedule search, every order up to a bound.
import * as X from './libmain.mjs';import {family,gapRun,rng} from './models.mjs';import {cycle} from './cycle.mjs';import {wide} from './wide.mjs';import {watcher,show} from './watch.mjs';import {movingOf} from './moving.mjs';import {contentOf} from './content.mjs';
const {js,K,A}=X,[,,secs='20',seed='1',which='generators']=process.argv,until=performance.now()+Number(secs)*1000;
const w=watcher({literal:{},carried:{carried:true},carriedHost:{carried:'host'}},{moving:true,origin:{literal:{},carriedHost:{carried:'host'}}});
const tot={},add=(k,n=1)=>{tot[k]=(tot[k]??0)+n},uncovered=new Map(),clashing=new Set(),sizes=[];let failed=0;
const two=[];
const cover=(program,group)=>{let m;try{m=movingOf(program)}catch(e){if(e.message!=='too many pairs')throw e;add(group+' moving too large');return false}
 add(group+' covered',m.conflicts.length?0:1);if(m.conflicts.length){const [a,b,x,c]=m.conflicts[0],k=c+' '+a[0]+b[0]+(x?' across a loop':'');const o=uncovered.get(k);if(!o||program.elements.length<o[1])uncovered.set(k,[(o?.[0]??0)+1,program.elements.length,w.label,js(m.conflicts[0])]);else o[0]++}return true};
if(which==='generators'){
 const drawings={family,cycle,gap:gapRun,wide};
 const refusedAsExpected=e=>/^\{|codec|refusal|not strictly/.test(String(e.message))||e.code==='ERR_ASSERTION';
 for(let i=Number(seed);performance.now()<until;i++)for(const [name,draw] of Object.entries(drawings)){if(performance.now()>=until)break;let m;w.on=false;try{m=draw(i)}catch(e){if(!refusedAsExpected(e))throw e;add(name+' not built');continue}
  if(!m){add(name+' not built');continue}if(m.refusals.length){add(name+' refused');continue}
  w.on=true;w.label=name+' '+i;w.size=m.program.elements.length;if(!cover(m.program,name))continue;const outs=new Set();let steps=0,long=false;
  const tap=globalThis.seatedStep;globalThis.seatedStep=(...a)=>{if(++steps>600)throw Error('endless');tap(...a)};
  for(let o=0;o<10&&performance.now()<until;o++){const r=rng(o*97+i*31+5);r();steps=0;const picks=[];w.picks=()=>picks.slice(0,40);
   try{const t=X.run(m.program,m.stimuli,n=>{const p=o===0?0:o===1?n-1:Math.floor(r()*n)%n;picks.push(p);return p});add('runs');outs.add(contentOf(m.program,t))}
   catch(e){if(e.message!=='endless')throw e;long=true;break}}
  globalThis.seatedStep=tap;add(name+(long?' endless':' accepted'));if(!long&&outs.size>1)two.push(w.label)}
}else{
 const D=await import('../packages/differential/test/schedule-oracle-families.ts'),S=await import('../packages/differential/test/schedule-oracle.ts'),G=await import('../packages/differential/test/schedule-oracle-gate.ts');
 const at=new Map(D.families.map(f=>[f.name,{seed:Number(seed)*1000+1,wait:[],ms:0}]));
 while(performance.now()<until){const f=D.families.reduce((l,q)=>at.get(q.name).ms/q.share<at.get(l.name).ms/l.share?q:l),t=at.get(f.name),from=performance.now();
  w.on=false;if(!t.wait.length){t.wait.push(...f.draw(t.seed,f.perSeed));t.seed++}
  const shape=t.wait.shift();if(shape!==undefined){const program=S.programOf(shape.json);if(G.admissionOf(program).code!==null)add(f.name+' refused');else{
   w.label=f.name+' seed '+(t.seed-1)+' '+shape.tag;w.size=program.elements.length;w.on=true;
   const undone=program.elements.some(e=>A.readingOf(program).compensates(e));if(undone)add(f.name+' with a compensation throw, outside the statement');
   else if(cover(program,f.name)){add(f.name+' accepted');const v=S.checkModel(shape.json,{...f.bounds,cap:60,total:1500,deadline:Math.min(until,performance.now()+1500)},shape.scripted);add('runs',v.orders);if(v.tier==='data'||v.tier==='journal')two.push(w.label+' '+v.tier)}}}
  t.ms+=performance.now()-from}
}
console.log('READING',which,'seed',seed,'| states',w.states,'pairs',w.pairs,'beside',w.beside,'two instances',w.loop,'| menus',w.menus,'due together',w.due,'| two results',two.length,two.slice(0,60).join('; '));
console.log('READING counts',js(Object.fromEntries(Object.entries(tot).sort())));
console.log('READING violations of the statement\n'+show(w.found,20));
console.log('READING due together though Moving does not say so\n'+show(w.untold,20));
console.log('READING due together and in conflict by one step\n'+show(w.clash,20,160));
console.log('READING new in a level without a step from what stood there\n'+show(w.origins,20,0));
console.log('READING not covered: first conflict of each model\n'+[...uncovered].sort((a,b)=>b[1][0]-a[1][0]).slice(0,14).map(([k,v])=>'  '+v[0]+' models: '+k+'; smallest '+v[2]+' ('+v[1]+') '+v[3]).join('\n'));
console.log('READING units that name no element',js([...w.skipped]));
