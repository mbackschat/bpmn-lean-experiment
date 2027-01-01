// One source of the fresh set, held to the frozen statement: node seated/gate.mjs <source> <seconds> [models of the set] [first seed]
// The first models that are accepted, lie in the class, have two units that may be under way together and differ from each other are the set;
// what follows until the time ends is held to the claims only. Every line begins with READING.
import * as X from './libmain.mjs';import {family,gapRun,rng} from './models.mjs';import {cycle} from './cycle.mjs';import {wide} from './wide.mjs';import {watcher,show} from './watch.mjs';import {movingOf} from './moving.mjs';import {contentOf} from './content.mjs';import {uncoveredLine} from './features.mjs';
const {js,A,L,T}=X,[,,source,secs='20',want='100',first]=process.argv,until=performance.now()+Number(secs)*1000,size=Number(want);
const say=(...a)=>console.log(a.join(' ').split('\n').map(l=>'READING '+l).join('\n'));
const w=watcher({frozen:{carried:'host'}},{moving:true,origin:{frozen:{carried:'host'}}}),tot={},add=(k,n=1)=>{tot[k]=(tot[k]??0)+n},seen=new Set(),two=[];
const set={all:0,covered:0,due:0,dueCovered:0,apart:0,ordinary:0},more={all:0};let endless=0,uncompared=0;
// The names of elements, flows and boundary Events in their order of appearance, so that two drawings that differ in these alone are one model.
const shapeOf=program=>{const names=new Set([...program.elements.flatMap(e=>[T.elementHeader(e).id,...(T.elementEnvelope(e)?.boundaries??[]).map(q=>q.id)]),...program.flows.map(f=>f.id)]),order=new Map();
 return js([program.elements,program.flows,program.processes]).replace(/"((?:[^"\\]|\\.)*)"/g,(t,v)=>{if(!names.has(v))return t;if(!order.has(v))order.set(v,order.size);return '#'+order.get(v)})};
/** Holds one accepted program to the statement; `run` gives its results under many orders. */
function take(program,label,run){
 if(program.elements.some(e=>A.readingOf(program).compensates(e))){add('outside the class: compensation throw');return}if(program.elements.some(L.inclusiveJoin)){add('outside the class: Inclusive join');return}
 let m;try{m=movingOf(program)}catch(e){if(e.message!=='too many pairs')throw e;m=null}if(m!==null&&!m.pairs.length){add('in the class, never two units under way together');return}
 const key=shapeOf(program);if(seen.has(key)){add('the same model again');return}seen.add(key);const inSet=set.all<size,due=w.due,why=m===null?{ordinary:false,apart:false,text:'table too large'}:m.conflicts.length?uncoveredLine(program,m):null;
 w.label=label;w.size=program.elements.length;w.on=true;run();w.on=false;const really=w.due>due;if(!inSet){more.all++;return}
 set.all++;if(why===null)set.covered++;else{set.apart+=why.apart?1:0;set.ordinary+=why.ordinary?1:0;say('UNCOVERED',source,label,'('+program.elements.length+' elements)',really?'':'never due together in a run','|',why.text)}
 if(really){set.due++;set.dueCovered+=why===null?1:0}}
w.on=false;let seed;
const drawings={family,cycle,gap:gapRun,wide};
if(source in drawings){seed=Number(first??9000001);const from=seed;
 for(;performance.now()<until;seed++){let m;try{m=drawings[source](seed)}catch(e){if(!(/^\{|codec|refusal|not strictly/.test(String(e.message))||e.code==='ERR_ASSERTION'))throw e;add('not built');continue}
  if(!m){add('not built');continue}if(m.refusals.length){add('refused');continue}add('accepted');const i=seed;
  take(m.program,source+' '+i,()=>{const outs=new Set(),tap=globalThis.seatedStep;let steps=0,long=false;globalThis.seatedStep=(...a)=>{if(++steps>600)throw Error('endless');tap(...a)};
   for(let o=0;o<10;o++){const r=rng(o*97+i*31+5),picks=[];r();steps=0;w.picks=()=>picks.slice(0,40);try{outs.add(contentOf(m.program,X.run(m.program,m.stimuli,n=>{const p=o===0?0:o===1?n-1:Math.floor(r()*n)%n;picks.push(p);return p})));add('runs')}catch(e){if(e.message!=='endless')throw e;long=true;break}}
   globalThis.seatedStep=tap;if(long)endless++;else if(outs.size>1)two.push(w.label)})}
 say('seeds',source,from,'to',seed-1);
}else{
 const D=await import('../packages/differential/test/schedule-oracle-families.ts'),S=await import('../packages/differential/test/schedule-oracle.ts'),G=await import('../packages/differential/test/schedule-oracle-gate.ts');
 const f=D.families.find(q=>q.name===source);if(f===undefined)throw Error('no source '+source);seed=Number(first??640000001);const from=seed;
 for(;performance.now()<until;seed++)for(const shape of f.draw(seed,f.perSeed)){if(performance.now()>=until)break;const program=S.programOf(shape.json);if(G.admissionOf(program).code!==null){add('refused');continue}add('accepted');
  take(program,source+' seed '+seed+' '+shape.tag,()=>{const v=S.checkModel(shape.json,{...f.bounds,cap:60,total:1500,deadline:performance.now()+1500},shape.scripted);add('runs',v.orders);add('verdict '+(v.tier??'none'));if(v.orders<2)uncompared++;if(v.tier==='data'||v.tier==='journal')two.push(w.label+' '+v.tier)})}
 say('seeds',source,from,'to',seed-1);
}
say('GATE G1',source+': models with two results',two.length,two.slice(0,40).join('; '),'| endless, not compared',endless,'| fewer than two orders run',uncompared);
say('GATE G2',source+': claim 1 broken in',w.found.size,'ways, claim 2 in',w.origins.size,', claim 3 in',w.untold.size);
say('GATE G4 set',source+': covered',set.covered,'of',set.all,'different models'+(set.all<size?', FEWER than '+size:''),'| uncovered with an ordinary cause',set.ordinary,'| uncovered only between two copies of one level',set.apart);
say('beside it',source+': really due together in a run',set.dueCovered,'of',set.due,'covered | further models held to the claims only',more.all,'| states',w.states,'pairs',w.pairs,'due together',w.due);
say('counts',source,js(Object.fromEntries(Object.entries(tot).sort())),'| units that name no element',js([...w.skipped]));
for(const [title,map,ex] of [['claim 1',w.found,420],['claim 2',w.origins,0],['claim 3',w.untold,160]])if(map.size)say('BROKEN',title,source+'\n'+show(map,12,ex));
say('due together and in conflict by one step',source+'\n'+show(w.clash,6,120));
