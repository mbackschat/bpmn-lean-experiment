import {registerHooks} from 'node:module';
import assert from 'node:assert/strict';
const root=new URL('file://'+process.cwd()+'/').href;
const dist=new URL('file://'+(process.env.KERNEL_DIST??process.cwd()+'/packages/kernel/dist')+'/').href;
const swap=(s,a,b)=>{assert(s.includes(a),a);return s.replace(a,()=>b)};
registerHooks({resolve(s,c,next){
 if(s==='@bpmn-lean/kernel'||s==='@bpmn-lean/kernel/testing')return {url:dist+(s.endsWith('testing')?'run':'index')+'.js',shortCircuit:true};
 return next(s,c);
},load(url,c,next){
 const r=next(url,c);let s;
 if(url===dist+'step/order.js')s=swap(String(r.source),'const options = enabledUnits(state, batch, idleScopes());','const options = globalThis.dueMenu(state);');
 if(url===dist+'step.js'){
  s=swap(String(r.source),'let stepped;\n        let ran;','let stepped;\n        let ran; const before_ = state;');
  s=swap(s,'state = stepped.value;\n        log = runRecord(log, ran);','state = stepped.value;\n        globalThis.stepped(before_, next, slot, ran, state);\n        log = runRecord(log, ran);');
  s=swap(s,'let log = runRecord(emptyRunLog, unit);','globalThis.opened(opening, state, unit); let log = runRecord(emptyRunLog, unit);');
 }
 if(url===dist+'admission/flow/concurrency.js')s=swap(String(r.source),'checkedWalk } from "./check.js";','checkedWalk as checkedWalk_ } from "./check.js";\nconst checkedWalk = (r, p, w, b) => ({ ...checkedWalk_(r, p, w, b), walk: w });')+'\nexport {stoppingAt, holding, heldWalk, pathBeside, joinBetween, continuation, conflict, takenBy, startedBy, joinHolders, againstHolders, pathOf, pairConflict, parallelJoin, inclusiveJoin, resumption, armedOn, begunInside, contested};';
 if(url===dist+'admission-registry.js')s=String(r.source)+'\nexport {reading as readingOf};';
 return s===undefined?r:{...r,source:s};
}});
export const K=await import(dist+'index.js'), R=await import(dist+'run.js'), O=await import(dist+'step/order.js');
export const C=await import(dist+'admission/flow/concurrency.js'), W=await import(dist+'admission/flow/closure.js'), A=await import(dist+'admission-registry.js');
export const L=await import(dist+'admission/flow/level.js'), N=await import(dist+'admission/flow/occurrences.js'), F=await import(dist+'admission/flow.js');
export const T=await import(dist+'il/types.js'), P=await import(dist+'il/paths.js'), Key=await import(dist+'state/key.js');
export const H=await import(root+'packages/kernel/test/admission-refusal-support.ts');
export const entries=m=>[...K.orderedEntries(m)];
export const text=k=>k.parent?text(k.parent)+'/'+k.step.tag[0]+(k.step.index===undefined?JSON.stringify(k.step):k.step.index+(k.step.ordinal===undefined?'':'.'+k.step.ordinal)+(k.step.round===undefined?'':'.'+k.step.round)):JSON.stringify(k.root,(_,v)=>typeof v==='bigint'?String(v):v);
const group=k=>['finish','ready'].includes((k.step??k.root).tag);
const ahead=(k,u)=>{const a=O.batchOf(k);for(let b=O.batchOf(u).parent;b;b=b.parent)if(!Key.compareUnitKey(a,b))return true;return false};
export const due=s=>O.enabledUnits(s,null,O.idleChecks(s)).filter(e=>e.tag!=='signal'||entries(s.queuedSignals).every(([k])=>group(k)||!ahead(k,e.unit)));
export const make=(elements,paths,variables=['x','y','items'],opts={})=>{
 const p=H.wired({...H.base(),variables,elements,flows:paths.flatMap(q=>q.slice(1).map((b,i)=>H.flow(q[i]+'_'+b,q[i],b)))});
 Object.assign(p.options,opts);assert.equal(p.options.branchSchedule,'orderInvariant');
 const d=K.decodeProgram(p);assert(d.ok,JSON.stringify(d.refusal));
 const a=K.admitAll(d.value);return {p,program:d.value,refusals:a.refusals.concat(a.skipped)};
};
export const begin={kind:'start',commandId:'s',instanceId:'I',variables:[{name:'items',value:{kind:'stringList',value:['a','b']}}]};
export const complete=(id='U',n=1)=>({kind:'command',commandId:'c'+id+n,occurrence:{processInstanceId:'I',elementId:id,activation:n},action:{kind:'completeUserTask',values:[]}});
export function run(program,stimuli,pick,onOpen,onStep){
 let state=null;const out=[];
 globalThis.dueMenu=s=>{globalThis.menu_=due(s);return globalThis.menu_};
 globalThis.opened=onOpen;globalThis.stepped=onStep;
 for(const st of stimuli){
  const q=K.firingStimulusFromJson(st);assert(q.ok,JSON.stringify(q));
  const [,input,firing]=q.value;
  const r=R.runStepScheduled(program,state,input,firing,{tag:'choose',pick:n=>pick(n)});
  if(!r.ok){out.push(r.failure);break}
  state=r.value;out.push('ok');
 }
 return {state,out};
}
