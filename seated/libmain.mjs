// Loads the compiled kernel with three taps in memory: what ran and what stands after every single step of a closure, one visit of
// admission's closure walk taken alone, and the functions of its table that the package does not publish. No file of dist changes.
import {registerHooks} from 'node:module';
import assert from 'node:assert/strict';
const root=new URL('../',import.meta.url).href,dist=root+'packages/kernel/dist/';
const swap=(s,a,b)=>{assert.equal(s.split(a).length,2,'not once: '+a);return s.replace(a,()=>b)};
registerHooks({resolve(s,c,next){
 if(s==='@bpmn-lean/kernel')return {url:dist+'index.js',shortCircuit:true};
 if(s==='@bpmn-lean/kernel/testing')return {url:dist+'run.js',shortCircuit:true};
 if(s==='@bpmn-lean/kernel/admission')return {url:dist+'admission-registry.js',shortCircuit:true};
 return next(s,c);
},load(url,c,next){
 const r=next(url,c);let s;
 if(url===dist+'step.js'){
  s=swap(String(r.source),'let log = runRecord(emptyRunLog, unit);','let log = runRecord(emptyRunLog, unit); globalThis.seatedOpen?.(ctx.program, state, unit);');
  s=swap(s,'let ran;\n        if (next !== undefined) {','let ran; const before_ = state;\n        if (next !== undefined) {');
  s=swap(s,'round = drawnRound(choice, fuel, round);','if (!firing) globalThis.seatedRound?.(ctx.program, state, round);\n            round = drawnRound(choice, fuel, round);');
  s=swap(s,'state = stepped.value;\n        log = runRecord(log, ran);','state = stepped.value;\n        globalThis.seatedStep?.(ctx.program, before_, next, slot, ran, state, batch, round);\n        log = runRecord(log, ran);');
 }
 if(url===dist+'admission/flow/closure.js')s=swap(String(r.source),'const next = visited(visit, top);','const next = visited(visit, top); if (globalThis.oneVisit) { frontier.length = 0; frontier.push = () => 0; }');
 if(url===dist+'admission/flow/level.js')s=String(r.source)+'\nexport {awaited, besidePairs, closedPairs, levelsOf, firstPairs};';
 if(url===dist+'admission/flow/concurrency.js')s=String(r.source)+'\nexport {conflict, parallelJoin};';
 if(url===dist+'admission-registry.js')s=String(r.source)+'\nexport {reading as readingOf};';
 return s===undefined?r:{...r,source:s};
}});
export const K={...await import(dist+'index.js'),...await import(dist+'admission-registry.js')}, R=await import(dist+'run.js'), O=await import(dist+'step/order.js');
export const C=await import(dist+'admission/flow/concurrency.js'), W=await import(dist+'admission/flow/closure.js'), A=await import(dist+'admission-registry.js'), Ck=await import(dist+'admission/flow/check.js');
export const L=await import(dist+'admission/flow/level.js'), N=await import(dist+'admission/flow/occurrences.js'), F=await import(dist+'admission/flow.js');
export const T=await import(dist+'il/types.js'), Key=await import(dist+'state/key.js'), Slots=await import(dist+'state/slots.js'), Occ=await import(dist+'state/occurrence.js');
export const H=await import(root+'packages/kernel/test/admission-refusal-support.ts');
export const entries=m=>[...K.orderedEntries(m)];
export const make=(elements,paths,variables=['x','y','items'],opts={})=>{
 const p=H.wired({...H.base(),variables,elements,flows:paths.flatMap(q=>q.slice(1).map((b,i)=>H.flow(q[i]+'_'+b,q[i],b)))});
 Object.assign(p.options,opts);assert.equal(p.options.branchSchedule,'orderInvariant');
 const d=K.decodeProgram(p);assert(d.ok,JSON.stringify(d.refusal));
 const a=K.admitAll(d.value);return {p,program:d.value,refusals:a.refusals.concat(a.skipped)};
};
export const begin={kind:'start',commandId:'s',instanceId:'I',variables:[{name:'items',value:{kind:'stringList',value:['a','b']}}]};
export const complete=(id='U',n=1)=>({kind:'command',commandId:'c'+id+n,occurrence:{processInstanceId:'I',elementId:id,activation:n},action:{kind:'completeUserTask',values:[]}});
/** One run of `stimuli` in the order `pick` draws among the units the kernel itself allows next. */
export function run(program,stimuli,pick){
 let state=null;const out=[];
 for(const st of stimuli){
  const q=K.firingStimulusFromJson(st);assert(q.ok,JSON.stringify(q));
  const [,input,firing]=q.value;
  const r=R.runStepScheduled(program,state,input,firing,{tag:'choose',pick:n=>pick(n)});
  if(!r.ok){out.push(r.failure);break}
  state=r.value;out.push('ok');
 }
 return {state,out};
}
export const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
