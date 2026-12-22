// Archived copy. Layout it runs in: <dir>/setup.mjs, <dir>/probes/*.mjs, <dir>/current/ (tsc -p packages/kernel/tsconfig.json
// --outDir <dir>/current --declaration false --sourceMap false), <dir>/reader/ (the same for packages/bpmn-source),
// <dir>/node_modules -> packages/bpmn-source/node_modules; run from the repository root.
// F1 search harness: the clone's own compiled kernel (f1/current, f1/reader), with one tap at every settle pick.
// Run from the clone root (cwd), as rv22's probes do: test helpers are imported from the clone's packages.
import {registerHooks} from 'node:module';
const r=process.cwd();
const here=new URL('.',import.meta.url);
registerHooks({resolve(s,c,next){
 if(s==='@bpmn-lean/kernel'||s==='@bpmn-lean/kernel/testing')return {url:new URL('./current/'+(s.endsWith('testing')?'run':'index')+'.js',here).href,shortCircuit:true};
 if(s==='@bpmn-lean/bpmn-source')return {url:new URL('./reader/index.js',here).href,shortCircuit:true};
 return next(s,c);
},load(url,c,next){
 let out=next(url,c);
 if(url.endsWith('/f1/current/step.js')){
  const src=out.source.toString(), anchor='const firing = round.length > 0;';
  if(!src.includes(anchor))throw Error('anchor missing');
  return {...out,source:src.replace(anchor,anchor+' globalThis.choiceTap?.(state, batch, body, firing);')};
 }
 if(url.endsWith('/f1/current/feature/subscriptions/conditions.js')){
  const src=out.source.toString();
  if(!src.includes('\nfunction withdrawnBy('))throw Error('withdrawnBy missing');
  const tapAt='const recorded = rekindItem(state, item.id,';
  if(!src.includes(tapAt))throw Error('evaluateItem edge anchor missing');
  return {...out,source:src.replace('\nfunction withdrawnBy(','\nexport function withdrawnBy(').replace(tapAt,'globalThis.evalTap?.(state, item, detail, value.value); '+tapAt)};
 }
 return out;
}});
export const K=await import('./current/index.js');
export const C=await import('./current/feature/subscriptions/conditions.js');
export const Ord=await import('./current/step/order.js');
export const H=await import(r+'/packages/kernel/test/admission-refusal-support.ts');
export const W=await import(r+'/packages/kernel/test/a5-pairing-witnesses.ts');
export const O=await import(r+'/packages/differential/test/schedule-oracle.ts');
export const startI={kind:'start',instanceId:'I',variables:[],commandId:'s0'};
import {kernelProfileOptions} from './reader/kernel-reader/wire.js';
import {readFileSync} from 'node:fs';
export const standard=kernelProfileOptions(JSON.parse(readFileSync(r+'/profiles/bpmn-2.0.2/profile.json','utf8')).bpmn.relationships);

// The accuracy monitor. At every settle pick (not a join round), each open Conditional item under `edge` is evaluated
// on the current state, off the record: `rise` = an evaluation now would fire (lastValue != true, predicate true);
// `fall` = lastValue true, predicate false; `nullFalse` = lastValue null, predicate false (firing-equivalent to false).
// Each finding records the enabled-unit count (>1 = a schedule choice), the queued signals, and whether a queued fire
// withdraws the item (`doomed`).
export const M={on:true,picks:0,checked:0,err:0,findings:[],keys:new Set()};
const idOf=i=>JSON.stringify(i.id);
// Changed-at-concurrency candidates (the class the BC frame square does not cover): an evaluation whose firing-relevant
// record changes (`lastValue === true` flips) on an item open at the latest settle pick, when that pick had more than one
// enabled unit. Over-approximates "a co-offerer changes the value": it does not check that the other unit offers it.
M.recent={options:0,open:new Set()};M.changed=[];M.changedKeys=new Set();M.inTap=false;
globalThis.evalTap=(state,item,detail,value)=>{
 if(!M.on||M.inTap)return;
 if((detail.lastValue===true)===(value===true))return;
 if(M.recent.options<2||!M.recent.open.has(idOf(item)))return;
 const f={element:item.element,last:detail.lastValue,now:value,options:M.recent.options,model:M.model};
 const key=JSON.stringify([f.element,f.last,f.now,f.model]);
 if(!M.changedKeys.has(key)){M.changedKeys.add(key);M.changed.push(f)}
};
globalThis.choiceTap=(state,batch,ctx,firing)=>{
 if(!M.on||firing)return;
 M.picks++;
 M.inTap=true;
 try{tapBody(state,batch,ctx)}finally{M.inTap=false}
};
function tapBody(state,batch,ctx){
 const all=Ord.enabledUnits(state,batch,Ord.idleChecks(state));
 M.recent={options:all.length,open:new Set(K.itemList(state.openItems).filter(i=>i.kind.tag==='conditional').map(idOf))};
 if(ctx.program.options.conditionalRetrigger!=='edge')return;
 const items=K.itemList(state.openItems).filter(i=>i.kind.tag==='conditional');
 let opts=null;
 for(const item of items){
  const trig=C.conditionOf(ctx,item); if(!trig)continue;
  M.checked++;
  const res=C.evaluateItem(ctx,item,trig,state);
  if(!res.ok){M.err++;continue}
  const [after,fires]=res.value;
  const now=K.itemList(after.openItems).find(i=>idOf(i)===idOf(item)).kind.detail.lastValue;
  const last=item.kind.detail.lastValue;
  const cls=fires?'rise':(last===true&&now===false)?'fall':(last===null&&now===false)?'nullFalse':null;
  if(!cls)continue;
  opts??=Ord.enabledUnits(state,batch,Ord.idleChecks(state));
  const queued=K.orderedValues(state.queuedSignals);
  const doomed=queued.some(sig=>{
   if(sig.tag!=='fire')return false;
   const fired=K.itemList(state.openItems).find(i=>JSON.stringify(i.id)===JSON.stringify(sig.item));
   if(fired===undefined)return false;
   const w=C.withdrawal(ctx,fired);
   return C.withdrawnBy(ctx,state,fired).some(k=>JSON.stringify(k)===idOf(item))||(w!==null&&C.region(state,w).some(sc=>JSON.stringify(sc)===JSON.stringify(item.scope)));
  });
  const f={cls,element:item.element,last,now,options:opts.length,optionTags:opts.map(o=>o.tag),queued:queued.map(s=>s.tag),doomed,model:M.model};
  const key=JSON.stringify([f.cls,f.element,f.options>1,f.queued.length>0,f.doomed,f.model]);
  if(!M.keys.has(key)){M.keys.add(key);M.findings.push(f)}
 }
}
// Harmful = rise or fall; a choice = more than one enabled unit.
export const harmful=f=>f.cls!=='nullFalse';
export function summary(){const h=M.findings.filter(harmful);return {picks:M.picks,checked:M.checked,err:M.err,findings:M.findings.length,harmful:h.length,harmfulAtChoice:h.filter(f=>f.options>1).length,harmfulUndoomed:h.filter(f=>!f.doomed).length}}
