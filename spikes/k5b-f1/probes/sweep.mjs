// Accuracy-monitor sweep: generated oracle shapes (all four families) over seeds, and the admitted orderInvariant corpus
// under every order of its own stimuli. Only admitted programs run. Writes one JSON line per model to argv[4].
import {K,O,M,summary,harmful} from '../setup.mjs';
import {appendFileSync,writeFileSync} from 'node:fs';
const r=process.cwd();
const S=await import(r+'/packages/differential/test/schedule-oracle-shapes.ts');
const [mode,a1,a2,out]=process.argv.slice(2);
writeFileSync(out,'');
const log=o=>appendFileSync(out,JSON.stringify(o)+'\n');
const t0=performance.now();
const tally={models:0,admitted:0,withConditional:0,orders:0,truncated:0,raced:0};
function run(tag,json,bounds,stimuli){
 const p=O.programOf(json); tally.models++;
 const ad=K.admit(p);
 const hasCond=JSON.stringify(json).includes('"condition"');
 if(ad!==null){log({tag,admit:ad});return}
 tally.admitted++; if(hasCond)tally.withConditional++;
 M.model=tag; const before=M.findings.length, picks=M.picks, checked=M.checked, cbefore=M.changed.length;
 const v=stimuli?O.everyOrder(p,stimuli,bounds.cap):O.checkModel(json,bounds);
 tally.orders+=v.orders; if(v.truncated)tally.truncated++; if(v.tier!=='none')tally.raced++;
 const found=M.findings.slice(before);
 log({tag,admit:null,cond:hasCond,tier:v.tier,orders:v.orders,sequences:v.sequences,truncated:v.truncated,racing:v.racing??null,picks:M.picks-picks,checked:M.checked-checked,findings:found,changed:M.changed.slice(cbefore)}); if(M.checked>checked)tally.monitored=(tally.monitored??0)+1;
}
if(mode==='shapes'){
 const seed0=Number(a1),seeds=Number(a2);
 for(let seed=seed0;seed<seed0+seeds;seed++){
  const g={depth:2,cap:720,total:20000};
  for(const s of S.shapes(seed,100))run(`shapes:${seed}:${s.tag}`,s.json,g);
  for(const s of S.roundShapes(seed,10))run(`round:${seed}:${s.tag}`,s.json,g);
  for(const s of S.undoneShapes(seed,20))run(`undone:${seed}:${s.tag}`,s.json,g);
  for(const s of S.openedShapes(seed,10))run(`opened:${seed}:${s.tag}`,s.json,S.openedBounds);
 }
}else if(mode==='corpus'){
 const {discoverScenarios,scenarioKernelInput}=await import(r+'/packages/differential/test/scenario-discovery.ts');
 let withScript=null; try{withScript=(await import(r+'/packages/temporal-host/src/script-results.ts')).withScriptResults}catch(e){log({note:'no withScriptResults',e:String(e)})}
 for(const sc of await discoverScenarios()){
  if(sc.kind!=='scenario')continue;
  const q=await scenarioKernelInput(sc.relativePath,sc.document.bpmn,sc.document.profile);
  if(q.kind!=='program')continue;
  const program=JSON.parse(JSON.stringify(q.program));
  if(program.options?.branchSchedule!=='orderInvariant')continue;
  let doc=JSON.parse(JSON.stringify(sc.document));
  if(withScript){try{doc=withScript(program,doc,{timeoutMs:2000})}catch(e){}}
  run(`corpus:${sc.relativePath}`,program,{cap:5040},doc.stimuli);
 }
}
const s={...summary(),changedCandidates:M.changed.length,changedModels:new Set(M.changed.map(f=>f.model)).size};
log({done:true,mode,a1,a2,tally,summary:s,seconds:Math.round((performance.now()-t0)/1000)});
console.log(JSON.stringify({tally,summary:s,seconds:Math.round((performance.now()-t0)/1000)}));
console.log(JSON.stringify(M.findings.filter(harmful).slice(0,20)));
