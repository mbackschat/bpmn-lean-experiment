// Evaluates `Placed` (R) at every hook boundary and `Seen` (V) at every Compensation dispatch, as Retention.lean states
// them: each function below is the definition of its name. Each program is run as the reader made it and, counted apart,
// with `interruptedScopeEnd = completed`.
// Arguments are folders of models, whose user tasks are completed and timers fired in every order up to BUDGET commands.
// PROFILE and OPTIONS (a list of option overrides) replace the profile and the second variant; WHY=1 names each refusal.
// CORPUS=1 replays the repository's own scenarios with their stimuli instead: timers, deliveries, effects, called
// processes; each is read under its own profile and under `bpmn-2.0.2`, whose schedule is `orderInvariant`.
// `kept` is the fact R needs of the records a record keeps as children, in retained records and in runs: each lies under
// its holder's subject, as HandedUp says, or is an instance of its holder's loop group.
// Controls, each of which must fail: WITHOUT=context drops HandlerContext from both, WITHOUT=mark reads it from the mark
// alone, WITHOUT=group drops the loop group from `kept`, CORRUPT=subject evaluates records under a subject no program has,
// CORRUPT=instance reads every completion of a looping element as its body's, CORRUPT=owner expects an owned scope occurrence of the parent's element, CORRUPT=parent reads the completed work one level too far out, CORRUPT=group cuts a loop group's instances out from above their kept records (and holds with WITHOUT=bare, which drops
// the clause that catches it).
import fs from "node:fs"; import path from "node:path"; import {createHash} from "node:crypto";
const here="/private/tmp/claude-501/s/905839234664/scratchpad/a2/"; const kd=here+"rev5/"+(process.env.KD??"kd")+"/"; const without=process.env.WITHOUT??""; const corrupt=process.env.CORRUPT??"";
const {programFromJson,stimuliFromJson}=await import(kd+"run.js"); const {step}=await import(kd+"step.js"); const {hooks}=await import(kd+"registry.js"); const {admit}=await import(kd+"admission-registry.js"); const {orderedValues,orderedGet}=await import(kd+"state/map.js"); const {compareScopeOccurrenceId}=await import(kd+"state/key.js"); const {referenceJson}=await import(kd+"run/wire.js"); const {visibleScopes}=await import(kd+"feature/compensation.js"); const {scopeRole}=await import(kd+"hooks.js"); const {hostView}=await import(kd+"host.js");
const {readSourceFor,discoverScenarios}=await import(here+"cibprobe/packages/differential/test/scenario-discovery.ts");
type Id=string|null; const J=(v:any):string=>JSON.stringify(v,(_k,x)=>typeof x==="bigint"?String(x):x!==null&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.entries(x).sort(([a],[b])=>a<b?-1:1)):x);
const count=new Map<string,number>(); const add=(k:string)=>count.set(k,(count.get(k)??0)+1); const bad=new Map<string,Set<string>>(); const fail=(k:string,f:string)=>{add("VIOLATION "+k);(bad.get(k)??bad.set(k,new Set()).get(k)!).add(f);};
const named=(v:any)=>Object.keys(v).length===0?"as the reader made them":"with "+Object.entries(v).map(([k,x])=>`${k} = ${x}`).join(", ");
async function* sources():AsyncGenerator<{f:string,program:any,stimuli:any[]|null,variants:any[]}>{
  if(process.env.CORPUS) for(const c of await discoverScenarios()){ if(c.kind!=="scenario"){add("population scenarios skipped");continue;} const d=c.document;
    for(const profile of new Set([d.profile,"bpmn-2.0.2"])){ const r:any=await readSourceFor(c.relativePath,d.bpmn,profile).catch((e:any)=>({kind:"refused",e})); if(r.kind==="refused"){add("refused by the reader");continue;} add("corpus programs read, branchSchedule "+r.program.options.branchSchedule); yield {f:c.relativePath,program:r.program,stimuli:stimuliFromJson(d,"s").map((x:any)=>x[1]),variants:[{}]}; } }
  for(const d of process.argv.slice(2)) for(const f of fs.readdirSync(d).filter(x=>x.endsWith(".bpmn")).sort()){
    const b=fs.readFileSync(path.join(d,f)); const r:any=await readSourceFor("scenarios/scratch/x.scenario.json",{id:"x",relativePath:"scenarios/scratch/x.bpmn",sha256:createHash("sha256").update(b).digest("hex"),sourceOverlay:null},process.env.PROFILE??"bpmn-2.0.2",b); if(r.kind==="refused"){add("refused by the reader"+(process.env.WHY?" "+r.code:""));continue;}
    yield {f,program:r.program,stimuli:null,variants:process.env.OPTIONS?JSON.parse(process.env.OPTIONS):[{},{interruptedScopeEnd:"completed"}]}; } }
for await(const {f,program,stimuli,variants} of sources()){
  for(const v of variants){ if(Object.keys(v).length>0&&Object.entries(v).every(([k,x])=>program.options[k]===x)) continue; const pj=JSON.parse(JSON.stringify(program)); Object.assign(pj.options,v); const p=programFromJson(pj,"p"); if(admit(p)!==null){add("refused at admission"+(process.env.WHY?" "+J(admit(p)):""));continue;} add("programs admitted, "+named(v));
    const el=new Map<string,any>(pj.elements.map((e:any)=>{const x=Object.values(e)[0] as any;return [x.header.id,x];}));
    const programScope=new Set<string>(pj.elements.filter((e:any)=>Object.keys(e)[0]==="scope").map((e:any)=>(Object.values(e)[0] as any).header.id));
    const parent=(i:string):Id=>el.get(i).header.parent??null; const env=(i:string)=>el.get(i)?.payload?.envelope; const handlersOf=(i:string):string[]=>env(i)?.compensationHandlers??[];
    const eventSubProcess=(i:string)=>el.get(i)?.payload?.kind?.eventSubProcess!==undefined; const isCompensationActivity=(i:string)=>env(i)?.forCompensation===true;
    const isHandler=(i:string)=>isCompensationActivity(i)||el.get(i)?.payload?.kind?.eventSubProcess?.start?.trigger==="compensation";
    const subjectOf=(h:string):string[]=>[...[...el.keys()].filter(i=>handlersOf(i).includes(h)),...(!isCompensationActivity(h)&&parent(h)!==null?[parent(h)!]:[])];
    const handedUp=(level:Id,from:Id):boolean=>from===level||(from!==null&&handlersOf(from).length===0&&handedUp(level,parent(from)));
    const top=(i:string):string=>parent(i)===null?i:top(parent(i)!); const processOf=(i:string):number=>(pj.processes??[]).findIndex((q:any)=>q.children.includes(top(i)));
    const holds=(h:any):Id[]=>[...(h.element===null?[null]:[]),...(h.calledInstance!==null?[null]:[]),...(h.element===null||h.calledInstance!==null?[]:h.occurrence!==null?[h.element]:isHandler(h.element)?subjectOf(h.element):[h.element])];
    const view=(s:any)=>{const scopes=new Map<any,any>((orderedValues(s.scopes) as any[]).map(x=>[x.id,x])); const occs=new Map<string,any>((orderedValues(s.occurrences) as any[]).map(x=>[J(x.id),x]));
      const declaredProcess=(h:any):number=>{const def=h.calledInstance!==null?orderedGet(s.slots.instances,h.id,compareScopeOccurrenceId)?.definition??null:null; return def===null?-1:(pj.processes??[]).findIndex((q:any)=>J(q.definition)===J(def));};
      const bodyScope=(h:any)=>h!==undefined&&h.occurrence!==null&&J(occs.get(J(h.occurrence))?.role??null).includes("multiInstanceBody");
      const handlerContext=(h:any)=>without!=="context"&&h!==undefined&&h.element!==null&&h.occurrence===null&&h.calledInstance===null&&isCompensationActivity(h.element)&&(without==="mark"||!eventSubProcess(h.element));
      return {scopes,occs,declaredProcess,bodyScope,handlerContext}; };
    let at="between commands"; const checked=new WeakSet();
    // CORRUPT=group is the review's synthetic tree: a group whose handler-carrying instances are cut out of it.
    const kept=(y:any,where:string)=>{ let x=y; let cs=orderedValues(x.children) as any[]; if(corrupt==="group"&&x.handler===null&&handlersOf(x.subject).length>0) cs=cs.filter(c=>c.subject!==x.subject).map(c=>({...c,group:[]})); for(const c of cs){ add(`kept: records ${where}, depth ${c.group.length}`);
        const holder=c.group.length===0?x:cs.find(o=>J(o.completion)===J(c.group.at(-1))&&J(o.group)===J(c.group.slice(0,-1)));
        if(holder===undefined){fail("kept: no holder",f);continue;} if(!el.has(c.subject)||!el.has(holder.subject)){fail("kept: subject not in the program",f);continue;}
        if(c.handler!==null&&!handlersOf(c.subject).includes(c.handler)) fail("kept: handler not of the subject",f);
        if(handedUp(holder.subject,parent(c.subject))&&(without==="bare"||holder.handler!==null||handlersOf(holder.subject).length===0)) add("kept: under its holder's subject"); else if(without!=="group"&&holder.handler===null&&c.subject===holder.subject) add("kept: an instance of its holder's group"); else fail("kept: not placed",f); } };
    const placed=(s:any)=>{ if(!s||typeof s!=="object"||!s.slots||!s.scopes||checked.has(s))return; checked.add(s); const V=view(s); const runs=new Set((orderedValues(s.slots.multiInstances) as any[]).map(x=>x.scope));
      for(const o of V.occs.values()) if(V.bodyScope(V.scopes.get(o.scope))) fail("an occurrence stands in a body scope",f);
      // `StandsAt`: a begun occurrence of an Event or an Event Sub-Process stands at the level its IL parent names, or in a handler context.
      for(const o of V.occs.values()){ const E=o.element as string; if(!o.begun||!el.has(E)||env(E)?.multiInstance!=null) continue; const kind=eventSubProcess(E)?"an Event Sub-Process":el.get(E).payload?.placement!==undefined?"a throw or end Event":null; if(kind===null) continue;
        const h=V.scopes.get(o.scope); const up=corrupt==="parent"&&parent(E)!==null?parent(parent(E)!):parent(E); add("S: "+kind+", role "+(typeof o.role==="string"?o.role:Object.keys(o.role??{})[0]));
        if(h===undefined||V.bodyScope(h)) fail("S: "+kind+" in no scope or a body scope",f); else if(holds(h).some(l=>l===up&&(l!==null||processOf(E)===V.declaredProcess(h)))) add("S: at the level of its parent"); else if(V.handlerContext(h)) fail("S: "+kind+" in a handler context alone",f); else fail("S: "+kind+" elsewhere",f); }
      for(const y of orderedValues(s.slots.compensation.retained) as any[]) kept(y,"retained");
      for(const run of orderedValues(s.slots.compensation.runs) as any[]) for(const y of [...orderedValues(run.pending),...orderedValues(run.running)] as any[]) kept(y,"in a run");
      for(const y of orderedValues(s.slots.compensation.retained) as any[]){ const x=corrupt==="subject"?{...y,subject:"absent"}:y; const h=V.scopes.get(x.scope); add("R: records checked");
        if(!el.has(x.subject)){fail("R: subject not in the program",f);continue;}
        if(x.handler!==null&&!handlersOf(x.subject).includes(x.handler)) fail("R: handler not of the subject",f);
        if(V.bodyScope(h)){if(h.element!==x.subject) fail("R: another element's record in a body scope",f); add("R: placed by a body scope"+(runs.has(x.scope)?"":", its run gone"));continue;}
        const ok=h!==undefined&&holds(h).some(l=>handedUp(l,parent(x.subject))&&(l!==null||processOf(x.subject)===V.declaredProcess(h))); if(ok) add("R: placed by a level"); else if(V.handlerContext(h)) add("R: placed by a handler context alone, "+at); else fail("R: not placed, "+at,f); } };
    const seen=(ctx:any,scope:any,trigger:any,s:any)=>{ const T=trigger.element as string; const chain:string[]=[]; for(let c=parent(T);c!==null;c=parent(c)) chain.push(c); const level:Id=chain.find(c=>!eventSubProcess(c))??null; const passed=chain.slice(0,level===null?chain.length:chain.indexOf(level));
      const V=view(s); const recs=orderedValues(s.slots.compensation.retained) as any[];
      for(const id of visibleScopes(ctx,s,scope)){ add("V: scopes seen"); const h=V.scopes.get(id); if(h===undefined) continue; const n=recs.some(x=>x.scope===id)?"with":"without"; if(V.bodyScope(h)) fail("V: body scope seen",f); if(V.handlerContext(h)) fail(`V: handler context seen, ${n} records`,f);
        for(const l of holds(h)){ if(l===null&&level===null&&processOf(T)!==V.declaredProcess(h)) fail("V: another process",f); if(!(l===T||l===level||(l!==null&&passed.includes(l)))) fail(`V: level neither the throw's nor passed, ${n} records`,f); else add("V: levels as stated"); } } };
    // `CompletesAt` at every `completed` that writes a record: where the completed work, or its body's scope, stands.
    const completes=(occ:any,before:any,after:any)=>{ const old=new Map((orderedValues(before.slots.compensation.retained) as any[]).map(x=>[J(x.completion),x.scope])); const V=view(before); const E=occ.element as string; const loops=env(E)?.multiInstance!=null;
      if(el.get(E)?.payload?.kind!==undefined&&programScope.has(E)){ const own=[...V.scopes.values()].find(h=>h.occurrence!==null&&J(h.occurrence)===J(occ.id)); if(own!==undefined){ add("O: completions owning a scope occurrence"); const wants=corrupt==="owner"?parent(E):E; if(own.element!==wants||own.calledInstance!==null) fail("O: owned scope occurrence of another element or called",f); // `OwnsOwn`: a body scope exactly where the element loops and the occurrence is no instance of it.
        const instance=V.scopes.get(occ.scope)?.element===E&&scopeRole(before,occ.scope)==="multiInstanceInstance"; const says=loops&&(corrupt==="instance"||!instance);
        if(V.bodyScope(own)!==says) fail(`O: ${V.bodyScope(own)?"a body scope":"no body scope"} where the element ${loops?"loops":"does not loop"}, ${instance?"an instance":"no instance"}`,f);
        else add(says?"O: a loop's body":loops?"O: an instance of a loop, no body scope":"O: no loop, no body scope"); } }
      for(const t of new Set((orderedValues(after.slots.compensation.retained) as any[]).filter(x=>old.get(J(x.completion))!==x.scope).map(x=>x.scope))){ const h=V.scopes.get(t); add("C: completions that retain");
        if(h===undefined){fail("C: no scope",f);continue;} if(V.bodyScope(h)){ if(h.element===E&&loops) add("C: an instance's record to its body"); else fail("C: another element's record to a body",f); continue; }
        const up=corrupt==="parent"&&parent(E)!==null?parent(parent(E)!):parent(E);
        if(holds(h).some(l=>l===up&&(l!==null||processOf(E)===V.declaredProcess(h)))) add("C: at the level of its parent"); else if(V.handlerContext(h)) add("C: in a handler context"); else fail("C: the completed work stands elsewhere",f); } };
    const w:any={}; for(const [k,fn] of Object.entries(hooks as any)) w[k]=typeof fn==="function"?(...a:any[])=>{ const was=at; at="input of "+k; a.forEach(placed); if(k==="compensate") seen(a[0],a[1],a[3],a[6]); const q=(fn as any)(...a); if(k==="completed"&&q?.ok) completes(a[1],a[2],q.value); at="result of "+k; if(q?.ok) (Array.isArray(q.value)?q.value:[q.value]).forEach(placed); at=was; return q; }:fn;
    let budget=Number(process.env.BUDGET??40); const go=(s:any,st:any,depth:number)=>{ if(budget--<=0) return; const o=step(w,p,s,stimuliFromJson({stimuli:[st]},"s")[0][1]); if(!o.ok){add("commands refused");return;} add("commands"); placed(o.value); if(depth>11) return;
      for(const wt of hostView(p,o.value).openWaits){ if(wt.view.deadlineMs===null) continue; add("timers tried"); go(o.value,{kind:"timerFire",commandId:"t",occurrence:referenceJson(wt.id),logicalTimeMs:Number(wt.view.deadlineMs)},depth+1); }
      for(const wt of hostView(p,o.value).openWaits){ if(wt.view.input!=="command"&&wt.view.userTask===null) continue; go(o.value,{kind:"command",commandId:"c",occurrence:referenceJson(wt.id),action:{kind:"completeUserTask",values:[]}},depth+1); } };
    if(stimuli!==null){ let s:any=null; for(const input of stimuli){ const o=step(w,p,s,input); if(!o.ok){add("commands refused, "+p.options.branchSchedule);continue;} add("commands, "+p.options.branchSchedule); s=o.value; placed(s); } continue; }
    go(null,{kind:"start",commandId:"s",instanceId:"I",variables:[{name:"items",value:{kind:"stringList",value:["a","b"]}}]},0); } }
const total=[...bad.values()].reduce((a,x)=>a+x.size,0); console.log(total===0?"VERDICT holds":`VERDICT fails in ${new Set([...bad.values()].flatMap(x=>[...x])).size} models`); for(const [k,n] of [...count].sort()) console.log("  "+k+": "+n+(k.startsWith("VIOLATION")?"  e.g. "+[...bad.get(k.slice(10))!].slice(0,2):""));
