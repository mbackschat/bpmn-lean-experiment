// The statement of the merge step, checked condition by condition along runs of the compiled kernel.
//
// THE ORDER, read off one run. A unit comes after
//  (q) the unit that queued it,
//  (c) every unit that ran in the scope occurrence it completes, and the one that opened it (idle check, a loop's finish),
//  (r) every unit that ran before the rest at which it fires a join,
//  (h) every handler run a compensation's readiness work waited for (a handler with two or more predecessors, the run's end).
// THE STATEMENT. For two branches a, b of one fan-out the territory of a against b is every unit after a and not after b.
// a's account against b covers its territory, a compensation handler's up to that handler's end; and any two live units
// that are not ordered lie in opposite territories of one pair whose accounts cover both, which admission compared.
//
// WHERE THE KERNEL FIXES AN ORDER (`settle` in step.ts, `enabledUnits` in step/order.ts), and what the order makes of it:
//  1 the input's transition runs first: every unit descends from it, or from what it seeds (q).
//  2 signals run before any token or idle check: no rule, since a token queued earlier may run before the signal's parent;
//    `parts` is asked of every two live units, due together or not, and an `ordered` pair is one this phase keeps apart.
//  3 a batch of signals runs in its order: no rule; two of one batch are branches, or one queues nothing (`barren`).
//  4 a loop's finish and a compensation's readiness run under a group's key, whichever member came last: (c) and (h).
//  5 an idle check waits until nothing stands or is queued in its place: (c), whose reading is `last`.
//  6 joins: `join` in feature/flow.ts only parks an arrival under orderInvariant (`parksOnly`), wherever the join lies and
//    whatever moved the token; `settle` is the one caller that offers a parked arrival again, when no signal, token or
//    idle check is left, and fires that round's joins one after the other before what they queue: (r).
//  7 the instance's completion follows an empty round: nothing runs beside it or after it.
//  8 an ended instance runs nothing more: units left over are gone, and admission refuses what could run beside such an end.
//  9 a waiting Data Input is offered again by a write (`queueReleases`) as a signal of that write's batch: (q), as 3.
// 10 the commit orders the journal and numbers the issues after the last unit: no unit.
import * as X from './libmain.mjs';
const {C,W,A,L,N,T,P,entries,text}=X,VT=W.VisitTag;
export const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
const scopeTextOf=o=>{const t=typeof o==='string'?o:js(o);return t.slice(t.indexOf('@')+1)};
const elemOf=o=>{const t=typeof o==='string'?o:String(o),i=t.indexOf(':'),n=Number(t.slice(0,i));return t.slice(i+1,i+1+n)};
const inside=(s,m)=>s!==undefined&&(s===m||m===''||s.endsWith('/'+m));
export const conditions=['start','queue','opened','last','ascends','shared','twin','handlers','taken','withdrawn','cleared','barren','parts','apart','ordered','sameUnits','sameOrder'];
const caches=new WeakMap();
// plant: a fault put into the statement, by which a condition must be found violated
export function watch(program,opt={}){
 const reading=A.readingOf(program),el=id=>T.programElement(program,id),plant=opt.plant??null;
 const target=f=>program.flows.find(x=>x.id===f).target,source=f=>program.flows.find(x=>x.id===f).source;
 const isMI=e=>e!==null&&(T.elementEnvelope(e)?.multiInstance??null)!==null;
 const cache=caches.get(program)??new Map();caches.set(program,cache);
 const memo=(k,f)=>{k=(plant??'')+k;if(!cache.has(k))cache.set(k,f());return cache.get(k)};
 const espOf=id=>{const e=el(id);if(e===null||T.elementStart(e)===null)return id;const q=T.elementHeader(e).parent,o=q===null?null:el(q),k=o&&T.elementScope(o);return k&&T.scopeKindStart(k[1].kind)!==null?q:id};
 const visitFor=id=>{const b=T.programBoundary(program,id);if(b)return {tag:VT.Fires,boundary:b[1]};const e=el(id);return T.elementScope(e)!==null?W.toEnter(e):W.toComplete(e)};
 const anchor=v=>N.anchorOf(program,v);
 // The account of the branch a against its sibling b, as admission computes it.
 const arm=(a,b)=>memo(js([a.mech,a.src,a.tag,b.tag]),()=>{
  if(plant==='start')[a,b]=[b,a];
  switch(a.mech){
   case 'signalled':{const e=el(a.src),taken=C.takenBy(reading,program,W.thrownSignal(e)),st=u=>C.startedBy(taken,u);
    if(a.tag[0]==='cont')return st(C.continuation(reading,program,e));
    const v=visitFor(a.tag[1]);if(b.tag[0]==='cont')return st(C.pathBeside(reading,program,v,e));
    const w=visitFor(b.tag[1]);return st(C.pathBeside(reading,program,v,anchor(w),a.tag[1]===b.tag[1]?null:C.joinBetween(program,v,w)))}
   case 'escalated':return a.tag[0]==='cont'?C.continuation(reading,program,el(a.src)):C.pathOf(reading,program,visitFor(a.tag[1]),el(a.src));
   case 'writes':{const e=el(a.src);if(a.tag[0]==='cont')return C.resumption(reading,program,e,false);
    const v=visitFor(a.tag[1]);if(b.tag[0]==='cont')return C.pathBeside(reading,program,v,e);const w=visitFor(b.tag[1]);
    return C.pathBeside(reading,program,v,anchor(w),a.tag[1]===b.tag[1]?null:C.joinBetween(program,v,w))}
   case 'armed':{const e=el(a.src),[,begun]=C.armedOn(program,e);if(a.tag[0]==='cont'){const shared=N.sharedBy(program,e,e),u=C.holding(reading,program,e,shared);
     return C.heldWalk(reading,program,u,[...begun.map(W.toEnter),...(begun.length?[]:[W.toComplete(e)])])}
    if(b.tag[0]==='cont')return C.pathOf(reading,program,visitFor(a.tag[1]),e);const v=visitFor(a.tag[1]),w=visitFor(b.tag[1]);return C.pathBeside(reading,program,v,anchor(w),C.joinBetween(program,v,w))}
   case 'compensating':{const h=el(a.src),u=C.holding(reading,program,h,[a.src,...N.sharedBy(program,h,h)],a.src);return C.heldWalk(reading,program,u,[W.toEnter(h)])}
   case 'rejoined':{const e=el(a.src),o=el(b.src);
    if(C.parallelJoin(e)&&C.parallelJoin(o)){const v=W.toComplete(e),w=W.toComplete(o);return C.pathBeside(reading,program,v,o,C.joinBetween(program,v,w))}
    return a.src===b.src?C.pathOf(reading,program,W.toComplete(e),e):C.continuation(reading,program,e)}
   case 'split':{const s=el(a.src)??T.programBoundary(program,a.src)[0];
    const u=C.holding(reading,program,s,N.sharedBy(program,s,s),L.sourceBlock(program,a.src)?.[0]??null);
    return C.heldWalk(reading,program,{...u,walk:{...u.walk,mayWait:N.heldBeside(reading,program,a.src)}},[W.toEnter(el(target(a.tag[1])))])}
   case 'instances':{const e=el(a.src),u=C.holding(reading,program,e,[a.src,...N.sharedBy(program,e,e)]);return C.heldWalk(reading,program,u,C.armedOn(program,e)[1].map(W.toEnter))}
   case 'entered':{const e=el(a.src),u=C.holding(reading,program,e,[a.src,...N.sharedBy(program,e,e)],L.entryBlock(program,e)?.[0]??null);return C.heldWalk(reading,program,u,[W.toEnter(el(a.tag[1]))])}
  }});
 const vis=(a,b)=>memo('v'+js([a.mech,a.src,a.tag,b.tag]),()=>{const s=new Set(arm(a,b).taken.map(([v])=>v.tag+':'+(v.boundary?.id??T.elementHeader(v.element).id)));
  if(plant==='ascends')for(const k of [...s])if(k.startsWith(VT.Completes)&&T.elementScope(el(k.slice(VT.Completes.length+1)))!==null)s.delete(k);
  if(plant==='opened')for(const k of [...s]){const e=el(k.slice(k.indexOf(':')+1));if(e!==null&&T.elementScope(e)!==null)s.delete(k)}
    if(plant==='queue')for(const k of [...s])if(k.startsWith(VT.Enters)&&el(k.slice(VT.Enters.length+1))&&T.elementEvent(el(k.slice(VT.Enters.length+1)))!==null)s.delete(k);
  return s});
 const E=id=>VT.Enters+':'+id,Q=id=>VT.Completes+':'+id,Z=id=>VT.Fires+':'+id;
 const goesInto=(a,b,e)=>{const w=arm(a,b).walk;return w.ascends&&(w.ascendsInto?.(e)??true)};
 const own=(a,e)=>a.mech==='instances'&&a.src===e;
 let ran_=null,rest=[],handlers,barren,batches,ev,pairs,opener,itemOf,parker,scopeOpener,byItem,round,trace,resting,void_;
 const n0=()=>({});const st={closures:0,states:0,units:0,cases:{},untold:{},kinds:{},selfQueue:{},selfLast:{},completions:0,completionsOfMany:0,livePairs:0,duePairs:0,livePairsWithCompletion:0,unnamed:{},refound:0};
 const violations=[];
 const count=(c,k='')=>{const m=st.cases[c]??={};m[k]=(m[k]??0)+1};
 const fail=(c,d)=>{violations.push({condition:c,...d,trace:trace.join(' ')})};
 const bit=i=>1n<<BigInt(i),after=(n,a)=>(ev[n].up>>BigInt(a)&1n)===1n,fed=(n,a)=>(ev[n].low>>BigInt(a)&1n)===1n; // `fed`: the order without the rest, by a join's own arrivals alone
 const node=(d,parents)=>{const i=ev.length;let up=bit(i),low=bit(i);for(const p of parents){up|=ev[p].up;low|=ev[p].low}ev.push({i,...d,up,low,kids:[],left:[],parents:[...new Set(parents)]});return i};
 const covers=(a,b,n)=>{const s=vis(a,b),x=ev[n],ran=e=>s.has(Q(e))||s.has(E(e))&&!(el(e)&&arm(a,b).walk.stop(el(e)));
  switch(x.kind){
   case 'cont':return true;
   case 'token':return s.has(E(target(x.flow)));
   case 'occur':case 'fire':return s.has(Z(x.el))||s.has(Q(x.el))||s.has(E(x.el));
   case 'begin':return s.has(E(x.el))||own(a,x.el);
   case 'join':return plant!=='twin'&&ran(x.el)||a.mech==='rejoined'&&a.src===x.el;
   case 'compensationReady':return a.i===n||ran(x.el);
   case 'raise':case 'compensate':return s.has(E(x.el))||s.has(Q(x.el));
   case 'cancel':return s.has(Q(x.el))||(T.elementEnvelope(el(x.el))?.boundaries??[]).some(z=>s.has(Z(z.id)));
   case 'idle':{const o=scopeOpener.get(x.home);return s.has(Q(x.el))||(o!==undefined&&after(o,a.i)&&!after(o,b.i)&&(s.has(E(x.el))||own(a,x.el)))}
   case 'complete':return x.flows?.length?x.flows.every(f=>s.has(E(target(f)))):ran(x.el)||s.has(Z(x.el))||own(a,x.el)||(a.tag[0]==='cont'||a.mech==='rejoined'||a.mech==='compensating')&&a.src===x.el; // the thrower's own leaving
   default:return s.has(Q(x.el))||s.has(E(x.el))||s.has(Z(x.el))||own(a,x.el);}};
 const name=n=>{const x=ev[n];return x.kind+':'+(x.flow??x.el??'')+(x.home!==undefined&&x.home!==''?'@'+x.home.replace(/[0-9a-f]{12,}[^/]*/g,'~'):'')};
 const bname=a=>a.mech+js(a.tag);
 const spots=s=>new Map(entries(s.scopeMap??s.scopes).map(([k,v])=>[String(v.id??k),v]));
 const items=s=>{const out=new Map(),sp=[...spots(s)];
  for(const [k,t] of entries(s.queuedTokens))out.set('t'+text(k),{kind:'token',id:'t'+text(k),flow:t.flow,home:String(t.scope),key:k});
  for(const [k,g] of entries(s.queuedSignals)){const id='s'+text(k),o=g.occurrence??g.item?.occurrence??null,it={id,key:k,kind:g.tag};
   if(g.tag==='begin'){it.el=g.request.element;it.home=String(g.request.scope);it.cont=g.request.continuation?.tag}
   else if(g.tag==='occur'){it.el=g.element;it.home=String(g.scope)}
   else if(o!==null){it.el=g.tag==='fire'?espOf(elemOf(o)):elemOf(o);it.home=scopeTextOf(o);if(g.tag==='complete'){it.flows=g.leave.selected??[];const m=sp.find(([,v])=>v.occurrence!==null&&String(v.occurrence)===String(o));if(m){it.spot=m[0];it.home=m[0]}}}
   else{it.home=String(g.scope??g.origin?.scope??'');it.el=g.origin?.element??g.trigger?.element;it.trigger=js(g.trigger??null);
    if(g.tag==='compensationReady'){const run=entries(s.slots.compensation.runs).map(([,v])=>v).find(v=>v.scope===g.scope&&js(v.trigger)===it.trigger),done=run&&entries(run.joins).find(([,at])=>at===g.ordinal)?.[0],rec=done===undefined?null:entries(run.pending).find(([k])=>js(k)===js(done))?.[1];if(rec){it.subject=rec.subject;it.handler=rec.handler}}}
   if(it.spot!==undefined&&String((k.step??k.root).tag).toLowerCase()==='finish'){it.kind='idle';it.finish=true}
   out.set(id,it);}
  // A queued cancellation runs before any idle check, so a place it ends has no completion to wait for.
  const ended=[];for(const [,g] of entries(s.queuedSignals))if(g.tag==='cancel')for(const [m,v] of sp)if(v.occurrence!==null&&String(v.occurrence)===String(g.occurrence))ended.push(m);
  const busy=[...out.values()].map(i=>i.home);
  for(const e of X.O.idleChecks(s)){const m=String(e.id);if(m===''||ended.some(h=>inside(m,h))||busy.some(h=>h!==undefined&&inside(h,m)))continue;out.set('i'+m,{kind:'idle',id:'i'+m,el:e.element,home:m})}
  return out};
 const things=s=>{const out=new Map();for(const [k,v] of entries(s.openItems))out.set('o'+js(k),{home:scopeTextOf(k.occurrence),passive:v.passive});return out};
 const arrivals=s=>{const out=new Map();for(const [k] of entries(s.slots.parked))out.set('p'+js(k),{home:scopeTextOf(k)});return out};
 // A new unit n: the statement for every pair of branches in whose territory it lies, then the conditions its proof uses.
 const judge=(n,by)=>{const x=ev[n];st.kinds[x.kind]=(st.kinds[x.kind]??0)+1;st.units++;
  for(const p of pairs)for(const [a,b] of [[p.a,p.b],[p.b,p.a]]){if(!after(n,a.i))continue;
   const sharedB=after(n,b.i);
   if(x.kind==='idle'&&sharedB){const o=scopeOpener.get(x.home);if(!(o!==undefined&&after(o,a.i))&&!goesInto(a,b,x.el))count('shared','both began inside'+(x.finish?' finish':''));continue}
   if(sharedB)continue;
   if(a.mech==='compensating'&&n!==a.i&&ev.some(y=>y.kind==='idle'&&y.ran&&y.el===a.src&&y.i!==n&&after(y.i,a.i)&&after(n,y.i))){count('handlers','past the handler\'s end');continue}
   const ok=covers(a,b,n),told=(c,k)=>{count(c,k);if(!ok)fail(c,{n:name(n),a:bname(a),b:bname(b)})};
   if(n===a.i){told('start',a.mech);continue}
   if(by==='queue'){const parent=x.parents[0];if(!covers(a,b,parent)){st.untold.queue=(st.untold.queue??0)+1;continue}told('queue',a.mech+' '+ev[parent].kind+'>'+x.kind);const k=ev[parent].kind+(ev[parent].kind==='idle'&&T.elementScope(el(ev[parent].el))===null?' of a Call':'');st.selfQueue[k]=(st.selfQueue[k]??0)+1}
   else if(by==='idle'){const o=scopeOpener.get(x.home),opened=o!==undefined&&after(o,a.i);
     if(opened){told('opened',a.mech+(x.finish?' finish':''));continue}
     if(!goesInto(a,b,x.el)){count('shared','');fail('shared',{n:name(n),a:bname(a),b:bname(b)});continue}
     const ran=x.parents,last=ran.filter(m=>after(m,a.i)&&!ran.some(k=>k!==m&&after(k,m)));
     if(!last.length){count('last','');fail('last',{n:name(n),why:'no last unit',a:bname(a),b:bname(b)});continue}
     const open=t=>inside(t.home,x.home)&&!(t.by!==undefined&&after(n,t.by)),clean=last.filter(m=>!ev[m].left.some(open));for(const m of last)st.selfLast[ev[m].kind]=(st.selfLast[ev[m].kind]??0)+1;count('last',a.mech);if(!clean.length){fail('last',{n:name(n),m:last.map(name),left:last.flatMap(m=>ev[m].left.filter(open).map(t=>t.what)),a:bname(a),b:bname(b)});continue}
     const good=clean.filter(m=>covers(a,b,m));if(!good.length){st.untold.idle=(st.untold.idle??0)+1;continue}
     told('ascends',a.mech+(x.finish?' finish':'')+(last.length>1?' several last':''))}
  }};
 const handled=h=>program.elements.filter(e=>(T.elementEnvelope(e)?.compensationHandlers??[]).includes(h)).map(e=>T.elementHeader(e).id);
 const pair=(a,b)=>{pairs.push({a,b});
    const c=memo('c'+js([a.mech,a.src,a.tag,b.src,b.tag]),()=>{
   if(a.tag[0]==='resumed'&&b.tag[0]==='resumed'&&C.contested(reading,program,visitFor(a.tag[1]),visitFor(b.tag[1])))return 'ordered';
   if(['signalled','writes','armed'].includes(a.mech)){const [c0,r]=a.tag[0]==='cont'?[a,b]:b.tag[0]==='cont'?[b,a]:[null,null];if(c0&&N.preempts(reading,program,visitFor(r.tag[1]),el(c0.src)))return 'ordered'}
   if(plant==='ordered')return 'ordered';return C.conflict(reading,program,arm(a,b),plant==='apart'?arm(a,b):arm(b,a))??'none'});
  const same=js([a.mech,a.src,a.tag])===js([b.mech,b.src,b.tag])||a.mech==='instances'||(a.tag[0]==='resumed'&&a.tag[1]===b.tag[1]);
  if(c==='ordered'&&plant!=='withdrawn'){pairs.at(-1).ordered=true;return}
  // Admission holds two occurrences of one subscription, and two instances, against each other by the finer `Account.twin`.
  if(same){st.twins=(st.twins??0)+1;return}
  count('apart',a.mech);if(c!=='none')fail('apart',{a:bname(a),b:bname(b),why:c})};
 // The units one unit queued: which fan-out makes them, and the pairs of its branches.
 const births=(p,kids)=>{const made=[];const x=ev[p];
  const entered=x.kind==='token'?target(x.flow):x.el,resumes=k=>k.kind==='fire'||k.kind==='occur';
  const fires=kids.filter(resumes),rest=kids.filter(k=>!resumes(k));let from=p,branches=[];
  const add=(k,parent)=>{const i=node({...k,item:k.id},[parent]);byItem.set(k.id,i);ev[parent].kids.push(i);ev[parent].left.push({what:'queued '+k.kind,home:k.home,item:k.id});made.push(i);return i};
  const throws=x.kind==='token'&&el(entered)&&W.thrownSignal(el(entered))!==null,sender=rest.find(k=>k.kind==='token');
  const mech=!fires.length?null:throws?'signalled':x.kind==='raise'?'escalated':rest.some(k=>k.kind==='begin')||x.kind==='token'&&!sender?'armed':'writes';
  // What a writer or a thrower goes on with is its own branch, also where it queues nothing now.
  if(mech!==null&&!(mech==='escalated'&&rest.every(k=>k.kind==='cancel'))){const src=mech==='writes'&&x.kind==='input'&&sender?source(sender.flow):entered;
   if(src!==undefined&&el(src)!==null){from=node({kind:'cont',el:src,home:x.home},[p]);ev[from].ran=true;branches.push({i:from,mech,src,tag:['cont']})}
   const seen=new Map();for(const f of fires){const k=seen.get(f.el)??0;seen.set(f.el,k+1);branches.push({i:add(f,p),mech,src,tag:['resumed',f.el,k]})}}
  else rest.push(...fires);
  const handling=x.kind==='compensate';const toks=rest.filter(k=>k.kind==='token'),begs=rest.filter(k=>k.kind==='begin'),others=rest.filter(k=>k.kind!=='token'&&k.kind!=='begin');
  const groups=[];
  if(toks.length)groups.push(toks.map(k=>({i:add(k,from),mech:'split',src:source(k.flow),tag:['flow',k.flow]})));
  if(begs.length)groups.push(begs.map((k,j)=>({i:add(k,from),mech:handling?'compensating':k.cont==='multiInstance'?'instances':'entered',src:handling||k.cont==='multiInstance'?k.el:T.elementHeader(el(k.el)).parent,tag:k.cont==='multiInstance'?['index',j]:['child',k.el]})));
  for(const k of others)groups.push([{i:add(k,from),mech:'other',src:k.el,tag:[k.kind]}]);
  for(const i of made)if(ev[i].kind==='compensationReady'){ // (h): the handler runs it waited for
   const x=ev[i],wait=plant==='handlers'?()=>true:x.subject?y=>handled(y.el).some(q=>q===x.subject||N.leadsTo(program,el(x.subject),q)):()=>true;
   for(const y of ev)if(y.i!==i&&y.ran&&y.kind==='idle'&&T.elementEnvelope(el(y.el))?.forCompensation&&wait(y)){x.up|=y.up;x.low|=y.low;x.parents.push(y.i)}}
  for(const i of made){const y=ev[i],h=y.kind==='compensationReady'?y.handler:y.kind==='begin'&&T.elementEnvelope(el(y.el))?.forCompensation&&ev[y.parents[0]].kind!=='compensationReady'?y.el:null;if(!h)continue;
   const br={i,mech:'compensating',src:h,tag:['child',h]};for(const o of handlers)if(!after(i,o.i)){count('handlers','two of one closure');pair(o,br)}handlers.push(br)}
  const link=bs=>{for(const [j,a] of bs.entries())for(const b of bs.slice(j+1))pair(a,b)};
  link(branches);for(const g of groups)if(g[0].mech!=='other'&&g[0].mech!=='compensating')link(g);
  if(groups.length>1)for(const g of groups)for(const k of g)if(k.mech==='other'){batches.push([k.i,groups.flat().map(b=>b.i)]);if(ev[k.i].kind==='cancel'||ev[k.i].kind==='complete'&&!ev[k.i].flows?.length)if(plant!=='barren')barren.add(k.i)}
  for(const [j,g] of groups.entries())for(const h of groups.slice(j+1)){if(![...g,...h].some(k=>barren.has(k.i))&&!pairs.some(q=>[q.a.i,q.b.i].includes(g[0].i)&&[q.a.i,q.b.i].includes(h[0].i)))fail('barren',{why:'two units of one batch go on and are no two branches',x:name(g[0].i),z:name(h[0].i)});const k=ev[g[0].i].kind+'+'+ev[h[0].i].kind;st.unnamed[k]=(st.unnamed[k]??0)+1}
  if(plant==='parts')pairs=pairs.filter(q=>q.a.tag[0]!=='cont'&&q.b.tag[0]!=='cont');
  return made};
 const settleIdle=(s)=>{ // the completions due now, each after all that ran in its place
  const now=items(s);
  for(const [id,i] of byItem)if(ev[i].kind==='idle'&&!now.has(id)&&!ev[i].ran){byItem.delete(id);ev[i].gone=true}
  for(const it of now.values()){if(it.kind!=='idle')continue;
   let from=ev.filter(x=>x.ran&&!x.gone&&inside(x.home,it.home)).map(x=>x.i);const o=scopeOpener.get(it.home);
   if(plant==='shared')from=from.slice(-1);if(plant==='last')from=from.slice(0,-1);
   if(o!==undefined)from.push(o);
   const had=byItem.get(it.id);if(had!==undefined&&js(ev[had].parents)===js([...new Set(from)]))continue;
   if(had!==undefined)ev[had].gone=true;
   const n=node({...it,item:it.id},from);byItem.set(it.id,n);
   st.completions++;if(from.filter(m=>!from.some(k=>k!==m&&after(k,m))).length>1)st.completionsOfMany++;
   if(!from.length)fail('last',{n:name(n),why:'completes with nothing that ran in it'});
   judge(n,'idle')}};
 const named=(x,z)=>{let found=null;for(const p of pairs)for(const [a,b] of [[p.a,p.b],[p.b,p.a]])if(after(x,a.i)&&!after(x,b.i)&&after(z,b.i)&&!after(z,a.i)&&covers(a,b,x)&&covers(b,a,z)){if(!p.ordered)return p;found=p}return found};
 // Two signals of one batch that are no two branches: one of them queues nothing, and the batch runs in its order before anything either queued.
 const mates=(x,z)=>[[x,z],[z,x]].some(([u,v])=>barren.has(u)&&ev[u].parents.some(p=>after(v,p)));
 const checkState=s=>{st.states++;settleIdle(s);const now=items(s),live=[...now.keys()].map(id=>byItem.get(id)).filter(i=>i!==undefined);
  if(live.length!==now.size)fail('parts',{why:'a live unit is unknown',ids:[...now.keys()].filter(k=>!byItem.has(k)).join()});
  const due=new Set(X.due(s).map(e=>e.tag==='signal'?'s'+text(e.unit):e.tag==='token'?'t'+text(e.unit):'i'+String(e.scope.id)));
  for(const [j,x] of live.entries())for(const z of live.slice(j+1)){
   if(after(x,z)||after(z,x)){st.liveOrdered=(st.liveOrdered??0)+1;continue}
   const both=due.has(ev[x].item)&&due.has(ev[z].item);
   st.livePairs++;if(both)st.duePairs++;const k=[ev[x].kind==='idle',ev[z].kind==='idle'].filter(Boolean).length;if(k)st.livePairsWithCompletion++;
   const p=named(x,z);if(!p&&!both&&mates(x,z)){count('barren','');continue}
   count('parts',(k?'completion':'')+(both?' due':''));if(!p){fail('parts',{x:name(x),z:name(z),due:both});continue}
   if(p.ordered)count('ordered','seen live, not due together');if(p.ordered&&both)fail('ordered',{x:name(x),z:name(z)})}};
 // What the unit n left standing or queued, and what it took of another's
 const reckon=(n,before,next)=>{const b=things(before),a=things(next),pb=arrivals(before),pa=arrivals(next),sb=spots(before),sa=spots(next);
  for(const [k,v] of a)if(!b.has(k)){opener.set(k,n);if(!v.passive)ev[n].left.push({what:'item '+k,home:v.home,item:k})}
  for(const [k] of b)if(!a.has(k)&&opener.has(k)){let o=opener.get(k);if(plant==='taken')o=ev.length-1;count('taken',ev[n].kind);if(!after(n,o))fail('taken',{by:name(n),opened:name(o),thing:k});else drop(o,k,n)}
  for(const [k,v] of pa)if(!pb.has(k)){parker.set(k,n);ev[n].left.push({what:'arrival',home:v.home,item:k})}
  const took=[];for(const [k] of pb)if(!pa.has(k)&&parker.has(k)){if(ev[n].kind==='join')took.push(parker.get(k));else{const o=parker.get(k);count('taken',ev[n].kind+' an arrival');if(!after(n,o))fail('taken',{by:name(n),parked:name(o)})}drop(parker.get(k),k,n)}
  for(const m of sa.keys())if(!sb.has(m))scopeOpener.set(m,n);
  return took};
 const drop=(o,k,by)=>{for(const t of ev[o].left)if(t.item===k)t.by=by};
 const reset=()=>{handlers=[];ran_=null;barren=new Set();batches=[];ev=[];pairs=[];opener=new Map();parker=new Map();scopeOpener=new Map();byItem=new Map();round=[];resting=false};
 // An occurrence's name also counts the units run before it, a number no observation reads.
 const plain=t=>plant==='sameUnits'?t:t?.replace(/#~\d+\.\d+:(\d+)\.([0-9a-f]+)\.\d+\./g,'#~$1.$2.');
 const shape=()=>{const key=new Map(),used=new Map();for(const x of ev){const k0=plain(x.item)??(x.kind==='cont'?'c'+(key.get(x.parents[0])):x.kind+(x.el??'')+'@'+plain(x.home)),k=used.has(k0)?k0+'#'+used.get(k0):k0;used.set(k0,(used.get(k0)??0)+1);if(x.ran)key.set(x.i,k)}
  return new Map([...key].map(([i,k])=>[k,new Set([...key].filter(([j])=>j!==i&&after(i,j)).map(([,q])=>q))]))};
 const shapes=[];const closed=()=>{if(ev?.length)shapes.push(shape());ev=[]};
 const opened=(o,s,u)=>{closed();st.closures++;reset();trace=['open'];const n=node({kind:'input',home:'\u0000'},[]);ev[n].ran=true;
  reckon(n,o,s);ev[n].left=[];const made=births(n,[...items(s).values()].filter(i=>i.kind!=='idle'));for(const k of ev.slice(1).map(x=>x.i))judge(k,made.includes(k)||ev[k].kind==='cont'?'queue':'');checkState(s)};
 const stepped=(before,next,slot,ran,now)=>{
  const b=items(before),a=items(now),U=text(ran);let n;
  const kids=[...a.values()].filter(i=>!b.has(i.id)&&i.kind!=='idle');
  if(next===undefined){ // one firing of a round
   n=node({kind:'join',el:slot.element,home:String(slot.scope)},[]);trace.push('join '+slot.element);
   const took=reckon(n,before,now);for(const p of took){ev[n].up|=ev[p].up;ev[n].low|=ev[p].low;ev[n].parents.push(p)}
   if(!resting)rest=ev.filter(y=>y.ran&&!y.gone).map(y=>y.i);if(plant!=='rest')for(const p of rest){ev[n].up|=ev[p].up;ev[n].parents.push(p)}ev[n].ran=true;
   if(!resting){round=[];resting=true;if([...b.values()].length)fail('parts',{why:'something is live when a round fires'})}
   const br={i:n,mech:'rejoined',src:slot.element,tag:['join',slot.element,round.length]};
   for(const o of round){const [e,f]=[el(o.src),el(br.src)];
    if(o.src!==br.src){if(C.parallelJoin(e)&&C.parallelJoin(f)&&!(N.heldBeside(reading,program,o.src)(f)||N.heldBeside(reading,program,br.src)(e)))fail('twin',{why:'two Parallel joins admission holds never ready together',n:name(n)});pair(o,br);continue}
    // One join of two places in one round. Admission compares no pair of its own for a Parallel one, so the pair that parted
    // the arrivals stands in, where its accounts pass the join, else a resumption held against itself that passes it.
    let twin=null;for(const q of pairs)for(const [c,d] of [[q.a,q.b],[q.b,q.a]])if(!twin&&fed(n,c.i)&&!fed(n,d.i)&&fed(o.i,d.i)&&!fed(o.i,c.i)&&covers(c,d,n)&&covers(d,c,o.i))twin=[{...c,i:n},{...d,i:o.i},'the pair that parted the arrivals'];
    if(!twin)for(const q of pairs)for(const c of [q.a,q.b])if(!twin&&c.tag[0]==='resumed'){const t={...c,i:n},u={...c,i:o.i};if(covers(t,u,n))twin=[t,u,'a resumption against itself']}
    if(!twin&&C.inclusiveJoin(e)){count('twin','an Inclusive join against itself');pair(o,br);continue}
    count('twin',twin?.[2]??'');if(!twin){fail('twin',{why:'no pair passes the join',n:name(n)});continue}pairs.push({a:twin[0],b:twin[1]})}
   round.push(br);judge(n,'join');
   for(const k of births(n,kids))judge(k,'queue');
   return}
  resting=false;
  const id=next.tag==='token'?'t'+U:next.tag==='signal'?'s'+U:'i'+String(next.scope.id);
  if(ev.length&&byItem.get(id)===undefined)settleIdle(before);
  n=byItem.get(id);if(n===undefined){fail('parts',{why:'ran a unit that is not known',id});return}
  const x=ev[n];if(plant==='sameOrder'&&ran_!==null)x.up|=ev[ran_].up;ran_=n;x.ran=true;byItem.delete(id);trace.push(name(n));
  if(x.kind==='idle'){x.place=x.home;x.home=x.home.split('/').slice(1).join('/')} // what completes a place runs in the one around it
  const gone=new Set();for(const [w] of b)if(w!==id&&!a.has(w)&&byItem.has(w)&&ev[byItem.get(w)].kind!=='idle'){const g=byItem.get(w),by=ev[g].parents[0];ev[g].gone=true;byItem.delete(w);const own=after(n,by)&&plant!=='withdrawn';count('withdrawn',own?'its own line':'a branch ordered before');drop(by,w,n);
   if(!own){const q=pairs.find(q=>q.ordered&&[[q.a,q.b],[q.b,q.a]].some(([c,d])=>c.tag[0]==='cont'&&after(g,c.i)&&after(n,d.i)));
    if(!q){fail('withdrawn',{by:name(n),what:name(g)});continue}
    const c=(q.a.tag[0]==='cont')!==(plant==='cleared')?q.a:q.b;gone.add(c.i)}}
  for(const c of gone){count('cleared','');for(const [w] of a)if(byItem.has(w)&&ev[byItem.get(w)].kind!=='idle'&&after(byItem.get(w),c))fail('cleared',{by:name(n),still:name(byItem.get(w))});
   pairs=pairs.filter(q=>q.a.i!==c&&q.b.i!==c);for(const y of ev)if(after(y.i,c)&&!after(n,y.i))y.gone=true}
  for(const p of x.parents)drop(p,id,n);
  reckon(n,before,now);
  const start=ev.length;births(n,kids);if(barren.has(n)&&kids.length)fail('barren',{why:'a unit read as barren queued work',n:name(n)});for(let k=start;k<ev.length;k++)judge(k,'queue');
  checkState(now)};
 return {opened,stepped,closed,shapes,stats:st,violations,fail,count,events:()=>ev,trace:()=>trace,name};
}
export const rng=seed=>()=>{seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff};
export function explore(m,stimuli,orders,opt={}){
 const w=watch(m.program,opt),outs=new Map(),T0=Date.now();let runs=0,first=null;
 for(let i=0;i<orders&&Date.now()-T0<(opt.ms??1e9);i++){const r=rng(i+1);r();runs++;
  w.shapes.length=0;const res=X.run(m.program,stimuli,n=>i===0?0:Math.floor(r()*n)%n,w.opened,w.stepped);w.closed();
  if(first===null)first=[...w.shapes];else for(const [c,g] of w.shapes.entries()){const f=first[c];if(!f)break;let same=true;
   const only=[...g.keys()].filter(k=>!f.has(k)),lost=[...f.keys()].filter(k=>!g.has(k));w.count('sameUnits','');if(only.length||lost.length){same=false;w.fail('sameUnits',{why:'the runs ran other units',x:only.slice(0,2).join(),z:lost.slice(0,2).join()})}
   w.count('sameOrder','');for(const [k,u] of g){const v=f.get(k);if(!v)continue;const d=[...u].filter(q=>f.has(q)&&!v.has(q)).concat([...v].filter(q=>g.has(q)&&!u.has(q)));if(d.length){same=false;w.fail('sameOrder',{why:'two runs order two units otherwise',x:k,z:d[0]});break}}
   if(!same)break}
  const o=js([res.out,[...entries(res.state?.variables??null)].map(([k,v])=>[String(k),js(entries(v))]),entries(res.state?.openItems??null).map(([k])=>elemOf(k.occurrence??k)).sort(),res.state?.status]);outs.set(o,(outs.get(o)??0)+1)}
 return {...w,outs:[...outs],runs};
}
