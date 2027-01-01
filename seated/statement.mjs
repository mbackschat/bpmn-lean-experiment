// The statement `Seated` with `Leaving` (k5b-bounded-attempt.md, section 2), held to every state between two steps.
import * as X from './libmain.mjs';
const {K,O,L,T,Slots,Occ,Key}=X;
export const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
const parentOf=e=>T.elementHeader(e).parent,idOf=e=>T.elementHeader(e).id;
/** The rules of `Beside`, each of which a planted fault can leave out; with none left out it is the kernel's own table. */
export const rules=['begun','aside','forked','fired','hosted','again','leaves','enters','joins'];
const concurrent=g=>g[1].kind.tag==='parallel'||g[1].kind.tag==='inclusive';
function table(program,without){
 const kernel=(level)=>L.firstPairs(program,level),levels=L.levelsOf(program,program.elements),held=new Set(),queue=[];
 const boundaries=e=>T.elementEnvelope(e)?.boundaries??[];
 const sourceOf=new Map();for(const e of program.elements){for(const b of boundaries(e))for(const f of b.outgoing)sourceOf.set('flow:'+f,b)}
 const aside=new Set(program.elements.filter(e=>{const s=T.elementScope(e);return T.elementIsCompensationActivity(e)||(s!==null&&T.scopeKindStart(s[1].kind)!==null)}).map(e=>'element:'+idOf(e)));
 const ruleOf=([a,b])=>aside.has(a)?'aside':a.startsWith('element:')&&b.startsWith('element:')?'begun':a===b?'again':a.startsWith('element:')?'hosted':sourceOf.has(a)?'fired':'forked';
 const put=(a,b)=>{for(const [p,q] of [[a,b],[b,a]]){const k=p+'|'+q;if(!held.has(k)){held.add(k);queue.push([p,q])}}};
 for(const l of levels)for(const pair of kernel(l))if(ruleOf(pair)!==without)put(...pair);
 const waiting=[];
 const go=([p,q])=>{
  if(p.startsWith('flow:')){const t=T.programTarget(program,p.slice(5)),e=t===null?null:T.programElement(program,t);if(e===null)return;const all=L.awaited(e);
   if(all.length){if(without==='joins')return;if(all.every(f=>held.has('flow:'+f+'|'+q)))put('element:'+idOf(e),q)}else if(without!=='enters')put('element:'+idOf(e),q)}
  else if(without!=='leaves')for(const f of X.F.around(program,p.slice(8)))put('flow:'+f,q)};
 for(let i=0;i<queue.length;i++)go(queue[i]);
 return held}
const known=new WeakMap();
export function tableOf(program,without=null){let m=known.get(program);if(!m)known.set(program,m=new Map());if(!m.has(without)){const t=table(program,without);m.set(without,t);
  if(without===null){const levels=L.levelsOf(program,program.elements),own=L.besidePairs(program,L.awaited,levels);if(!L.closedPairs(program,L.awaited,levels,own))throw Error('the kernel cut its search short');
   if(own.size!==t.size||[...own.values()].some(([a,b])=>!t.has(a+'|'+b)))throw Error('own table differs from the kernel: '+own.size+' '+t.size)}}return m.get(without)}
// A unit key holds its whole line of units, so it is named by the object that the kernel keeps for it.
const keys=new WeakMap();let made=0;const keyOf=u=>{if(!keys.has(u))keys.set(u,++made);return keys.get(u)};
/** `Leaving`: a queued cancel, or a queued completion that takes no flow. */
const leaving=state=>{const out=new Set();for(const [,g] of X.entries(state.queuedSignals)){if(g.tag==='cancel'||(g.tag==='complete'&&g.leave.tag==='flows'&&g.leave.selected.length===0))out.add(js(g.occurrence))}return out};
/**
 * The tenants of `state`, as the paper states them. `option.carried` adds what has fired or been reserved and is about to go on, a boundary
 * Event at the flows that leave it: a stronger statement, measured beside the first and not put in its place. Under `carried: 'host'` an
 * occurrence counts as leaving, too, once an interrupting boundary Event of it is queued to occur.
 */
export function tenants(program,state,option={}){
 const out=[],gone=option.noLeaving?new Set():leaving(state),parked=new Map(X.entries(state.slots.parked).map(([k,w])=>[js(k),w]));
 if(option.carried==='host')for(const [,g] of X.entries(state.queuedSignals)){const b=g.tag==='occur'?T.programBoundary(program,g.element):null;if(b===null||!b[1].interrupting)continue;const at=idOf(b[0]);
  for(const o of K.occurrenceList(state.occurrences))if(o.element===at&&js(o.scope)===js(g.scope))gone.add(js(o.id))}
 const seen=(scope,what,places,kind,element)=>{for(const place of places)out.push({c:js(scope),scope,what,place,kind,element})};
 const boundary=id=>T.programBoundary(program,id),placesOf=id=>{const b=boundary(id);return b!==null?b[1].outgoing.map(f=>'flow:'+f):['element:'+id]};
 for(const o of K.occurrenceList(state.occurrences)){const k=js(o.id);if(!o.begun||parked.has(k)||gone.has(k))continue;const b=boundary(o.element);
  seen(o.scope,'o'+k,b!==null&&option.carried?placesOf(o.element):['element:'+o.element],b!==null?'boundary':'stands',o.element)}
 for(const [k,w] of parked)seen(Key.occurrenceIdScope(w.occurrence),'o'+k,option.noParked?['element:'+T.programTarget(program,w.flow)]:['flow:'+w.flow],'parked',w.flow);
 for(const [u,t] of X.entries(state.queuedTokens))if(t.tag==='flow')seen(t.scope,'u'+keyOf(u),['flow:'+t.flow],'token',t.flow);
 for(const [u,g] of X.entries(state.queuedSignals))if(g.tag==='begin'&&g.request.reserved===null)seen(g.request.scope,'u'+keyOf(u),option.carried?placesOf(g.request.element):['element:'+g.request.element],'begins',g.request.element);
 if(option.carried)for(const [u,g] of X.entries(state.queuedSignals)){
  if(g.tag==='begin'&&g.request.reserved!==null)seen(g.request.scope,'o'+js(g.request.reserved),placesOf(g.request.element),'reserved',g.request.element);
  if(g.tag==='occur')seen(g.scope,'u'+keyOf(u),placesOf(g.element),'occurs',g.element);
  if(g.tag==='complete'&&!gone.has(js(g.occurrence))){const o=K.occurrenceList(state.occurrences).find(q=>js(q.id)===js(g.occurrence));if(o&&!o.begun)seen(o.scope,'o'+js(o.id),placesOf(o.element),'reserved',o.element)}}
 return out}
const sort=(program,t)=>{const id=t.place.replace(/^(element|flow):/,'');if(t.place.startsWith('flow:'))return t.kind+' flow';const e=T.programElement(program,id);if(e===null)return t.kind+' boundary '+(T.programBoundary(program,id)?.[1].outgoing.length?'with flow':'without flow');
 const s=T.elementScope(e);return t.kind+' '+(s?s[1].kind.tag:e.tag)+(T.elementEnvelope(e)?.multiInstance?' loop':'')+(L.awaited(e).length?' parallel join':'')};
/** Every pair of `state` that `Seated` does not allow. */
export function unseated(program,state,option={},stats=null){
 const t=tableOf(program,option.without??null),by=new Map();for(const x of tenants(program,state,option)){if(!by.has(x.c))by.set(x.c,[]);by.get(x.c).push(x)}
 const scopes=new Map(K.scopeList(state.scopes).map(s=>[js(s.id),s])),bad=[];
 for(const [c,list] of by){const scope=scopes.get(c);if(!scope){bad.push({sort:'tenant of a scope occurrence that is gone',a:list[0]});continue}
  for(let i=0;i<list.length;i++)for(let j=i+1;j<list.length;j++){const [x,y]=[list[i],list[j]];if(x.what===y.what)continue;if(stats)stats.pairs++;
   if(t.has(x.place+'|'+y.place)){if(stats)stats.beside++;continue}
   if(!option.noLoop&&scope.element!==null&&x.place==='element:'+scope.element&&y.place===x.place){if(stats)stats.loop++;continue}
   bad.push({sort:[sort(program,x),sort(program,y)].sort().join(' + ')+(x.place===y.place?' (one place)':''),a:x.what+' '+x.place,b:y.what+' '+y.place,in:scope.element})}}
 return bad}
/** Whether each thing that is new in a scope occurrence that stood before stands one step on from something that stood there: what a proof by steps would have to show. */
export function unexplained(program,before,after,option={}){
 const was=new Map();for(const x of tenants(program,before,option)){if(!was.has(x.c))was.set(x.c,[]);was.get(x.c).push(x)}
 const stood=new Set(K.scopeList(before.scopes).map(s=>js(s.id))),out=[];
 for(const x of tenants(program,after,option)){if(!stood.has(x.c))continue;const old=was.get(x.c)??[];if(old.some(y=>y.what===x.what&&y.place===x.place))continue;
  const steps=y=>{if(y.place.startsWith('flow:')){const t=T.programTarget(program,y.place.slice(5));return t===null?[]:['element:'+t]}return X.F.around(program,y.place.slice(8)).map(f=>'flow:'+f)};
  // One unit may take a token through an element that waits for nothing: two steps of `Beside`.
  if(old.some(y=>y.place===x.place||steps(y).some(p=>p===x.place||steps({place:p}).includes(x.place))))continue;
  const e=x.place.startsWith('element:')?T.programElement(program,x.place.slice(8)):null,s=e&&T.elementScope(e);if(s&&T.scopeKindStart(s[1].kind)!==null)continue;
  out.push(sort(program,x))}
 return out}
