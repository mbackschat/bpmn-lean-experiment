// `Moving` (k5b-bounded-attempt.md, section 2): which two units can be under way in one closure, told from the model alone.
// `movingOf(program,'paper')` is the first reading, in which a host that a raise passes counts as completing and may do so beside the boundary
// Event that interrupts it; no run does that. Both are measured.
// An item is a letter and an id: f a token on a flow, e a begin, c a completion, b a boundary that fires, g a join that fires, h a host
// that a raise passes, each moving;
// w an occurrence that stands, p a token parked at a join, j a begin that waits for its job or its data, each waiting. A pair carries the
// loop in two instances of which its items lie, or `~` and the Sub-Process or Call that stands twice and holds one of them in each, or nothing. No rule reads how a pair came about.
import * as X from './libmain.mjs';
const {T,C,W,A,F,L}=X;
const moving=k=>'fecbgh'.includes(k[0]),id=k=>k.slice(2),idOf=e=>T.elementHeader(e).id,parentOf=e=>T.elementHeader(e).parent,root='w:$root';
const known=new WeakMap();
/** The rules a planted fault can leave out. */
export const movingRules=['levels','stays','instances','wakes','round','inputs','upward','forks','openStart','ownInstance'];
export function movingOf(program,without=null){if(without!==null)return build(program,without);let m=known.get(program);if(!m)known.set(program,m=build(program,null));return m}
function build(program,without){
 const wide=without==='paper';
 const rd=A.readingOf(program),el=i=>T.programElement(program,i),env=e=>T.elementEnvelope(e),memo=f=>{const m=new Map();return k=>{if(!m.has(k))m.set(k,f(k));return m.get(k)}};
 const loops=e=>{const l=env(e)?.multiInstance;return l==null?null:rd.runsAtOnce(e)?'parallel':'sequential'};
 const isCall=e=>{const a=T.elementActivity(e);return a!==null&&T.workCall(a[1].work)!==null};
 const isSub=e=>{const s=T.elementScope(e);return s!==null&&T.scopeKindStart(s[1].kind)!==null};
 const stands=e=>F.awaitsStimulus(e)||T.elementScope(e)!==null||isCall(e)||loops(e)!==null;
 const process=e=>T.programProcessOf(program,T.elementHeader(e)),callersOf=e=>{const p=process(e);return p===null?[]:W.callers(program,p)};
 const elementOf=k=>'fp'.includes(k[0])?el(T.programTarget(program,id(k))):k[0]==='b'?T.programBoundary(program,id(k))[0]:el(id(k));
 // The Scopes and Calls around an item, itself left out; a called process counts as lying in each of its Calls.
 const around=memo(k=>{const out=new Set();if(k===root)return out;const go=x=>{const p=parentOf(x),up=p!==null?[el(p)]:callersOf(x);for(const u of up)if(!out.has(idOf(u))){out.add(idOf(u));go(u)}};go(elementOf(k));return out});
 const manyCalls=memo(k=>k!==root&&callersOf(elementOf(k)).length>1);
 const clears=new Set(program.elements.filter(e=>W.removal(rd,e).length).map(idOf));
 const one=memo(k=>{const e=elementOf(k),v=k[0]==='b'?{tag:'fires',boundary:T.programBoundary(program,id(k))[1]}:k[0]==='c'?W.toComplete(e):k[0]==='h'?W.toPass(e):W.toEnter(e);
  globalThis.oneVisit=true;try{return {...X.Ck.checkedWalk(rd,program,{stop:()=>true,ascends:false},[v]),checked:true}}finally{globalThis.oneVisit=false}});
 // A visit admission says a throw, a write or a raise may wake, as the item that waits and the one that moves.
 const wakeOf=v=>{const i=v.tag==='fires'?v.boundary.id:idOf(v.element);
  if(v.tag==='fires')return [['w:'+idOf(T.programBoundary(program,i)[0]),'b:'+i]];if(v.tag==='passes')return [['w:'+i,(wide?'c:':'h:')+i]];if(v.tag==='released')return [['j:'+i,'e:'+i]];
  if(v.tag==='completes'){const from=W.anchors(program,v);return (from.length?from:[i]).map(a=>['w:'+a,'c:'+i])}
  const p=parentOf(v.element);if(p!==null)return [['w:'+p,'e:'+i]];return process(v.element)===null?[[root,'e:'+i]]:callersOf(v.element).map(c=>['w:'+idOf(c),'e:'+i])};
 const wakes=memo(k=>{const e=elementOf(k),vs=[];if(k[0]==='f'&&L.firesAtRest(e))return [];const wr=one(k).footprint.writes;if(wr.all||wr.names.length)vs.push(...W.writeWakes(program,wr));
  if(k[0]==='c'){vs.push(...W.signalsCaught(program,e));if(rd.raises(e))vs.push(...W.catchers(rd,program,e))}
  return without==='wakes'?[]:vs.flatMap(wakeOf)});
 /** The moving item of a visit that an entry makes at once: a condition of a boundary, of an arm or of a catch may hold already. */
 const itemOf=v=>v.tag==='fires'?'b:'+v.boundary.id:(v.tag==='completes'?'c:':'e:')+idOf(v.element);
 // Where a unit goes itself: `items` it leaves, one of them only under `either`; `ends` where its token goes no further; `across` the loop whose instances it begins at once.
 const next=memo(k=>{const e=elementOf(k),i=id(k),out=(items,more={})=>({items:[...new Set(items)],...more});
  switch(k[0]){
   case 'h':return out([]);
   case 'f':if(L.firesAtRest(e))return out(['p:'+i]);return out([...(T.elementJobBefore(e)||W.mayHold(program,e)?['j:'+idOf(e)]:[]),...(T.elementJobBefore(e)?[]:['e:'+idOf(e)])],{either:true});
   case 'e':if(!stands(e))return out(['c:'+i]);return out(['w:'+i,...[...W.entering(rd,program,e),...W.calledEntry(program,e)].map(itemOf),...(W.runsThrough(rd,e)?['c:'+i]:[])],{across:loops(e)==='parallel'?i:null});
   case 'b':{const fl=T.programBoundary(program,i)[1].outgoing;return out(fl.map(f=>'f:'+f),{ends:fl.length===0})}
   default:{const flows=F.leavingOn(program,i),link=F.continuing(program,e).filter(t=>!flows.some(f=>T.programTarget(program,f)===idOf(t)));const g=T.elementGateway(e);
    return out([...flows.map(f=>'f:'+f),...link.map(t=>'e:'+idOf(t)),...(rd.nextInstance(e)?['e:'+i]:[])],{ends:flows.length+link.length===0,either:g!==null&&g[1].kind.tag==='exclusive'})}}});
 const last=k=>next(k).ends||k[0]==='c'&&clears.has(id(k));
 const upward=memo(k=>{const e=elementOf(k);if(W.handler(rd,e)||without==='upward')return [];const p=parentOf(e);return p!==null?['c:'+p]:callersOf(e).map(c=>'c:'+idOf(c))});
 // What an input may wake of a waiting item: its own completion, its arms, its boundaries and the Event Sub-Processes of its level.
 const external=memo(k=>{if(k[0]==='j')return ['e:'+id(k)];if(k[0]!=='w')return [];const subs=l=>l.filter(isSub).map(z=>'e:'+idOf(z));if(k===root)return subs(T.programChildren(program,null));
  const e=el(id(k)),out=[];if(T.elementGateway(e)!==null)out.push(...F.continuing(program,e).map(a=>'c:'+idOf(a)));else if(F.awaitsStimulus(e))out.push('c:'+id(k));
  out.push(...(env(e)?.boundaries??[]).map(b=>'b:'+b.id),...subs(T.elementScope(e)!==null?T.programChildren(program,id(k)):W.calledLevel(program,e)));return out});
 // One input reaches at once every subscription to one Signal, and every condition.
 const conditions=new Set(W.conditionalCatches(program).flatMap(wakeOf).map(([,m])=>m));
 const address=memo(k=>{if(conditions.has(k))return 'write';const s=W.visitSubscription(k[0]==='b'?{tag:'fires',boundary:T.programBoundary(program,id(k))[1]}:k[0]==='e'?W.toEnter(elementOf(k)):W.toComplete(elementOf(k)));
  return s!==null&&W.signalled(s)?'signal '+X.js(T.triggerView(s.trigger).signal.signalRef):null});
 const together=(a,b)=>address(a)!==null&&address(a)===address(b);
 const held=new Map(),queue=[],beside=new Map();
 const held_=a=>a[0]==='e'&&W.mayHold(program,elementOf(a))?['j:'+id(a)]:[];
 const put=(a,b,x=null)=>{if(a===root&&b===root)return;
  if(x!==null&&x[0]==='~'){const s=x.slice(1),in_=k=>inside(k,s),at=k=>k!==root&&id(k)===s&&'wecbh'.includes(k[0]);if(!(in_(a)&&(in_(b)||at(b))||in_(b)&&at(a)))x=null}
  // A begin that may wait for its data waits where it stands.
  for(const j of held_(a))put(j,b,x);for(const j of held_(b))put(a,j,x);
  for(const [p,q,x_] of [[a,b,x],[b,a,x],[a,root,null],[b,root,null],[root,a,null],[root,b,null]]){if(p===q&&p===root)continue;const k=p+'|'+q+'|'+(x_??'');if(held.has(k))continue;held.set(k,[p,q,x_]);queue.push([p,q,x_]);if(!beside.has(p))beside.set(p,[]);beside.get(p).push([q,x_])}};
 const has=(a,b,x)=>held.has(a+'|'+b+'|'+(x??'')),inside=(k,s)=>around(k).has(s);
 /** Whether the unit `k` surely removes `y`, which lies in another instance of the loop `x` where that is named. */
 const removes=(k,y,x)=>{if(y===root||manyCalls(y)||manyCalls(k))return false;let at=null,own=null,self=false;
  if(k[0]==='b'){const [h,b]=T.programBoundary(program,id(k));if(!b.interrupting)return false;at=idOf(h);self=true}
  else if((k[0]==='e'||k[0]==='c')&&clears.has(id(k))){own=id(k);at=parentOf(elementOf(k));if(at===null){if(callersOf(elementOf(k)).length)return false;return id(y)!==own&&!inside(y,own)}}
  else return false;
  // A handler that interrupts one instance of the loop `at` leaves the work of the others; a boundary Event hangs on the whole loop.
  if(x!==null&&(x[0]==='~'?!inside('w:'+x.slice(1),at):(!self&&without!=='ownInstance'||x!==at)&&!inside('w:'+x,at)))return false;
  if(self&&(y==='w:'+at||!wide&&(y==='c:'+at||y==='h:'+at)))return true;return inside(y,at)&&!(own!==null&&(id(y)===own||inside(y,own)))};
 /** What `k` leaves beside `y`: where it goes, and the end of its level where nothing of that level is left. */
 const leaves=(k,y,x)=>{const out=[...next(k).items];
  if(last(k))for(const u of upward(k)){const s=id(u);if(y==='w:'+s&&x===null)continue;if(inside(y,s)&&x===null&&!manyCalls(k))continue;out.push(u)}
  // An instance of a loop that ends sends nothing on while another one runs.
  return k[0]==='c'&&x===id(k)?out.filter(i=>i[0]==='e'):out};
 // One unit may stand twice beside itself: in two instances of a loop, or in a process that several Calls start.
 const twice=(m,o,x)=>m!==o||x!==null||manyCalls(m);
 /** What a unit wakes stands beside where that unit goes, and two things that one cause wakes stand beside each other. */
 /** A handler that begins beside its level, or a boundary Event that does not interrupt, leaves standing what `m` was woken from. */
 const stay=(from,m,x)=>{if(without!=='stays'&&from!==root&&(m[0]==='e'&&from[0]==='w'||m[0]==='b'&&!removes(m,from,null)))put(m,from,x)};
 const batch=(m,o,x,cause=false)=>{if(!cause)put(m,o,x);else if(!removes(o,m,x))for(const i of leaves(m,o,x))put(i,o,x)};
 // A conditional Event Sub-Process of the process level may start as the instance starts, where its condition holds by then.
 const opens=e=>L.begunOnEntry(program,e)||without!=='openStart'&&isSub(e)&&W.conditional(W.visitSubscription(W.toEnter(e)));
 for(const e of T.programChildren(program,null))if(opens(e)){put('e:'+idOf(e),root);for(const o of T.programChildren(program,null))if(o!==e&&opens(o))put('e:'+idOf(e),'e:'+idOf(o))}
 const joins=program.elements.filter(L.firesAtRest),holders=program.elements.filter(e=>T.elementScope(e)!==null||isCall(e)).map(idOf);
 for(let at=0,before=-1;before!==held.size;){before=held.size;
  for(;at<queue.length;at++){if(queue.length>200000)throw Error('too many pairs');const [k,y,x]=queue[at];
   if(moving(k)){const n=next(k),w=wakes(k);
    if(!removes(k,y,x))for(const i of leaves(k,y,x))put(i,y,x);
    // What completes at once, a loop that runs empty or a catch whose condition holds, does not stand as well; of a gateway's arms one wins; a
    // boundary hangs on the whole loop and not on an instance.
    const both=k[0]==='e'&&stands(elementOf(k))?n.items.filter(i=>i!=='c:'+id(k)):n.items;
    if(y===root){if(!n.either&&without!=='forks')for(const a of both)for(const b of both)if(a!==b&&!(a[0]==='c'&&b[0]==='c'))put(a,b);
     if(n.across&&without!=='instances')for(const a of both)for(const b of both)if(a[0]!=='b'&&b[0]!=='b')put(a,b,n.across);
     if(k[0]==='b'&&!T.programBoundary(program,id(k))[1].interrupting)for(const i of n.items)put(i,'w:'+idOf(T.programBoundary(program,id(k))[0]));
     for(const [from,m] of w)if(from===root)batch(k,m,null,true)}
    // The unit wakes what waits beside it.
    for(const [from,m] of w)if(from===y){batch(k,m,x,true);stay(from,m,null)}
   }else if(!moving(y)){for(const m of without==='inputs'?[]:external(k)){put(m,y,x);stay(k,m,null);for(const o of external(y))if(together(m,o)&&twice(m,o,x))batch(m,o,x)}
    if(y===root||k===root){const ms=external(k===root?y:k);for(const m of ms)for(const o of ms)if(twice(m,o,null)&&together(m,o))batch(m,o,null)}}}
  // A Sub-Process or a Call that stands twice: what waits in one beside what waits in the other, and beside what the other begins.
  if(without!=='levels')for(const s of holders){const at='w:'+s,be='e:'+s,twiceIn=has(at,at,null),joining=has(be,at,null),both=has(be,be,null);if(!twiceIn&&!joining&&!both)continue;
   const waits=(beside.get(at)??[]).filter(([z,x])=>x===null&&!moving(z)&&inside(z,s)).map(([z])=>z),begun=next(be).items.filter(i=>inside(i,s));
   if(twiceIn||joining)for(const z of waits){put(at,z,'~'+s);for(const o of waits)put(z,o,'~'+s);if(joining)for(const i of begun)put(i,z,'~'+s)}
   if(joining)for(const i of begun)put(i,at,'~'+s);if(both)for(const i of begun)for(const o of begun)put(i,o,'~'+s)}
  // A third unit wakes things that wait beside it and beside each other.
  for(const t of [...beside.keys()].filter(moving)){const w=wakes(t);if(!w.length)continue;const near=new Set((beside.get(t)??[]).map(([q])=>q));near.add(root);
   for(const [from,m] of w){if(!near.has(from))continue;stay(from,m,null);for(const [z,x] of [...(beside.get(from)??[])]){if(z===t&&x===null||!near.has(z))continue;if(!removes(m,z,x))put(m,z,x);for(const [from2,m2] of w)if(from2===z&&twice(m,m2,x))batch(m,m2,x)}
    for(const [from2,m2] of w)if(from2===from&&twice(m,m2,null))batch(m,m2,null)}}
  // A join fires at a rest: beside what waits, and beside the other joins of its round.
  for(const j of joins){const g='g:'+idOf(j),of=e=>T.elementIncoming(e).map(f=>'p:'+f),all=e=>L.awaited(e).length>0,mine=of(j);
   const ready=(e,test)=>all(e)?of(e).every(test):of(e).some(test);
   const near=new Map();for(const p of mine)for(const [z,x] of beside.get(p)??[])near.set(z+'|'+(x??''),[z,x]);
   for(const [z,x] of near.values())if(!moving(z)&&!(x===null&&mine.includes(z)&&all(j)&&!manyCalls(g))&&ready(j,p=>has(p,z,x)))put(g,z,x);
   if(without!=='round')for(const o of joins)for(const x of new Set([...near.values()].map(([,q])=>q)))if((o!==j||x!==null||manyCalls(g))&&ready(j,p=>ready(o,q=>has(p,q,x))))put(g,'g:'+idOf(o),x)}}
 const named=k=>k[0]==='f'?T.programTarget(program,id(k)):id(k),units=new Set(),pairs=[],conflicts=[];
 const conflictOf=(a,b)=>C.conflict(rd,program,one(a),one(b));
 for(const [a,b,x] of held.values())if(moving(a)&&moving(b)){units.add(named(a)+'|'+named(b));if(a<=b){pairs.push([a,b,x]);const c=conflictOf(a,b);if(c!==null)conflicts.push([a,b,x,c])}}
 return {pairs,conflicts,units,named,size:held.size,conflictOf,address,around};
}
