// Route 1's condition on one run: any two units the run does not have to order are independent.
import * as L from './lib.mjs';const {X,js,diff,keyText,ents,cmpOf}=L;
const D=new URL('file://'+(process.env.KERNEL_DIST??process.cwd()+'/packages/kernel/dist')+'/').href;
const S=await import(D+'state.js'),FP=await import(D+'il/footprint.js'),RD=await import(D+'il/reads.js'),WT=await import(D+'state/wait.js');
const {K,O,T,Key,entries}=X;
const st=x=>keyText(x);
const DERIVED=new Set(['busyCount','idled','tokensIn','elements','reachIn','calledIn','offerRounds','slots.parkedIndex','comp.holders','comp.resumes','comp.triggers','comp.retainedIn','·reporting','leftInstances','issued','slots.parkedBy']);
const reach0=s=>S.featureSlotsKeptAlive?S.featureSlotsKeptAlive(s.slots):[];
function busy(s){const m=new Map();const add=(i,x)=>{m.set(i,st(x))};
 for(const [k,t] of entries(s.queuedTokens))add('T'+st(k),t.scope??t.request?.scope);
 for(const [k,i] of entries(s.openItems))for(const x of S.openItemBusy(i))add('I'+st(k),x);
 for(const [k,o] of entries(s.occurrences))for(const x of S.occurrenceBusy(o))add('O'+st(k),x);
 for(const e of S.scopeList(s.scopes)){const p=S.scopeOccurrenceParent(e);if(p!==null)add('S'+st(e.id),p)}
 let n=0;for(const x of reach0(s))add('K'+(n++)+st(x),x);return m}
export function reads(program,el){const e=el&&T.programElement(program,el);if(!e)return {all:false,names:[]};
 const f=FP.runData(program,e),c=FP.footprint(program,e);// the closure's account, with what subscriptions evaluate
 const un=(a,b)=>({all:a.all||b.all,names:[...a.names,...b.names]});let r=un(c.reads,FP.servedReads?FP.servedReads(e):f.reads);return r}
export function checker(program){
 const ev=[];let phase=0,entry=new Map(),withdrawn=[],found=new Map(),stats={units:0,pairs:0,unordered:0,rounds:0,closures:0,late:0},dueIdle=new Map(),anyScope=new Map(),creator=new Map();
 const note=(c,d)=>{const o=found.get(c);if(o)o.n++;else found.set(c,{n:1,d})};
 const bit=i=>1n<<BigInt(i);
 let base=0;
 const begin=(s)=>{ev.length=0;phase=0;entry=new Map();withdrawn=[];dueIdle=new Map();creator=new Map();for(const [i,x] of busy(s))entry.set(i,{x,by:-1,gone:null,at:-1});};
 const opened=(opening,state,unit)=>{stats.closures++;begin(opening);add(opening,{tag:'input'},undefined,unit,state,[])};
 const add=(before,next,slot,unit,after,rd)=>{if(ev.length>Number(process.env.CAP??160))throw Error('LONG');
  const i=ev.length,k=X.text(unit),w=diff(before,after),e={i,k,unit,tag:next?.tag??(slot?'round':'finish'),phase,w,rd,before,name:next?.signal?.tag??'',el:null,pre:0n};
  const tr=S.orderedGet(after.transitions,unit,S.compareUnitKey);e.el=tr?.element??null;e.started=tr?.started.map(f=>f.occurrence.element)??[];e.ended=tr?.ended.map(f=>f.occurrence?.element??f[0]?.element)??[];
  if(!e.el)e.el=e.ended[0]??e.started[0]??null;
  // what queued it
  const c=creator.get(st(unit));const preds=new Set();if(c!==undefined)preds.add(c);
  let pr=unit.parent;for(let j=0;j<i;j++)if(pr&&ev[j].k===X.text(pr))preds.add(j);
  if(e.tag==='round'||e.tag==='finish'){for(let j=0;j<i;j++)preds.add(j)}
  const isGroup=['finish','ready'].includes((unit.step??unit.root).tag);if(isGroup)e.group=true;
  if(e.tag==='signal'){e.root=isGroup?i:c!==undefined?ev[c].root:0;
   for(let j=0;j<i;j++)if(ev[j].tag==='signal'){const a=O.batchOf(ev[j].unit);const group=['finish','ready'].includes((ev[j].unit.step??ev[j].unit.root).tag);
     let ahead=Key.compareUnitKey(a,O.batchOf(unit))===0&&S.breadthUnitKey(ev[j].unit,unit)<0;for(let b=O.batchOf(unit).parent;b&&!ahead;b=b.parent)if(!Key.compareUnitKey(a,b))ahead=true;
     if(ahead&&!group)preds.add(j)}}
  else e.root=i;
  if(e.tag==='idle'){const x=st(next.scope.id);for(const [,z] of entry)if(z.x===x&&z.gone!==null&&z.gone>=0)preds.add(z.gone);const o=creator.get('S'+x);if(o!==undefined)preds.add(o);dueIdle.delete(x)}
  const g=[unit.step,unit.root].find(z=>z?.tag==='finish'||z?.tag==='ready');
  if(e.tag==='signal'&&g)for(let j=0;j<i;j++)if(ev[j].w.some(w=>(w.f==='slots.multiInstances'&&g.tag==='finish'&&ctxScopes(next).some(z=>js(w.v??w.u).includes(js(z))))||(g.tag==='ready'&&w.f.startsWith('comp.runs'))))preds.add(j);
  // everything of an earlier phase
  for(let j=0;j<i;j++)if(ev[j].phase<phase||ev[j].tag==='round')preds.add(j);
  for(const j of preds)e.pre|=ev[j].pre|bit(j);
  if(e.group)e.must=e.pre; // what counted towards a group's unit, which any of them may queue
  if(e.tag!=='signal'){for(let go=true;go;){go=false;for(let j=0;j<i;j++){if(e.pre&bit(j))continue;const g=ev[ev[j].root];
    if(ev.some(q=>q.root===ev[j].root&&(e.pre&bit(q.i)))||(g?.group&&(g.must&e.pre)===g.must)){e.pre|=ev[j].pre|bit(j);go=true}}}}
  // entries of scope occurrences
  const a=busy(before),b=busy(after);e.marks=[];
  for(const [id,x] of b)if(!a.has(id)){entry.set(id,{x,by:i,gone:null,at:i});e.marks.push([id,x]);if(id[0]==='S')creator.set(id,i)}
  const own='T'+st(unit);
  for(const [id] of a)if(!b.has(id)){const z=entry.get(id);if(z)z.gone=i}
  if(next?.tag==='token'&&entry.get(own)?.gone===null)entry.get(own).gone=i;
  e.stood=new Set([...a.keys()]);if(next?.tag==='token')e.stood.add(own);
  // queue entries it made and dropped
  for(const [f,cls] of [['queuedTokens','token'],['queuedSignals','signal']]){const p=ents(before[f]),q=ents(after[f]);
   for(const u of q.keys())if(!p.has(u)||p.get(u)!==q.get(u))creator.set(u,i);
   for(const u of p.keys())if(!q.has(u)&&u!==st(unit)){const c=creator.get(u);withdrawn.push([u,cls,c,i])}}
  ev.push(e);stats.units++;if(e.tag==='round'){phase++;stats.rounds++}
  // idle checks due and then gone without having run
  if(entries(after.queuedSignals).length===0){const now=new Set(O.idleChecks(after).map(z=>st(z.id)));for(const [x,j] of [...dueIdle])if(!now.has(x)){note('IDLE '+(after&&[...entries(after.scopes)].some(([z])=>st(z)===x)?'busy again':'removed'),{x,by:e.k,el:e.el,name:e.name});dueIdle.delete(x)}for(const x of now)if(!dueIdle.has(x))dueIdle.set(x,i)}
 };
 const cells=e=>{if(e.c)return e.c;const W=new Map(),R=new Map(),scans=[];const put=(m,c,v)=>{if(!m.has(c))m.set(c,v)};
  for(const w of e.w){const f=w.f.split('/')[0];if(DERIVED.has(f))continue;if(w.shell||w.f==='variables'){put(W,f+'|'+w.k+'|shell',{idem:true,w});continue}
   if(f==='owners'||f==='attached'||f==='variables'){const o=w.f.slice(f.length+1);put(W,f+'|'+o+(f==='variables'?'|'+w.k:''),{w,f});continue}
   if(f==='slots.multiInstances'&&w.u&&w.v){const p=ents(w.u.iterations),q=ents(w.v.iterations);for(const k of new Set([...p.keys(),...q.keys()]))if(js(p.get(k))!==js(q.get(k)))put(W,'loop.iteration|'+w.k+'|'+k,{w,f});
    for(const k of Object.keys(w.v))if(k!=='iterations'&&js(w.u[k])!==js(w.v[k]))put(W,'loop.'+k+'|'+w.k,{w,f,sum:!cond(w.v.element)&&['active','completed','begun','awaiting','terminated'].includes(k)});continue}
   put(W,f+'|'+w.k,{w,f,idem:w.v===true||f==='slots.touchedBodies'})}
  const rd=reads(program,e.el);
  for(const r of e.rd){if(r.scan){if(r.f&&!DERIVED.has(r.f.split('/')[0]))scans.push(r);continue}
   if(r.f===null){for(const f of cmpOf.get(r.cmp)??[])if(!DERIVED.has(f)&&f!=='variables')put(R,f+'|'+r.k,{maybe:true});continue}
   const f=r.f.split('/')[0];if(DERIVED.has(f))continue;if(f==='variables')put(R,r.f.includes('/')?'variables|'+r.f.slice(10)+'|'+r.k:'variables|'+r.k+'|shell',{});else if(f==='owners'||f==='attached')put(R,f+'|'+(r.f.includes('/')?r.f.slice(f.length+1):r.k),{});else put(R,f+'|'+r.k,{})}
  return e.c={W,R,scans,rd}};
 const ctxScopes=n=>{const o=[];const go=(v,d)=>{if(d>4||v===null||typeof v!=='object')return;if(v.occurrence&&v.scope!==undefined&&typeof v.id!=='object'){o.push(v.id)}if(typeof v.occurrence==='string')o.push(v.occurrence);for(const x of Object.values(v))go(x,d+1)};go(n?.signal,0);return o.filter(z=>typeof z==='string')};
 const cond=id=>{const e=T.programElement(program,id);return js(e).includes('"completionCondition":{')};
 const reader=(w,r,out)=>{const a=cells(w),b=cells(r);
  for(const [c,x] of a.W){if(c.startsWith('loop.')){const k='slots.multiInstances|'+c.split('|')[1];if(b.R.has(k)){const el=x.w.v.element,counts=[...b.W.keys()].some(z=>z.startsWith('loop.')&&z.split('|')[1]===c.split('|')[1]);if(!(counts&&!cond(el)))out.push(['WR',c.split('|')[0]+(counts?' counted':'')+'|'+c,x,b.R.get(k)])}continue}
   if(b.R.has(c)&&!(c.endsWith('|shell')))out.push(['WR',c,x,b.R.get(c)]);}
  for(const s of b.scans)for(const [c,x] of a.W){const f=c.split('|')[0];if(f!==s.f.split('/')[0]||x.idem)continue;
   if(f==='variables'){if(c.startsWith('variables|'+s.f.slice(10)+'|')&&(b.rd.all||b.rd.names.includes(x.w.k)))out.push(['WR',c,x,{scan:'variables'}]);continue}
   if((f==='owners'||f==='attached')&&s.f.includes('/')&&c!==f+'|'+s.f.slice(f.length+1))continue;
   if(s.test){let hit=false;for(const v of [x.w.u,x.w.v])if(v!==undefined)try{hit||=!!s.test(v,x.w.k,L.keyObj.get(x.w.k)??x.w.k)}catch{hit=true}if(!hit&&f==='openItems'&&s.scan==='select')for(const v of [x.w.u,x.w.v]){const sig=v&&WT.openKindView(v.kind)?.signal;if(sig&&!S.orderedGet(r.before.scopes,v.scope,S.compareScopeOccurrenceId)){const n=js(sig.address).match(/"localName":"([^"]*)"|"name":"([^"]*)"|"value":"([^"]*)"/g)??[js(sig.address)];const el=js(T.programElement(program,r.el)??'');if(n.some(q=>el.includes(q.split(':').pop())))hit=true}}
     if(!hit)continue}
   out.push(['WS',c,x,s])}};
 const close=()=>{const n=ev.length;
  // a mark in X must be made while something the run has to end later (or that maker itself ends) keeps X busy
  const grounded=new Map();const isG=(id)=>{if(grounded.has(id))return grounded.get(id);const z=entry.get(id);grounded.set(id,false);const rt=z.by===-1?-1:ev[z.by].root,op=creator.get('S'+z.x);let ok=z.by===-1||(op!==undefined&&ev[op].root===rt);
    if(!ok)for(const [q,y] of entry){if(y.x!==z.x||q===id||!ev[rt].stood.has(q))continue;if(!(y.gone===null||ev[y.gone].root===rt||(ev[y.gone].pre&bit(rt))))continue;if(isG(q)){ok=true;break}}
    grounded.set(id,ok);return ok};
  for(const [id,z] of entry)if(z.by>=0&&ev.some(e=>e.tag==='idle')&&!isG(id)&&ev[z.by].k!=='x'){const idle=ev.find(e=>e.tag==='idle'&&e.i>z.by&&creatorScope(e)===z.x);if(idle){stats.late++;note('LATE MARK',{mark:id.slice(0,60),by:ev[z.by].k,el:ev[z.by].el,x:z.x.slice(0,40)})}}
  for(const [u,cls,c,by] of withdrawn){const m=c!==undefined?ev[c].root:-1;if(cls==='token'){if(m!==ev[by].root)note('WITHDRAWN token',{u:u.length,by:ev[by].k,name:ev[by].name,el:ev[by].el,from:c!==undefined?ev[c].k:null})}else note('withdrawn signal',{by:ev[by].k,name:ev[by].name})}
  for(let j=0;j<n;j++)for(let i=0;i<j;i++){if(ev[i].phase!==ev[j].phase)continue;stats.pairs++;if(ev[j].pre&bit(i))continue;stats.unordered++;
   const out=[];for(const [c,x] of cells(ev[i]).W)if(cells(ev[j]).W.has(c)){const y=cells(ev[j]).W.get(c);out.push([(x.idem&&y.idem)||(x.sum&&y.sum)?'ww same':'WW',c,x,y])}
   reader(ev[i],ev[j],out);reader(ev[j],ev[i],out);
   if(process.env.IDX)for(const [p,q] of [[ev[i],ev[j]],[ev[j],ev[i]]])for(const r of q.rd){if(!r.by||!r.f||/^(reachMark|reachUnmark|tokensAdd|tokensDrop|itemsPut|itemsDrop|busyMark|busyUnmark|idleReport)/.test(r.by))continue;const f=r.f.split('/')[0];for(const w of p.w){if(w.f.split('/')[0]!==f)continue;const wk=w.f.includes('/')?w.f.slice(f.length+1):w.k,rk=r.f.includes('/')?r.f.slice(f.length+1):r.k;if(rk===null||rk===wk)out.push(['INDEX '+r.by,f+'|'+wk,{w},{at:r.by}])}}
  const seen=new Set();for(const [t,c,x,y] of out){if(t==='ww same')continue;const f=c.split('|')[0]+(c.endsWith('|shell')?' shell':'');const lab=t+' '+f+(y?.maybe?'?':'')+(y?.scan?'!'+y.scan:'');if(seen.has(lab))continue;seen.add(lab);note(lab,{a:ev[i].k,an:ev[i].name,ae:ev[i].el,b:ev[j].k,bn:ev[j].name,be:ev[j].el,c:c.slice(0,90),v:js(x.w.v)?.slice(0,300),at:y?.at})}}
 };
 const creatorScope=e=>e.x;
 return {opened,stepped:(before,next,slot,ran,after)=>{add(before,next,slot,ran,after,L.lastReads);const e=ev.at(-1);if(next?.tag==='idle')e.x=st(next.scope.id)},close,found,stats,ev}}
export function explore(m,stim,orders,rng){const outs=new Map(),c=checker(m.program);let lastOpen=false,free=0;const kinds=new Map();
 const total=()=>{let n=0;for(const v of c.found.values())n+=v.n;return n};
 for(let i=0;i<orders;i++){const r=rng(i*7+1);r();r();const units=[];const was=total(),cls=new Map([...c.found].map(([k,v])=>[k,v.n]));
  const end=()=>{if(lastOpen){units.push(c.ev.map(e=>e.k+' '+e.el+' '+js(e.started)+js(e.ended)).sort());c.close()}lastOpen=false};
  const res=X.run(m.program,stim,n=>i===0?0:Math.floor(r()*n)%n,(o,s,u)=>{end();lastOpen=true;c.opened(o,s,u)},c.stepped);end();
  if(total()===was)free++;const what=[...c.found].filter(([k,v])=>v.n!==(cls.get(k)??0)).map(([k])=>k).sort().join(' + ');kinds.set(what,(kinds.get(what)??0)+1);
  const o=js([res.out,res.state?.variables,entries(res.state?.openItems??null).map(([k])=>String(st(k))).sort(),res.state?.status,units]);outs.set(o,(outs.get(o)??0)+1)}
 return {found:c.found,stats:c.stats,outs,free,kinds,refuted:free>0&&outs.size>1}}
export const rng=seed=>()=>{seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff};
export {X};
