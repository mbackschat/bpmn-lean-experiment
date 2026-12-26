// The invariant of the merge lemma, clause by clause, along runs in Due order.
import * as X from './libmain.mjs';
const {K,C,W,A,L,N,T,P,Key,entries,text}=X;
const VT=W.VisitTag, js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
const scopeTextOf=o=>{const t=typeof o==='string'?o:js(o);return t.slice(t.indexOf('@')+1)};
const elemOf=o=>{const t=String(o),i=t.indexOf(':'),n=Number(t.slice(0,i));return t.slice(i+1,i+1+n)};
export function checker(program,opt={}){
 const reading=A.readingOf(program), el=id=>T.programElement(program,id);
 const target=f=>program.flows.find(x=>x.id===f).target, source=f=>program.flows.find(x=>x.id===f).source;
 const isMI=e=>e!==null&&(T.elementEnvelope(e)?.multiInstance??null)!==null;
 const cache=new Map(),memo=(k,f)=>{if(!cache.has(k))cache.set(k,f());return cache.get(k)};
 const visitFor=id=>{const b=T.programBoundary(program,id);return b?{tag:VT.Fires,boundary:b[1]}:W.toComplete(el(id))};
 const anchor=v=>N.anchorOf(program,v);
 const arm=(a,b)=>memo(js([a.mech,a.src,a.tag,b.tag]),()=>{
  switch(a.mech){
   case 'signalled':{const e=el(a.src),taken=C.takenBy(reading,program,W.thrownSignal(e)),st=u=>C.startedBy(taken,u);
    if(a.tag[0]==='cont')return st(C.continuation(reading,program,e));
    const v=visitFor(a.tag[1]);if(b.tag[0]==='cont')return st(C.pathBeside(reading,program,v,e));
    const w=visitFor(b.tag[1]);return st(C.pathBeside(reading,program,v,anchor(w),a.tag[1]===b.tag[1]?null:C.joinBetween(program,v,w)));}
   case 'round':{const v=W.toComplete(el(a.tag[1])),w=W.toComplete(el(b.tag[1]));return C.pathBeside(reading,program,v,el(b.tag[1]),a.tag[1]===b.tag[1]?null:C.joinBetween(program,v,w));}
   case 'split':{const s=el(a.src)??T.programBoundary(program,a.src)[0];
    const u=C.holding(reading,program,s,N.sharedBy(program,s,s),L.sourceBlock(program,a.src)?.[0]??null);
    return C.heldWalk(reading,program,{...u,walk:{...u.walk,mayWait:N.heldBeside(reading,program,a.src)}},[W.toEnter(el(target(a.tag[1])))]);}
   case 'instances':{const e=el(a.src),u=C.holding(reading,program,e,[a.src,...N.sharedBy(program,e,e)]);return C.heldWalk(reading,program,u,P.programEnteredChildren(program,a.src).map(W.toEnter));}
   case 'entered':{const e=el(a.src),u=C.holding(reading,program,e,[a.src,...N.sharedBy(program,e,e)],L.entryBlock(program,e)?.[0]??null);return C.heldWalk(reading,program,u,[W.toEnter(el(a.tag[1]))]);}
  }});
 const vis=(a,b)=>memo('v'+js([a.mech,a.src,a.tag,b.tag]),()=>new Set(arm(a,b).taken.map(([v])=>v.tag+':'+(v.boundary?.id??T.elementHeader(v.element).id))));
 const E=id=>VT.Enters+':'+id,Q=id=>VT.Completes+':'+id,Z=id=>VT.Fires+':'+id;
 const ends=(a,b,e,m)=>vis(a,b).has(Q(e))||(a.mech==='instances'&&a.src===e&&!body(e,m));
 const body=(e,m)=>{const up=m.split('/')[1];return isMI(el(e))&&!(up&&elemOf(up)===e)};
 const covers=(a,b,it)=>{const s=vis(a,b),along=f=>s.has(E(target(f)))&&(a.tag[1]===f||(a.tag[0]==='cont'&&a.src===source(f))||s.has(E(source(f)))||s.has(Q(source(f)))||s.has(Z(source(f))));
  switch(it.kind){
   case 'token':return along(it.flow);
   case 'fire':return s.has(Z(it.el))||s.has(Q(it.el));
   case 'begin':return s.has(E(it.el))||(a.mech==='instances'&&a.src===it.el);
   case 'complete':return it.spot?ends(a,b,it.el,it.spot):it.flows.length?it.flows.every(along):s.has(E(it.el))||s.has(Q(it.el))||(a.tag[0]==='cont'&&a.src===it.el);
   case 'idle':return ends(a,b,it.el,it.home);
   case 'cancel':return s.has(Q(it.el))||(T.elementEnvelope(el(it.el))?.boundaries??[]).some(z=>s.has(Z(z.id)));
   default:return s.has(Q(it.el))||s.has(E(it.el));}};
 const bk=a=>a.fan+js(a.tag),sib=(a,b)=>a.fan===b.fan&&bk(a)!==bk(b);
 const uniq=ls=>[...new Map(ls.map(l=>[l.map(bk).join('>'),l])).values()];
 const st={states:0,pairs:0,duePairs:0,mates:0,items:0,spots:0,repWithin:0,repLive:0,repGathered:0,repStays:0,merges:0,loopMerges:0,mergePairs:0,shutPairs:0,ending:0,rounds:0,roundsOfMany:0};
 const violations=[];let trace=[],lin,gathered,shut,fans,opens0,resting,roundNo=0,pend=null,births=new Map(),doomed=new Set();
 const inside=(s,m)=>s!==undefined&&(s===m||m===''||s.endsWith('/'+m));
 const hostOf=it=>{if(it.kind==='cancel')return it.el;const b=it.el!==undefined&&T.programBoundary(program,it.el);return b&&b[1].interrupting?T.elementHeader(b[0]).id:null};
 const inn=(it,m)=>{if(inside(it.home,m))return true;const h=hostOf(it);if(h===null)return false;for(let t=m;t!=='';t=t.split('/').slice(1).join('/'))if(elemOf(t)===h&&t.split('/').slice(1).join('/')===it.home)return true;return false};
 const spots=s=>new Map(X.K.stateScopes?[]:s.scopeList??entries(s.scopeMap??s.scopes).map(([k,v])=>[String(v.id??k),v]));
 const items=s=>{const out=new Map(),sp=[...spots(s)];
  for(const [k,t] of entries(s.queuedTokens))out.set('t'+text(k),{kind:'token',id:'t'+text(k),flow:t.flow,home:String(t.scope),key:k});
  for(const [k,g] of entries(s.queuedSignals)){const id='s'+text(k),o=g.occurrence??g.item?.occurrence??null,it={id,key:k,kind:g.tag,sig:g};
   if(g.tag==='begin'){it.el=g.request.element;it.home=String(g.request.scope);it.cont=g.request.continuation?.tag}
   else if(o!==null){it.el=elemOf(o);it.home=scopeTextOf(o);if(g.tag==='complete'){it.flows=g.leave.selected??[];const m=sp.find(([,v])=>v.occurrence!==null&&String(v.occurrence)===String(o));if(m){it.spot=m[0];it.home=m[0]}}}
   out.set(id,it);}
  const busy=[...out.values()].map(i=>i.home);
  for(const e of X.O.idleChecks(s)){const m=String(e.id);if(busy.some(h=>h!==undefined&&inside(h,m)))continue;out.set('i'+m,{kind:'idle',id:'i'+m,el:e.element,home:m,inst:isMI(el(e.element))})}
  return out};
 const parts=(ls,ms,ok)=>{for(const l of ls)for(const m of ms){let i=0;while(i<l.length&&i<m.length&&bk(l[i])===bk(m[i]))i++;if(i<l.length&&i<m.length&&sib(l[i],m[i])&&ok(l[i],m[i]))return [l[i],m[i]]}return null};
 const begun=(a,m)=>shut.has(bk(a)+'|'+m),exit=(a,b,m)=>begun(a,m)&&!begun(b,m);
 const name=it=>it.kind+':'+(it.flow??it.el),show=ls=>(ls??[]).map(l=>l.map(a=>a.mech+js(a.tag)).join('>'));
 const fail=(what,d)=>violations.push({what,...d,trace:[...trace]});
 const mate=(x,y)=>x.kind==='cancel'&&y.id[0]==='s'&&!Key.compareUnitKey(X.O.batchOf(x.key),X.O.batchOf(y.key))||x.id[0]==='s'&&y.id[0]==='s'&&!Key.compareUnitKey(X.O.batchOf(x.key),X.O.batchOf(y.key))&&x.kind==='complete'&&!x.flows.length&&!x.spot&&y.kind==='complete'&&x.el===y.el;
 const stays=(s,m)=>entries(s.openItems).some(([k,v])=>!v.passive&&!opens0.has(js(k))&&inside(scopeTextOf(k.occurrence),m))||entries(s.slots.parked).some(([k])=>inside(scopeTextOf(String(k)),m)&&!opens0.has('p'+js(k)));
 const rep=(s,live,m,zl,zc,self)=>{
  for(const w of live)if(w!==self&&!doomed.has(w.id)&&inn(w,m)&&parts(lin.get(w.id)??[],zl,(e,f)=>exit(e,f,m)&&covers(e,f,w)&&zc(f,e))){st.repLive++;return true}
  for(const [m1,{element:me}] of spots(s))if(inside(m1,m)&&parts(gathered.get(m1)??[],zl,(e,f)=>exit(e,f,m)&&ends(e,f,me,m1)&&zc(f,e))){st.repGathered++;if(m1!==m)st.repInner=(st.repInner??0)+1;return true}
  if(stays(s,m)){st.repStays++;return true}return false};
 const checkState=s=>{st.states++;const live=[...items(s).values()],sp=spots(s);
  const due=new Set(X.due(s).map(e=>e.tag==='signal'?'s'+text(e.unit):e.tag==='token'?'t'+text(e.unit):'i'+String(e.scope.id)));
  for(const [i,x] of live.entries())for(const y of live.slice(i+1)){st.pairs++;const both=due.has(x.id)&&due.has(y.id);if(both)st.duePairs++;
   if(mate(x,y)||mate(y,x)){st.mates++;if(both)fail('mates due together',{x:name(x),y:name(y)});continue}
   if(opt.conflicts&&both&&!parts(lin.get(x.id)??[],lin.get(y.id)??[],(a,b)=>covers(a,b,x)&&covers(b,a,y)&&C.conflict(reading,program,arm(a,b),arm(b,a))===null)){const p=parts(lin.get(x.id)??[],lin.get(y.id)??[],(a,b)=>covers(a,b,x)&&covers(b,a,y));if(p){st.conflicts=(st.conflicts??0)+1;fail('every covering pair conflicts',{x:name(x),y:name(y),a:p[0].mech+js(p[0].tag),b:js(p[1].tag)})}}
   if(!parts(lin.get(x.id)??[],lin.get(y.id)??[],(a,b)=>covers(a,b,x)&&covers(b,a,y)))fail('no parting',{due:both,x:name(x),y:name(y),Lx:show(lin.get(x.id)),Ly:show(lin.get(y.id))})}
  const check=(kind,ls,zc,home,self,isSpot)=>{for(const l of ls)for(const b of l)for(const m of sp.keys()){if(!begun(b,m))continue;st[kind]++;
    if((self?inn(self,m):inside(home,m))||(isSpot&&inside(m,home))){st.repWithin++;continue}
    if(!rep(s,live,m,ls,zc,self))fail('a line outside without an answer inside ('+kind+')',{z:self?name(self):home,m,b:js(b.tag),L:show(ls),G:show(gathered.get(m))})}};
  for(const z of live)check('items',lin.get(z.id)??[],(a,b)=>covers(a,b,z),z.home,z,false);
  for(const [m,ls] of gathered)if(sp.has(m))check('spots',ls,(a,b)=>ends(a,b,sp.get(m).element,m),m,null,true);
 };
 const mk=(U,mech,src,tag)=>{const b={fan:U+'#'+mech,mech,src,tag},f=fans.get(b.fan)??[];if(!f.some(x=>bk(x)===bk(b)))f.push(b);fans.set(b.fan,f);return b};
 const close=(s,kids)=>{for(const m of spots(s).keys())for(const y of kids)for(const b of y.brs??[])if(y.kind?inn(y,m):inside(y.home,m)){shut.add(bk(b)+'|'+m);st.shutPairs++}};
 const born=(U,base,thrower,kids,after,home)=>{
  const fires=kids.filter(i=>i.kind==='fire'),toks=kids.filter(i=>i.kind==='token'),begs=kids.filter(i=>i.kind==='begin'),heard=fires.length>0&&thrower!==null;
  const cont=heard?[mk(U,'signalled',thrower,['cont'])]:[],seen=new Map();
  for(const it of kids){let ext=cont;
   if(it.kind==='fire'&&heard){const n=seen.get(it.el)??0;seen.set(it.el,n+1);ext=[mk(U,'signalled',thrower,['resumed',it.el,n])]}
   else if(it.kind==='token'&&toks.length>1)ext=[...cont,mk(U,'split',source(it.flow),['flow',it.flow])];
   else if(it.kind==='begin'&&begs.length>1)ext=[...cont,it.cont==='multiInstance'?mk(U,'instances',it.el,['index',begs.indexOf(it)]):mk(U,'entered',T.elementHeader(el(it.el)).parent,['child',it.el])];
   it.brs=ext;lin.set(it.id,uniq(base.map(l=>[...l,...ext])));}
  for(const f of fires){const at=T.programBoundary(program,f.el),host=at&&at[1].interrupting?T.elementHeader(at[0]).id:null;if(host!==null)for(const k of kids)if(k.kind!=='fire'&&String(k.home).split('/').some(z=>z&&elemOf(z)===host))doomed.add(k.id)}
  close(after,[...kids,...(heard?[{home,brs:cont}]:[])],U);return cont};
 const reset=s=>{lin=new Map();gathered=new Map();shut=new Set();fans=new Map();doomed=new Set();opens0=new Set([...entries(s.openItems).map(([k])=>js(k)),...entries(s.slots.parked).map(([k])=>'p'+js(k))])};
 const opened=(o,s,u)=>{reset(s);trace=['open'];resting=false;pend=null;born(text(u),[[]],null,[...items(s).values()].filter(i=>i.kind!=='idle'),s,'');checkState(s)};
 const stepped=(before,next,slot,ran,after)=>{
  const b=items(before),a=items(after),U=text(ran);let kids=[...a.values()].filter(i=>!b.has(i.id)&&i.kind!=='idle');
  if(next===undefined){ const others=[...b.values()].filter(i=>!(resting&&births.has(i.id)));st.roundChecks=(st.roundChecks??0)+1;if(entries(before.slots.parked).length>1)st.roundWithParked=(st.roundWithParked??0)+1;
   if(others.length)fail('something else is live when a round fires',{x:others.map(name).join()});
   // a firing of a round: the round's own branching, nothing kept from before
   if(!resting){resting=true;roundNo++;st.rounds++;reset(after);births=new Map()}else st.roundsOfMany++;
   const br=mk('R'+roundNo,'round',slot.element,['join',slot.element,js(slot.scope)]);trace.push('join '+slot.element);
   for(const k of kids){lin.set(k.id,[[br]]);births.set(k.id,br)}
   const kk=[...items(after).values()].filter(i=>births.has(i.id)).map(i=>({...i,brs:[births.get(i.id)]}));shut=new Set();close(after,kk,'R'+roundNo);
   pend=after;return} // between two firings of one round no unit runs
  resting=false;if(pend){const p=pend;pend=null;checkState(p)}
  const id=next.tag==='token'?'t'+U:next.tag==='signal'?'s'+U:'i'+String(next.scope.id),x=b.get(id);if(!x){fail('ran an item that is not live',{id});return}
  trace.push(name(x));const base=lin.get(id)??[],thrower=x.kind==='token'&&W.thrownSignal(el(target(x.flow)))?target(x.flow):null,sp=spots(after);
  const finish=kids.filter(k=>k.spot&&String((k.key.step??k.key.root).tag).toLowerCase()==='finish');kids=kids.filter(k=>!finish.includes(k));
  let home=x.kind==='idle'?x.home.split('/').slice(1).join('/'):x.home;while(home!==''&&!sp.has(home))home=home.split('/').slice(1).join('/');const barren=[...b.values()].some(y=>y!==x&&mate(x,y)&&a.has(y.id)),cont=born(U,base,thrower,kids,after,home);
  if(!opt.last)for(const w of b.values())if(w!==x&&!a.has(w.id)){st.withdrawn=(st.withdrawn??0)+1;if(doomed.has(w.id)){st.doomed=(st.doomed??0)+1;continue}let at=w.home;while(at!==''&&!sp.has(at))at=at.split('/').slice(1).join('/');for(const [m,{element:e}] of sp)if(m===at){
    for(const l of lin.get(w.id)??[])for(const p of l)for(const q of fans.get(p.fan)??[])if(sib(p,q)&&covers(p,q,w)&&!(begun(p,m)&&begun(q,m))&&e!==null&&!ends(p,q,e,m))fail('a withdrawn line does not reach its place',{x:name(x),w:name(w),m});
    st.withdrawnEnds=(st.withdrawnEnds??0)+1;gathered.set(m,uniq([...(gathered.get(m)??[]),...(lin.get(w.id)??[])]))}}
  for(const [m1] of spots(before))if(!sp.has(m1)&&gathered.has(m1)){if(x.kind==='idle'&&x.home===m1||x.spot===m1){st.closes=(st.closes??0)+1;const own=new Set((lin.get(x.id)??[]).map(l=>l.map(bk).join('>')));if(gathered.get(m1).some(l=>!own.has(l.map(bk).join('>'))))fail('what goes on lacks a line that ended',{x:name(x),m:m1})}
    else{st.folds=(st.folds??0)+1;let at=m1;while(at!==''&&!sp.has(at))at=at.split('/').slice(1).join('/');if(sp.has(at)&&!opt.last)gathered.set(at,uniq([...(gathered.get(at)??[]),...gathered.get(m1)]))}gathered.delete(m1)}
  const had=new Set(entries(before.openItems).map(([k])=>js(k))),goesOn=kids.some(k=>k.kind!=='fire'),waits=entries(after.openItems).some(([k])=>!had.has(js(k)))||entries(after.slots.parked).length>entries(before.slots.parked).length;
  if(!goesOn&&!waits&&!barren&&sp.has(home)){const ls=base.map(l=>[...l,...cont]);
   st.ending++;for(const m of [home])gathered.set(m,opt.last?ls:uniq([...(gathered.get(m)??[]),...ls]));
   for(const [m,{element:e}] of sp)if(e!==null&&m===home)for(const l of base)for(const p of l)for(const q of fans.get(p.fan)??[])if(sib(p,q)&&covers(p,q,x)&&!(begun(p,m)&&begun(q,m))&&!ends(p,q,e,m))fail('a line ends where an open pair does not reach',{x:name(x),m,a:js(p.tag),b:js(q.tag)})}
  for(const n of [...[...a.values()].filter(i=>i.kind==='idle'&&!b.has(i.id)),...finish]){const m=n.kind==='idle'?n.home:n.spot;st.merges++;if(n.kind!=='idle')st.loopMerges++;
   lin.set(n.id,gathered.get(m)??[]);if(!lin.get(n.id).length)fail('a merge with nothing gathered',{n:name(n),m});
   for(const z of a.values())if(z!==n){st.mergePairs++;if(inn(z,m))fail('a merge beside work inside',{n:name(n),z:name(z)})}}
  checkState(after)};
 return {opened,stepped,stats:st,violations,trace:()=>trace};
}
export const rng=seed=>()=>{seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff};
export function explore(m,stimuli,orders,opts={}){
 const c=checker(m.program,opts),outs=new Map(),seen=new Set();
 for(let i=0;i<orders;i++){const r=rng(i+1);r();const res=X.run(m.program,stimuli,n=>i===0?0:Math.floor(r()*n)%n,c.opened,c.stepped);
  const o=js([res.out,res.state.variables,entries(res.state.openItems).map(([k])=>elemOf(k.occurrence??k)).sort()]);outs.set(o,(outs.get(o)??0)+1);seen.add(c.trace().join(' '))}
 return {...c,outs:[...outs],orders:seen.size};
}
