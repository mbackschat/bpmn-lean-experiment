// What a model holds, and why `Moving` finds a conflict in it. The three causes that the gate calls ordinary have a name of their own.
import * as X from './libmain.mjs';
const {A,T,L,W}=X;
export const features=p=>{const out=new Set(),rd=A.readingOf(p);for(const e of p.elements){const g=T.elementGateway(e),env=T.elementEnvelope(e);if(L.awaited(e).length)out.add('join');if(L.inclusiveJoin(e))out.add('inclusive join');if(g&&g[1].kind.tag==='parallel'&&g[1].outgoing.length>1)out.add('split');if(rd.compensates(e))out.add('compensation');
  if(env?.multiInstance)out.add(rd.runsAtOnce(e)?'parallel loop':'sequential loop');if(env?.multiInstance&&rd.runsAtOnce(e)&&W.declaredIn(p,50,T.programChildren(p,T.elementHeader(e).id)).some(i=>L.awaited(i).length))out.add('parallel loop that joins');
  if(T.elementScope(e)&&env?.boundaries.length)out.add('boundary on a Sub-Process');if(W.signalsCaught(p,e).length>1)out.add('a Signal to two');if(T.elementActivity(e)&&T.workCall(T.elementActivity(e)[1].work))out.add('call');if(g&&g[1].kind.tag==='eventBased')out.add('event gateway');if(T.elementScope(e)&&T.scopeKindStart(T.elementScope(e)[1].kind))out.add('event sub-process')}return [...out].sort()};
const joins=(p,id)=>W.declaredIn(p,50,T.programChildren(p,id)).some(i=>L.awaited(i).length);
/** The causes of one conflict of `m`, a table of `movingOf`; several may hold. */
export function causesOf(p,m,[a,b,x]){
 const out=new Set(),host=k=>k[0]==='b'?T.programBoundary(p,k.slice(2))[0]:null,loopAt=id=>T.elementEnvelope(T.programElement(p,id))?.multiInstance!=null;
 for(const k of [a,b]){const h=host(k);if(h===null)continue;out.add(T.elementScope(h)!==null?'ORDINARY boundary Event on a Sub-Process':'boundary Event on an Activity')}
 const at=m.address(a);if(at!==null&&at===m.address(b)&&a!==b)out.add(at==='write'?'one write makes two conditions true':'ORDINARY one Signal wakes two');
 const loops=new Set([...m.around(a),...m.around(b),...(x===null?[]:[x.replace(/^~/,'')])].filter(loopAt));if([...loops].some(l=>joins(p,l)))out.add('ORDINARY a loop that splits and joins');
 if(x!==null)out.add('two copies of one level');if(!out.size)out.add('other');return [...out].sort()}
/** One line that names an uncovered model. */
export function uncoveredLine(p,m){
 const all=new Map();for(const c of m.conflicts){const k=c[3]+': '+causesOf(p,m,c).join(' + ');all.set(k,(all.get(k)??0)+1)}
 const causes=[...all].sort((a,b)=>b[1]-a[1]).map(([k,n])=>n+'x '+k);
 return {ordinary:causes.some(k=>k.includes('ORDINARY')),apart:m.conflicts.every(c=>c[2]!==null),
  text:`${m.conflicts.length} of ${m.pairs.length} pairs | ${causes.slice(0,4).join('; ')}${causes.length>4?'; and '+(causes.length-4)+' more kinds':''} | first ${X.js(m.conflicts[0].slice(0,3))} | holds ${features(p).join(', ')}`}}
