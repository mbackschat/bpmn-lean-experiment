// Listens to every step a run takes and holds the statement to the state it leaves.
import * as X from './libmain.mjs';import {unseated,unexplained,js} from './statement.mjs';import {movingOf} from './moving.mjs';
const {O,T,K,Key}=X;
const kind=(program,id,c)=>T.programBoundary(program,id)!==null?'b:'+id:T.programElement(program,id)===null?null:c+':'+id;
/** The unit `u` of the menu as `Moving` names it, `null` for one that begins, completes or fires no element. */
function unitOf(program,state,u){
 if(u.tag==='token')return u.token.tag==='flow'?'f:'+u.token.flow:u.token.tag==='begin'?kind(program,u.token.request.element,'e'):null;
 if(u.tag==='idle')return u.scope.element===null?null:'c:'+u.scope.element;
 const g=u.signal;switch(g.tag){case 'begin':return kind(program,g.request.element,'e');case 'complete':return kind(program,X.Key.occurrenceIdParts(g.occurrence).element,'c');case 'occur':return kind(program,g.element,'c');
  case 'fire':{const it=X.entries(state.openItems).find(([k])=>js(k)===js(g.item));return it===undefined?null:kind(program,it[1].element,'c')}default:return null}}
export function watcher(options={literal:{}},{moving=false,origin=null,without=null}={}){
 const w={states:0,pairs:0,beside:0,loop:0,found:new Map(),menus:0,due:0,untold:new Map(),clash:new Map(),origins:new Map(),skipped:new Map(),label:'',size:0,picks:null,on:true};
 const tables=new WeakMap(),table=p=>{if(without===null)return movingOf(p);if(!tables.has(p))tables.set(p,movingOf(p,without));return tables.get(p)};
 const note=(m,k,ex)=>{const o=m.get(k);if(!o)m.set(k,{n:1,models:new Set([w.label]),size:w.size,at:w.label,ex});else{o.n++;o.models.add(w.label);if(w.size<o.size){o.size=w.size;o.at=w.label;o.ex=ex}}};
 let last=null;
 const look=(program,state)=>{if(state===last)return;last=state;w.states++;let first=true;for(const [name,option] of Object.entries(options)){for(const b of unseated(program,state,option,first?w:null))note(w.found,name+' | '+b.sort,js({...b,picks:w.picks?.()}));first=false}};
 const pair=(program,a,b)=>{w.due++;const m=table(program),sort=k=>k[0]+' '+(T.programElement(program,m.named(k))?.tag??'boundary');
  if(!m.units.has(m.named(a)+'|'+m.named(b))){note(w.untold,[a,b].map(sort).sort().join(' + '),a+' with '+b);w.onUntold?.(program,a,b)};const c=m.conflictOf(a,b);if(c!==null)note(w.clash,c+' '+[a,b].map(sort).sort().join(' + '),a+' with '+b)};
 const nameOf=(program,state,u)=>{if(u.slot)return 'g:'+u.slot.element;const n=unitOf(program,state,u);if(n===null){const k=u.tag+' '+(u.signal?.tag??u.token?.tag??'');w.skipped.set(k,(w.skipped.get(k)??0)+1)}return n};
 // What was due when a unit was picked and is still to run: `next` and all it sets off could have come after each of them.
 let rest=[];const same=(a,b)=>a.tag===b.tag&&(a.tag==='idle'?a.scope.id===b.scope.id:a.tag==='join'?a.slot===b.slot:a.unit===b.unit||Key.compareUnitKey(a.unit,b.unit)===0);
 const ran=(program,state,next,menu)=>{if(next.tag!=='signal')rest=[];for(const u of menu)if(!same(u,next)&&!rest.some(([v])=>same(u,v)))rest.push([u,nameOf(program,state,u)]);rest=rest.filter(([u])=>!same(u,next));if(!rest.length)return;
  w.menus++;const name=nameOf(program,state,next);if(name!==null)for(const [,other] of rest)if(other!==null)pair(program,name,other)};
 let round_=[];
 globalThis.seatedOpen=(program,state)=>{if(!w.on)return;last=null;rest=[];w.batch=null;look(program,state)};
 globalThis.seatedRound=(program,state,round)=>{round_=round.map(slot=>({tag:'join',slot}))};
 globalThis.seatedStep=(program,before,next,slot,unit,state,batch,round)=>{if(!w.on)return;look(program,state);
  if(origin)for(const [name,option] of Object.entries(origin))for(const k of unexplained(program,before,state,option))note(w.origins,name+' | '+k+' after '+(next===undefined?'a join':next.tag+' '+(next.signal?.tag??next.token?.tag??'')),'');
  if(!moving)return;
  if(next===undefined){const at=round_.find(u=>u.slot===slot);ran(program,before,at??{tag:'join',slot},round_);round_=round_.filter(u=>u!==at);return}
  const forced=next.tag==='signal'&&X.entries(before.queuedSignals).filter(([k])=>!Key.compareUnitKey(O.batchOf(k),next.batch)).length>0&&w.batch!==undefined&&w.batch!==null&&!Key.compareUnitKey(w.batch,next.batch);
  ran(program,before,next,forced?[]:O.enabledUnits(before,null,O.idleChecks(before)));w.batch=next.tag==='signal'?next.batch:null};
 return w}
export const show=(m,n=12,len=420)=>[...m].sort((a,b)=>b[1].models.size-a[1].models.size).slice(0,n).map(([k,v])=>`  ${v.n} in ${v.models.size} models: ${k}; smallest ${v.at} (${v.size}): ${String(v.ex).slice(0,len)}`).join('\n')||'  none';
