// One join ready in two occurrences of its holder in one round, on main's kernel: is it admitted, and do the orders agree?
import * as X from './libmain.mjs';
const {H,C,W,N,A,T}=X,{start,activity,userWork,end,catchEvent,hears,throws,throwing,scope,loop,writer,gateway,flow}=H;
const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
const rng=seed=>()=>{seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff};
const cond=(v)=>({condition:{payload:{condition:{simpleBoolean:{body:{stringEquals:{name:v,value:v}}}},variableName:null,variableEvents:[]}}});
export function generate(r){
 let n=0;const els=[],flows=[],id=k=>k+(++n),pick=a=>a[Math.floor(r()*a.length)%a.length],link=(a,b)=>flows.push(flow(a+'_'+b,a,b));
 const g=(i,p,k='parallel')=>gateway(i,k,{},p),P='P';
 els.push(start('S'),g('F',null));link('S','F');const users=[];
 const user=(p)=>{const i=id('T');els.push(activity(i,userWork(),{},p));users.push(i);return i};
 for(let i=0;i<2;i++){const u=user(null),x=id('X');els.push(end(x,throws(i?'B':'A')));link('F',u);link(u,x)}
 const shape=pick(['loop','loop','twoTokens','plain']);
 els.push(scope(P,'embedded',{},shape==='loop'?{multiInstance:loop({outputDataItem:null})}:{}));
 if(shape==='twoTokens'){const a=user(null),b=user(null);els.push(gateway('M',{exclusive:{candidates:['M_P'],default:null}}));link('F',a);link('F',b);link(a,'M');link(b,'M');link('M',P)}else link('F',P);
 els.push(end('E'));link(P,'E');
 const kind=pick(['parallel','parallel','inclusive']);
 els.push(start('PS',null,[],P),g('I',P),gateway('J',kind==='inclusive'?{inclusive:{candidates:[],default:null}}:kind,{},P),end('PE','none',P));link('PS','I');
 const effect=(from,to,must)=>{const k=must?pick(['write','throw','arm','write']):pick(['none','none','write','throw','arm','raise']);let at=from;
  if(k==='write'){const i=id('W'),nm=pick(['x','x','y']),e=[scope(i,'embedded',{},{outputs:[H.mapping(nm,shape==='loop'?H.variable('item'):H.literalValue({kind:'string',value:i}))]},P),start(i+'S',null,[],i),end(i+'E','none',i)];els.push(...e);flows.push(flow(i+'s',i+'S',i+'E'));link(at,i);at=i}
  if(k==='throw'){const i=id('N');els.push(throwing(i,throws('B'),P));link(at,i);at=i}
  if(k==='arm'){const i=id('D');els.push(catchEvent(i,hears('B'),[],P));link(at,i);at=i}
  link(at,to)};
 const regions=2+(r()<.2?1:0);
 for(let q=0;q<regions;q++){let at='I';const len=1+Math.floor(r()*3);
  for(let i=0;i<len;i++){const k=pick(['T','C','C','X','stray','inner']);
   if(k==='T'){const t=user(P);link(at,t);at=t}
   else if(k==='C'){const c=id('C');els.push(catchEvent(c,hears(pick(['A','A','B'])),[],P));link(at,c);at=c}
   else if(k==='X'){const x=id('Y');els.push(throwing(x,throws(pick(['A','B'])),P));link(at,x);at=x}
   else {const s=id('K');els.push(g(s,P));link(at,s);
     const c1=id('C'),c2=id('C'),j=id('J');els.push(catchEvent(c1,hears('A'),[],P),catchEvent(c2,hears('A'),[],P),g(j,P));link(c1,j);link(c2,j);
     if(k==='inner'){link(s,c1);link(s,c2);at=j}else{const s2=id('K');els.push(g(s2,P));link(s,s2);link(s2,c1);link(s2,c2);const e=id('E');els.push(end(e,'none',P));effect(j,e,false);at=s}}}
  if(at==='I'){const t=user(P);link(at,t);at=t}
  link(at,'J')}
 effect('J','PE',r()<.7);
 return {els,flows,users,shape,kind}}
export const st0={kind:'start',commandId:'s',instanceId:'I',variables:[{name:'items',value:{kind:'stringList',value:['a','b']}}]};
export const done=(id,n)=>({kind:'command',commandId:'c'+id+n,occurrence:{processInstanceId:'I',elementId:id,activation:n},action:{kind:'completeUserTask',values:[]}});
export const result=s=>js([s.variables,X.entries(s.openItems).map(([k])=>String(k.occurrence??k).replace(/~[^@/]*/g,'~')).sort()]);
export function tryMake(q){const p=H.wired({...H.base(),variables:['x','y','items'],elements:q.els,flows:q.flows});const d=X.K.decodeProgram(p);if(!d.ok)return {bad:d.refusal};const a=X.K.admitAll(d.value);return {p,program:d.value,refusals:a.refusals.concat(a.skipped)}}
export const selfJoin=(program)=>{const rd=A.readingOf(program);return program.elements.filter(e=>C.parallelJoin(e)).map(e=>[T.elementHeader(e).id,C.againstHolders(rd,program,C.joinHolders(rd,program,e),N.openTwice(rd,program),C.pathOf(rd,program,W.toComplete(e),e))]).filter(([,c])=>c)};
export const gen=(i)=>{const r=rng(i*104729);r();r();r();return generate(r)};
if(process.argv[1].endsWith('gap.mjs')){
 const T0=Date.now(),lim=Number(process.argv[2])*1000,tot={generated:0,bad:0,admitted:0,refused:0,selfFlagged:0,closures:0,rounds:0,sameJoinTwice:0,sameJoinPrograms:0,twoResults:0},why=new Map(),byShape={};const found=[];
 for(let i=1;Date.now()-T0<lim;i++){const r=rng(i*104729+Number(process.argv[3]??0));r();r();r();const q=generate(r);tot.generated++;let m;try{m=tryMake(q)}catch(e){tot.bad++;why.set(String(e.message).slice(0,80),1);continue}if(m.bad){tot.bad++;why.set(js(m.bad).slice(0,80),1);continue}
  const force=process.argv[4]==='refused';
  if(m.refusals.length){tot.refused++;for(const f of m.refusals)if(f.code)why.set(f.code,(why.get(f.code)??0)+1);if(!force)continue}else tot.admitted++;
  if(!m.refusals.length){byShape[q.shape+' '+q.kind]=(byShape[q.shape+' '+q.kind]??0)+1;const f=selfJoin(m.program);if(f.length){tot.selfFlagged++;found.push(['STATIC',i,js(f)])}}
  let same=false;
  const flagged=!m.refusals.length&&selfJoin(m.program).length>0;for(let run=0;run<(flagged?40:6);run++){const sts=[st0];const rr=rng(i*31+run*7919+3);rr();let guard=0;
   let state=null,joins=[],hit=null;const spy=(b,nx,slot)=>{if(nx===undefined)joins.push([slot.element,js(slot.scope)]);else joins.push(null)};
   const go=(s,k)=>X.run(m.program,s,k,()=>{joins=[]},spy);
   while(guard++<(flagged?16:10)){const cand=[];for(const u of q.users)for(const a of [1,2])cand.push([u,a]);const [u,a]=cand[Math.floor(rr()*cand.length)%cand.length];const next=[...sts,done(u,a)];const t=go(next,()=>0);if(t.out.at(-1)!=='ok')continue;sts.push(done(u,a));tot.closures++;
    let two=false,sm=false;for(let z=1;z<joins.length;z++)if(joins[z]&&joins[z-1]){two=true;for(let y=z-1;y>=0&&joins[y];y--)if(joins[y][0]===joins[z][0])sm=true}
    if(two){tot.rounds++;if(sm){tot.sameJoinTwice++;same=true;if(flagged){tot.flaggedTwice=(tot.flaggedTwice??0)+1;(globalThis.ft??=new Set()).add(i)}}
     const outs=new Set();for(let o=0;o<24;o++){const ro=rng(o*97+5);ro();const t2=go(sts,n=>o===0?0:Math.floor(ro()*n)%n);if(t2.out.at(-1)==='ok')outs.add(result(t2.state));else outs.add(js(t2.out.at(-1)))}
     if(outs.size>1&&!m.refusals.length){tot.twoResults++;found.push(['TWO RESULTS',i,run,js(sts.slice(1).map(z=>z.commandId)),[...outs].map(z=>z.slice(0,300))])}
     if(outs.size>1&&m.refusals.length){tot.refusedTwo=(tot.refusedTwo??0)+1}}}}
  if(same)tot.sameJoinPrograms++;
 }
 console.log(js(tot),js(byShape));console.log([...why].slice(0,14),'flagged programs that reached it',[...(globalThis.ft??[])].slice(0,20));for(const f of found.slice(0,8))console.log(js(f).slice(0,900));
}
