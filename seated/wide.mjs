// Random structured programs over every mechanism that queues: what earlier searches held constant varies here, the number of
// occurrences of one block, the depth, which branch writes, and how many branches wait for one Signal.
import * as X from './libmain.mjs';import {own,is,set,startWith,xor} from './models.mjs';
const {H}=X,{start,activity,userWork,gateway,catchEvent,end,scope,loop,throwing,hears,throws,boundary}=H;
export const rng=seed=>()=>{seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff};
const cond=(name,value)=>({condition:{payload:{condition:{simpleBoolean:{body:{stringEquals:{name,value}}}},variableName:null,variableEvents:[]}}});
const inc=candidates=>({inclusive:{candidates,default:null}}),esc={escalation:{payload:{code:'E1'}}},err={error:{payload:{code:'c',message:null}}};
export function wide(i){
 const r=rng(i*2654435+97);r();r();r();const pick=a=>a[Math.floor(r()*a.length)%a.length],chance=p=>r()<p;
 let n=0;const els=[],paths=[],conds={},id=k=>k+(++n),add=e=>{els.push(e)},names=['A','A','B'],depth=pick([2,2,3,3,4]),items=pick([['a','b'],['a','b'],['a','b','c']]),mix=pick(['signal','signal','all','all','conditional']);
 const pass=p=>{const x=id('M');add(throwing(x,'none',p));return [x,x]},stop=(b,p)=>{if(b[1]!==null){const e=id('E');add(end(e,'none',p));paths.push([b[1],e])}};
 const small=(p,w)=>{const q=[];if(chance(0.4))q.push(writer(p));if(chance(0.25)){const x=id('X');add(end(x,throws(pick(names)),p));q.push([x,null])}else q.push(pass(p));for(let k=1;k<q.length;k++)paths.push([q[k-1][1],q[k][0]]);return [q[0][0],q.at(-1)[1]]};
 const writer=p=>{const w=id('W');add(scope(w,'embedded',{},set(pick(['x','x','y','z','v']),pick(['go','go','no',w])),p));const s=id('S'),e=id('E');add(start(s,null,[],w));add(end(e,'none',w));paths.push([s,e]);return [w,w]};
 // [entry, exit]; exit null where every line ended. `wait`: the block stands until a throw. `caught`: what an enclosing boundary catches
 const block=(d,p,wait,caught)=>{
  const quiet=['pass','writer','throwEnd','throwOn',...(mix==='signal'?[]:['writer']),...caught];
  const k=pick(d<=0?quiet:['par','par','par','stray','seq','seq','scope','scope','bound','bound','loop','either',...(mix==='all'?['events','incl','choice','user']:['events']),...quiet]);
  if(wait&&(quiet.includes(k)||k==='choice'||k==='user')){const c=id('C');add(catchEvent(c,mix==='conditional'||mix==='all'&&chance(0.25)?cond('x','go'):hears(pick(names)),[],p));return [c,c]}
  switch(k){
   case 'pass':return pass(p);case 'writer':return writer(p);
   case 'throwEnd':{const x=id('X');add(end(x,throws(pick(names)),p));return [x,null]}
   case 'throwOn':{const x=id('T');add(throwing(x,throws(pick(names)),p));return [x,x]}
   case 'escalate':{const x=id('X');add(end(x,esc,p));return [x,null]}
   case 'fail':{const x=id('X');add(end(x,err,p));return [x,null]}
   case 'user':{const x=id('H');add(activity(x,userWork(),{},p));return [x,x]}
   case 'seq':{const a=block(d-1,p,wait,caught);if(a[1]===null)return a;const b=block(d-1,p,wait&&chance(0.3),caught);paths.push([a[1],b[0]]);return [a[0],b[1]]}
   case 'choice':{const g=id('G'),m=id('N'),a=block(d-1,p,false,caught),b=block(0,p,false,caught);add(gateway(g,xor([g+'_'+a[0]],g+'_'+b[0]),{},p));conds[g+'_'+a[0]]=is('x',pick(['no','go']));paths.push([g,a[0]],[g,b[0]]);
     const open=[a,b].filter(q=>q[1]!==null);if(!open.length)return [g,null];add(gateway(m,xor([],null),{},p));for(const q of open)paths.push([q[1],m]);return [g,m]}
   case 'par':case 'stray':case 'incl':{const f=id('F'),bs=[];for(let w=2+(chance(0.3)?1:0);w;w--)bs.push(block(d-1,p,wait,caught));for(const b of bs)paths.push([f,b[0]]);
     if(k==='incl'){const cs=bs.map(b=>f+'_'+b[0]);for(const c of cs)conds[c]=is(pick(['x','z']),'no');add(gateway(f,inc(cs),{},p))}else add(gateway(f,'parallel',{},p));
     const open=bs.filter(b=>b[1]!==null);if(k==='stray'||open.length<2||k==='par'&&open.length<bs.length){for(const b of open)stop(b,p);return [f,null]}
     const j=id('J');add(gateway(j,k==='incl'||chance(0.15)?inc([]):'parallel',{},p));for(const b of open)paths.push([b[1],j]);return [f,j]}
   case 'scope':case 'bound':case 'loop':case 'either':case 'events':{const s=id('P'),env={},inside=[];let after=[];
     if(k==='loop'||chance(0.1))env.multiInstance=loop({outputDataItem:null,mode:chance(0.8)?'parallel':'sequential'});
     if(k==='bound'||k==='either'){env.boundaries=[];for(let q=k==='either'?2:1;q;q--){const b=id('B'),t=pick(mix==='signal'?['s','s','e']:mix==='conditional'?['c','c','s']:['s','e','c','f']);
        const trig=t==='s'?hears(pick(names)):t==='c'?cond('x','go'):t==='e'?H.escalationTrigger():H.errorTrigger();if(t==='e')inside.push('escalate','escalate');if(t==='f')inside.push('fail','fail');
        env.boundaries.push(boundary(b,trig,{interrupting:t==='f'||chance(0.5)}));const x=small(p);paths.push([b,x[0]]);stop(x,p)}}
     add(scope(s,'embedded',{},env,p));const t=id('S'),b=block(d-1,s,wait,inside);add(start(t,null,[],s));paths.push([t,b[0]]);stop(b,s);
     if(k==='events'){const z=id('Z'),trig=mix==='signal'||chance(0.5)?hears(pick(names)):cond('x','go');add(scope(z,H.eventSubProcess(trig,chance(0.4)),{},{},s));const zs=id('S');add(start(zs,trig,[],z));const x=small(z);paths.push([zs,x[0]]);stop(x,z)}
     return [s,s]}
  }};
 add(start('S'));add(gateway('F','parallel'));paths.push(['S','F']);
 const line=(from,b)=>{paths.push([from,b[0]]);stop(b,null)};
 // U stands beside waiting work, or inside it
 if(chance(0.75)){add(activity('U',userWork(),{}));paths.push(['F','U']);line('U',block(depth,null,false,[]))}
 else{add(scope('PU','embedded',{},chance(0.5)?{boundaries:[boundary('BU',pick([hears('A'),H.escalationTrigger()]),{interrupting:chance(0.6)})]}:{}));add(start('SU',null,[],'PU'));add(activity('U',userWork(),{},'PU'));paths.push(['F','PU'],['SU','U']);
  if(els.some(e=>JSON.stringify(e).includes('"BU"'))){const x=small(null);paths.push(['BU',x[0]]);stop(x,null)}
  const b=block(depth,'PU',false,['escalate']);paths.push(['U',b[0]]);stop(b,'PU');const a=pass(null);paths.push(['PU',a[0]]);stop(a,null)}
 line('F',block(depth,null,true,[]));if(chance(0.4))line('F',block(depth-1,null,true,[]));
 const m=own(els,paths,conds,['x','y','z','v','items'],[{...startWith(['x','no'],['z','no']),variables:[{name:'items',value:{kind:'stringList',value:items}},...startWith(['x','no'],['z','no']).variables]},X.complete('U')],[],{interruptedScopeEnd:'completed'});
 return {...m,size:els.length};
}
