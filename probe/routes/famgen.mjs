import * as X from '../merge/libmain.mjs';const {H}=X,{start,activity,userWork,catchEvent,end,scope,loop,hears,throws,mapping,literalValue}=H;const assert=(await import('node:assert/strict')).default,K=X.K;const g=(id,p)=>H.gateway(id,'parallel',{},p);
export function generate(r,spec=null){
 let n=0;const els=[],paths=[],pickOf=a=>a[Math.floor(r()*a.length)%a.length],id=k=>k+(++n);let feats=new Set();
 const add=e=>{els.push(e)};
 // each block returns [entry, exit|null]; exit null: every line ended
 const block=(d,p,wait)=>{
  const k=pickOf(d<=0?['pass','throw','catch','pass']:['par','par','parEnd','seq','scope','loop','throw','catch','pass','write']);
  const catches=()=>{const i=id('C');add(catchEvent(i,hears(pickOf(['A','A','B'])),[],p));feats.add('catch');return [i,i]};
  if(wait&&(k==='pass'||k==='throw'||k==='write'))return catches();
  switch(k){
   case 'catch':return wait?catches():pass(p);
   case 'pass':return pass(p);
   case 'throw':{const i=id('X');add(end(i,throws(pickOf(['A','A','B'])),p));feats.add('throw');return [i,null]}
   case 'seq':{const a=block(d-1,p,wait);if(a[1]===null)return a;const b=block(d-1,p,wait);paths.push([a[1],b[0]]);return [a[0],b[1]]}
   case 'par':case 'parEnd':{const f=id('F');add(g(f,p));const w=2+(r()<0.25?1:0),bs=[];for(let i=0;i<w;i++)bs.push(block(d-1,p,wait));
     for(const b of bs)paths.push([f,b[0]]);const open=bs.filter(b=>b[1]!==null);
     if(k==='parEnd'||open.length<bs.length||open.length<2){for(const b of open){const e=id('E');add(end(e,'none',p));paths.push([b[1],e])}return [f,null]}
     const j=id('J');add(g(j,p));for(const b of open)paths.push([b[1],j]);feats.add('join');return [f,j]}
   case 'write':case 'scope':case 'loop':{const s=id('P');
     const env=k==='loop'?{multiInstance:loop({outputDataItem:null})}:k==='write'?{outputs:[mapping(pickOf(['x','y']),literalValue({kind:'string',value:s}))]}:{};
     add(scope(s,'embedded',{},env,p));const t=id('S');add(start(t,null,[],s));const b=block(k==='write'?0:d-1,s,wait);paths.push([t,b[0]]);
     if(b[1]!==null){const e=id('E');add(end(e,'none',s));paths.push([b[1],e])}feats.add(k);return [s,s]}
  }};
 const pass=p=>{const i=id('M');add(H.throwing(i,'none',p));return [i,i]};
 add(start('S'));add(g('F',null));add(activity('U',userWork(),{},null));paths.push(['S','F'],['F','U']);
 const close=(from,b)=>{paths.push([from,b[0]]);if(b[1]!==null){const e=id('E');add(end(e));paths.push([b[1],e])}};
 const conds={};
 const cycle=(p,spec)=>{const xor=(i,c,d)=>add(H.gateway(i,{exclusive:{candidates:c,default:d}},{},p)),m=id('M'),s=id('P'),q=id('G'),w=id('R');
  xor(m,[m+'_'+s],null);paths.push([m,s,q]);add(scope(s,'embedded',{},spec.loop?{multiInstance:loop({outputDataItem:null,mode:spec.loop})}:{},p));
  const t=id('S'),f=id('F');add(start(t,null,[],s));add(g(f,s));paths.push([t,f]);let lines=0;const line=b=>{lines++;paths.push([f,b[0]]);if(b[1]!==null){const e=id('E');add(end(e,'none',s));paths.push([b[1],e])}};
  if(spec.signal){const i=id('X');add(end(i,throws(spec.signal),s));line([i,null])}
  if(spec.nested){const n=id('P'),nt=id('S'),nf=id('F');add(scope(n,'embedded',{},{},s));add(start(nt,null,[],n));add(g(nf,n));paths.push([nt,nf]);for(let i=0;i<2;i++){const e=id('E');add(end(e,i===0&&spec.signal?throws('B'):'none',n));paths.push([nf,e])}line([n,n])}
  for(let i=0;i<spec.extra;i++)line(block(1,s,false));
  while(lines<2)line(pass(s));
  const rs=id('S'),re=id('E');add(scope(w,'embedded',{},{outputs:[mapping('z',literalValue({kind:'string',value:'no'}))]},p));add(start(rs,null,[],w));add(end(re,'none',w));paths.push([rs,re]);
  const out=id('M');add(H.throwing(out,'none',p));paths.push([q,w,m],[q,out]);xor(q,[q+'_'+w],q+'_'+out);conds[q+'_'+w]={simpleBoolean:{body:{stringEquals:{name:'z',value:'yes'}}}};
  feats.add('cycle '+spec.holder+(spec.loop?' loop '+spec.loop:'')+(spec.signal?' signal':'')+(spec.nested?' nested':''));return [m,out]};
 if(spec){let b;if(spec.holder==='top')b=cycle(null,spec);else{const o=id('P'),t=id('S'),e=id('E');
   let h=o;add(scope(o,'embedded',{},spec.holder==='loop'?{multiInstance:loop({outputDataItem:null,mode:'sequential'})}:{}));add(start(t,null,[],o));add(end(e,'none',o));
   if(spec.holder==='loop'){h=id('P');const ht=id('S'),he=id('E');add(scope(h,'embedded',{},{inputs:[mapping('z',literalValue({kind:'string',value:'yes'}))]},o));add(start(ht,null,[],h));add(end(he,'none',h));const c=cycle(h,spec);paths.push([ht,c[0]],[c[1],he],[t,h,e])}
   else{const c=cycle(o,spec);paths.push([t,c[0]],[c[1],e])}b=[o,o]}close('U',b)}
 else close('U',block(3,null,false));
 close('F',block(3,null,true));
 return {els,paths,feats,conds};
}
export const beginZ={...X.begin,variables:[...X.begin.variables,{name:'z',value:{kind:'string',value:'yes'}}]};
export const specOf=r=>{const pick=a=>a[Math.floor(r()*a.length)%a.length];return {holder:pick(['top','scope','loop']),loop:pick([null,null,null,'parallel','sequential']),signal:pick([null,'A','B']),nested:r()<0.5,extra:Math.floor(r()*3)}};
export const makeCycle=q=>{const p=H.wired({...H.base(),variables:['x','y','items','z'],elements:q.els,flows:q.paths.flatMap(w=>w.slice(1).map((b,i)=>{const f=w[i]+'_'+b;return H.flow(f,w[i],b,q.conds[f]??null)}))});
 const d=X.K.decodeProgram(p);if(!d.ok)throw Error(JSON.stringify(d.refusal));const a=X.K.admitAll(d.value);return {program:d.value,refusals:a.refusals.concat(a.skipped)}};
