import * as X from './libmain.mjs';import {explore,rng} from './invm.mjs';import {gen,tryMake,st0,done} from './gap.mjs';
const {H}=X,{start,activity,userWork,catchEvent,end,scope,loop,hears,throws,mapping,literalValue}=H;
const g=(id,p)=>H.gateway(id,'parallel',{},p);
// a structured program: U, then a body; beside U a waiting body whose catches the throws resume
function generate(r){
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
 close('U',block(3,null,false));close('F',block(3,null,true));
 return {els,paths,feats};
}

const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
const T0=Date.now(),lim=Number(process.argv[2])*1000,tot={programs:0,refused:0,twoResults:0},sum={},feat={},bad=new Map();let last=0,lastProgs=0,lastEx=null,sameTwice=0;
const add=(e,label,size,m)=>{for(const [k,v] of Object.entries(e.stats))sum[k]=(sum[k]??0)+v;if(e.outs.length>1)tot.twoResults++;const seen=new Set();for(const v of e.violations){const q=v.what+' '+String(v.x??v.z).replace(/[0-9]+/g,'#')+' '+String(v.y??'').replace(/[0-9]+/g,'#');if(seen.has(q))continue;seen.add(q);const o=bad.get(q);if(!o)bad.set(q,[1,size,label,v]);else{o[0]++;if(o[1]>size){o[1]=size;o[2]=label;o[3]=v}}}};
for(let i=1;Date.now()-T0<lim;i++){
 {const r=rng(i*7919+900001);r();r();const q=generate(r);let m=null;try{m=X.make?X.make(q.els,q.paths):null}catch{}
  if(m&&!m.refusals.length){tot.programs++;for(const f of q.feats)feat[f]=(feat[f]??0)+1;add(explore(m,[X.begin,X.complete('U')],15,{conflicts:true}),'family '+i,q.els.length,m);
   const d=explore(m,[X.begin,X.complete('U')],10,{last:true});if(d.violations.length)lastProgs++}else tot.refused++}
 {const q=gen(i),m=tryMake(q);if(!m.bad&&!m.refusals.length){tot.programs++;feat[q.shape]=(feat[q.shape]??0)+1;const rr=rng(i*77+5);rr();const sts=[st0];
   for(let g=0;g<7;g++){const cand=q.users.flatMap(u=>[[u,1],[u,2]]).filter(([u,a])=>!sts.some(s=>s.commandId==='c'+u+a));if(!cand.length)break;const [u,a]=cand[Math.floor(rr()*cand.length)%cand.length];const t=X.run(m.program,[...sts,done(u,a)],()=>0,()=>{},()=>{});if(t.out.at(-1)==='ok')sts.push(done(u,a))}
   add(explore(m,sts,6,{conflicts:true}),'gap '+i+' '+sts.slice(1).map(s=>s.commandId).join(','),q.els.length,m)}else tot.refused++}
}
console.log(js(tot),js(feat));console.log(js(sum));console.log('programs that fail when only the last ended line is kept',lastProgs);
for(const [k,[c,s,l,v]] of [...bad].sort((a,b)=>b[1][0]-a[1][0]).slice(0,8))console.log(c,k,l,js(v).slice(0,900));
