import * as X from './libmain.mjs';import {explore,rng} from './invm.mjs';import {gen,tryMake,st0,done} from './gap.mjs';
const {H}=X,{start,activity,userWork,catchEvent,end,scope,loop,hears,throws,mapping,literalValue}=H;
const g=(id,p)=>H.gateway(id,'parallel',{},p);
// a structured program: U, then a body; beside U a waiting body whose catches the throws resume
// `cycle`: U leads into a Sub-Process with an inner split that one closure leaves and enters again (M, P, G, R, back to M; R writes z, which G reads).
// spec: holder (where the cycle lies: top, scope, loop), loop (P is itself a parallel loop), signal (one inner line ends in a Signal End),
// nested (one inner line is a Sub-Process with a split of its own), extra (further random inner lines)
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

const beginZ={...X.begin,variables:[...X.begin.variables,{name:'z',value:{kind:'string',value:'yes'}}]};
const specOf=r=>{const pick=a=>a[Math.floor(r()*a.length)%a.length];return {holder:pick(['top','scope','loop']),loop:pick([null,null,null,'parallel','sequential']),signal:pick([null,'A','B']),nested:r()<0.5,extra:Math.floor(r()*3)}};
const makeCycle=q=>{const p=H.wired({...H.base(),variables:['x','y','items','z'],elements:q.els,flows:q.paths.flatMap(w=>w.slice(1).map((b,i)=>{const f=w[i]+'_'+b;return H.flow(f,w[i],b,q.conds[f]??null)}))});
 const d=X.K.decodeProgram(p);if(!d.ok)throw Error(JSON.stringify(d.refusal));const a=X.K.admitAll(d.value);return {program:d.value,refusals:a.refusals.concat(a.skipped)}};
const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
const T0=Date.now(),lim=Number(process.argv[2])*1000,tot={programs:0,refused:0,twoResults:0},sum={},feat={},bad=new Map();let last=0,lastProgs=0,lastEx=null,sameTwice=0;
const all=[],add=(e,label,size,m)=>{for(const v of e.violations)all.push([label,v]);for(const [k,v] of Object.entries(e.stats))sum[k]=(sum[k]??0)+v;if(e.outs.length>1)tot.twoResults++;const seen=new Set();for(const v of e.violations){const q=v.what+' '+String(v.x??v.z).replace(/[0-9]+/g,'#')+' '+String(v.y??'').replace(/[0-9]+/g,'#');if(seen.has(q))continue;seen.add(q);const o=bad.get(q);if(!o)bad.set(q,[1,size,label,v]);else{o[0]++;if(o[1]>size){o[1]=size;o[2]=label;o[3]=v}}}};
const why=new Map();
const cyc=(i,spec,r)=>{const q=generate(r,spec),label='cycle '+i+' '+js(spec);let m;try{m=makeCycle(q)}catch(e){m={refusals:[{code:'build: '+String(e.message).slice(0,200)}]}}
 if(m.refusals.length){tot.refused++;const c=[...new Set(m.refusals.map(r=>r.code).filter(Boolean))].join('+');why.set(c,(why.get(c)??0)+1);return}
 tot.programs++;tot.cycles=(tot.cycles??0)+1;for(const f of q.feats)feat[f]=(feat[f]??0)+1;const e=explore(m,[beginZ,X.complete('U')],15,{conflicts:true});if(e.stats.oldClauseFails)tot.reachOldClause=(tot.reachOldClause??0)+1;add(e,label,q.els.length,m)};
const gapOne=i=>{const q=gen(i),m=tryMake(q);if(!m.bad&&!m.refusals.length){tot.programs++;feat[q.shape]=(feat[q.shape]??0)+1;const rr=rng(i*77+5);rr();const sts=[st0];
   for(let g=0;g<7;g++){const cand=q.users.flatMap(u=>[[u,1],[u,2]]).filter(([u,a])=>!sts.some(s=>s.commandId==='c'+u+a));if(!cand.length)break;const [u,a]=cand[Math.floor(rr()*cand.length)%cand.length];const t=X.run(m.program,[...sts,done(u,a)],()=>0,()=>{},()=>{});if(t.out.at(-1)==='ok')sts.push(done(u,a))}
   add(explore(m,sts,6,{conflicts:true}),'gap '+i+' '+sts.slice(1).map(s=>s.commandId).join(','),q.els.length,m)}else tot.refused++};
// one program: `invfam.mjs one gap <number>` or `invfam.mjs one '<spec as JSON>' [seed]`
const one=process.argv[2]==='one';
if(one&&process.argv[3]==='gap')gapOne(Number(process.argv[4]));
else if(one){const r=rng(Number(process.argv[4]??1));r();r();cyc(process.argv[4]??1,JSON.parse(process.argv[3]),r)}
else for(let i=1;Date.now()-T0<lim;i++){
 {const r=rng(i*15485863+77);r();r();r();cyc(i,specOf(r),r)}
 {const r=rng(i*7919+900001);r();r();const q=generate(r);let m=null;try{m=X.make?X.make(q.els,q.paths):null}catch{}
  if(m&&!m.refusals.length){tot.programs++;for(const f of q.feats)feat[f]=(feat[f]??0)+1;add(explore(m,[X.begin,X.complete('U')],15,{conflicts:true}),'family '+i,q.els.length,m);
   const d=explore(m,[X.begin,X.complete('U')],10,{last:true});if(d.violations.length)lastProgs++}else tot.refused++}
 gapOne(i);
}
console.log(js(tot),js(feat));console.log(js(sum));console.log('programs that fail when only the last ended line is kept',lastProgs);
for(const [k,[c,s,l,v]] of [...bad].sort((a,b)=>b[1][0]-a[1][0]).slice(0,8))console.log(c,k,l,js(v).slice(0,900));
console.log('refused cycles',js([...why]));
// The one known report: two catches of one Signal whose accounts conflict on paper while every order ends alike.
const known=new Set([
  "gap 1042 cT11,cT101,cT102,cT31|every covering pair conflicts|complete:J8|complete:J8|round[\"join\",\"J8\",\"\\\"1:P#0/1:P#1/1:P#0/\\\"\"]|[\"join\",\"J8\",\"\\\"1:P#0/1:P#0/1:P#0/\\\"\"]",
  "gap 1042 cT11,cT101,cT102,cT31|every covering pair conflicts|token:J8_Y9|token:J8_Y9|round[\"join\",\"J8\",\"\\\"1:P#0/1:P#0/1:P#0/\\\"\"]|[\"join\",\"J8\",\"\\\"1:P#0/1:P#1/1:P#0/\\\"\"]",
  "gap 1042 cT11,cT101,cT102,cT31|every covering pair conflicts|token:J8_Y9|token:Y9_J|round[\"join\",\"J8\",\"\\\"1:P#0/1:P#1/1:P#0/\\\"\"]|[\"join\",\"J8\",\"\\\"1:P#0/1:P#0/1:P#0/\\\"\"]",
  "gap 1042 cT11,cT101,cT102,cT31|every covering pair conflicts|token:Y9_J|token:Y9_J|round[\"join\",\"J8\",\"\\\"1:P#0/1:P#1/1:P#0/\\\"\"]|[\"join\",\"J8\",\"\\\"1:P#0/1:P#0/1:P#0/\\\"\"]",
  "gap 1042 cT11,cT101,cT102,cT31|every covering pair conflicts|complete:J8|complete:J8|round[\"join\",\"J8\",\"\\\"1:P#0/1:P#0/1:P#0/\\\"\"]|[\"join\",\"J8\",\"\\\"1:P#0/1:P#1/1:P#0/\\\"\"]",
  "gap 1042 cT11,cT101,cT102,cT31|every covering pair conflicts|token:J8_Y9|token:Y9_J|round[\"join\",\"J8\",\"\\\"1:P#0/1:P#0/1:P#0/\\\"\"]|[\"join\",\"J8\",\"\\\"1:P#0/1:P#1/1:P#0/\\\"\"]",
]);
const keyOf=v=>[v.what,v.x??v.z??'',v.y??v.m??'',v.a??'',v.b??''].join('|');
const fresh=all.filter(([l,v])=>!known.has(l+'|'+keyOf(v)));
console.log('violations',all.length,'other than the known one',fresh.length,'programs with two results',tot.twoResults);
for(const k of [...new Set(fresh.map(([l,v])=>l+'|'+keyOf(v)))].slice(0,20))console.log('NEW',k);
if(fresh.length||tot.twoResults||!tot.programs||(!one&&!tot.reachOldClause)){console.log('FAILED');process.exitCode=1}
