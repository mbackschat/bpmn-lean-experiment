// Route 1's condition over generated programs: batch.mjs <family|cycle|gap> <seconds> [first]
import {X,explore,rng} from './race.mjs';
const [,,kind,secs,first]=process.argv;const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
const argv=process.argv.splice(2);process.argv.push('one','none'); // keep invfam from starting its own loop
const G=await import('../merge/gap.mjs');
const tot={programs:0,refused:0,flaggedPrograms:0,twoResults:0,units:0,unordered:0,rounds:0,closures:0,late:0},bad=new Map(),why=new Map(),refusedFlag={twoResults:0,flagged:0,twoNotFlagged:0,run:0};
const T0=Date.now();const {generate,specOf,makeCycle,beginZ}=await import('./famgen.mjs');
const FORCE=process.env.FORCE==='1';
const count=Number(process.env.COUNT??1e9);
for(let i=Number(first??1),done=0;done<count&&Date.now()-T0<Number(secs)*1000;i++,done++){let m,stim,label=kind+' '+i;
 try{if(kind==='family'){const r=rng(i*7919+900001);r();r();const q=generate(r);m=X.make(q.els,q.paths);stim=[X.begin,X.complete('U')]}
 else if(kind==='cycle'){const r=rng(i*15485863+77);r();r();r();m=makeCycle(generate(r,specOf(r)));stim=[beginZ,X.complete('U')]}
 else{const q=G.gen(i);m=G.tryMake(q);if(m.bad){continue}const rr=rng(i*77+5);rr();stim=[G.st0];if(!m.refusals.length||FORCE)for(let g=0;g<7;g++){const cand=q.users.flatMap(u=>[[u,1],[u,2]]).filter(([u,a])=>!stim.some(s=>s.commandId==='c'+u+a));if(!cand.length)break;const [u,a]=cand[Math.floor(rr()*cand.length)%cand.length];const n=[...stim,G.done(u,a)];if(X.run(m.program,n,()=>0,()=>{},()=>{}).out.at(-1)==='ok')stim=n}}}catch(e){why.set(String(e.message).slice(0,60),(why.get(String(e.message).slice(0,60))??0)+1);continue}
 const refused=m.refusals.length>0;if(refused){tot.refused++;if(!FORCE)continue}
 let e;try{e=explore(m,stim,Number(process.env.ORDERS??(FORCE?12:4)),rng)}catch(x){why.set('RUN '+String(x.message).slice(0,80),1);continue}
 if(e.refuted){tot.REFUTED=(tot.REFUTED??0)+1;why.set('REFUTED '+label,e.free)}
 if(refused){refusedFlag.run++;if(e.outs.size>1)refusedFlag.twoResults++;if(e.found.size)refusedFlag.flagged++;if(e.outs.size>1&&!e.found.size){refusedFlag.twoNotFlagged++;why.set('TWO RESULTS, NOT FLAGGED '+label,1)}continue}
 tot.programs++;for(const k of ['units','unordered','rounds','closures','late'])tot[k]+=e.stats[k];if(e.outs.size>1){tot.twoResults++;why.set('ACCEPTED, TWO '+label,1)}
 if(e.found.size)tot.flaggedPrograms++;for(const [k,v] of e.found){const o=bad.get(k)??{programs:0,n:0,ex:label,d:v.d};o.programs++;o.n+=v.n;bad.set(k,o)}}
console.log(js(tot),FORCE?js(refusedFlag):'',js([...why].slice(0,12)));
for(const [k,v] of [...bad].sort((a,b)=>b[1].programs-a[1].programs))console.log(k,v.programs,v.n,v.ex,js(v.d).slice(0,520));
