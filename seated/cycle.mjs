// Sub-Processes left and entered again in one closure, below a top level, a scope or a loop.
import * as X from './libmain.mjs';import {generate} from './family.mjs';
const {H}=X,{mapping,literalValue}=H,js=v=>JSON.stringify(v);
const beginZ={...X.begin,variables:[...X.begin.variables,{name:'z',value:{kind:'string',value:'yes'}}]};
const specOf=r=>{const pick=a=>a[Math.floor(r()*a.length)%a.length];return {holder:pick(['top','scope','loop']),loop:pick([null,null,null,'parallel','sequential']),signal:pick([null,'A','B']),nested:r()<0.5,extra:Math.floor(r()*3)}};
const makeCycle=q=>{const p=H.wired({...H.base(),variables:['x','y','items','z'],elements:q.els,flows:q.paths.flatMap(w=>w.slice(1).map((b,i)=>{const f=w[i]+'_'+b;return H.flow(f,w[i],b,q.conds[f]??null)}))});
 const d=X.K.decodeProgram(p);if(!d.ok)throw Error(JSON.stringify(d.refusal));const a=X.K.admitAll(d.value);return {program:d.value,refusals:a.refusals.concat(a.skipped)}};
const rng=seed=>()=>{seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff};
export const cycle=i=>{const r=rng(i*15485863+77);r();r();r();const q=generate(r,specOf(r));return {...makeCycle(q),stimuli:[beginZ,X.complete('U')],size:q.els.length}};
