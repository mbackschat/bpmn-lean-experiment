// Read/write sets of every unit of a closure, on the compiled kernel, by hooks in memory only (nh's dist is not touched).
import {registerHooks} from 'node:module';
const dist=new URL('file://'+(process.env.KERNEL_DIST??process.cwd()+'/packages/kernel/dist')+'/').href;
const names=['orderedInsert','orderedPut','orderedGet','orderedHas','orderedErase','orderedTake','orderedMinKey','orderedMaxKey','orderedKeyAbove','orderedKeyBelow','orderedAny','orderedCount','orderedEntries','orderedValues','orderedSelect','orderedFind','orderedInsertIfNew','countMark','countUnmark','orderedGetD','orderedModify','orderedFilter'];
registerHooks({load(url,c,next){const r=next(url,c);
 if(url===dist+'state/map.js'){let s=String(r.source);
  for(const n of names){const a='export function '+n+'(';if(!s.includes(a))throw Error(n);s=s.replace(a,'function '+n+'(')}
  s+='\nconst G=globalThis;'+names.map(n=>`\nfunction w_${n}(...a){return G.mapCall?G.mapCall('${n}',${n},a):${n}(...a)}`).join('')+'\nexport {'+names.map(n=>`w_${n} as ${n}`).join(',')+'};';
  return {...r,source:s}}
 if(url===dist+'state/range.js'){let s=String(r.source);for(const n of ['eraseRange','rangeKeys','rangeValues']){if(!s.includes('export function '+n+'('))throw Error(n);s=s.replace('export function '+n+'(','function '+n+'(')}
  s+="\nfunction w_e(...a){return globalThis.rangeCall?globalThis.rangeCall(eraseRange,a):eraseRange(...a)}\nfunction w_k(...a){return globalThis.rangeCall?globalThis.rangeCall(rangeKeys,a):rangeKeys(...a)}\nfunction w_v(...a){return globalThis.rangeCall?globalThis.rangeCall(rangeValues,a):rangeValues(...a)}\nexport {w_e as eraseRange,w_k as rangeKeys,w_v as rangeValues};";return {...r,source:s}}
 if(url===dist+'step.js'){let s=String(r.source); // libmain's own hook has already run on this source or runs after; only add the recorder
  if(!s.includes('function microStep('))throw Error('microStep');
  s=s.replace('function microStep(','function microStep(...a){globalThis.unitIn?.(a[2],a[7]);try{return microStep_(...a)}finally{globalThis.unitOut?.()}}\nfunction microStep_(');
  return {...r,source:s}}
 return r}});
export const X=await import('../merge/libmain.mjs');
export const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x instanceof Function?undefined:x);
const isMap=v=>v===null||(typeof v==='object'&&'left' in v&&'right' in v&&'height' in v);
export function fieldsOf(s){const out={};for(const [k,v] of Object.entries(s)){if(isMap(v))out[k]=v}
 for(const [k,v] of Object.entries(s.slots)){if(isMap(v))out['slots.'+k]=v}
 for(const [k,v] of Object.entries(s.slots.compensation??{})){if(isMap(v))out['comp.'+k]=v}return out}
const IDX=new Set(['busyCount','idled','tokensIn','elements','reachIn','calledIn','offerRounds','slots.parkedIndex','slots.parkedBy','comp.holders','comp.resumes','comp.triggers','comp.retainedIn','leftInstances']);
let tags=new WeakMap(),rec=null;const kt=new WeakMap();
export const keyText=k=>{if(typeof k!=='object'||k===null)return String(k);let t=kt.get(k);if(t===undefined){t=js(k);kt.set(k,t)}return t};
export const cmpOf=new Map(); // field -> comparator names seen
export const tagState=s=>{for(const [k,v] of Object.entries(fieldsOf(s)))if(v!==null)tags.set(v,k)};
// An empty map is null and carries no name: the place in the code that reads it does, once it was seen reading a map that was not empty.
const NESTED=new Set(['variables','owners','attached','elements','tokensIn','reachIn','calledIn','idled','slots.parkedIndex','slots.parkedBy','comp.holders','comp.resumes','comp.triggers']);
export const siteField=new Map();let siteHits=0;export const unknownSites=new Map();
const site=()=>new Error().stack.split('\n').slice(3,14).map(x=>x.trim().split(' ').slice(1).join(' ').replace(/^.*dist\//,'')).filter(x=>!/state\/(map|range)\.js/.test(x)&&!/lib\.mjs/.test(x)&&!x.includes('w_')).slice(0,2).join('<');
const root=(m)=>{if(m!==null){const t=tags.get(m);if(rec&&t){const k=site();const f=t.split('/')[0],o=siteField.get(k);if(o===undefined)siteField.set(k,f);else if(o!==f)siteField.set(k,'*')}return t}
 if(!rec)return null;const k=site(),f=siteField.get(k);if(f&&f!=='*'){if(NESTED.has(f))for(let i=rec.length-1;i>=0&&i>rec.length-4;i--)if(rec[i].f===f&&rec[i].k!=null)return f+'/'+rec[i].k;return f}unknownSites.set(k,(unknownSites.get(k)??0)+1);return null};
globalThis.mapCall=(n,f,a)=>{const m=a[0],t=root(m);
 const log=(k,extra)=>{if(rec&&process.env.IDX&&t&&IDX.has(t.split('/')[0]))extra={...extra,k:k===null?null:keyText(k),scan:extra?.scan??'get',by:new Error().stack.split('\n').slice(3,13).map(x=>x.trim().split(' ')[1]).filter(x=>!/^(w_|globalThis|file:|Array|ordered)/.test(x)).slice(0,5).join('<')};if(rec)rec.push(extra?{f:t,...extra}:{f:t??null,k:keyText(k),cmp:a[n==='orderedInsert'||n==='orderedInsertIfNew'||n==='orderedPut'?3:2]?.name})};
 switch(n){
  case 'orderedGet':case 'orderedGetD':case 'orderedHas':{if(t!==undefined)log(a[1]);const v=f(...a);if(t&&v&&typeof v==='object'&&isMap(v)&&!tags.has(v))tags.set(v,t+'/'+keyText(a[1]));return v}
  case 'orderedInsert':case 'orderedErase':case 'countMark':case 'countUnmark':{const v=f(...a);if(t&&v)tags.set(v,t);if(t&&a.at(-1)?.name){let s=cmpOf.get(a.at(-1).name);if(!s)cmpOf.set(a.at(-1).name,s=new Set());s.add(t.split('/')[0])}return v}
  case 'orderedInsertIfNew':case 'orderedModify':{if(t!==undefined)log(a[1]);const v=f(...a);if(t&&v)tags.set(v,t);return v}
  case 'orderedFilter':{if(t)log(null,{scan:'filter'});const v=f(...a);if(t&&v)tags.set(v,t);return v}
  case 'orderedPut':case 'orderedTake':{if(t!==undefined)log(a[1]);const v=f(...a);if(t&&v[0])tags.set(v[0],t);return v}
  case 'orderedSelect':case 'orderedFind':if(t)log(null,{scan:'select',test:a[1]});return f(...a);
  case 'orderedAny':case 'orderedCount':if(t)log(null,{scan:'any',test:(v,k)=>a[1](k,v)});return f(...a);
  default:if(t)log(null,{scan:n,at:(process.env.WHERE?new Error().stack.split('\n').slice(3,7).map(x=>x.trim().split(' ')[1]).join('<'):'')});return f(...a)}};
let cur=null;
globalThis.rangeCall=(f,a)=>{const m=a[0],t=root(m);if(t&&rec)rec.push({f:t,scan:'range',test:(v,k,ko)=>a[2](ko)});const keep=rec;rec=null;try{return f(...a)}finally{rec=keep}};
globalThis.unitIn=(unit,state)=>{if(!state)throw Error('no state');rec=null;tagState(state);cur=[];rec=cur};
globalThis.unitOut=()=>{rec=null;lastReads=cur};
export let lastReads=null;
// writes: entries that differ, inner maps opened
export const keyObj=new Map();
export const ents=m=>{const o=new Map();const go=x=>{if(x===null)return;go(x.left);{const q=keyText(x.key);if(typeof x.key==='object')keyObj.set(q,x.key);o.set(q,x.value)}go(x.right)};go(m);return o};
export function diff(a,b){const out=[];const A=fieldsOf(a),B=fieldsOf(b);
 const d=(f,x,y)=>{if(x===y)return;const p=ents(x),q=ents(y);for(const k of new Set([...p.keys(),...q.keys()])){const u=p.get(k),v=q.get(k);if(u===v)continue;
   const um=u!==undefined&&u!==null&&typeof u==='object'&&isMap(u),vm=v!==undefined&&v!==null&&typeof v==='object'&&isMap(v);
   if(um||vm){d(f+'/'+k,um?u:null,vm?v:null);if((u===undefined)!==(v===undefined))out.push({f,k,had:p.has(k),has:q.has(k),shell:true})}
   else if(js(u)!==js(v))out.push({f,k,u,v,had:p.has(k),has:q.has(k)})}};
 for(const f of Object.keys(A))if(B[f]!==undefined)d(f,A[f],B[f]);
 for(const k of Object.keys(a)){if((k in A&&k in B)||k==='slots')continue;if(a[k]!==b[k]&&js(a[k])!==js(b[k]))out.push({f:'·'+k,k:'',u:a[k],v:b[k],had:true,has:true})}
 return out}
