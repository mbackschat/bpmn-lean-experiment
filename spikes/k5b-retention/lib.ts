import fs from "node:fs";
export const kd="/private/tmp/claude-501/s/905839234664/scratchpad/a2/rev5/kd/";
export const { programFromJson, stimuliFromJson } = await import(kd+"run.js");
export const { step } = await import(kd+"step.js"); export const { hooks } = await import(kd+"registry.js");
export const { admit } = await import(kd+"admission-registry.js");
export const { orderedValues, orderedGet, orderedEntries } = await import(kd+"state/map.js");
export const { scopeParent, compareScopeOccurrenceId } = await import(kd+"state/key.js");
export const J=(v:any)=>JSON.stringify(v,(_k,x)=>typeof x==="bigint"?String(x):x);
export const load=(f:string,opt:any={})=>{const j=JSON.parse(fs.readFileSync(f,"utf8")); Object.assign(j.options,opt); return j;};
/** Runs the stimuli through the kernel's own step; `at` sees every hook call's name, arguments and result, and every commit. */
export function run(pj:any,sj:any,at:(w:string,args:any[],res:any)=>void,commit:(id:string,s:any,o:any)=>void){
  const p=programFromJson(pj,"p"); const wrapped:any={}; for(const [k,f] of Object.entries(hooks as any)) wrapped[k]=typeof f==="function"?(...a:any[])=>{const r=(f as any)(...a); at(k,a,r); return r;}:f;
  let s:any=null; for(const [id,input] of stimuliFromJson(sj,"s")){ const o=step(wrapped,p,s,input); if(o.ok) s=o.value; commit(id,s,o); } return {p,s}; }
export function il(pj:any){ const par=new Map<string,any>(),el=new Map<string,any>(); for(const e of pj.elements){const k=Object.keys(e)[0]!;el.set(e[k].header.id,[k,e[k]]);par.set(e[k].header.id,e[k].header.parent??null);} 
  const kindEsp=(i:any)=>i!==null&&el.get(i)?.[1].payload?.kind?.eventSubProcess; const compEsp=(i:any)=>kindEsp(i)?.start?.trigger==="compensation";
  const handles=(i:any)=>i!==null&&(el.get(i)?.[1].payload?.envelope?.forCompensation===true||compEsp(i));
  const hs=(i:any)=>el.get(i)?.[1].payload?.envelope?.compensationHandlers??[];
  const subjects=(h:string)=>[...[...el.keys()].filter(i=>hs(i).includes(h)),...(compEsp(h)&&par.get(h)!==null?[par.get(h)]:[])];
  const levels=(x:any,f=64):any[]=>x===null?[null]:f===0?[x]:handles(x)?[x,...subjects(x)]:(kindEsp(x)||el.get(x)?.[0]==="event")?[x,...levels(par.get(x),f-1)]:[x];
  const listed=(holder:any,h:any)=>handles(h)&&subjects(h).some(s=>levels(holder).includes(par.get(s)));
  const handed=(level:any,from:any,f=64):boolean=>from===level||(f>0&&from!==null&&hs(from).length===0&&handed(level,par.get(from),f-1));
  const listedUp=(holder:any,h:any)=>handles(h)&&subjects(h).some(s=>levels(holder).some(l=>handed(l,par.get(s))));
  const lies=(holder:any,x:any)=>{const h=holder.element,px=par.get(x);return h===null?px===null:(px===h||x===h||(holder.calledInstance!==null&&px===null));};
  const placed=(holder:any,x:any)=>lies(holder,x)||(par.get(x)!=null&&lies(holder,par.get(x)));
  return {par,el,handles,subjects,levels,listed,listedUp,placed,compEsp}; }
