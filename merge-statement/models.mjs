// The named models of the merge step, each with the stimuli of its run.
import * as X from './libmain.mjs';import {programs} from './programs.mjs';import {generate as familyOf} from './family.mjs';import {gen,tryMake,st0,done} from './gap.mjs';
const {H,begin,complete}=X,{start,activity,userWork,gateway,catchEvent,end,scope,loop,throwing,hears,throws,boundary,mapping,literalValue,flow}=H;
const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
export const rng=seed=>()=>{seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff};
const st=[begin,complete('U')];
export const models=Object.fromEntries(Object.entries(programs).map(([n,p])=>[n,()=>({...X.make(p.elements,p.paths,p.variables,p.opts),stimuli:p.stimuli})]));
export const family=i=>{const r=rng(i*7919+900001);r();r();const q=familyOf(r);return {...X.make(q.els,q.paths),stimuli:st,size:q.els.length}};
models.family975=()=>family(975);models.family1068=()=>family(1068);
export const gap=(i,ids)=>{const q=gen(i),m=tryMake(q);return {...m,stimuli:[st0,...ids.map(([u,n])=>done(u,n))]}};
models.gap1042=()=>gap(1042,[['T1',1],['T10',1],['T10',2],['T3',1]]);
const xor=(candidates,def)=>({exclusive:{candidates,default:def}});
const own=(els,pairs,conds,variables,stimuli)=>{const f=pairs.flatMap(w=>w.slice(1).map((b,i)=>flow(w[i]+'_'+b,w[i],b,conds[w[i]+'_'+b]??null)));
 const p=H.wired({...H.base(),variables,elements:els,flows:f});const d=X.K.decodeProgram(p);if(!d.ok)throw Error(js(d.refusal));const a=X.K.admitAll(d.value);return {program:d.value,refusals:a.refusals.concat(a.skipped),stimuli}};
const is=(n,v)=>({simpleBoolean:{body:{stringEquals:{name:n,value:v}}}}),set=(n,v)=>({outputs:[mapping(n,literalValue({kind:'string',value:v}))]});
const startWith=(...vs)=>({kind:'start',commandId:'s',instanceId:'I',variables:vs.map(([name,v])=>({name,value:{kind:'string',value:v}}))});
// a Sub-Process left and entered again in one closure
models.again=()=>own([start('S'),activity('U',userWork(),{}),gateway('M',xor(['M_P'],null)),scope('P','embedded'),start('PS',null,[],'P'),gateway('K','parallel',{},'P'),end('PE1','none','P'),end('PE2','none','P'),
  gateway('G',xor(['G_R'],'G_E')),scope('R','embedded',{},set('x','no')),start('RS',null,[],'R'),end('RE','none','R'),end('E')],
 [['S','U','M','P','G','R','M'],['G','E'],['PS','K','PE1'],['K','PE2'],['RS','RE']],{G_R:is('x','yes')},['x'],[startWith(['x','yes']),complete('U')]);
// a boundary armed and taken in one closure, twice, the second removing a place a line ended in
models.twoRemovals=()=>({...X.make([start('S'),activity('U',userWork(),{}),scope('O','embedded'),end('E'),start('OS',null,[],'O'),scope('P','embedded',{},{boundaries:[boundary('BP',hears('C'))]},'O'),end('OE','none','O'),end('OB','none','O'),
 start('PS',null,[],'P'),scope('Q','embedded',{},{boundaries:[boundary('BQ',hears('B'))]},'P'),end('PE','none','P'),end('Y',throws('C'),'P'),start('QS',null,[],'Q'),throwing('N',throws('B'),'Q'),end('QE','none','Q')],
 [['S','U','O','E'],['OS','P','OE'],['BP','OB'],['PS','Q','PE'],['BQ','Y'],['QS','N','QE']]),stimuli:st});
