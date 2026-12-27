// One Signal's removals release the same Inclusive join in two instances of a loop. No account admission compares covers
// what follows the join in one instance beside what follows the instance's inner place in the other. Here the first instance
// goes on to wait for Signal D, and the second leaves the inner place and throws D: does the order decide who hears it?
import * as X from './libmain.mjs';import {explore,js,conditions} from './statement.mjs';import {own,startWith} from './models.mjs';import {kinds} from './kinds.mjs';
const {H}=X,{start,activity,userWork,gateway,catchEvent,end,scope,loop,throwing,hears,throws,boundary}=H,and=(id,p)=>gateway(id,'parallel',{},p),user=(id,p)=>activity(id,userWork(),{},p),none=(id,p)=>throwing(id,'none',p);
const itemIs=v=>({simpleBoolean:{body:{stringEquals:{name:'item',value:v}}}});
// `waits`: the other token of the join comes from a User Task done before, so the loop instances' own account stops short of the join.
export const race=(thrown,waits)=>own([start('S'),and('F'),user('U'),end('XA',throws('A')),scope('P','embedded',{},{multiInstance:loop({outputDataItem:null})}),start('PS',null,[],'P'),end('PE','none','P'),
  scope('Q','embedded',{},{},'P'),start('QS',null,[],'Q'),end('QE','none','Q'),end('QW','none','Q'),and('F2','Q'),scope('R','embedded',{},{boundaries:[boundary('BR',hears('A'))]},'Q'),start('RS',null,[],'R'),user('N','R'),end('RE','none','R'),waits?user('M','Q'):none('M','Q'),
  gateway('J',{inclusive:{candidates:[],default:null}},{},'Q'),gateway('G',{exclusive:{candidates:['G_C'],default:'G_QE'}},{},'Q'),catchEvent('C',hears('D'),[],'Q'),end('EB','none','Q'),throwing('T',thrown?throws('D'):'none','P'),end('E')],
 [['S','F','U','XA'],['F','P','E'],['PS','Q','T','PE'],['QS','F2','R','J','G','QE'],['F2','M','J'],['G','C','QW'],['RS','N','RE'],['BR','EB']],{G_C:itemIs('a')},['x','items'],[{...startWith(),variables:X.begin.variables},...(waits?[X.complete('M',1),X.complete('M',2)]:[]),X.complete('U')],[],{interruptedScopeEnd:'completed'});
for(const [label,thrown,waits=false] of [['T throws nothing',false],['T throws D',true],['M waits, T throws nothing',false,true],['M waits, T throws D',true,true]]){let m;try{m=race(thrown,waits)}catch(e){console.log(label,'BUILD',String(e.message).slice(0,300));continue}
 const e=explore(m,m.stimuli,80,{ms:4000});console.log('##',label,m.refusals.length?'refused '+js([...new Set(m.refusals.filter(r=>r.code).map(r=>r.code+'@'+r.element))]):'ACCEPTED','| results',e.outs.length,'in',e.runs,'| violations',js(Object.entries(Object.groupBy(e.violations,v=>v.condition)).map(([k,v])=>k+' '+v.length)));
 for(const [o,k] of e.outs.slice(0,4))console.log('   R',k,o.slice(0,420))}
{const m=kinds.compensationJoinsRun(),e=explore(m,m.stimuli,12,{plant:'handlers'});console.log('readiness after every handler run instead of those it waited for:',js(Object.entries(Object.groupBy(e.violations,v=>v.condition)).map(([k,v])=>k+' '+v.length)))}
