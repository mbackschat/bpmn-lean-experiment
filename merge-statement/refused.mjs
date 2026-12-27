// Models admission refuses, among them the two that refuted the race-free run (PF64): what the statement says of them.
import * as X from './libmain.mjs';import {explore,js} from './statement.mjs';import {models} from './models.mjs';
const {H}=X,{start,activity,userWork,end,scope,hears,throws,throwing,loop,catchEvent}=H,gw=id=>H.gateway(id,'parallel'),user=id=>activity(id,userWork(),{});
const esp=(p,ev,interrupting=false)=>[scope('Z',H.eventSubProcess(ev,interrupting),{},{},p),start('ZS',ev,[],'Z'),end('ZE','none','Z')];
const shapes={
 trap:()=>[[start('S'),gw('G0'),user('U'),gw('F'),throwing('T1',throws('A')),throwing('T2',throws('B')),end('E1'),end('E2'),scope('X','embedded'),start('XS',null,[],'X'),catchEvent('C1',hears('B'),[],'X'),end('XE','none','X'),...esp('X',hears('A')),end('E3')],[['S','G0','U','F','T1','E1'],['F','T2','E2'],['G0','X','E3'],['XS','C1','XE'],['ZS','ZE']]],
 lateMark:()=>[[start('S'),user('U'),gw('F'),scope('X','embedded'),start('XS',null,[],'X'),end('XE','none','X'),...esp('X',hears('A')),throwing('T',throws('A')),end('E1'),end('E2')],[['S','U','F','X','E1'],['F','T','E2'],['XS','XE'],['ZS','ZE']]],
 terminate:()=>[[start('S'),user('U'),gw('F'),throwing('M1','none'),throwing('M2','none'),end('E1','terminate'),end('E2')],[['S','U','F','M1','M2','E2'],['F','E1']]],
};
const all={...Object.fromEntries(Object.entries(shapes).map(([n,f])=>[n,()=>({...X.make(...f()),stimuli:[X.begin,X.complete('U')]})])),race:models.race,loop:models.loop};
for(const [name,f] of Object.entries(all)){const m=f(),e=explore(m,m.stimuli,40);
 console.log('##',name,m.refusals.length?'refused '+[...new Set(m.refusals.map(r=>r.code).filter(Boolean))]:'ACCEPTED','| results',e.outs.length,'| violations',js(Object.entries(Object.groupBy(e.violations,v=>v.condition)).map(([k,v])=>k+' '+v.length)));
 const seen=new Set();for(const v of e.violations){if(seen.has(v.condition))continue;seen.add(v.condition);console.log('  ',js({...v,trace:undefined}).slice(0,330))}}
