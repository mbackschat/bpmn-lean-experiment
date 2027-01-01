// What the search of 26 December left out, each as small as it goes: the process level, calls, Event-Based Gateways, jobs, loops, boundary
// Events without an outgoing flow, and arrivals at a join before they are parked.
import * as X from './libmain.mjs';import {own,set,is,xor} from './models.mjs';
const {H}=X,{start,activity,userWork,gateway,catchEvent,end,scope,loop,throwing,hears,throws,boundary}=H;
const u=(id,p=null,e={})=>activity(id,userWork(),e,p),and=(id,p=null)=>gateway(id,'parallel',{},p),c=(id,n='A',p=null)=>catchEvent(id,hears(n),[],p),none=(id,p=null)=>throwing(id,'none',p);
const go=[X.begin,X.complete('U')],m=(els,paths,opts={},conds={},stimuli=go)=>own(els,paths,conds,['x','y','items'],stimuli,[],opts);
const w=(id,n,v,p=null)=>[scope(id,'embedded',{},n?set(n,v):{},p),start(id+'S',null,[],id),end(id+'E','none',id)];
const stray=(n1,n2)=>m([start('S'),and('F'),u('U'),end('X',throws('A')),and('I'),and('K'),c('C1'),c('C2'),and('J'),...w('W1',n1,'1'),...w('W2',n2,'2'),end('E1'),end('E2')],
 [['S','F','U','X'],['F','I','K','J','W2','E2'],['K','C1','W1','E1'],['I','C2','J'],['W1S','W1E'],['W2S','W2E']]);
const edge=(interrupting,flow,async_={})=>m([start('S'),and('F'),u('U'),end('X',throws('A')),{...u('H',null,{boundaries:[{...boundary('B',hears('A'),{interrupting}),...async_}]})},end('E'),...(flow?[none('M'),end('EB')]:[])],
 [['S','F','U','X'],['F','H','E'],...(flow?[['B','M','EB']]:[])]);
const edgeScope=(interrupting,flow)=>m([start('S'),and('F'),u('U'),end('X',throws('A')),scope('P','embedded',{},{boundaries:[boundary('B',hears('A'),{interrupting})]}),start('PS',null,[],'P'),and('G','P'),c('C1','A','P'),u('H','P'),end('PE','none','P'),end('E'),...(flow?[none('M'),end('EB')]:[])],
 [['S','F','U','X'],['F','P','E'],['PS','G','C1','PE'],['G','H','PE'],...(flow?[['B','M','EB']]:[])]);
export const shapes={
 stray:()=>stray(null,null),strayTwoNames:()=>stray('x','y'),
 processLevel:()=>m([start('S'),and('F'),u('U'),and('G'),none('M1'),none('M2'),none('M3'),and('J'),end('E1'),end('E2')],[['S','F','U','G','M1','J','E1'],['G','M2','J'],['F','M3','E2']]),
 twoStarts:()=>m([u('U'),none('A1'),none('A2'),and('J'),end('E'),end('E2')],[['A1','J','E'],['A2','J'],['U','E2']]),
 eventGateway:()=>m([start('S'),and('F'),u('U'),end('X',throws('A')),gateway('G',H.eventBased()),c('C1','A'),c('C2','B'),c('C3','A'),end('E1'),end('E2'),end('E3')],[['S','F','U','X'],['F','G','C1','E1'],['G','C2','E2'],['F','C3','E3']]),
 interruptingWithFlow:()=>edge(true,true),interruptingWithoutFlow:()=>edge(true,false),besideWithFlow:()=>edge(false,true),besideWithoutFlow:()=>edge(false,false),
 scopeInterruptingWithFlow:()=>edgeScope(true,true),scopeInterruptingWithoutFlow:()=>edgeScope(true,false),scopeBesideWithFlow:()=>edgeScope(false,true),scopeBesideWithoutFlow:()=>edgeScope(false,false),
 arrivals:()=>m([start('S'),u('U'),and('G'),none('M1'),none('M2'),none('M3'),and('J'),and('K'),end('E')],[['S','U','G','M1','J','K','E'],['G','M2','J'],['G','M3','K']]),
 directArrivals:()=>m([start('S'),u('U'),and('G'),and('H'),and('J'),and('K'),none('N'),end('E')],[['S','U','G','H','J','N','K','E'],['G','J'],['H','K']]),
 loopTask:()=>m([start('S'),and('F'),u('U'),u('L',null,{multiInstance:loop(),boundaries:[boundary('B',hears('A'),{interrupting:false})]}),end('X',throws('A')),none('M'),end('E'),end('EB')],[['S','F','U','X'],['F','L','E'],['B','M','EB']]),
 loopSplitJoin:()=>m([start('S'),u('U'),scope('P','embedded',{},{multiInstance:loop({outputDataItem:null})}),start('PS',null,[],'P'),and('I','P'),none('M1','P'),none('M2','P'),and('J','P'),end('PE','none','P'),end('E')],[['S','U','P','E'],['PS','I','M1','J','PE'],['I','M2','J']]),
 sequentialLoop:()=>m([start('S'),u('U'),scope('P','embedded',{},{multiInstance:loop({outputDataItem:null,mode:'sequential'})}),start('PS',null,[],'P'),and('I','P'),none('M1','P'),none('M2','P'),and('J','P'),end('PE','none','P'),end('E')],[['S','U','P','E'],['PS','I','M1','J','PE'],['I','M2','J']]),
 eventSubProcess:()=>m([start('S'),and('F'),u('U'),end('X',throws('A')),u('H'),end('E'),scope('Z',H.eventSubProcess(hears('A'),false),{},{}),start('ZS',hears('A'),[],'Z'),and('ZG','Z'),none('Z1','Z'),none('Z2','Z'),and('ZJ','Z'),end('ZE','none','Z')],[['S','F','U','X'],['F','H','E'],['ZS','ZG','Z1','ZJ','ZE'],['ZG','Z2','ZJ']]),
 // Two Calls of one process whose body splits and joins, and a Signal both hear.
 calls:()=>{const body=(k)=>[start(k+'S'),and(k+'I'),none(k+'1'),c(k+'2','A'),and(k+'J'),end(k+'E')],call=id=>activity(id,H.callWork({calledElement:H.text('Called')}),{});
  return own([start('S'),and('F'),u('U'),end('X',throws('A')),call('K1'),call('K2'),and('J'),end('E'),...body('q')],[['S','F','U','X'],['F','K1','J','E'],['F','K2','J'],['qS','qI','q1','qJ','qE'],['qI','q2','qJ']],{},['x','y','items'],go,
   [{definition:H.definitionRef('Called'),children:['qS','qI','q1','q2','qJ','qE'],variables:[],executable:true,declarations:[],priorities:{job:null,task:null},listeners:[]}])},
 // Jobs before and after the branches of a split.
 jobs:()=>m([start('S'),u('U'),and('G'),u('A1',null,{asyncBefore:true}),u('A2',null,{asyncAfter:true}),none('M3'),and('J'),end('E')],[['S','U','G','A1','J','E'],['G','A2','J'],['G','M3','J']]),
 // A level without a start Event, which begins two Activities at once.
 implicitLevel:()=>m([start('S'),u('U'),scope('P','embedded'),activity('A1','manual',{},'P'),activity('A2','manual',{},'P'),activity('A3','manual',{},'P'),end('E')],[['S','U','P','E'],['A1','A3']]),
 twoFlowsOfABoundary:()=>m([start('S'),and('F'),u('U'),end('X',throws('A')),u('H',null,{boundaries:[boundary('B',hears('A'))]}),end('E'),none('M1'),none('M2'),end('E1'),end('E2')],[['S','F','U','X'],['F','H','E'],['B','M1','E1'],['B','M2','E2']]),
 firesTwice:()=>m([start('S'),and('F'),u('U'),and('G'),end('X1',throws('A')),end('X2',throws('A')),u('H',null,{boundaries:[boundary('B',hears('A'),{interrupting:false})]}),end('E'),none('M1'),end('E1')],[['S','F','U','G','X1'],['G','X2'],['F','H','E'],['B','M1','E1']]),
 twoRounds:()=>m([start('S'),u('U'),and('F'),and('G1'),and('G2'),none('A1'),none('A2'),none('B1'),none('B2'),and('J1'),and('J2'),end('E1'),end('E2')],[['S','U','F','G1','A1','J1','E1'],['G1','A2','J1'],['F','G2','B1','J2','E2'],['G2','B2','J2']]),
 signalToTwo:()=>m([start('S'),and('F'),u('U'),end('X',throws('A')),c('C1'),c('C2'),none('M1'),none('M2'),end('E1'),end('E2')],[['S','F','U','X'],['F','C1','M1','E1'],['F','C2','M2','E2']]),
 orderProcess:()=>m([start('S'),u('U'),and('F'),...['K','C'].flatMap(p=>[scope(p,'embedded',{},{}),start(p+'S',null,[],p),and(p+'F',p),none(p+'1',p),none(p+'2',p),and(p+'J',p),end(p+'E','none',p)]),and('J'),none('SHIP'),end('E')],
  [['S','U','F','K','J','SHIP','E'],['F','C','J'],...['K','C'].flatMap(p=>[[p+'S',p+'F',p+'1',p+'J',p+'E'],[p+'F',p+'2',p+'J']])]),
};
