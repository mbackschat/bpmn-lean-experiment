// One accepted model per kind of unit that the generated ones never queue.
import * as X from './libmain.mjs';import {own,is,set,startWith,xor} from './models.mjs';
const {H,complete}=X,{start,activity,userWork,gateway,catchEvent,end,scope,loop,throwing,hears,throws,boundary,mapping,literalValue}=H;
const user=(id,p=null,env={})=>activity(id,userWork(),env,p),and=(id,p=null)=>gateway(id,'parallel',{},p),none=(id,p=null)=>throwing(id,'none',p);
const esc=code=>({escalation:{payload:{code}}}),err=code=>({error:{payload:{code,message:null}}});
const cond=b=>({condition:{payload:{condition:{simpleBoolean:{body:b}},variableName:null,variableEvents:[]}}}),eq=(name,value)=>cond({stringEquals:{name,value}});
const sub=(id,p,env={},kind='embedded')=>[scope(id,kind,{},env,p),start(id+'S',kind==='embedded'?null:Object.values(kind)[0].start.trigger,[],id),end(id+'E','none',id)];
const handler=(id,env={})=>[scope(id,'embedded',{},{incoming:[],outgoing:[],forCompensation:true,...env}),start(id+'S',null,[],id),end(id+'E','none',id)];
const st=[startWith(['x','no'],['z','no']),complete('U')];
const V=['x','y','z','v'];
// Overlapping compensation joins: HX1 waits for HY and HZ, HX2 for HZ and HW. `late`: the two joins' handlers wait for a command; `out`: what a handler writes
function overlapping(late,out={}){const ids=['X1','X2','Y','Z','W'],wait=id=>activity('H'+id,userWork(),{incoming:[],outgoing:[],forCompensation:true}),run=id=>handler('H'+id,out[id]?set(out[id],id):{});
 return own([start('S'),...['F0','F1','F2','JZ','J'].map(g=>and(g)),...ids.map(id=>user(id,null,{compensationHandlers:['H'+id]})),...ids.flatMap(id=>late&&id[0]==='X'?[wait(id)]:run(id)),end('E',{compensation:{payload:{activity:null,waitForCompletion:true}}})],
  [['S','F0','X1','F1','Y','J','E'],['F0','X2','F2','W','J'],['F1','JZ','Z','J'],['F2','JZ'],...ids.filter(id=>!late||id[0]!=='X').map(id=>['H'+id+'S','H'+id+'E'])],{},V,[startWith(['x','no']),...ids.map(id=>complete(id))]);}
const all={
 // an Escalation End leaves a Sub-Process, whose boundary leaves it standing; two lines of the Sub-Process
 escalation:()=>own([start('S'),user('U'),scope('Y','embedded',{},{boundaries:[boundary('B',H.escalationTrigger(),{interrupting:false})]}),start('YS',null,[],'Y'),and('K','Y'),none('N','Y'),end('YX',esc('E1'),'Y'),end('YE','none','Y'),...sub('W',null,set('x','b')),...sub('T',null,set('y','t')),end('EB'),end('E')],
  [['S','U','Y','T','E'],['YS','K','N','YE'],['K','YX'],['B','W','EB'],['WS','WE'],['TS','TE']],{},V,st),
 escalationInterrupts:()=>thrown(esc('E1'),H.escalationTrigger()),error:()=>thrown(err('c'),H.errorTrigger()),
 // a write wakes two Conditional boundaries of tasks in two regions
 conditional:()=>own([start('S'),and('F'),user('U'),...sub('W',null,set('x','go')),end('E'),user('A',null,{boundaries:[boundary('CA',eq('x','go'))]}),user('B',null,{boundaries:[boundary('CB',eq('x','go'),{interrupting:false})]}),end('A1'),end('A2'),end('B1'),end('B2'),none('WA'),none('WB')],
  [['S','F','U','W','E'],['WS','WE'],['F','A','A1'],['F','B','B1'],['CA','WA','A2'],['CB','WB','B2']],{},V,st),
 conditionalCatch:()=>own([start('S'),and('F'),and('F2'),user('U'),...sub('W',null,set('x','go')),end('E'),catchEvent('C1',eq('x','go')),catchEvent('C2',eq('x','go')),and('J'),none('N1'),none('N2'),end('E2'),...sub('WA',null,set('y','a'))],
  [['S','F','U','W','E'],['WS','WE'],['F','F2','C1','N1','J','WA','E2'],['F2','C2','N2','J'],['WAS','WAE']],{},V,st),
 // entering a Sub-Process arms a Conditional boundary already true, beside the Sub-Process's own run
 armed:()=>own([start('S'),user('U'),scope('Y','embedded',{},{boundaries:[boundary('CB',eq('x','no'),{interrupting:false})]}),start('YS',null,[],'Y'),none('N','Y'),end('YE','none','Y'),end('E'),end('EB'),...sub('WB',null,set('v','b'))],
  [['S','U','Y','E'],['YS','N','YE'],['CB','WB','EB'],['WBS','WBE']],{},V,st),
 // Event Sub-Processes, one leaving its Scope standing, one interrupting it
 eventScope:()=>own([start('S'),and('F'),user('U'),end('XA',throws('A')),scope('Y','embedded'),start('YS',null,[],'Y'),user('N','Y'),end('YE','none','Y'),...sub('Z','Y',{},H.eventSubProcess(hears('A'),false)),end('E')],
  [['S','F','U','XA'],['F','Y','E'],['YS','N','YE'],['ZS','ZE']],{},V,st),
 eventScopeInterrupts:()=>own([start('S'),and('F'),user('U'),end('XA',throws('A')),scope('Y','embedded'),start('YS',null,[],'Y'),user('N','Y'),end('YE','none','Y'),...sub('Z','Y',{},H.eventSubProcess(hears('A'),true)),end('E'),...sub('W',null,set('v','w'))],
  [['S','F','U','XA'],['F','Y','W','E'],['YS','N','YE'],['ZS','ZE'],['WS','WE']],{},V,st,[],{interruptedScopeEnd:'completed'}),
 eventScopeConditional:()=>own([start('S'),and('F'),user('U'),...sub('W',null,set('x','go')),end('E1'),scope('Y','embedded'),start('YS',null,[],'Y'),user('N','Y'),end('YE','none','Y'),...sub('Z','Y',{},H.eventSubProcess(eq('x','go'),false)),end('E')],
  [['S','F','U','W','E1'],['WS','WE'],['F','Y','E'],['YS','N','YE'],['ZS','ZE']],{},V,st),
 // two Calls entered beside each other, completed by one Signal
 call:()=>called(['D1','D2'],{}),callLoop:()=>called(['D1'],{multiInstance:loop({outputDataItem:null})}),
 // a loop's finish: every line that merges in it began inside the loop; and one that comes to it out of an inner place
 loopMerges:()=>looped(false),loopMergesInner:()=>looped(true),
 // Inclusive split with both flows taken, joined again
 inclusive:()=>own([start('S'),user('U'),gateway('G',{inclusive:{candidates:['G_N1','G_N2'],default:null}}),none('N1'),none('N2'),gateway('J',{inclusive:{candidates:[],default:null}}),end('E')],
  [['S','U','G','N1','J','E'],['G','N2','J']],{G_N1:is('x','no'),G_N2:is('z','no')},V,st),
 // the Inclusive join is released by a removal, with no arrival of this closure
 inclusiveReleased:()=>own([start('S'),and('F'),and('F2'),user('U'),end('XA',throws('A')),scope('R','embedded',{},{boundaries:[boundary('BR',hears('A'))]}),start('RS',null,[],'R'),user('N','R'),end('RE','none','R'),none('M'),gateway('J',{inclusive:{candidates:[],default:null}}),end('E'),end('EB')],
  [['S','F','U','XA'],['F','F2','R','J','E'],['RS','N','RE'],['F2','M','J'],['BR','EB']],{},V,st),
 // the same join in two places of a loop, both released by one Signal's removals, with no arrival of this closure
 inclusiveReleasedTwice:()=>released(false),inclusiveReleasedTwiceInner:()=>released(true),
 // one region of a block sent its token to the join and goes on elsewhere
 stray:()=>own([start('S'),and('F'),user('U'),end('X',throws('A')),and('I'),and('K'),catchEvent('C1',hears('A')),catchEvent('C2',hears('A')),and('J'),...sub('W1',null,set('x','1')),...sub('W2',null,set('x','2')),end('E1'),end('E2')],
  [['S','F','U','X'],['F','I','K','J','W2','E2'],['K','C1','W1','E1'],['I','C2','J'],['W1S','W1E'],['W2S','W2E']],{},V,st),
 sequential:()=>own([start('S'),and('F'),user('U'),end('E1'),scope('Y','embedded',{},{multiInstance:loop({outputDataItem:null,mode:'sequential'})}),start('YS',null,[],'Y'),and('K','Y'),none('N1','Y'),none('N2','Y'),end('Y1','none','Y'),end('Y2','none','Y'),end('E2')],
  [['S','F','U','Y','E1'],['F','E2'],['YS','K','N1','Y1'],['K','N2','Y2']],{},[...V,'items'],[{...startWith(),variables:X.begin.variables},complete('U')]),
 terminate:()=>own([start('S'),scope('Y','embedded'),start('YS',null,[],'Y'),and('K','Y'),user('N','Y'),user('U','Y'),end('YX','terminate','Y'),end('YE','none','Y'),...sub('W',null,set('x','b')),end('E')],
  [['S','Y','W','E'],['YS','K','N','YE'],['K','U','YX'],['WS','WE']],{},V,st,[],{abnormalScopeEnd:'completesNormally'}),
 compensationJoins:()=>overlapping(true),compensationJoinsRun:()=>overlapping(false),compensationJoinsWrite:()=>overlapping(false,{X1:'x',W:'y',Y:'z',X2:'v'}),
 // two handlers of subjects no flow orders, begun by one trigger
 compensation:()=>own([start('S'),and('F'),user('A',null,{compensationHandlers:['HA']}),user('B',null,{compensationHandlers:['HB']}),and('J'),...handler('HA'),...handler('HB'),user('U'),throwing('CT',{compensation:{payload:{activity:null,waitForCompletion:true}}}),end('E')],
  [['S','F','A','J','U','CT','E'],['F','B','J'],['HAS','HAE'],['HBS','HBE']],{},V,[startWith(['x','no']),complete('A'),complete('B'),complete('U')]),
};
// U, inside Y, throws out of it while N waits there; Y lies in a Sub-Process beside a line outside
function thrown(record,trigger){return own([start('S'),scope('O','embedded'),start('OS',null,[],'O'),end('OE','none','O'),end('OB','none','O'),scope('Y','embedded',{},{boundaries:[boundary('B',trigger)]},'O'),start('YS',null,[],'Y'),and('K','Y'),user('U','Y'),user('N','Y'),end('YX',record,'Y'),end('YE','none','Y'),...sub('W',null,set('x','b')),end('E')],
  [['S','O','W','E'],['OS','Y','OE'],['YS','K','N','YE'],['K','U','YX'],['B','OB'],['WS','WE']],{},V,st,[],{interruptedScopeEnd:'completed'});}
function looped(inner){const els=[start('S'),and('F'),user('U'),end('XA',throws('A')),scope('P','embedded',{},{multiInstance:loop({outputDataItem:null})}),start('PS',null,[],'P'),and('K','P'),catchEvent('C2',hears('A'),[],'P'),end('P1','none','P'),end('P2','none','P'),...sub('W',null),end('E')];
 if(inner)els.push(scope('Q','embedded',{},{},'P'),start('QS',null,[],'Q'),catchEvent('C1',hears('A'),[],'Q'),end('QE','none','Q'));else els.push(catchEvent('C1',hears('A'),[],'P'));
 return own(els,[['S','F','U','XA'],['F','P','W','E'],['WS','WE'],['PS','K','C2','P2'],...(inner?[['K','Q','P1'],['QS','C1','QE']]:[['K','C1','P1']])],{},[...V,'items'],[{...startWith(),variables:X.begin.variables},complete('U')]);}
function released(inner){const or={inclusive:{candidates:[],default:null}},p=inner?'Q':'P';
 return own([start('S'),and('F'),user('U'),end('XA',throws('A')),scope('P','embedded',{},{multiInstance:loop({outputDataItem:null})}),start('PS',null,[],'P'),end('PE','none','P'),...(inner?[scope('Q','embedded',{},{},'P'),start('QS',null,[],'Q'),end('QE','none','Q'),none('N3','P')]:[]),
  and('F2',p),scope('R','embedded',{},{boundaries:[boundary('BR',hears('A'))]},p),start('RS',null,[],'R'),user('N','R'),end('RE','none','R'),none('M',p),gateway('J',or,{},p),none('N2',p),end('EB','none',p),end('E')],
  [['S','F','U','XA'],['F','P','E'],...(inner?[['PS','Q','N3','PE'],['QS','F2','R','J','N2','QE']]:[['PS','F2','R','J','N2','PE']]),['RS','N','RE'],['F2','M','J'],['BR','EB']],{},[...V,'items'],[{...startWith(),variables:X.begin.variables},complete('U')],[],{interruptedScopeEnd:'completed'});}
function called(ids,env){const out=[start('S'),and('F'),user('U'),end('XA',throws('A')),start('CS'),catchEvent('C1',hears('A')),catchEvent('C2',hears('A')),and('CF'),end('CE1'),end('CE2')],paths=[['S','F','U','XA'],['CS','CF','C1','CE1'],['CF','C2','CE2']];
 for(const d of ids){out.push(activity(d,H.callWork({}),env),none('W'+d),end('E'+d));paths.push(['F',d,'W'+d,'E'+d])}
 const children=['CS','C1','C2','CF','CE1','CE2'];
 return own(out,paths,{},[...V,'items'],[{...startWith(),variables:X.begin.variables},complete('U')],[{definition:H.definitionRef('Called'),children,variables:['x','y'],executable:true,declarations:[],priorities:{job:null,task:null},listeners:[]}]);}
export const kinds=all;
