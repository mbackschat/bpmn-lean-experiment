// Controls for the accuracy monitor (C9): it must flag F8's armed item and an injected stale BC, and nothing on the
// untouched two-writer pair.
import {K,H,W,O,M,Ord,startI,standard,summary,harmful} from '../setup.mjs';
const {base,wired,start,end,gateway,flow,model,writer,activity,userWork,boundary,scope,eventSubProcess,text,message,mapping,variable,withEventSubProcessStart,condition}=H;
let fail=0;const check=(name,ok,detail)=>{console.log(ok?'PASS':'FAIL',name,JSON.stringify(detail));if(!ok)fail++};
// 1. overlap pair, untouched and injected.
const [a,f]=writer('Pack','y','packed'), [b,g]=writer('Track','z','tracked'), trig=W.whenPresent('x');
const seq=model([start('S'),gateway('F','parallel'),activity('C',userWork(),{boundaries:[boundary('BC',trig,{interrupting:false})]}),end('EB'),...a,...b,end('E1'),end('E2'),end('E3')],[flow('a','S','F'),flow('b','F','Pack'),flow('c','F','C'),flow('d','C','E1'),flow('e','Pack','E2'),flow('g','F','Track'),flow('h','Track','E3'),...f,...g,flow('bb','BC','EB')]);
const j=wired(O.declaringAll(seq(base()))),p=O.programOf({...j,options:standard});
const withX={...startI,variables:[{name:'x',value:{kind:'string',value:'set'}}]};
M.findings=[];M.keys=new Set();M.model='overlap';
let v=O.everyOrder(p,[withX],2000);
check('overlap untouched: admitted, no harmful finding',K.admit(p)===null&&M.findings.filter(harmful).length===0,{admit:K.admit(p),v,s:summary()});
const tap=globalThis.choiceTap;let injected=0;
globalThis.choiceTap=(state,batch,ctx,firing)=>{
 if(!firing&&K.orderedValues(state.queuedSignals).length===0&&Ord.idleChecks(state).length===2){const it=K.itemList(state.openItems).find(i=>i.element==='BC');if(it&&it.kind.detail.lastValue===true){it.kind.detail.lastValue=false;injected++}}
 tap(state,batch,ctx,firing)};
M.findings=[];M.keys=new Set();M.model='overlap-injected';
v=O.everyOrder(p,[withX],2000);globalThis.choiceTap=tap;
const hf=M.findings.filter(harmful);
check('overlap injected: monitor flags rise at a choice, oracle differs',injected>0&&hf.some(f=>f.cls==='rise'&&f.options>1)&&v.tier!=='none',{injected,v,hf:hf.slice(0,2)});
// 2. F8 armed model (m=true,n=true,nested), interruptedScopeEnd completed, predicates z and always.
const deliver={kind:'deliver',commandId:'s1',occurrence:{processInstanceId:'I',elementId:'MS',activation:1},trigger:{kind:'message',channel:{kind:'directMessage',messageId:'M'}},payload:{kind:'string',value:'p'}};
for(const name of ['z','always']){
 const mt=message({messageRef:'M',name:text('M')});
 const es=eventSubProcess(mt,true);es.eventSubProcess.start.outputs=[mapping('x',variable('Out'),'dataAssociation')];
 const cond=name==='always'?condition():W.whenPresent(name);
 const jj=wired({...withEventSubProcessStart(model([start('S'),scope('P2','embedded',{},{boundaries:[boundary('B',W.whenPresent('x'))]}),start('P2S',null,[],'P2'),scope('P','embedded',{}, {},'P2'),end('P2E','none','P2'),start('PS',null,[],'P'),activity('U',userWork(),{},'P'),end('PE','none','P'),end('E'),end('BE'),scope('M',es,{},{},'P'),scope('N',eventSubProcess(cond,true),{}, {},'M')],[flow('outer','S','P2'),flow('end','P2','E'),flow('ps','P2S','P'),flow('pe','P','P2E'),flow('be','B','BE'),flow('pu','PS','U'),flow('ue','U','PE')])(base()),'M','N'),variables:['x','z']});
 jj.options={...standard,interruptedScopeEnd:'completed'};const pp=O.programOf(jj);
 M.findings=[];M.keys=new Set();M.model='armed-'+name;
 const vv=O.everyOrder(pp,[startI,deliver],100);
 const want=name==='always'?'rise':'nullFalse';
 check('armed '+name+': monitor flags '+want+' doomed with a queued fire',K.admit(pp)===null&&M.findings.some(f=>f.cls===want&&f.doomed&&f.queued.includes('fire')&&f.element==='NS'),{admit:K.admit(pp),vv,f:M.findings});
}
console.log(fail?'CONTROLS FAILED '+fail:'CONTROLS OK');process.exitCode=fail?1:0;
