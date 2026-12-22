// Targeted route search with the accuracy monitor. Family F8: an Event Sub-Process begin whose outer dispatch interrupts
// it (review F8), beside every concurrent-writer site we could build, under the option grid kernel admission accepts
// beside orderInvariant. Family LF: a host whose own frame shadows the name its Conditional boundary reads, removed while
// the boundary stands. Family RV: the rv22 models. Every model is logged, admitted or not.
import {K,H,W,O,M,startI,standard,summary,harmful} from '../setup.mjs';
import {appendFileSync,writeFileSync,readFileSync} from 'node:fs';
const out=process.argv[2]; writeFileSync(out,'');
const log=o=>appendFileSync(out,JSON.stringify(o)+'\n');
const {base,wired,start,end,gateway,activity,flow,model,scope,eventSubProcess,text,userWork,boundary,message,mapping,variable,withEventSubProcessStart,condition,writer,literalValue,catchEvent}=H;
const tally={models:0,admitted:0,orders:0,truncated:0,raced:0,monitored:0};
function run(tag,json,scripted,bounds){
 const p=O.programOf(json); tally.models++;
 const ad=K.admit(p);
 if(ad!==null){log({tag,admit:ad});return}
 tally.admitted++;
 M.model=tag; const before=M.findings.length, picks=M.picks, checked=M.checked, cbefore=M.changed.length;
 let v;
 try{v=O.checkModel(json,bounds,scripted)}catch(e){log({tag,admit:null,error:String(e)});return}
 tally.orders+=v.orders; if(v.truncated)tally.truncated++; if(v.tier!=='none')tally.raced++; if(M.checked>checked)tally.monitored++;
 log({tag,admit:null,tier:v.tier,orders:v.orders,sequences:v.sequences,truncated:v.truncated,racing:v.racing??null,picks:M.picks-picks,checked:M.checked-checked,findings:M.findings.slice(before),changed:M.changed.slice(cbefore)});
}
const grid=[];
for(const ise of ['completed','terminated'])for(const ase of ['completesNormally','withoutOutflow'])for(const otf of ['dropped','refused'])grid.push({interruptedScopeEnd:ise,abnormalScopeEnd:ase,overtakenFiring:otf});
const optTag=o=>`${o.interruptedScopeEnd[0]}${o.abnormalScopeEnd[0]}${o.overtakenFiring[0]}`;
// F8 family.
const deliver={kind:'deliver',commandId:'s1',occurrence:{processInstanceId:'I',elementId:'MS',activation:1},trigger:{kind:'message',channel:{kind:'directMessage',messageId:'M'}},payload:{kind:'string',value:'p'}};
const sites=['nested','hold','beside','writing','root','besideU','esp'];
for(const m of [true,false])for(const n of [true,false])for(const name of ['z','always','x'])for(const site of sites){
 const trig=message({messageRef:'M',name:text('M')});
 const es=eventSubProcess(trig,m);es.eventSubProcess.start.outputs=[mapping('x',variable('Out'),'dataAssociation')];
 const cond=name==='always'?condition():W.whenPresent(name);
 const other=['beside','hold','writing'].includes(site);
 const [wa,wf]=writer('ZW','z','ok');
 const [ua,uf]=writer('ZU','z','ok','P');
 const [ea,ef]=writer('ZE','z','ok','Z');
 const els=[start('S'),scope('P2','embedded',{},{boundaries:[boundary('B',W.whenPresent('x'))]}),start('P2S',null,[],'P2'),scope('P','embedded',{}, {},'P2'),end('P2E','none','P2'),start('PS',null,[],'P'),activity('U',userWork(),{},'P'),end('PE','none','P'),end('E'),end('BE'),scope('M',es,{}, {},'P'),scope('N',eventSubProcess(cond,n),{}, {},'M'),
  ...(site==='root'?[scope('Z',eventSubProcess(W.whenPresent('x'),false))]:[]),
  ...(site==='esp'?[scope('Z',eventSubProcess(W.whenPresent('x'),false)),...ea,end('ZEE','none','Z')]:[]),
  ...(site==='besideU'?[gateway('PF','parallel',{},'P'),...ua,end('ZUE','none','P')]:[]),
  ...(other?[gateway('F','parallel'),activity('Hold',userWork(),{boundaries:site==='hold'?[]:[boundary('C',W.whenPresent('x'),{interrupting:false})]}),end('HE'),...(site==='hold'?[]:[end('CE')]),...(site==='writing'?wa:[])]:[])];
 const fl=[flow('outer',other?'F':'S','P2'),flow('end','P2','E'),flow('ps','P2S','P'),flow('pe','P','P2E'),flow('be','B','BE'),...(site==='besideU'?[flow('pu','PS','PF'),flow('pfu','PF','U'),flow('pfz','PF','ZU'),flow('zue','ZU','ZUE'),...uf]:[flow('pu','PS','U')]),flow('ue','U','PE'),
  ...(site==='esp'?[flow('zs','ZS','ZE'),flow('ze','ZE','ZEE'),...ef]:[]),
  ...(other?[flow('sf','S','F'),flow('fh','F','Hold'),flow('he','Hold','HE'),...(site==='writing'?[flow('cz','C','ZW'),flow('ze2','ZW','CE'),...wf]:site==='hold'?[]:[flow('ce','C','CE')])]:[])];
 let j;
 try{const prog=withEventSubProcessStart(model(els,fl)(base()),'M','N',...(site==='root'||site==='esp'?['Z']:[]));
  if(site==='esp'){prog.flows=prog.flows.filter(f=>f.id!=='ZS_toEnd');prog.elements=prog.elements.filter(e=>H.elementId(e)!=='ZSEnd')}
  j=wired({...prog,variables:['x','z']});}catch(e){log({tag:`f8:${m}${n}:${name}:${site}`,build:String(e)});continue}
 for(const o of grid){
  const jj=JSON.parse(JSON.stringify(j)); jj.options={...standard,...o};
  run(`f8:${m?'i':'n'}${n?'i':'n'}:${name}:${site}:${optTag(o)}`,jj,[[startI,deliver],[startI,deliver,{kind:'command',occurrence:{processInstanceId:'I',elementId:'U',activation:1},action:{kind:'completeUserTask',values:[]},commandId:'u'}]],{depth:1,cap:600,total:4000});
 }
}
// LF family: Sub-Process H, its own frame holding x (an input) or not, a Conditional boundary on H reading x, beside a
// writer of y and of x, interrupting or not.
for(const local of [true,false])for(const inter of [false,true])for(const inner of ['user','writer','none'])for(const sib of ['y','x','none']){
 const [sa,sf]=writer('SW',sib==='none'?'y':sib,'v');
 const [ia,iff]=writer('IW','x','w','H');
 const env={boundaries:[boundary('BC',W.whenPresent('x'),{interrupting:inter})],...(local?{inputs:[mapping('x',literalValue({kind:'string',value:'l'}))]}:{})};
 const els=[start('S'),gateway('F','parallel'),scope('H','embedded',{},env),start('HS',null,[],'H'),end('HE','none','H'),...(inner==='user'?[activity('HU',userWork(),{},'H')]:inner==='writer'?ia:[]),end('E1'),end('EB'),...(sib==='none'?[activity('SU',userWork())]:sa),end('E2')];
 const hin=inner==='user'?[flow('h1','HS','HU'),flow('h2','HU','HE')]:inner==='writer'?[flow('h1','HS','IW'),flow('h2','IW','HE'),...iff]:[flow('h1','HS','HE')];
 const fl=[flow('a','S','F'),flow('b','F','H'),flow('c','H','E1'),flow('bb','BC','EB'),flow('d','F',sib==='none'?'SU':'SW'),flow('e',sib==='none'?'SU':'SW','E2'),...(sib==='none'?[]:sf),...hin];
 let j; try{j=wired(O.declaringAll(model(els,fl)(base())))}catch(e){log({tag:`lf`,build:String(e)});continue}
 for(const o of grid){const jj=JSON.parse(JSON.stringify(j));jj.options={...standard,...o};
  run(`lf:${local?'L':'-'}${inter?'i':'n'}:${inner}:${sib}:${optTag(o)}`,jj,[],{depth:2,cap:600,total:6000});}
}
// RV family: the rv22 models, standard options and the grid.
const rv=JSON.parse(readFileSync('/private/tmp/claude-501/s/905839234664/scratchpad/a2/review-c/rv22/base/sharedstd.json','utf8'));
for(const o of grid){const jj={...rv,options:{...standard,...o}};run(`rv:overlap:${optTag(o)}`,jj,[],{depth:2,cap:2000,total:20000})}
const called=JSON.parse(readFileSync('/private/tmp/claude-501/s/905839234664/scratchpad/a2/review-c/rv22/calledstd.json','utf8'));
for(const o of grid){const jj={...called,options:{...standard,...o}};run(`rv:called:${optTag(o)}`,jj,[],{depth:2,cap:2000,total:20000})}
const s={...summary(),changedCandidates:M.changed.length,changedModels:new Set(M.changed.map(f=>f.model)).size};
log({done:true,tally,summary:s});
console.log(JSON.stringify({tally,summary:s}));
console.log(JSON.stringify(M.findings.slice(0,30)));
