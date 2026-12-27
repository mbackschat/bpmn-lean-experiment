// The model at which the closing-join condition falls, made small: one region of the block I..J has sent its token to J and
// goes on elsewhere, and one Signal wakes both that stray branch and the other region.
import * as X from './libmain.mjs';import {explore,js} from './statement.mjs';import {own,set} from './models.mjs';
const {H,C,W,T}=X,{start,activity,userWork,gateway,catchEvent,end,scope,throws,hears}=H,and=id=>gateway(id,'parallel'),el=(p,i)=>T.programElement(p,i);
const w=(id,n,v)=>[scope(id,'embedded',{},n?set(n,v):{}),start(id+'S',null,[],id),end(id+'E','none',id)];
const build=(n1,n2)=>own([start('S'),and('F'),activity('U',userWork(),{}),end('X',throws('A')),and('I'),and('K'),catchEvent('C1',hears('A')),catchEvent('C2',hears('A')),and('J'),...w('W1',n1,'1'),...w('W2',n2,'2'),end('E1'),end('E2')],
 [['S','F','U','X'],['F','I','K','J','W2','E2'],['K','C1','W1','E1'],['I','C2','J'],['W1S','W1E'],['W2S','W2E']],{},['x','y'],[X.begin,X.complete('U')].map((s,i)=>i?s:{...s,variables:[]}));
for(const [label,a,b] of [['no writes',null,null],['two names','x','y'],['one name','x','x']]){const m=build(a,b),e=explore(m,m.stimuli,60);
 console.log('##',label,m.refusals.length?'refused '+[...new Set(m.refusals.map(r=>r.code+'@'+r.element).filter(c=>!c.startsWith('undefined')))]:'ACCEPTED','| join between the two catches',C.joinBetween(m.program,W.toComplete(el(m.program,'C1')),W.toComplete(el(m.program,'C2'))),'| results',e.outs.length,'in',e.runs,'| violations',js(Object.entries(Object.groupBy(e.violations,v=>v.condition)).map(([k,v])=>k+' '+v.length)));
 for(const c of ['closing','parts']){const v=e.violations.find(v=>v.condition===c);if(v)console.log('  ',js(v).slice(0,600))}
 if(e.outs.length>1)for(const [o,k] of e.outs)console.log('   R',k,o.slice(0,260))}
