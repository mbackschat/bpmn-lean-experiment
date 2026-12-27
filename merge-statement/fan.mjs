// What each unit queues, per accepted model: node merge-statement/fan.mjs <name...>
import * as X from './libmain.mjs';import {models} from './models.mjs';import {kinds} from './kinds.mjs';
const {entries,text}=X,js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);const all={...models,...kinds};
for(const name of process.argv.slice(2)){let m;try{m=all[name]()}catch(e){console.log('##',name,'BUILD',String(e.message).slice(0,300));continue}
 console.log('##',name,m.refusals.length?'REFUSED '+js(m.refusals).slice(0,300):'accepted');if(m.refusals.length)continue;
 const units=s=>new Map([...entries(s.queuedTokens).map(([k,t])=>['t'+text(k),'token '+t.flow]),...entries(s.queuedSignals).map(([k,g])=>['s'+text(k),g.tag+' '+(g.request?.element??(String(g.occurrence??g.item?.occurrence??g.element??'').match(/^\d+:([A-Za-z0-9_]+)@/)?.[1]??js({...g,tag:undefined}).slice(0,60)))+(g.item?' ':'')])]);
 const d=(b,a)=>[...a].filter(([k])=>!b.has(k)).map(([,v])=>v).join(', ');
 const r=X.run(m.program,m.stimuli,()=>0,(o,s)=>console.log('  input =>',d(units(o),units(s))),(b,n,slot,ran,a)=>{const B=units(b);const id=n===undefined?'join '+slot.element:n.tag==='signal'?B.get('s'+text(ran)):n.tag==='token'?B.get('t'+text(ran)):'idle '+js(n.scope.element);const gone=[...B].filter(([k])=>!units(a).has(k)&&k.slice(1)!==text(ran)).map(([,v])=>v);console.log('   ',id,'=>',d(B,units(a)),gone.length?'| gone '+gone.join(','):'')});
 console.log('  ',js(r.out).slice(0,300),r.state?.status)}
