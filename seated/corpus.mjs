// How many of the project's accepted scenarios under any order `Moving` covers, and the statement along their runs: node seated/corpus.mjs <orders> [part of a path]
import * as X from './libmain.mjs';import {rng} from './models.mjs';import {watcher,show} from './watch.mjs';import {movingOf} from './moving.mjs';import {features,uncoveredLine} from './features.mjs';
const {js,K,A,T,L,W}=X,[,,orders='6',only]=process.argv;
const D=await import('../packages/differential/test/scenario-discovery.ts'),host=await import('../packages/temporal-host/dist/testing.js').catch(e=>{console.log('READING no script results:',String(e.message).slice(0,120));return null});
const w=watcher({frozen:{carried:'host'}},{moving:true,origin:{frozen:{carried:'host'}}}),rows=[],errors=new Map(),models=new Map();let refused=0,other=0,options=null;const fixed=[];let late=0;
for(const s of await D.discoverScenarios()){if(s.kind!=='scenario'||(only&&!s.relativePath.includes(only)))continue;
 try{const input=await D.scenarioKernelInput(s.relativePath,s.document.bpmn,s.document.profile);if(input.kind==='refused'){refused++;continue}
  const json=JSON.parse(JSON.stringify(input.program));if(json.options?.branchSchedule!=='orderInvariant'){other++;fixed.push([s.relativePath,json]);continue}options??=json.options;const d=K.decodeProgram(json);if(!d.ok){refused++;continue}if(K.admit(d.value)!==null){refused++;continue}
  const program=d.value,f=features(program),m=movingOf(program),paper=movingOf(program,'paper');w.label=s.relativePath.replace(/^scenarios\//,'');w.size=program.elements.length;w.on=!f.includes('compensation');
  const key=js(json.elements)+js(json.flows);models.set(key,(models.get(key)??0)+1);rows.push({at:w.label,key,f,covered:m.conflicts.length===0,paper:paper.conflicts.length===0,first:m.conflicts[0],n:m.conflicts.length,pairs:m.pairs.length,why:m.conflicts.length?uncoveredLine(program,m):null});
  const doc=host===null?JSON.parse(JSON.stringify(s.document)):host.withScriptResults(JSON.parse(JSON.stringify(json)),JSON.parse(JSON.stringify(s.document)),{timeoutMs:5000});
  for(let o=0;o<Number(orders);o++){if(performance.now()>380000){late++;break}const r=rng(o*97+5);r();X.R.runHostViewScheduled(json,JSON.parse(JSON.stringify(doc)),{tag:'choose',pick:n=>o===0?0:o===1?n-1:Math.floor(r()*n)%n})}
 }catch(e){const k=String(e.message).slice(0,140);errors.set(k,(errors.get(k)??0)+1)}}
// The scenarios of the other profiles, each model read under the options of an any-order scenario: a wider sample, for coverage alone.
const read=[];let unread=0;for(const [at,json] of options===null?[]:fixed){try{const d=K.decodeProgram({...json,options});if(!d.ok||K.admit(d.value)!==null){unread++;continue}const program=d.value,m=movingOf(program),paper=movingOf(program,'paper');
  read.push({at,f:features(program),covered:m.conflicts.length===0,paper:paper.conflicts.length===0,pairs:m.pairs.length,first:m.conflicts[0]})}catch(e){const k='read: '+String(e.message).slice(0,140);errors.set(k,(errors.get(k)??0)+1)}}
const count=(name,list)=>console.log('READING',name+':',list.filter(r=>r.covered).length,'of',list.length,'covered;',list.filter(r=>r.paper).length,'by the first reading');
count('all accepted scenarios under any order',rows);count('of these within the class (no compensation throw, no Inclusive join)',rows.filter(r=>!r.f.includes('compensation')&&!r.f.includes('inclusive join')));
const one=new Map();for(const r of rows)if(!one.has(r.key))one.set(r.key,r);count('DIFFERENT MODELS',[...one.values()]);const inside=r=>!r.f.includes('compensation')&&!r.f.includes('inclusive join');count('different models within the class',[...one.values()].filter(inside));
count('within the class with two units that may be under way together',rows.filter(r=>inside(r)&&r.pairs>0));count('different models within the class with two units that may be under way together',[...one.values()].filter(r=>inside(r)&&r.pairs>0));
{const set=rows.filter(r=>inside(r)&&r.pairs>0),kept=[...one.values()].filter(r=>inside(r)&&r.pairs>0);console.log('READING GATE G4 scenarios: covered',set.filter(r=>r.covered).length,'of',set.length,'| the same as different models',kept.filter(r=>r.covered).length,'of',kept.length);
 for(const r of kept.filter(r=>!r.covered))console.log('READING UNCOVERED scenarios',r.at,'and',set.filter(q=>q.key===r.key).length-1,'more of this model |',r.why.text)}
console.log('READING GATE G2 scenarios: claim 1 broken in',w.found.size,'ways, claim 2 in',w.origins.size,', claim 3 in',w.untold.size);
count('with two units that may be under way together',rows.filter(r=>r.pairs>0));
for(const q of ['split','join','inclusive join','compensation','parallel loop','parallel loop that joins','sequential loop','a Signal to two','boundary on a Sub-Process','call','event gateway','event sub-process'])count('with '+q,rows.filter(r=>r.f.includes(q)));
count('OTHER profiles read under any order, '+unread+' refused',read);count('OTHER, with two units that may be under way together',read.filter(r=>r.pairs>0));for(const r of read.filter(r=>!r.covered).slice(0,25))console.log('  OTHER not covered',r.at,'['+r.f+']',js(r.first));
console.log('READING different models',models.size,'| refused',refused,'under a fixed order',other,'errors',js([...errors]));
for(const r of rows.filter(r=>!r.covered))console.log('  not covered',r.at,'['+r.f+']',r.n+' of '+r.pairs,js(r.first));
console.log('READING scenarios not run to the end for lack of time',late);console.log('READING statement along the runs: states',w.states,'pairs',w.pairs,'due together',w.due);
console.log('READING violations of the statement\n'+show(w.found,20));console.log('READING due together though Moving does not say so\n'+show(w.untold,20));console.log('READING due together and in conflict by one step\n'+show(w.clash,20,160));console.log('READING new in a level without a step from what stood there\n'+show(w.origins,20,0));console.log('READING units that name no element',js([...w.skipped]));
