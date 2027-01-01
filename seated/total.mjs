// Reads the saved log of the run and says which parts of the gate hold: node seated/total.mjs <log>
import {readFileSync} from 'node:fs';
const sources=['family','cycle','gap','wide','generated','rounds','opened','contested','standing','occurrences','results','merges','rests','exits','instances'];
// The log holds every line twice, once as it was written and once at the end of its part.
const lines=[...new Set(readFileSync(process.argv[2],'utf8').split(/\r?\n/).filter(l=>l.includes('READING ')).map(l=>l.slice(l.indexOf('READING ')+8)))];
const of=(start)=>lines.filter(l=>l.startsWith(start)),numbers=l=>[...l.matchAll(/(?<![\w])\d+/g)].map(([n])=>Number(n)),at=(what,s)=>of(what+' '+s+':')[0]?.slice((what+' '+s+':').length);
const say=(name,ok,text)=>console.log((ok===null?'UNREAD':ok?'PASSED':'FAILED')+' '+name+': '+text);
const gone=what=>sources.filter(s=>at(what,s)===undefined);
{const miss=gone('GATE G1'),bad=sources.filter(s=>numbers(at('GATE G1',s)??'0')[0]>0);say('G1 two results',bad.length?false:miss.length?null:true,'with two results: '+(bad.join(', ')||'none')+'; no line from: '+(miss.join(', ')||'none'))}
{const names=[...sources,'scenarios','named models'],claims=s=>{const l=at('GATE G2',s);return l===undefined?null:['claim 1 broken in','claim 2 in','claim 3 in'].map(c=>Number(l.split(c)[1].trim().split(/\D/)[0]))};
 const miss=names.filter(s=>claims(s)===null),bad=names.filter(s=>claims(s)?.some(n=>n>0));say('G2 claims 1, 2, 3',bad.length?false:miss.length?null:true,'broken: '+(bad.map(s=>s+' '+claims(s).join('/')).join(', ')||'none')+'; no line from: '+(miss.join(', ')||'none'))}
{const l=of('GATE G3')[0];say('G3 planted faults',l===undefined?null:l.includes('every planted fault was found'),l??'no line')}
{let covered=0,all=0;for(const s of sources){const l=at('GATE G4 set',s);if(l===undefined)continue;const [c,a]=numbers(l);covered+=c;all+=a;console.log('       '+s+' '+c+' of '+a+(l.includes('FEWER')?' (fewer than asked)':''))}
 const miss=gone('GATE G4 set');say('G4a fresh set',miss.length?null:covered>=0.9*all,covered+' of '+all+' = '+(100*covered/all).toFixed(1)+' %; no line from: '+(miss.join(', ')||'none'))}
{const l=at('GATE G4','scenarios');if(l===undefined)say('G4b scenarios',null,'no line');else{const [c,a]=numbers(l);say('G4b scenarios',c>=0.9*a,c+' of '+a+' = '+(100*c/a).toFixed(1)+' %')}}
{const named=of('UNCOVERED'),bad=named.filter(l=>l.includes('ORDINARY'));say('G5 ordinary causes',bad.length?false:named.length||of('GATE G4').length?true:null,bad.length+' of '+named.length+' uncovered models have one');
 const why=new Map();for(const l of named)for(const c of new Set([...l.matchAll(/(?<=x flow\.\w+: )[^;|]+/g)].map(([t])=>t.trim())))why.set(c,(why.get(c)??0)+1);for(const [c,n] of [...why].sort((a,b)=>b[1]-a[1]))console.log('       '+n+' models: '+c)}
const broken=lines.filter(l=>/CUT OFF|FAILED|DID NOT RUN/.test(l));console.log(broken.length?'PARTS THAT DID NOT END WELL\n  '+broken.slice(0,20).join('\n  '):'every part ended well');
