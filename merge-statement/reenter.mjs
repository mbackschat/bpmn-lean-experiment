// A line leaves its Sub-Process by an Escalation, whose boundary leaves it standing, and enters the same Sub-Process again.
import * as X from './libmain.mjs';
const {H}=X,{start,activity,userWork,gateway,end,scope,mapping,flow,boundary,literalValue}=H;
const js=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
const rng=seed=>()=>{seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff};
const xor=(candidates,def)=>({exclusive:{candidates,default:def}}),is=(n,v)=>({simpleBoolean:{body:{stringEquals:{name:n,value:v}}}});
const w=(id,n,v,p=null)=>[scope(id,'embedded',{},{outputs:[mapping(n,literalValue({kind:'string',value:v}))]},p),start(id+'S',null,[],id),end(id+'E','none',id)];
export const build=(variant)=>{
 const esc={escalation:{payload:{code:null,codeVariable:null}}};
 const els=[start('S'),activity('U',userWork(),{}),gateway('M',xor(['M_Y'],null)),{...scope('Y','embedded',{},{boundaries:[boundary('B',H.escalationTrigger(),{interrupting:false})]})},
  start('YS',null,[],'Y'),gateway('K','parallel',{},'Y'),gateway('G',xor(['G_YX'],'G_YN'),{},'Y'),end('YX',variant.throw,'Y'),end('YN','none','Y'),gateway('W',xor(['W_H'],'W_YE'),{},'Y'),activity('H',userWork(),{},'Y'),end('YE','none','Y'),
  ...w('BW','z','no'),...w('T','v','t'),end('ET')];
 const f=[['S','U'],['U','M'],['M','Y'],['Y','T'],['YS','K'],['K','G'],['G','YX'],['G','YN'],['K','W'],['W','YE'],['W','H'],['H','YE'],['B','BW'],['BWS','BWE'],['BW','M'],['TS','TE'],['T','ET']]
  .map(([a,b])=>flow(a+'_'+b,a,b,a==='G'&&b==='YX'?is('z','yes'):a==='W'&&b==='H'?is('v','t'):null));
 const p=H.wired({...H.base(),variables:['v','z'],elements:els,flows:f});const d=X.K.decodeProgram(p);if(!d.ok)throw Error(js(d.refusal));
 const a=X.K.admitAll(d.value);return {program:d.value,refusals:a.refusals.concat(a.skipped)}};
const m=build({throw:{escalation:{payload:{code:'E1'}}}});
console.log(js(m.refusals).slice(0,1500)||'ADMITTED');
const begin={kind:'start',commandId:'s',instanceId:'I',variables:[{name:'z',value:{kind:'string',value:'yes'}}]};
const outs=new Map();for(let o=0;o<200;o++){const r=rng(o*97+5);r();const t=X.run(m.program,[begin,X.complete('U')],n=>o===0?0:Math.floor(r()*n)%n,()=>{},()=>{});const k=js([t.out,X.entries(t.state.openItems).map(([k])=>String(k.occurrence)),t.state?.variables,t.state.status]).slice(0,900);outs.set(k,(outs.get(k)??0)+1)}
console.log('results',outs.size);for(const [k,n] of outs)console.log(n,k.slice(0,700));
{const {A,C,W,T,L,N}=X,program=m.program,rd=A.readingOf(program),el=id=>T.programElement(program,id),k=el('K');
const u=C.holding(rd,program,k,N.sharedBy(program,k,k),L.sourceBlock(program,'K')?.[0]??null);console.log('shared',N.sharedBy(program,k,k),'sure',u.sure);
for(const t of ['G','W']){const c=C.heldWalk(rd,program,u,[W.toEnter(el(t))]);console.log(t,js(c.footprint),js(c.uses),c.taken.map(([v])=>v.tag+':'+(v.boundary?.id??T.elementHeader(v.element).id)).join(' '))}}
