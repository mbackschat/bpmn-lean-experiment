// Each condition's planted violation, found on an accepted model: node merge-statement/plants.mjs
import {explore,conditions} from './statement.mjs';import {models as named} from './models.mjs';import {kinds} from './kinds.mjs';const models={...named,...kinds};
const on={start:['ends'],queue:['ends','conditional'],opened:['again','sequential','loopMergesInner','family975'],last:['ends','family975'],ascends:['ends','family975'],shared:['ends','again','sequential'],handlers:['compensationJoinsRun','compensationJoinsWrite'],twin:['gap1042','family1068'],
 taken:['twoRemovals','sequential'],withdrawn:['twoRemovals'],cleared:['twoRemovals'],barren:['nested','inclusive'],parts:['ends'],apart:['conditionalCatch','escalation','armed','again'],ordered:['twoRemovals','ends'],sameUnits:['escalation','armed'],sameOrder:['ends']};
let missed=0;{const m=models.stray(),v=explore(m,m.stimuli,6,{plant:'rest'}).violations;console.log('rest rule ',v.length?'its loss is found on stray '+v.length+' times':'NOT FOUND');if(!v.length)missed++}
for(const c of conditions){let found=null,clean=true;for(const n of on[c]??[]){const m=models[n]();if(m.refusals.length)throw Error(n+' is refused');
  if(explore(m,m.stimuli,6).violations.length)clean=false;const v=explore(m,m.stimuli,6,{plant:c}).violations.filter(v=>v.condition===c);if(v.length){found=[n,v.length];break}}
 console.log(c.padEnd(10),clean?'':'NOT CLEAN WITHOUT THE PLANT',found?'found on '+found[0]+' '+found[1]+' times':'NOT FOUND');if(!found||!clean)missed++}
if(missed)process.exitCode=1;
