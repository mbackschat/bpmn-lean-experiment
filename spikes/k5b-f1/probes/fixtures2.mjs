// The admitted changed-value control: a root non-interrupting Conditional Event Sub-Process Z on x, a fork into Pack
// (writes x) and Track (writes z) beside a User Task. Pack's offer changes Z; Track's offer evaluates Z unchanged.
import {K,H,W,O,startI,standard} from '../setup.mjs';
import {writeFileSync} from 'node:fs';
const {base,wired,start,end,gateway,flow,model,writer,activity,userWork,scope,eventSubProcess,withEventSubProcessStart}=H;
const dir=process.argv[2];
for(const [name,packs,hold] of [['esp','x',true],['espY','y',true],['espNoHold','x',false]]){
 const [a,f]=writer('Pack',packs,'packed'), [b,g]=writer('Track','z','tracked');
 const els=[start('S'),gateway('F','parallel'),...(hold?[activity('C',userWork()),end('E1')]:[]),...a,...b,end('E2'),end('E3'),scope('Z',eventSubProcess(W.whenPresent('x'),false))];
 const fl=[flow('a','S','F'),...(hold?[flow('c','F','C'),flow('d','C','E1')]:[]),flow('b','F','Pack'),flow('e','Pack','E2'),flow('g','F','Track'),flow('h','Track','E3'),...f,...g];
 const j={...wired(O.declaringAll(withEventSubProcessStart(model(els,fl)(base()),'Z'))),options:standard};
 const p=O.programOf(j);
 console.log(name,JSON.stringify({admit:K.admit(p),orders:O.everyOrder(p,[startI],5040)}));
 writeFileSync(dir+'/'+name+'.json',JSON.stringify(j));
}
