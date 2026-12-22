// The F1 square's fixtures: the reviewer's two-writer pair (Pack writes y, Track writes z) and the changed-value control
// (Pack writes x, the name BC reads), standards options, with admission verdicts and every-order tiers.
import {K,H,W,O,startI,standard} from '../setup.mjs';
import {writeFileSync} from 'node:fs';
const {base,wired,start,end,gateway,flow,model,writer,activity,userWork,boundary}=H;
const dir=process.argv[2];
for(const [name,packs] of [['pair','y'],['changed','x']]){
 const [a,f]=writer('Pack',packs,'packed'), [b,g]=writer('Track','z','tracked'), trig=W.whenPresent('x');
 const seq=model([start('S'),gateway('F','parallel'),activity('C',userWork(),{boundaries:[boundary('BC',trig,{interrupting:false})]}),end('EB'),...a,...b,end('E1'),end('E2'),end('E3')],[flow('a','S','F'),flow('b','F','Pack'),flow('c','F','C'),flow('d','C','E1'),flow('e','Pack','E2'),flow('g','F','Track'),flow('h','Track','E3'),...f,...g,flow('bb','BC','EB')]);
 const j={...wired(O.declaringAll(seq(base()))),options:standard};
 const p=O.programOf(j);
 const withX={...startI,variables:[{name:'x',value:{kind:'string',value:'set'}}]};
 console.log(name,JSON.stringify({admit:K.admit(p),orders:O.everyOrder(p,[startI],3000),withX:O.everyOrder(p,[withX],3000)}));
 writeFileSync(dir+'/'+name+'.json',JSON.stringify(j));
}
