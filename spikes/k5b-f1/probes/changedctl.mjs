// Control for the changed-at-concurrency tally: it must flag the admitted root-ESP pair (Pack writes x, Z reads x) and
// must not flag the reviewer's BC pair (no co-offerer changes BC).
import {K,O,M,startI} from '../setup.mjs';
import {readFileSync} from 'node:fs';
const d='/private/tmp/claude-501/s/905839234664/scratchpad/a2/k5b-checker/spikes/k5b-f1/fixtures/';
for(const n of ['espNoHold','pair']){
 const p=O.programOf(JSON.parse(readFileSync(d+n+'.json','utf8')));
 M.model=n; const c0=M.changed.length;
 const v=O.everyOrder(p,[startI],5040);
 console.log(n,JSON.stringify({admit:K.admit(p),tier:v.tier,orders:v.orders,changed:M.changed.slice(c0)}));
}
