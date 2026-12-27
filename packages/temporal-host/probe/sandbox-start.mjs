// The kernel and capacity work of a chain's start activation (`workflow-host.ts`, `args.kind === Start`), without the SDK, so
// every arm of `sandbox-factor.mjs` runs the same code. Texts are parsed here, in the caller's own realm, as a payload is.
import { canonicalBytes, eventBudget } from "../dist/capacity.js";
import { judgeCommitted } from "../dist/chain-candidate.js";
import { applyInput, historyBudget } from "../dist/host-machine.js";
import { kernelPort as port } from "../dist/kernel-port.js";
import { initialCursor, openLog } from "../dist/publication.js";

export function startPath(programText, startText, now) {
  const at = [now()];
  const wire = JSON.parse(programText);
  const program = port.decodeProgram(wire);
  if (port.admit(program) !== null) throw new Error("refused");
  const config = { scheduling: "external", effectStartToCloseMs: 60_000, historyEventBudget: null };
  eventBudget(historyBudget(port.requirements(program)), null);
  const frame = { port, program, programBytes: canonicalBytes(wire), config, population: null, run: 1 };
  const decoded = port.decodeStimulus(JSON.parse(startText));
  at.push(now());
  const applied = applyInput(port, program, null, decoded.input);
  if (!applied.committed) throw new Error(`not committed: ${applied.code}`);
  at.push(now());
  const judged = judgeCommitted(frame, openLog(initialCursor), decoded.commandId, applied.state, applied.view,
    () => ({ registeredAddresses: [], deliveries: [], emits: [], startOutcome: null }));
  at.push(now());
  // The scenario itself ends here with `host.capacity.publicationBatch`: the host refuses a start whose journal is this long.
  return { code: judged.committed ? null : judged.code, admitMs: at[1] - at[0], stepMs: at[2] - at[1], judgeMs: at[3] - at[2] };
}
