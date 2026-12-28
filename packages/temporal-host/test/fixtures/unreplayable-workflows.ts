/**
 * The host's Workflows as a release would ship them whose instances begin otherwise than those that run: its Worker can
 * replay none of them, while the population's own Workflows go on.
 */
import { sleep } from "@temporalio/workflow";

import type { ProcessResult, RunProcessArgs } from "@bpmn-lean/temporal-host/workflow";

export {
  runCommandRecord, runDeployment, runKeyShard, runPopulationIngress, runRegistryShard, runSettledRecord, runTimerStartFiring,
} from "@bpmn-lean/temporal-host/workflow";

export async function runProcess(_args: RunProcessArgs): Promise<ProcessResult> {
  await sleep("1 day");
  throw new Error("an instance of this release never gets here");
}
