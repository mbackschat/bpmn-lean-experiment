/**
 * The host's Workflows as a release would ship them that cannot replay some instances it finds, those a test names
 * `silent`, while it runs all others and the population's own Workflows.
 */
import { sleep, workflowInfo } from "@temporalio/workflow";

import { runProcess as run, type ProcessResult, type RunProcessArgs } from "@bpmn-lean/temporal-host/workflow";

export {
  runCommandRecord, runDeployment, runKeyShard, runPopulationIngress, runRegistryShard, runSettledRecord, runTimerStartFiring,
} from "@bpmn-lean/temporal-host/workflow";

export async function runProcess(args: RunProcessArgs): Promise<ProcessResult> {
  if (workflowInfo().workflowId.includes("-silent-")) await sleep("1 day");
  return run(args);
}
