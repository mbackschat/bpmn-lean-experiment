/**
 * The host's Workflows as a release would ship them that cannot replay some instances it finds, those a test names
 * `silent`, while it runs all others and the population's own Workflows. Their first command is one the host never sends:
 * SDK Core compares a command with its Event by kind and number alone, so a Timer would pass for the instance's own first one.
 */
import { sleep, upsertMemo, workflowInfo } from "@temporalio/workflow";

import { runProcess as run, type ProcessResult, type ProgramVerdict, type RunProcessArgs } from "@bpmn-lean/temporal-host/workflow";

export {
  runCommandRecord, runDeployment, runKeyShard, runPopulationIngress, runRegistryShard, runSettledRecord, runTimerStartFiring,
} from "@bpmn-lean/temporal-host/workflow";

export async function runProcess(args: RunProcessArgs, verdict: ProgramVerdict): Promise<ProcessResult> {
  if (workflowInfo().workflowId.includes("-silent-")) {
    upsertMemo({ unreplayable: true });
    await sleep("1 day");
  }
  return run(args, verdict);
}
