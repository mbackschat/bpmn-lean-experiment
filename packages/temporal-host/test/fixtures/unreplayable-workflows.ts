/**
 * The host's Workflows as a release would ship them that cannot replay some instances it finds, those a test names
 * `silent`, nor the ingress of a population so named, while it runs all others and the population's other Workflows. Their first
 * command is one the host never sends: SDK Core compares a command with its Event by kind and number alone, so a Timer would pass
 * for the Workflow's own first one.
 */
import { sleep, upsertMemo, workflowInfo } from "@temporalio/workflow";

import { runPopulationIngress as ingress, runProcess as run, type ProcessResult, type RunProcessArgs } from "@bpmn-lean/temporal-host/workflow";

export {
  runCommandRecord, runDeployment, runKeyShard, runRegistryShard, runSettledRecord, runTimerStartFiring,
} from "@bpmn-lean/temporal-host/workflow";

export async function runPopulationIngress(args: Parameters<typeof ingress>[0]): Promise<void> {
  if (args.population.includes("-silent-")) {
    upsertMemo({ unreplayable: true });
    await sleep("1 day");
  }
  return ingress(args);
}

export async function runProcess(args: RunProcessArgs): Promise<ProcessResult> {
  if (workflowInfo().workflowId.includes("-silent-")) {
    upsertMemo({ unreplayable: true });
    await sleep("1 day");
  }
  return run(args);
}
