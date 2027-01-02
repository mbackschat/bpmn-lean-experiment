/**
 * The host's Workflows as a release would ship them that cannot replay some instances it finds, those a test names
 * `silent`, nor the ingress of a population so named, while it runs all others and the population's other Workflows. Their first
 * command is one the host never sends: SDK Core compares a command with its Event by kind and number alone, so a Timer would pass
 * for the Workflow's own first one, and a change of the memo for the mark of its first step. A deployment gets nothing but Queries, whose replay ends with its last Task and compares no
 * command with an Event, so one of a population named `mute` fails outright. Nor does it get an instance of a population named
 * `unstartable` through its first step.
 */
import { getExternalWorkflowHandle, sleep, workflowInfo } from "@temporalio/workflow";

import { runDeployment as deployment, runPopulationIngress as ingress, runProcess as run, type ProcessResult, type ProgramVerdict, type RunProcessArgs } from "@bpmn-lean/temporal-host/workflow";

export {
  runCommandRecord, runKeyShard, runRegistryShard, runSettledRecord, runTimerDriver, runTimerStartFiring,
} from "@bpmn-lean/temporal-host/workflow";

async function unlikeTheHost(): Promise<void> {
  void getExternalWorkflowHandle("nobody").signal("nothing").catch(() => undefined);
  await sleep("1 day");
}

export async function runDeployment(args: Parameters<typeof deployment>[0]): Promise<void> {
  if (args.population.includes("-mute-")) throw new Error("this release cannot run the deployment");
  return deployment(args);
}

export async function runPopulationIngress(args: Parameters<typeof ingress>[0]): Promise<void> {
  if (args.population.includes("-silent-")) {
    await unlikeTheHost();
  }
  return ingress(args);
}

export async function runProcess(args: RunProcessArgs, verdict: ProgramVerdict): Promise<ProcessResult> {
  if (args.population?.population.includes("-unstartable-") === true) throw new Error("this release cannot begin the instance");
  if (workflowInfo().workflowId.includes("-silent-")) {
    await unlikeTheHost();
  }
  return run(args, verdict);
}
