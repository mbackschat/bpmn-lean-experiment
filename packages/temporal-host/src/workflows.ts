/**
 * The Workflow bundle's entry: Temporal registers every exported function as a Workflow type, so this module exports
 * exactly the process Workflow, under `protocol.workflowType`, the population ingress, under
 * `populationIngressWorkflowType`, the deployment Workflow, under `deploymentWorkflowType`, a registry shard, under
 * `registryShardWorkflowType`, a key shard, under `keyShardWorkflowType`, a command's record, under
 * `commandRecordWorkflowType`, the record of a settled hand-off, under `settledRecordWorkflowType`, a Timer start's firing Workflow, under
 * `timerFiringWorkflowType`, and a Timer start's driver, under `timerDriverWorkflowType`.
 */
import { kernelPort } from "./kernel-port.js";
import type {
  CommandAnswer, CommandRecordArgs, DeploymentArgs, KeyShardArgs, PopulationIngressArgs, RegistryShardArgs, SettledRecordArgs,
  TimerDriverArgs, TimerFiringArgs,
} from "./population-contract.js";
import { createRunDeployment, createRunKeyShard, createRunPopulationIngress, createRunRegistryShard } from "./population-ingress.js";
import { populationPort } from "./population-port.js";
import type { ProcessResult, ProgramVerdict, RunProcessArgs } from "./protocol.js";
import type { TimerDriverView } from "./timer-driver.js";
import { driveTimer } from "./timer-driving.js";
import { fireTimerStart } from "./timer-firing.js";
import { createRunProcess } from "./workflow-host.js";

const run = createRunProcess(kernelPort, populationPort);
const populationIngress = createRunPopulationIngress(kernelPort, populationPort);
const deployment = createRunDeployment(kernelPort, populationPort);
const registryShard = createRunRegistryShard();
const keyShard = createRunKeyShard();

export async function runPopulationIngress(args: PopulationIngressArgs): Promise<void> {
  return populationIngress(args);
}

export async function runDeployment(args: DeploymentArgs): Promise<void> {
  return deployment(args);
}

export async function runRegistryShard(args: RegistryShardArgs): Promise<void> {
  return registryShard(args);
}

export async function runKeyShard(args: KeyShardArgs): Promise<void> {
  return keyShard(args);
}

/** It does nothing and ends in its first Workflow Task: what it keeps is its input, and it keeps it closed as well. */
export async function runCommandRecord(_args: CommandRecordArgs): Promise<void> {}

/** Holds its argument for as long as Temporal retains it (`settledRecordWorkflowType`). */
export async function runSettledRecord(_args: SettledRecordArgs): Promise<void> {}

export async function runTimerStartFiring(args: TimerFiringArgs): Promise<CommandAnswer> {
  return fireTimerStart(args);
}

export async function runTimerDriver(args: TimerDriverArgs): Promise<TimerDriverView> {
  return driveTimer(args);
}

/** Whoever starts it sends `args` alone: the Worker adds the verdict (`ProgramVerdict`). */
export async function runProcess(args: RunProcessArgs, verdict: ProgramVerdict): Promise<ProcessResult> {
  return run(args, verdict);
}

export { runTrialFeeds, runTrialFills, runTrialLives, runTrialReceiver, runTrialSender, runTrialTells, runTrialThrows, runTrialUntrue } from "./intake-trial-workflows.js";
export { runIntakeCommand, runIntakeKey, runIntakePart, runIntakeRoom } from "./intake-workflows.js";
export type { ProcessResult, ProgramVerdict, RunProcessArgs } from "./protocol.js";
