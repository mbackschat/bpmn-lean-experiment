/**
 * The mark of a process chain: how long the history of its Run was at its last step, which each step writes into the chain's memo,
 * where the server's list of running Workflows shows it without a Worker. An instance's state follows from its history alone, so an
 * unmoved mark tells that nothing of the state changed, and no feature has to report its changes. What a server or a clock changes
 * without a step, as that an Activity waits for a Worker, it does not tell.
 *
 * The Workflow bundle takes this module as an interceptor (`worker.ts`), so the mark is written at one place for every step. That
 * interface of the SDK is marked experimental: `change-mark.test.ts` has the installed one replay a mark. It takes only types from
 * the host's other modules: one that both entries of the bundle use is hoisted into neither (`concatenateModules`; 2026-12-31).
 */
import { defaultPayloadConverter, workflowInfo, type ActivateInput, type ConcludeActivationInput, type WorkflowInterceptors } from "@temporalio/workflow";

import type { workflowType } from "./host-contract.js";
import type { changeMarkMember } from "./process-port.js";

type Job = NonNullable<ActivateInput["activation"]["jobs"]>[number];
type Command = ConcludeActivationInput["commands"][number];

const endsRun = ({ completeWorkflowExecution, failWorkflowExecution, cancelWorkflowExecution, continueAsNewWorkflowExecution }: Command): boolean =>
  completeWorkflowExecution != null || failWorkflowExecution != null || cancelWorkflowExecution != null || continueAsNewWorkflowExecution != null;

/**
 * Asked for each activation of one Run in turn: whether one of these jobs, which brought these commands, is a step that the chain goes
 * on from. Questions and refused Updates are none: they change nothing and leave no Event, which a mark would make of them. The last
 * step of a Run leaves none either, since only running ones are listed and the next Run writes its own.
 *
 * Nor does anything after it. One Workflow Task may take several activations: a withdrawn Activity is answered by another one in the same
 * task, also when the Run ended with the withdrawal. SDK Core puts the end last within one activation only (1.27.0, `managed_run.rs`,
 * `preprocess_command_sequence`), and the server refuses the whole task for a command behind it, again and again.
 */
export function stepsOfRun(): (jobs: readonly Job[], commands: readonly Command[]) => boolean {
  let over = false;
  return (jobs, commands) => {
    over ||= commands.some(endsRun);
    return !over && (jobs.some(({ queryWorkflow, doUpdate }) => queryWorkflow == null && doUpdate == null) ||
      commands.some(({ respondToQuery, updateResponse }) => respondToQuery == null && updateResponse?.rejected == null));
  };
}

/** What the SDK calls once for each Run, whatever its Workflow; only a process chain has a mark. */
export function interceptors(): WorkflowInterceptors {
  if (workflowInfo().workflowType !== ("runProcess" satisfies typeof workflowType)) return {};
  const isStep = stepsOfRun();
  const jobs: Job[] = [];
  return { internals: [{
    activate: (input, next) => {
      // Copied before the SDK takes the first one out.
      jobs.push(...input.activation.jobs ?? []);
      next(input);
    },
    concludeActivation: (input, next) => {
      const { commands } = next(input);
      if (!isStep(jobs.splice(0), commands)) return { commands };
      const fields = { ["changeMark" satisfies typeof changeMarkMember]: defaultPayloadConverter.toPayload(workflowInfo().historyLength) };
      return { commands: [...commands, { modifyWorkflowProperties: { upsertedMemo: { fields } } }] };
    },
  }] };
}
