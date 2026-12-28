/** Small Workflows that begin closed and are opened by a Signal, to show what the Temporal server and the SDK do with one. */
import { ApplicationFailure, condition, continueAsNew, defineQuery, defineSignal, defineUpdate, setHandler, workflowInfo } from "@temporalio/workflow";

export const open = defineSignal("open");
export const roll = defineSignal("roll");
/** Answers in which Run it was taken; a closed shell refuses it as `absent`. */
export const ask = defineUpdate<string, [string]>("ask");
export const look = defineQuery<{ readonly isOpen: boolean; readonly runId: string; readonly firstRunId: string }>("look");

/** `opensFirst`: whether the handler of the opening is set before those that need it. */
export interface ShellInput {
  readonly run: number;
  readonly opensFirst: boolean;
}

/** A Run after the first is open, since only an open one continues as new. */
export async function shell({ run, opensFirst }: ShellInput): Promise<never> {
  let isOpen = run > 1;
  let rolling = false;
  const opening = () => { setHandler(open, () => { isOpen = true; }); };
  if (opensFirst) opening();
  setHandler(look, () => ({ isOpen, runId: workflowInfo().runId, firstRunId: workflowInfo().firstExecutionRunId }));
  setHandler(ask, (name: string): string => `${name} in run ${String(run)}`, {
    validator: (_name: string) => { if (!isOpen) throw ApplicationFailure.nonRetryable("absent"); },
  });
  setHandler(roll, () => { rolling = true; });
  if (!opensFirst) opening();
  await condition(() => isOpen && rolling);
  return continueAsNew<typeof shell>({ run: run + 1, opensFirst });
}
