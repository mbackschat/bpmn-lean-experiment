/** The host's process Workflow as a release would ship it whose admission refuses nothing. A plain SDK Worker runs it. */
import { runProcess as run, type ProcessResult, type RunProcessArgs } from "@bpmn-lean/temporal-host/workflow";

export function runProcess(args: RunProcessArgs): Promise<ProcessResult> {
  return run(args, { refused: null });
}
