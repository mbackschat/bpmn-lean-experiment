/** The process Workflow of a release with a fault: it throws whenever the step `Bad` is to run in its job. */
import { kernelPort } from "../../dist/kernel-port.js";
import { populationPort } from "../../dist/population-port.js";
import type { ProcessResult, ProgramVerdict, RunProcessArgs } from "../../dist/protocol.js";
import { createRunProcess } from "../../dist/workflow-host.js";

const run = createRunProcess({ ...kernelPort, timerInput: (timer, deadlineMs, atMs) => {
  if (timer.elementId === "Bad") throw new Error("a fault of this release");
  return kernelPort.timerInput(timer, deadlineMs, atMs);
} }, populationPort);

export async function runProcess(args: RunProcessArgs, verdict: ProgramVerdict): Promise<ProcessResult> {
  return run(args, verdict);
}
