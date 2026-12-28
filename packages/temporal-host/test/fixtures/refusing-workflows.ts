/** The process Workflow as a release would ship it whose admission refuses every program: today's host over a kernel that differs in that answer alone. */
import { kernelPort } from "../../dist/kernel-port.js";
import { populationPort } from "../../dist/population-port.js";
import { createRunProcess } from "../../dist/workflow-host.js";
import type { ProcessResult, RunProcessArgs } from "@bpmn-lean/temporal-host/workflow";

export const refusedCode = "trial.refused";

const run = createRunProcess({ ...kernelPort, admit: () => refusedCode }, populationPort);

export async function runProcess(args: RunProcessArgs): Promise<ProcessResult> {
  return run(args);
}
