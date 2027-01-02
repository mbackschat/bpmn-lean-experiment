/** The process Workflow with short loans of three seconds, so that a hosted test sees slots come back. */
import { loanTerms } from "../../dist/effect-slots.js";
import { kernelPort } from "../../dist/kernel-port.js";
import { populationPort } from "../../dist/population-port.js";
import type { ProcessResult, ProgramVerdict, RunProcessArgs } from "../../dist/protocol.js";
import { createRunProcess } from "../../dist/workflow-host.js";

const run = createRunProcess(kernelPort, populationPort, { ...loanTerms, shortMs: 3_000 });

export async function runProcess(args: RunProcessArgs, verdict: ProgramVerdict): Promise<ProcessResult> {
  return run(args, verdict);
}
