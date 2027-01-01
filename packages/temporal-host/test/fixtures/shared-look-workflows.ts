/**
 * The engine's Workflows with one change in the instance: its Query for a Message's receivers also takes a list of Messages
 * that differ in their criteria alone, and answers with each receiver the place in the list of the Message it is for. A
 * question for one Message is answered as the engine answers it.
 */
import { kernelPort } from "../../dist/kernel-port.js";
import { populationPort } from "../../dist/population-port.js";
import type { ProcessResult, ProgramVerdict, RunProcessArgs } from "../../dist/protocol.js";
import { createRunProcess } from "../../dist/workflow-host.js";
import { listing } from "./shared-look-port.ts";

export {
  runCommandRecord, runDeployment, runKeyShard, runPopulationIngress, runRegistryShard, runSettledRecord, runTimerDriver, runTimerStartFiring,
} from "../../dist/workflows.js";

const run = createRunProcess(kernelPort, listing(populationPort));

export async function runProcess(args: RunProcessArgs, verdict: ProgramVerdict): Promise<ProcessResult> {
  return run(args, verdict);
}
