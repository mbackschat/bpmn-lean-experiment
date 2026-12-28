/** A Workflow under the type name of a process chain that does nothing but go on into another Run, to be listed. */
import { condition, continueAsNew } from "@temporalio/workflow";

/** Continues as new `rolls` times, then ends or, with `stays`, waits for good. */
export async function runProcess(rolls: number, stays: boolean): Promise<void> {
  if (rolls > 0) return await continueAsNew<typeof runProcess>(rolls - 1, stays);
  if (stays) await condition(() => false);
}
