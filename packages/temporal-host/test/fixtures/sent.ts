/** What the hosted tests share to send something and to wait meanwhile for what it does, so that a sending that failed is told and not waited for in vain. */
import assert from "node:assert/strict";

import { PopulationStandsError, type PopulationClient } from "@bpmn-lean/temporal-host/client";

/** What `seen` shows of what `sending` does. A sending that fails first ends the test with its reason, in place of a wait for what cannot come. */
export const whileSending = <T>(sending: Promise<unknown>, seen: Promise<T>): Promise<T> => Promise.race([seen, sending.then(() => seen)]);

/**
 * Publishes the Message `command` and ends once the population has it. Its caller may hear that the population stands, or lose
 * the answer with a Worker that goes, while the population goes on with the Message, so a failure counts only where it holds none.
 */
export async function published(population: PopulationClient, command: Parameters<PopulationClient["command"]>[1]): Promise<void> {
  let answer: Awaited<ReturnType<PopulationClient["command"]>>;
  try {
    answer = await population.command("publish", command);
  } catch (error) {
    if (error instanceof PopulationStandsError) return;
    const held = await population.result(command.commandId).catch(() => null);
    if (held?.kind === "unknown") throw error;
    console.error(`whoever sent the Message ${command.commandId} lost its answer`, error);
    return;
  }
  assert.ok(!("refused" in answer), JSON.stringify(answer));
}
