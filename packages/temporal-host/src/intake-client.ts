/** PROBE, never merged: a Message as a Workflow of its own, named by its identifier (rules 4 and 5). */
import { WorkflowExecutionAlreadyStartedError, type Client } from "@temporalio/client";

import { intakeQueue, searchQueue } from "./handler-queue.js";
import { commandWorkflowId, type CommandArgs, type CommandOutcome } from "./intake.js";
import { lookOf, populationPort } from "./population-port.js";
import type { JsonValue } from "./port.js";

/** Starts the command, which is its acceptance, and answers the name of its Workflow; a repeat begins nothing. */
export async function acceptMessage(client: Client, population: string, engineQueue: string, command: JsonValue & { readonly commandId: string }, isCured = false): Promise<string> {
  // Throws for a malformed one, before anything is started (rule 4).
  const { command: read } = populationPort.decodeCommand("publish", command);
  const look = lookOf(read);
  if (look === null) throw new TypeError("the probe takes a Message by its name");
  const workflowId = commandWorkflowId(population, command.commandId);
  const args: CommandArgs = { population, command: read, look, turn: look.key ?? null, ...isCured ? { search: searchQueue(engineQueue) } : {} };
  try {
    await client.workflow.start("runIntakeCommand", { workflowId, taskQueue: intakeQueue(engineQueue), args: [args], workflowIdReusePolicy: "REJECT_DUPLICATE" });
  } catch (error) {
    if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
  }
  return workflowId;
}

/** Accepts the command and waits for its outcome; a repeat hears the same one. */
export async function sendMessage(client: Client, population: string, engineQueue: string, command: JsonValue & { readonly commandId: string }, isCured = false): Promise<CommandOutcome> {
  return await client.workflow.getHandle(await acceptMessage(client, population, engineQueue, command, isCured)).result() as CommandOutcome;
}
