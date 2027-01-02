/** PROBE, never merged: a Message as a Workflow of its own, named by its identifier (rules 4 and 5). */
import { createHash } from "node:crypto";

import { WorkflowExecutionAlreadyStartedError, type Client } from "@temporalio/client";

import { canonicalJson } from "./canonical-json.js";

import { intakeQueue, searchQueue } from "./handler-queue.js";
import { commandWorkflowId, noEffort, patience, type CommandArgs, type CommandOutcome } from "./intake.js";
import { lookOf, populationPort } from "./population-port.js";
import type { JsonValue } from "./port.js";

/** What an identifier belongs to: the kind and the content of its command, whatever the order of the members. */
const contentOf = (command: JsonValue): string => createHash("sha256").update(`publish ${canonicalJson(command)}`).digest("base64url");
/** An identifier that belongs to another content (rule 5). */
export class ContentMismatch extends Error {}

/** Starts the command, which is its acceptance, and answers the name of its Workflow; a repeat begins nothing. */
export async function acceptMessage(client: Client, population: string, engineQueue: string, command: JsonValue & { readonly commandId: string }, isCured = false): Promise<string> {
  // Throws for a malformed one, before anything is started (rule 4).
  const { command: read } = populationPort.decodeCommand("publish", command);
  const look = lookOf(read);
  if (look === null) throw new TypeError("the probe takes a Message by its name");
  const workflowId = commandWorkflowId(population, command.commandId);
  const args: CommandArgs = { population, command: read, look, turn: look.key ?? null, ...isCured ? { search: searchQueue(engineQueue) } : {},
    ...process.env["INTAKE_SILENCE_MS"] === undefined ? {} : { patience: { ...patience, silenceMs: Number(process.env["INTAKE_SILENCE_MS"]) } } };
  try {
    await client.workflow.start("runIntakeCommand", { workflowId, taskQueue: intakeQueue(engineQueue), args: [args], workflowIdReusePolicy: "REJECT_DUPLICATE", memo: { content: contentOf(command) } });
  } catch (error) {
    if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
    // Temporal's own record answers, so this needs no Worker.
    if ((await client.workflow.getHandle(workflowId).describe()).memo?.["content"] !== contentOf(command)) throw new ContentMismatch(command.commandId);
  }
  return workflowId;
}

/** Accepts the command and waits for its outcome; a repeat hears the same one. */
export async function sendMessage(client: Client, population: string, engineQueue: string, command: JsonValue & { readonly commandId: string }, isCured = false): Promise<CommandOutcome> {
  try {
    return await client.workflow.getHandle(await acceptMessage(client, population, engineQueue, command, isCured)).result() as CommandOutcome;
  } catch (error) {
    if (error instanceof ContentMismatch) return { kind: "refused", code: "command-content-mismatch", effort: noEffort, turnMs: 0, findMs: 0, deliverMs: 0 };
    throw error;
  }
}
