/** PROBE, never merged: a Message as a Workflow of its own, named by its identifier (rules 4 and 5). */
import { createHash } from "node:crypto";

import { WorkflowExecutionAlreadyStartedError, type Client } from "@temporalio/client";

import { canonicalJson } from "./canonical-json.js";

import { intakeQueue, searchQueue } from "./handler-queue.js";
import { commandWorkflowId, keyWorkflowId, noEffort, patience, stillTriedMs, wantSignal, type AsksBy, type CommandArgs, type CommandOutcome } from "./intake.js";
import type { runIntakeKey } from "./intake-workflows.js";
import { lookOf, populationPort } from "./population-port.js";
import type { JsonValue } from "./port.js";

/** What an identifier belongs to: the kind and the content of its command, whatever the order of the members. */
const contentOf = (command: JsonValue): string => createHash("sha256").update(`publish ${canonicalJson(command)}`).digest("base64url");
/** An identifier that belongs to another content (rule 5). */
export class ContentMismatch extends Error {}
/** Temporal may hold the command already, which then acts at some time: never "not accepted", but to be sent again under the same identifier, which brings its answer or has it accepted. */
export class Unsure extends Error {
  constructor(cause: unknown) { super("it is unknown whether it is accepted: send it again under the same identifier", { cause }); }
}

/** Opens the key's Workflow and puts the command in its line, in one request (rule 13). A command that stands there already keeps its place. */
export async function askForTurn(client: Pick<Client, "workflow">, taskQueue: string, population: string, key: string, command: string): Promise<void> {
  await client.workflow.signalWithStart("runIntakeKey", {
    workflowId: keyWorkflowId(population, key), taskQueue, signal: wantSignal, signalArgs: [command],
    args: [{ waiting: [] }] satisfies Parameters<typeof runIntakeKey>, workflowIdReusePolicy: "ALLOW_DUPLICATE", workflowIdConflictPolicy: "USE_EXISTING",
  });
}

/** Starts the command, or finds the one of this identifier, and says whether it still has to come into the line of its key. */
export async function startCommand(client: Client, population: string, engineQueue: string, command: JsonValue & { readonly commandId: string }, isCured = false): Promise<{ readonly workflowId: string; readonly turn: string | null }> {
  // Throws for a malformed one, before anything is started (rule 4).
  const { command: read } = populationPort.decodeCommand("publish", command);
  const look = lookOf(read);
  if (look === null) throw new TypeError("the probe takes a Message by its name");
  const workflowId = commandWorkflowId(population, command.commandId);
  const args: CommandArgs = { population, command: read, look, turn: look.key ?? null, ...isCured ? { search: searchQueue(engineQueue) } : {},
    // The trial's own: how its commands learn what an instance says, and whether they leave looks at the parts.
    ...process.env["INTAKE_BY"] === undefined ? {} : { asks: process.env["INTAKE_BY"] as AsksBy, leavesLooks: process.env["INTAKE_LEAVES"] === "1" },
    ...process.env["INTAKE_SILENCE_MS"] === undefined ? {} : { patience: { ...patience, silenceMs: Number(process.env["INTAKE_SILENCE_MS"]) } } };
  try {
    await client.workflow.start("runIntakeCommand", { workflowId, taskQueue: intakeQueue(engineQueue), args: [args], workflowIdReusePolicy: "REJECT_DUPLICATE", memo: { content: contentOf(command) } });
  } catch (error) {
    if (!(error instanceof WorkflowExecutionAlreadyStartedError)) throw error;
    // Temporal's own record answers, so this needs no Worker.
    const { memo, status } = await client.workflow.getHandle(workflowId).describe();
    if (memo?.["content"] !== contentOf(command)) throw new ContentMismatch(command.commandId);
    if (status.name !== "RUNNING") return { workflowId, turn: null };
  }
  return { workflowId, turn: args.turn };
}

/**
 * Accepts the command and answers the name of its Workflow; a repeat begins nothing. With a key it is accepted only once it stands in the line of that
 * key: were it left to the command's own step, one that is accepted later could come before it, since no order holds between the steps of two Workflows.
 */
export async function acceptMessage(client: Client, population: string, engineQueue: string, command: JsonValue & { readonly commandId: string }, isCured = false): Promise<string> {
  try {
    const { workflowId, turn } = await startCommand(client, population, engineQueue, command, isCured);
    // After the start, never before it: the key would find nobody of that name and go on. Also for a repeat, whose first request may have ended between the two.
    if (turn !== null) await askForTurn(client, intakeQueue(engineQueue), population, turn, workflowId);
    return workflowId;
  } catch (error) {
    // What was refused before anything was started is no secret.
    throw error instanceof ContentMismatch || error instanceof TypeError ? error : new Unsure(error);
  }
}

/** Accepts the command and waits for its outcome, for two minutes at most: then it is `pending`, not delivered yet and still being tried. A repeat hears the same outcome, also where this one is `unknown`. */
export async function sendMessage(client: Client, population: string, engineQueue: string, command: JsonValue & { readonly commandId: string }, isCured = false): Promise<CommandOutcome> {
  const says = (kind: string, code: string): CommandOutcome => ({ kind, code, effort: noEffort, turnMs: 0, findMs: 0, deliverMs: 0 });
  /** Without it the library would ask for the result for as long as the command runs, though nobody waits any more. */
  const isHeard = new AbortController();
  let clock: NodeJS.Timeout | undefined;
  try {
    const workflowId = await acceptMessage(client, population, engineQueue, command, isCured);
    const result = client.withAbortSignal(isHeard.signal, () => client.workflow.getHandle(workflowId).result() as Promise<CommandOutcome>);
    result.catch(() => undefined);
    return await Promise.race([result, new Promise<CommandOutcome>((resolve) => { clock = setTimeout(() => { resolve(says("pending", "still-tried")); }, stillTriedMs); })]);
  } catch (error) {
    if (error instanceof ContentMismatch) return says("refused", "command-content-mismatch");
    if (error instanceof Unsure) return says("unknown", "send-again");
    throw error;
  } finally {
    clearTimeout(clock);
    isHeard.abort();
  }
}
