/** A command's verdict as Product 2 records it. */
import type { EngineCommandResult } from "@bpmn-lean/engine-api";

/** The kernel's outcome names (`failureName`, and `committed`). */
export type ProcessCommandOutcome = "committed" | "rolledBack" | "rejected" | "semanticFailure" | "unsupported";

/**
 * The kernel's verdict with its refusal code; the instance having ended before the command arrived, with its final
 * status (`null` when the ended instance's state could not be read); the address holding no instance the host can
 * describe (`processUnknown`), which proves neither that the command committed nor that the instance ended; or the
 * instance having no room for this submission of the command at that moment (`notTaken`), or none before a service that it
 * waits for answers (`waitsForService`).
 */
export type ProcessCommandResult =
  | Readonly<{ kind: "semantic"; commandId: string; outcome: ProcessCommandOutcome; code: string | null }>
  | Readonly<{
      kind: "processClosed";
      commandId: string;
      receipt: Readonly<{ processInstanceId: string; status: string | null }>;
    }>
  | Readonly<{ kind: "processUnknown"; commandId: string; processInstanceId: string }>
  | Readonly<{ kind: "notTaken"; commandId: string; code: string; waitsForService?: true }>;

const outcomes: ReadonlySet<string> = new Set<ProcessCommandOutcome>(
  ["committed", "rolledBack", "rejected", "semanticFailure", "unsupported"]);

export function processCommandResult(result: EngineCommandResult): ProcessCommandResult {
  if (result.kind !== "semantic") return result;
  return { ...result, outcome: commandOutcome(result.outcome) };
}

export function commandOutcome(outcome: string): ProcessCommandOutcome {
  if (!outcomes.has(outcome)) throw new TypeError(`unknown command outcome ${outcome}`);
  return outcome as ProcessCommandOutcome;
}
