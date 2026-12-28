/**
 * The variables of a running instance, written or removed from outside its model. The step a command names only says where
 * the search for a name begins: the engine takes every such change as coming from outside, also when the person who works
 * on the step sends it, so it gives no order of undoing, not even where the value is a draft of that step's own work. A
 * value that must order the undoing is reported by completing the task with it before its reader runs (CIB-EXT-0079).
 */
import { requireWireString, snapshotValue, type EngineBinding, type EngineOccurrenceId, type JsonValue } from "./common.js";
import type { EngineHost } from "./host.js";
import { requireOccurrence, submitCommand, type EngineCommandResult } from "./process-observation.js";
import { parseEngineProcessLocator, type EngineProcessLocator } from "./process-locator.js";

/**
 * Where a variable command starts: an open wait or an open Sub-Process, also one of a called instance, or a running
 * instance, the started one or one it called. An instance's command acts at its top level alone: an inner variable of the
 * same name is untouched, and a called instance's caller is never reached.
 */
export type EngineVariableSubject = Readonly<{ occurrence: EngineOccurrenceId }> | Readonly<{ processInstanceId: string }>;

export type EngineVariableCommandRequest = Readonly<{
  host: EngineHost;
  locator: EngineProcessLocator;
  hostingProcessInstanceId: string;
  commandId: string;
  subject: EngineVariableSubject;
  /**
   * CIB's `…Local` forms, which never search outward. At an instance they are the same as the others. At a step the kernel
   * refuses them (CIB-LIM-0214): `unsupported variable-local`, and `variable-local-without-scope` where the step has no
   * scope of its own (CIB-LIM-0099).
   */
  local?: boolean;
}>;

export type EngineSetVariablesRequest = EngineVariableCommandRequest & Readonly<{ values: readonly EngineBinding[] }>;
export type EngineRemoveVariablesRequest = EngineVariableCommandRequest & Readonly<{ names: readonly string[] }>;

/**
 * Writes each value where the search from the subject outward first finds its name, else at the top level of the
 * subject's instance, all of them or none. `values` are in ascending order of their names, each once, as the kernel
 * reads every list of values. A step that has already read a variable keeps the old value, one that reads it later gets
 * the new one, and a Conditional Event the write makes true fires with it. Repeats and `sendBeforeEpochMs` are
 * `submitCommand`'s.
 */
export function setEngineProcessVariables(request: EngineSetVariablesRequest, sendBeforeEpochMs: number): Promise<EngineCommandResult> {
  const values = request.values.map((binding) => ({
    name: requireWireString(binding.name, "values.name"),
    value: snapshotValue(binding.value, "values.value"),
  }));
  return submit(request, { kind: "setVariables", values: values as unknown as JsonValue }, sendBeforeEpochMs);
}

/** Removes each name where the search from the subject outward first finds it; a name found nowhere is no error. */
export function removeEngineProcessVariables(request: EngineRemoveVariablesRequest, sendBeforeEpochMs: number): Promise<EngineCommandResult> {
  const names = request.names.map((name) => requireWireString(name, "names"));
  return submit(request, { kind: "removeVariables", names }, sendBeforeEpochMs);
}

function submit(request: EngineVariableCommandRequest, action: Readonly<Record<string, JsonValue>>, sendBeforeEpochMs: number): Promise<EngineCommandResult> {
  const { subject } = request;
  const addressed: Readonly<Record<string, JsonValue>> = "occurrence" in subject
    ? { occurrence: requireOccurrence(subject.occurrence, "subject.occurrence") }
    : { processInstanceId: requireWireString(subject.processInstanceId, "subject.processInstanceId") };
  return submitCommand(request.host, parseEngineProcessLocator(request.locator), request.hostingProcessInstanceId, {
    kind: "command",
    commandId: requireWireString(request.commandId, "commandId"),
    ...addressed,
    // Left out where it is false, so that both ways to say so are one input.
    action: request.local === true ? { ...action, local: true } : action,
  }, sendBeforeEpochMs);
}
