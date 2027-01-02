import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodePublicFormValue } from "./work-task-form-decoders.js";
import { decodePublicWorkTaskId, requireWireString } from "./work-task-snapshot-decoders.js";
import type { PublicFormValue, PublicWorkTaskId } from "./work-tasks.js";

/** Completes a task that has no form of either kind; the server refuses it for a task with one. */
export type WorkCompletionRequestWithoutEntries = DeepReadonly<{
  taskId: PublicWorkTaskId;
  expectedClaimGeneration: number;
  submittedValues: [];
  /**
   * The `version` of the values that the person was told the completion takes over. Where they are others by now, nothing
   * is completed. A caller that read no detail leaves it out, and nothing is compared.
   */
  shownVersion?: string;
}>;

/** One value that a completion without entries takes from the variable `from` and writes to `to`, replacing what is there. */
export type PublicTakenOverValue = DeepReadonly<{
  from: string;
  value: PublicFormValue;
  to: string;
  /** `absent` where `to` holds nothing yet; `unsupported` also where nobody can tell what it holds. */
  replaced: PublicFormValue;
}>;

/** What a person must know of a task without a form before completing it. */
export type PublicEmptyCompletion =
  /** The process model expects values, as by a Data Output, and nothing can stand in for them: the engine always refuses the completion. */
  | DeepReadonly<{ kind: "refused" }>
  /** The variables of these names would stand in, and are not there: the engine refuses the completion until another step has stored them. */
  | DeepReadonly<{ kind: "missing"; names: [string, ...string[]] }>
  /**
   * `computed` names the variables that the process model computes from such values. `copiedNowhere` names the variables that the engine
   * needs as well and that go nowhere, since another output of the task writes their targets. Not all three lists are empty.
   */
  | DeepReadonly<{ kind: "takesOver"; values: PublicTakenOverValue[]; computed: string[]; copiedNowhere: string[]; version: string }>
  /** The platform does not have the file of the called process that the task names, which may give the task a form. */
  | DeepReadonly<{ kind: "calledVersionUnknown" }>
  /** Nobody can tell which of the others holds, or whether the task simply asks for nothing. */
  | DeepReadonly<{ kind: "notKnown" }>;

/** The request without entries that `value` is, `null` where it submits something. */
export function decodeRequestWithoutEntries(value: object): WorkCompletionRequestWithoutEntries | null {
  const submittedValues = readOwn(value, "submittedValues");
  if (!Array.isArray(submittedValues) || submittedValues.length !== 0) return null;
  const hasShown = Object.hasOwn(value, "shownVersion");
  requireExactKeys(value, "Work completion request", ["expectedClaimGeneration", "submittedValues", "taskId", ...(hasShown ? ["shownVersion"] : [])]);
  return {
    taskId: decodePublicWorkTaskId(readOwn(value, "taskId"), "Work completion request.taskId"),
    expectedClaimGeneration: requirePositiveSafeInteger(readOwn(value, "expectedClaimGeneration"), "Work completion request.expectedClaimGeneration"),
    submittedValues: [],
    ...(hasShown ? { shownVersion: requireWireString(readOwn(value, "shownVersion"), "Work completion request.shownVersion", false) } : {}),
  };
}

export function decodePublicEmptyCompletion(value: unknown): PublicEmptyCompletion {
  const label = "Work task detail.emptyCompletion";
  requireObject(value, label);
  const kind = readOwn(value, "kind");
  switch (kind) {
    case "refused":
    case "calledVersionUnknown":
    case "notKnown":
      requireExactKeys(value, label, ["kind"]);
      return { kind };
    case "missing": {
      requireExactKeys(value, label, ["kind", "names"]);
      const [first, ...others] = decodeNames(readOwn(value, "names"), `${label}.names`);
      if (first === undefined) throw new TypeError(`${label}.names must not be empty`);
      return { kind, names: [first, ...others] };
    }
    case "takesOver": {
      requireExactKeys(value, label, ["computed", "copiedNowhere", "kind", "values", "version"]);
      const values = readOwn(value, "values");
      if (!Array.isArray(values)) throw new TypeError(`${label}.values must be a list`);
      const computed = decodeNames(readOwn(value, "computed"), `${label}.computed`);
      const copiedNowhere = decodeNames(readOwn(value, "copiedNowhere"), `${label}.copiedNowhere`);
      if (values.length + computed.length + copiedNowhere.length === 0) throw new TypeError(`${label} must name a value`);
      return { kind, values: values.map(decodeTakenOverValue), computed, copiedNowhere, version: requireWireString(readOwn(value, "version"), `${label}.version`, false) };
    }
    default:
      throw new TypeError(`${label}.kind is not known`);
  }
}

function decodeNames(value: unknown, label: string): string[] {
  if (!Array.isArray(value)) throw new TypeError(`${label} must be a list`);
  return value.map((name, index) => requireWireString(name, `${label}[${String(index)}]`, false));
}

function decodeTakenOverValue(value: unknown, index: number): PublicTakenOverValue {
  const label = `Work task detail.emptyCompletion.values[${String(index)}]`;
  requireObject(value, label);
  requireExactKeys(value, label, ["from", "replaced", "to", "value"]);
  return {
    from: requireWireString(readOwn(value, "from"), `${label}.from`, false),
    value: decodePublicFormValue(readOwn(value, "value"), `${label}.value`),
    to: requireWireString(readOwn(value, "to"), `${label}.to`, false),
    replaced: decodePublicFormValue(readOwn(value, "replaced"), `${label}.replaced`),
  };
}
