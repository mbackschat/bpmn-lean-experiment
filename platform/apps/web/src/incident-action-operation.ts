import {
  decodeIncidentActionRequest,
} from "@bpmn-lean/platform-contracts";
import type {
  IncidentActionRequest,
  IncidentActionResult,
} from "@bpmn-lean/platform-contracts";

import { IncidentOperationsApiError } from "./incident-operations-api.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";

export const IncidentActionView = {
  Committed: "committed",
  Indeterminate: "indeterminate",
  RejectedCurrent: "rejectedCurrent",
  RejectedNoLongerCurrent: "rejectedNoLongerCurrent",
} as const;

export type IncidentActionView =
  typeof IncidentActionView[keyof typeof IncidentActionView];

type IncidentActionRetained = Readonly<{
  actionId: string;
  interaction: IncidentActionRequest;
}>;

/** The server's answer that it neither stored nor sent anything for this action. */
export type IncidentActionRefusal = IncidentActionRetained & Readonly<{
  state: "refused";
  code: IncidentOperationsApiError["code"];
  reason: string;
}>;

/** Owns one retry-safe action identity until the server gives a terminal disposition or refuses its first submission. */
export class IncidentActionOperation {
  readonly #api: Pick<IncidentOperationsApi, "submitAction">;
  #retained: IncidentActionRetained | null = null;
  #submittedBefore = false;

  constructor(api: Pick<IncidentOperationsApi, "submitAction">) {
    this.#api = api;
  }

  get hasRetainedAction(): boolean {
    return this.#retained !== null;
  }

  begin(actionId: string, interaction: IncidentActionRequest): IncidentActionRetained {
    if (this.#retained !== null) {
      throw new Error("An incident action is already pending");
    }
    if (actionId.length === 0) throw new TypeError("actionId must be nonempty");
    const exact = deepFreeze(decodeIncidentActionRequest(structuredClone(interaction)));
    this.#retained = Object.freeze({ actionId, interaction: exact });
    this.#submittedBefore = false;
    return this.#retained;
  }

  /**
   * Submits the retained action and throws while its outcome is uncertain.
   * Only a first submission can be refused: a refused repeat says nothing about the earlier one,
   * which the server may still be reading or may have stored for another actor.
   */
  async submit(): Promise<IncidentActionResult | IncidentActionRefusal> {
    const retained = this.#retained;
    if (retained === null) throw new Error("No incident action is pending");
    const repeated = this.#submittedBefore;
    this.#submittedBefore = true;
    let result: IncidentActionResult;
    try {
      result = await this.#api.submitAction(
        retained.actionId,
        retained.interaction,
      );
    } catch (cause: unknown) {
      if (
        repeated ||
        !(cause instanceof IncidentOperationsApiError) ||
        !refusesBeforeStoring(cause.code)
      ) throw cause;
      this.#retained = null;
      return { ...retained, state: "refused", code: cause.code, reason: cause.message };
    }
    if (result.state === "committed" || result.state === "rejected") {
      this.#retained = null;
    }
    return result;
  }
}

function refusesBeforeStoring(code: IncidentOperationsApiError["code"]): boolean {
  switch (code) {
    case "invalidRequest":
    case "methodNotAllowed":
    case "unsupportedMediaType":
    case "payloadTooLarge":
    case "conflict":
    case "forbidden":
      return true;
    case "notFound":
    case "incidentSnapshotUnavailable":
    case "internalFailure":
      return false;
  }
}

export function refusedIncidentActionMessage(refusal: IncidentActionRefusal): string {
  return `${incidentActionLabel(refusal.interaction.kind)} was refused and nothing was sent to the Process. ${refusal.reason} ${refusalAdvice(refusal.code)}`;
}

function refusalAdvice(code: IncidentActionRefusal["code"]): string {
  switch (code) {
    case "conflict":
      return "The incident may have changed: check its current details before you choose an action again.";
    case "forbidden":
      return "Ask someone who may operate this incident.";
    default:
      return "Reload the page before you choose an action again.";
  }
}

export function incidentActionLabel(kind: IncidentActionRequest["kind"]): string {
  switch (kind) {
    case "retryIncident":
      return "Retry";
    case "cancelIncidentProcess":
      return "Cancel Process";
  }
}

export function incidentActionView(
  result: IncidentActionResult,
  incidentStillPublished: boolean,
): IncidentActionView {
  switch (result.state) {
    case "committed":
      return IncidentActionView.Committed;
    case "indeterminate":
      return IncidentActionView.Indeterminate;
    case "rejected":
      return result.engineResult.kind === "processClosed" || !incidentStillPublished
        ? IncidentActionView.RejectedNoLongerCurrent
        : IncidentActionView.RejectedCurrent;
  }
}

export function retainedIncidentActionLabel(
  kind: IncidentActionRequest["kind"],
): string {
  switch (kind) {
    case "retryIncident":
      return "Submit Retry again";
    case "cancelIncidentProcess":
      return "Submit Cancel Process again";
  }
}

function deepFreeze<Value>(value: Value): Value {
  if (value !== null && typeof value === "object") {
    Object.freeze(value);
    for (const child of Object.values(value)) deepFreeze(child);
  }
  return value;
}
