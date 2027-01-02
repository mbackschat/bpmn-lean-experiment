import {
  decodeIncidentActionRequest,
  incidentAuditSubjectParts,
} from "@bpmn-lean/platform-contracts";
import type {
  IncidentActionRequest,
  IncidentActionResult,
  IncidentAuditActionKind,
  IncidentAuditOutcome,
  IncidentAuditSubject,
  PublicEffectOccurrenceId,
  PublicIncident,
} from "@bpmn-lean/platform-contracts";

import { IncidentOperationsApiError } from "./incident-operations-api.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { NotAdmittedError } from "./page-person.ts";
import { refusesSubmission, submitOnce } from "./submission-refusal.ts";

export const IncidentActionView = {
  Committed: "committed",
  Indeterminate: "indeterminate",
  RejectedCurrent: "rejectedCurrent",
  RejectedNoLongerCurrent: "rejectedNoLongerCurrent",
  OutcomeUnknown: "outcomeUnknown",
  OutcomeUnknownNoLongerCurrent: "outcomeUnknownNoLongerCurrent",
} as const;

export type IncidentActionView =
  typeof IncidentActionView[keyof typeof IncidentActionView];

type IncidentActionRetained = Readonly<{
  actionId: string;
  interaction: IncidentActionRequest;
}>;

/** The server's answer that this submission sent nothing. */
export type IncidentActionRefusal = IncidentActionRetained & Readonly<{
  state: "refused";
  /** `null` where the platform took nothing because of who is signed in. */
  code: IncidentOperationsApiError["code"] | null;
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

  /** Submits the retained action and throws while its outcome is uncertain. */
  async submit(): Promise<IncidentActionResult | IncidentActionRefusal> {
    const retained = this.#retained;
    if (retained === null) throw new Error("No incident action is pending");
    return submitOnce(retained, () => this.#send(retained));
  }

  async #send(retained: IncidentActionRetained): Promise<IncidentActionResult | IncidentActionRefusal> {
    const submittedBefore = this.#submittedBefore;
    this.#submittedBefore = true;
    let result: IncidentActionResult;
    try {
      result = await this.#api.submitAction(
        retained.actionId,
        retained.interaction,
      );
    } catch (cause: unknown) {
      if (cause instanceof NotAdmittedError && !submittedBefore) {
        this.#retained = null;
        return { ...retained, state: "refused", code: null, reason: cause.message };
      }
      if (
        !(cause instanceof IncidentOperationsApiError) ||
        !refusesSubmission(cause, submittedBefore)
      ) throw cause;
      this.#retained = null;
      return { ...retained, state: "refused", code: cause.code, reason: cause.message };
    }
    if (result.state !== "indeterminate") this.#retained = null;
    return result;
  }
}

/** What an operator is told of an action that may have taken effect or not, on its page and in every audit. */
export function unknownIncidentOutcomeText(kind: IncidentAuditActionKind): string {
  const subject = kind === "cancelInstance" ? "the instance's current status" : "the step's current state";
  return `The engine's answer was lost and is no longer held, so the action may have taken effect. Look at ${subject}.`;
}

const waysToCancel = "Cancel Process on the page of the instance cancels it.";

/** What is told in every audit of an action that was not applied, `null` where the outcome says it all. The audit does not tell why it was refused. */
export function refusedIncidentActionText(kind: IncidentAuditActionKind): string | null {
  return kind === "cancelIncidentProcess"
    ? `It cancelled nothing, mostly because the step's failure had ended in another way by then, as by a Retry. If the instance still runs, ${waysToCancel}`
    : null;
}

/** What an operator is told on the page of the incident whose action the engine refused. */
export function rejectedIncidentActionMessage(
  kind: IncidentActionRequest["kind"],
  refusal: Extract<IncidentActionResult, { state: "rejected" }>["engineResult"],
): string {
  return kind === "cancelIncidentProcess" && refusal.kind === "semantic" && refusal.outcome === "rejected"
    ? `Cancel Process cancelled nothing. This failure of the step had ended in another way by then, as by a Retry, and the Process instance runs on. ${waysToCancel}`
    : `${incidentActionLabel(kind)} rejected with ${refusal.kind === "semantic" ? refusal.outcome : refusal.kind}.`;
}

/** What the platform does about an action that it recorded and whose outcome is open. Of one instance it sends only some Retries and Releases at once. */
export function openIncidentActionText(kind: IncidentActionRequest["kind"]): string {
  const sent = "The action is recorded, and if nothing stands in its way, the platform goes on sending it by itself, at the latest after a start at which the engine answers.";
  switch (kind) {
    case "retryIncident":
    case "releaseHeldStep":
      return `${sent} Other Retries and permissions for this Process instance may go first. Cancel Process on the page of the instance does not wait for it.`;
    case "cancelIncidentProcess":
    case "cancelInstance":
      return sent;
  }
}

export function openIncidentActionMessage(kind: IncidentActionRequest["kind"]): string {
  return `${incidentActionLabel(kind)} outcome is indeterminate. ${openIncidentActionText(kind)} Submit the exact action again to ask how it stands.`;
}

export function unknownIncidentActionMessage(
  result: Readonly<{ actionId: string; interaction: IncidentActionRequest }>,
): string {
  const { actionId, interaction } = result;
  return `The outcome of ${incidentActionLabel(interaction.kind)} action ${actionId} on ${unknownSubject(interaction)} is unknown. ${unknownIncidentOutcomeText(interaction.kind)}`;
}

function unknownSubject(interaction: IncidentActionRequest): string {
  switch (interaction.kind) {
    case "retryIncident":
    case "cancelIncidentProcess":
      return `generation ${interaction.incidentId.generation}`;
    case "releaseHeldStep":
      return `step ${interaction.heldStepId.occurrence.elementId}`;
    case "cancelInstance":
      return `instance ${interaction.processInstanceId}`;
  }
}

/** What an operator who acted on a step is told where its whole instance was over; `ended` is `null` where it stopped without a BPMN end. */
export function rootProcessOverMessage(ended: string | null): string {
  return `Rejected, no longer current. The root Process ${ended === null ? "has stopped" : `is ${ended}`}.`;
}

export function auditedIncidentActionLabel(kind: IncidentAuditActionKind): string {
  return kind === "releaseHeldStep" ? "Allow one more attempt" : incidentActionLabel(kind);
}

/** What an audited action was about: the incident or the held step by its occurrence, or the instance that every event names. */
export function auditedSubjectLabel(subject: IncidentAuditSubject): string {
  const parts = incidentAuditSubjectParts(subject);
  switch (parts.kind) {
    case "incident":
      return `${occurrenceLabel(parts.occurrence)} / generation ${parts.generation}`;
    case "heldStep":
      return `${occurrenceLabel(parts.occurrence)} / hold ${parts.number}`;
    case "instance":
      return "The whole instance";
  }
}

function occurrenceLabel({ processInstanceId, elementId, activation }: PublicEffectOccurrenceId): string {
  return `${processInstanceId} / ${elementId} / activation ${activation}`;
}

/** An audited outcome by its public name, and one that names no effect with what it means. */
export function auditedIncidentOutcomeLabel(
  { actionKind, outcome }: Readonly<{ actionKind: IncidentAuditActionKind; outcome: IncidentAuditOutcome }>,
): string {
  if (outcome === "outcomeUnknown") return `${outcome}. ${unknownIncidentOutcomeText(actionKind)}`;
  const refused = outcome === "rejected" ? refusedIncidentActionText(actionKind) : null;
  return refused === null ? outcome : `${outcome}. ${refused}`;
}

export function refusedIncidentActionMessage(refusal: IncidentActionRefusal): string {
  return `${incidentActionLabel(refusal.interaction.kind)} was refused, and this submission sent nothing to the Process. ${refusal.reason} ${refusalAdvice(refusal.code)}`.trimEnd();
}

function refusalAdvice(code: IncidentActionRefusal["code"]): string {
  switch (code) {
    case "conflict":
      return "The incident may have changed: check its current details before you choose an action again.";
    case "cancelUnderway":
      return "The Audit tab shows how the cancellation stands. Once it has its end, and the instance still runs, you can give the action again.";
    case "forbidden":
      return "Ask someone who may operate this incident.";
    case "incidentSnapshotUnavailable":
    case null:
      return ""; // The reason says when to try again.
    default:
      return "Reload the page before you choose an action again.";
  }
}

export type EndedIncidentActionNotice = Readonly<{ message: string }> & (
  | Readonly<{ currentness: "checking" | "over" | "unavailable" }>
  | Readonly<{ currentness: "current"; incident: PublicIncident }>
);

/** Tells at once how an action ended, and again when the incident has been read afresh or could not be. */
export async function* endedIncidentActionNotices(
  ended: string,
  readIncident: () => Promise<PublicIncident>,
): AsyncGenerator<EndedIncidentActionNotice, void, void> {
  yield { message: `${ended} Checking whether this incident is still current.`, currentness: "checking" };
  let incident: PublicIncident;
  try {
    incident = await readIncident();
  } catch (cause: unknown) {
    if (cause instanceof IncidentOperationsApiError && cause.code === "notFound") {
      yield {
        message: `${ended} This incident is no longer current. If the step failed again, that failure is a new incident with a higher generation.`,
        currentness: "over",
      };
      return;
    }
    const reason = cause instanceof Error ? cause.message : "Unknown incident operation failure";
    yield { message: `${ended} The current incident could not be confirmed. ${reason}`, currentness: "unavailable" };
    return;
  }
  yield { message: `${ended} This incident is still current.`, currentness: "current", incident };
}

export function incidentActionLabel(kind: IncidentActionRequest["kind"]): string {
  switch (kind) {
    case "retryIncident":
      return "Retry";
    case "cancelIncidentProcess":
    case "cancelInstance":
      return "Cancel Process";
    case "releaseHeldStep":
      return "One more attempt";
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
      return result.engineResult.kind !== "semantic" || !incidentStillPublished
        ? IncidentActionView.RejectedNoLongerCurrent
        : IncidentActionView.RejectedCurrent;
    case "outcomeUnknown":
      return incidentStillPublished
        ? IncidentActionView.OutcomeUnknown
        : IncidentActionView.OutcomeUnknownNoLongerCurrent;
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
    case "cancelInstance":
      return "Ask again how the cancellation stands";
    case "releaseHeldStep":
      return "Submit the same permission again";
  }
}

function deepFreeze<Value>(value: Value): Value {
  if (value !== null && typeof value === "object") {
    Object.freeze(value);
    for (const child of Object.values(value)) deepFreeze(child);
  }
  return value;
}
