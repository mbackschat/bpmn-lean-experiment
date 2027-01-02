import { ExecutionPublicationUnavailableMessage, LocalExecutionHistoryTooLongMessage } from "@bpmn-lean/platform-contracts";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { cameOld } from "./answer-age.ts";
import { LatestRequest } from "./latest-request.ts";
import { isLeft } from "./process-stop-label.ts";
import { pauseAfterFailures, readAgainAfterMs } from "./read-again.ts";
import { ProcessExecutionApiError, ProcessExecutionForeignAnswerError, ProcessExecutionProtocolError, ProcessExecutionUnavailableError } from "./process-execution-api.ts";
import type { ProcessExecutionApi, ShownExecution } from "./process-execution-api.ts";

export const ProcessExecutionDetailLoadKind = {
  Pending: "pending",
  Current: "current",
  Failed: "failed",
} as const;

export type ProcessExecutionDetailLoadState =
  | Readonly<{
      kind: typeof ProcessExecutionDetailLoadKind.Pending;
      requested: PublicProcessInstanceIdentity;
    }>
  | Readonly<{
      kind: typeof ProcessExecutionDetailLoadKind.Current;
      instance: PublicProcessInstanceIdentity;
      publication: ShownExecution;
      /** When `publication` came, by the computer's clock. */
      answeredAtMs: number;
      /** How many readings in a row got no answer since. They say nothing of the instance, so what is shown stays, with its age. */
      unanswered: number;
      /** What the server gave as the reason at the last of them, `null` where it gave none. */
      why: string | null;
      /** The last of them met a failure inside the server. */
      isBroken: boolean;
    }>
  | Readonly<{
      kind: typeof ProcessExecutionDetailLoadKind.Failed;
      message: string;
      requested: PublicProcessInstanceIdentity;
      /** The failure answers what the reader asked for, not a read the page made by itself. */
      asked: boolean;
      /**
       * Set where no answer came, or the server had no complete publication at that moment, as while the instance commits faster than
       * it is read. It says the same of a publication that will never be complete, so the page reads again ever less often, but often
       * enough to meet a new reading while it is current: the server asks for one when the page reads.
       */
      again: Readonly<{ failures: number; seenRevision: number; isBroken: boolean }> | null;
    }>;

export type ProcessExecutionDetailSelection = ProcessExecutionDetailLoadState | null;

type SettledLoadState = Exclude<ProcessExecutionDetailLoadState, { kind: "pending" }>;
type CurrentLoadState = Extract<ProcessExecutionDetailLoadState, { kind: "current" }>;
type PublishSelection = (state: ProcessExecutionDetailSelection) => void;

/**
 * Whether `cause` is the platform's word about the instance, which takes the place of what is shown and stands until the reader asks again.
 * A server that is away, started anew or has nothing at the moment gives none. A history too long for local mode stays too long.
 */
function isAnswer(cause: unknown): boolean {
  if (cause instanceof ProcessExecutionUnavailableError) return cause.message === LocalExecutionHistoryTooLongMessage;
  if (cause instanceof ProcessExecutionApiError) return cause.status < 500;
  return cause instanceof ProcessExecutionProtocolError && !(cause instanceof ProcessExecutionForeignAnswerError);
}

/** The server's own words on why it has nothing newer, `null` where it says no more than that. */
function reasonOf(cause: unknown): string | null {
  return cause instanceof ProcessExecutionUnavailableError && cause.message !== ExecutionPublicationUnavailableMessage ? cause.message : null;
}

/** Whether the server itself failed. It logs that each time, and it seldom passes from one moment to the next. */
const isBrokenInside = (cause: unknown): boolean => cause instanceof ProcessExecutionApiError && cause.status >= 500;

/** How `requested` failed: by whose request, after how many failures in a row, and behind which shown revision. */
export function failedLoad(
  requested: PublicProcessInstanceIdentity,
  cause: unknown,
  { asked, failures = 0, seenRevision = 0 }: Readonly<{ asked: boolean; failures?: number; seenRevision?: number }>,
): Extract<ProcessExecutionDetailLoadState, { kind: "failed" }> {
  return {
    kind: ProcessExecutionDetailLoadKind.Failed,
    message: cause instanceof Error ? cause.message : "Unknown execution publication failure",
    requested,
    asked,
    again: isAnswer(cause) ? null : { failures: failures + 1, seenRevision, isBroken: isBrokenInside(cause) },
  };
}

/** A reading stays current for 30 seconds in the shipped setting. */
const longestRereadDelayMs = 8_000;

const delayAfterFailures = (failures: number, isBroken: boolean): number => isBroken
  ? pauseAfterFailures(readAgainAfterMs.quiet, failures) : pauseAfterFailures(2_000, failures, longestRereadDelayMs);

/** What came this old is not awaited from one moment to the next: nothing newer ever comes of an instance that the engine has deleted. */
const oldForLongMs = 600_000;

/** In how many milliseconds the page reads the shown instance again by itself, `null` when only the reader asks. */
export function rereadDelay(detail: ProcessExecutionDetailSelection, polled: boolean): number | null {
  switch (detail?.kind) {
    case ProcessExecutionDetailLoadKind.Failed:
      return detail.again === null ? null : delayAfterFailures(detail.again.failures, detail.again.isBroken);
    case ProcessExecutionDetailLoadKind.Current: {
      const { age, current } = detail.publication;
      if (current.state.status !== "running" || isLeft(current)) return null;
      if (detail.unanswered > 0) return delayAfterFailures(detail.unanswered, detail.isBroken);
      // Whoever sees an old state waits for the present one. The server had none, so it is not asked as often as one that has.
      if (age !== undefined && cameOld(age)) return age.ageMs > oldForLongMs ? readAgainAfterMs.quiet : readAgainAfterMs.waiting;
      return polled ? 500 : null;
    }
    case ProcessExecutionDetailLoadKind.Pending:
    case undefined:
      return null;
  }
}

/** Corroborates a selected public identity with one fresh complete committed publication. */
export class ProcessExecutionDetailLoader {
  readonly #requests = new LatestRequest();

  async load(requested: PublicProcessInstanceIdentity, api: ProcessExecutionApi, publish: PublishSelection): Promise<void> {
    const loaded = this.#read(requested, { asked: true }, api, publish);
    publish({ kind: ProcessExecutionDetailLoadKind.Pending, requested });
    await loaded;
  }

  /** Reads what `previous` shows again and leaves it standing until an answer is there. */
  async refresh(previous: SettledLoadState, api: ProcessExecutionApi, publish: PublishSelection): Promise<void> {
    await (previous.kind === ProcessExecutionDetailLoadKind.Current
      ? this.#read(previous.instance, { asked: false, seenRevision: previous.publication.current.revision }, api, publish, previous)
      : this.#read(previous.requested, { asked: previous.asked, ...previous.again }, api, publish));
  }

  clear(api: ProcessExecutionApi, publish: PublishSelection): void {
    this.invalidate(api);
    publish(null);
  }

  invalidate(api: ProcessExecutionApi): void {
    this.#requests.invalidate();
    api.invalidate();
  }

  async #read(
    instance: PublicProcessInstanceIdentity,
    before: Parameters<typeof failedLoad>[2],
    api: ProcessExecutionApi,
    publish: PublishSelection,
    held?: CurrentLoadState,
  ): Promise<void> {
    const generation = this.#requests.begin();
    try {
      const publication = await api.getComplete(instance, held?.publication);
      if (!this.#requests.isCurrent(generation)) return;
      if (publication.current.revision < (before.seenRevision ?? 0)) throw new ProcessExecutionProtocolError("committed execution revision regressed during polling");
      publish({ kind: ProcessExecutionDetailLoadKind.Current, instance, publication, answeredAtMs: Date.now(), unanswered: 0, why: null, isBroken: false });
    } catch (cause: unknown) {
      if (!this.#requests.isCurrent(generation)) return;
      publish(held === undefined || isAnswer(cause) ? failedLoad(instance, cause, before) : { ...held, unanswered: held.unanswered + 1, why: reasonOf(cause), isBroken: isBrokenInside(cause) });
    }
  }
}
