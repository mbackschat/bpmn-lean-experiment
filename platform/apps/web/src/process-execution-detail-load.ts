import { LocalExecutionHistoryTooLongMessage } from "@bpmn-lean/platform-contracts";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { cameOld } from "./answer-age.ts";
import { LatestRequest } from "./latest-request.ts";
import { isLeft } from "./process-stop-label.ts";
import { readAgainAfterMs } from "./read-again.ts";
import { ProcessExecutionUnavailableError } from "./process-execution-api.ts";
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
    }>
  | Readonly<{
      kind: typeof ProcessExecutionDetailLoadKind.Failed;
      message: string;
      requested: PublicProcessInstanceIdentity;
      /** The failure answers what the reader asked for, not a read the page made by itself. */
      asked: boolean;
      /**
       * Set where the server had no complete publication at that moment, as while the instance commits faster than it is
       * read. It says the same of a publication that will never be complete, so the page reads again ever less often, but often
       * enough to meet a new reading while it is current: the server asks for one when the page reads.
       */
      again: Readonly<{ failures: number; seenRevision: number }> | null;
    }>;

export type ProcessExecutionDetailSelection = ProcessExecutionDetailLoadState | null;

type SettledLoadState = Exclude<ProcessExecutionDetailLoadState, { kind: "pending" }>;
type PublishSelection = (state: ProcessExecutionDetailSelection) => void;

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
    // A history too long for local mode stays too long, so the page does not read it again by itself.
    again: cause instanceof ProcessExecutionUnavailableError && cause.message !== LocalExecutionHistoryTooLongMessage
      ? { failures: failures + 1, seenRevision }
      : null,
  };
}

/** A reading stays current for 30 seconds in the shipped setting. */
const longestRereadDelayMs = 8_000;

/** In how many milliseconds the page reads the shown instance again by itself, `null` when only the reader asks. */
export function rereadDelay(detail: ProcessExecutionDetailSelection, polled: boolean): number | null {
  switch (detail?.kind) {
    case ProcessExecutionDetailLoadKind.Failed:
      return detail.again === null ? null : Math.min(1_000 * 2 ** detail.again.failures, longestRereadDelayMs);
    case ProcessExecutionDetailLoadKind.Current: {
      const { age, current } = detail.publication;
      if (current.state.status !== "running" || isLeft(current)) return null;
      // Whoever sees an old state waits for the present one. The server had none, so it is not asked as often as one that has.
      if (age !== undefined && cameOld(age)) return readAgainAfterMs.waiting;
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

  /** Reads what `previous` shows again and leaves it standing until the answer is there. */
  async refresh(previous: SettledLoadState, api: ProcessExecutionApi, publish: PublishSelection): Promise<void> {
    await (previous.kind === ProcessExecutionDetailLoadKind.Current
      ? this.#read(previous.instance, { asked: false, seenRevision: previous.publication.current.revision }, api, publish, previous.publication)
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
    held?: ShownExecution,
  ): Promise<void> {
    const generation = this.#requests.begin();
    try {
      const publication = await api.getComplete(instance, held);
      if (!this.#requests.isCurrent(generation)) return;
      if (publication.current.revision < (before.seenRevision ?? 0)) throw new TypeError("committed execution revision regressed during polling");
      publish({ kind: ProcessExecutionDetailLoadKind.Current, instance, publication });
    } catch (cause: unknown) {
      if (this.#requests.isCurrent(generation)) publish(failedLoad(instance, cause, before));
    }
  }
}
