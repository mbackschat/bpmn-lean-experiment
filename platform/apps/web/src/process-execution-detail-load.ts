import type { CurrentCommittedExecution, ExecutionPublicationExport, PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { LatestRequest } from "./latest-request.ts";
import { ProcessExecutionUnavailableError } from "./process-execution-api.ts";
import type { ProcessExecutionApi } from "./process-execution-api.ts";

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
      publication: ExecutionPublicationExport;
    }>
  | Readonly<{
      kind: typeof ProcessExecutionDetailLoadKind.Failed;
      message: string;
      requested: PublicProcessInstanceIdentity;
      /** The failure answers what the reader asked for, not a read the page made by itself. */
      asked: boolean;
      /**
       * Set where the server had no complete publication at that moment, as while the instance commits faster than it is
       * read. It says the same of a publication that will never be complete, so the page reads again ever less often.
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
    again: cause instanceof ProcessExecutionUnavailableError ? { failures: failures + 1, seenRevision } : null,
  };
}

/** In how many milliseconds the page reads the shown instance again by itself, `null` when only the reader asks. */
export function rereadDelay(detail: ProcessExecutionDetailSelection, polled: boolean): number | null {
  switch (detail?.kind) {
    case ProcessExecutionDetailLoadKind.Failed:
      return detail.again === null ? null : Math.min(1_000 * 2 ** detail.again.failures, 60_000);
    case ProcessExecutionDetailLoadKind.Current: {
      const { state, stopped } = detail.publication.current;
      return polled && state.status === "running" && stopped === undefined ? 500 : null;
    }
    case ProcessExecutionDetailLoadKind.Pending:
    case undefined:
      return null;
  }
}

/** Corroborates a selected public identity with one fresh complete committed publication. */
export class ProcessExecutionDetailLoader {
  readonly #requests = new LatestRequest();
  /** Counts how often an instance was left, by which a reading begun before finds out that nobody waits for it. */
  #left = 0;

  async load(requested: PublicProcessInstanceIdentity, api: ProcessExecutionApi, publish: PublishSelection): Promise<void> {
    const loaded = this.#read(requested, { asked: true }, api, publish);
    publish({ kind: ProcessExecutionDetailLoadKind.Pending, requested });
    await loaded;
  }

  /** Reads what `previous` shows again and leaves it standing until the answer is there. */
  async refresh(previous: SettledLoadState, api: ProcessExecutionApi, publish: PublishSelection): Promise<void> {
    await (previous.kind === ProcessExecutionDetailLoadKind.Current
      ? this.#read(previous.instance, { asked: false, seenRevision: previous.publication.current.revision }, api, publish)
      : this.#read(previous.requested, { asked: previous.asked, ...previous.again }, api, publish));
  }

  /**
   * Reads the instance again and publishes what it read, `null` where it could not. A poll may supersede the first reading;
   * the second supersedes that poll, and no other is due until something is published. Once the instance is left, nothing
   * more is read of it.
   */
  async readAgain(
    previous: ProcessExecutionDetailLoadState,
    api: ProcessExecutionApi,
    publish: PublishSelection,
  ): Promise<CurrentCommittedExecution | null> {
    let read: ProcessExecutionDetailSelection = null;
    const publishRead = (state: ProcessExecutionDetailSelection): void => {
      read = state;
      publish(state);
    };
    const settled = (): ProcessExecutionDetailSelection => read;
    const left = this.#left;
    for (let attempt = 0; attempt < 2 && left === this.#left; attempt += 1) {
      if (previous.kind === ProcessExecutionDetailLoadKind.Pending) await this.load(previous.requested, api, publishRead);
      else await this.refresh(previous, api, publishRead);
      const state = settled();
      if (state?.kind === ProcessExecutionDetailLoadKind.Current) return state.publication.current;
      if (state?.kind === ProcessExecutionDetailLoadKind.Failed) return null;
    }
    return null;
  }

  clear(api: ProcessExecutionApi, publish: PublishSelection): void {
    this.invalidate(api);
    publish(null);
  }

  invalidate(api: ProcessExecutionApi): void {
    this.#left += 1;
    this.#requests.invalidate();
    api.invalidate();
  }

  async #read(
    instance: PublicProcessInstanceIdentity,
    before: Parameters<typeof failedLoad>[2],
    api: ProcessExecutionApi,
    publish: PublishSelection,
  ): Promise<void> {
    const generation = this.#requests.begin();
    try {
      const publication = await api.getComplete(instance);
      if (!this.#requests.isCurrent(generation)) return;
      if (publication.current.revision < (before.seenRevision ?? 0)) throw new TypeError("committed execution revision regressed during polling");
      publish({ kind: ProcessExecutionDetailLoadKind.Current, instance, publication });
    } catch (cause: unknown) {
      if (this.#requests.isCurrent(generation)) publish(failedLoad(instance, cause, before));
    }
  }
}
