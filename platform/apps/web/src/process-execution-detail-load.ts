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
      /** The server had no complete publication at that moment, as while the instance commits faster than it is read. */
      temporary: boolean;
    }>;

export type ProcessExecutionDetailSelection = ProcessExecutionDetailLoadState | null;

type SettledLoadState = Exclude<ProcessExecutionDetailLoadState, { kind: "pending" }>;
type PublishSelection = (state: ProcessExecutionDetailSelection) => void;

export function failedLoad(requested: PublicProcessInstanceIdentity, cause: unknown): Extract<ProcessExecutionDetailLoadState, { kind: "failed" }> {
  return {
    kind: ProcessExecutionDetailLoadKind.Failed,
    message: cause instanceof Error ? cause.message : "Unknown execution publication failure",
    requested,
    temporary: cause instanceof ProcessExecutionUnavailableError,
  };
}

/** In how many milliseconds the page reads the shown instance again by itself, `null` when only the reader asks. */
export function rereadDelay(detail: ProcessExecutionDetailSelection, polled: boolean): number | null {
  switch (detail?.kind) {
    case ProcessExecutionDetailLoadKind.Failed:
      return detail.temporary ? 2_000 : null;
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
    const loaded = this.#read(requested, 0, api, publish);
    publish({ kind: ProcessExecutionDetailLoadKind.Pending, requested });
    await loaded;
  }

  /** Reads what `previous` shows again and leaves it standing until the answer is there. */
  async refresh(previous: SettledLoadState, api: ProcessExecutionApi, publish: PublishSelection): Promise<void> {
    await (previous.kind === ProcessExecutionDetailLoadKind.Current
      ? this.#read(previous.instance, previous.publication.current.revision, api, publish)
      : this.#read(previous.requested, 0, api, publish));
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

  async #read(instance: PublicProcessInstanceIdentity, seenRevision: number, api: ProcessExecutionApi, publish: PublishSelection): Promise<void> {
    const generation = this.#requests.begin();
    try {
      const publication = await api.getComplete(instance);
      if (!this.#requests.isCurrent(generation)) return;
      if (publication.current.revision < seenRevision) throw new TypeError("committed execution revision regressed during polling");
      publish({ kind: ProcessExecutionDetailLoadKind.Current, instance, publication });
    } catch (cause: unknown) {
      if (this.#requests.isCurrent(generation)) publish(failedLoad(instance, cause));
    }
  }
}
