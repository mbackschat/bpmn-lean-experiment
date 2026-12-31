/**
 * The requests that no answer has decided: a start by hand, a start by Message and a Message to waiting instances, each with the
 * identity under which the same values sent again ask what became of it and do nothing twice.
 *
 * They are kept in the tab's `sessionStorage`, so a reload does not lose them, and nowhere that outlives the tab: somebody else who
 * sends the same values from the same computer means a request of their own, and must not be answered with an old instance. Of what
 * was sent only a SHA-256 digest is kept, never a value or a business key. Where the browser gives no storage, they last as long as
 * the page.
 */
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import { refusesSubmission } from "./submission-refusal.ts";

export const OpenRequestKind = {
  Start: "start",
  MessageStart: "messageStart",
  CorrelatedMessage: "correlatedMessage",
} as const;

export type OpenRequestKind = typeof OpenRequestKind[keyof typeof OpenRequestKind];

/** What is kept of one request: `sentAt` is when it was first sent, `digest` stands for its values. */
export type OpenRequest = Readonly<{
  kind: OpenRequestKind;
  processId: string;
  version: number;
  id: string;
  sentAt: string;
  digest: string;
}>;

export type RequestStorage = Readonly<{
  getItem: (key: string) => string | null;
  setItem: (key: string, value: string) => void;
}>;

/** One sending of a request; exactly one of its three ends is called with what the answer told. */
export type Sending = Readonly<{
  id: string;
  /** Whether this identity was sent before, so that what an answer says of this sending says nothing of the earlier one. */
  sentBefore: boolean;
  /** No answer decided it: it stays open. */
  unanswered: () => void;
  /** An answer told that nothing was done, under an identity that serves on as long as the page does. */
  answered: () => void;
  /** An answer decided what became of it. */
  decided: () => void;
}>;

/** The requests of one kind that a tab keeps; a person who has more open has lost track of them anyway. */
export const rememberedRequests = 50;

const storageKey = "bpmnLean.openRequests";

/** Whether an error answer to the first sending of an identity says that nothing was done under it. */
export const nothingDone = (cause: unknown, sentBefore: boolean): boolean =>
  !sentBefore && cause instanceof DefinitionApiError && (cause.status < 500 || refusesSubmission(cause, false));

/** The tab's own storage; none where the browser refuses it, which some do with an exception. */
export function tabStorage(): RequestStorage | null {
  try {
    // Typed by hand, since tests also compile this module where the types of a browser are absent.
    return (globalThis as typeof globalThis & Readonly<{ sessionStorage?: RequestStorage }>).sessionStorage ?? null;
  } catch {
    return null;
  }
}

type Held = OpenRequest & {
  /** How many sendings of it are on their way. */
  sending: number;
  /** An answer told that nothing was done: it is not open, only its identity serves on. */
  answered: boolean;
};

export class OpenRequests {
  /** By kind, version and digest, the one sent last at the end. */
  readonly #held = new Map<string, Held>();
  readonly #storage: RequestStorage | null;
  readonly #now: () => Date;
  readonly #watchers = new Set<() => void>();
  /** What `open` has answered since the last change, which React needs to be the same object each time. */
  readonly #shown = new Map<string, readonly OpenRequest[]>();

  constructor(storage: RequestStorage | null = null, now: () => Date = () => new Date()) {
    this.#storage = storage;
    this.#now = now;
    for (const kept of readKept(storage)) this.#held.set(keyOf(kept), { ...kept, sending: 0, answered: false });
  }

  /**
   * The identity under which `values` are sent now, kept before anything is sent: `chosen` where the person chose one, else that
   * of the same values where it is still held, else `draw()`.
   */
  async send(
    { kind, definition, values }: Readonly<{ kind: OpenRequestKind; definition: DeployedDefinitionVersion; values: string }>,
    draw: () => string,
    chosen?: string,
  ): Promise<Sending> {
    const digest = await digestOf(values);
    const { processId, version } = definition;
    const key = keyOf({ kind, processId, version, digest });
    const held = this.#held.get(key);
    const id = chosen ?? held?.id ?? draw();
    const same = held?.id === id ? held : undefined;
    this.#held.delete(key);
    this.#held.set(key, { kind, processId, version, id, digest, sentAt: same?.sentAt ?? this.#now().toISOString(), sending: (same?.sending ?? 0) + 1, answered: false });
    this.#forgetOldest(kind);
    this.#changed();
    const end = (apply: (entry: Held) => void): void => {
      const entry = this.#held.get(key);
      // A later request of the same values has another identity, and this answer says nothing of it.
      if (entry?.id !== id) return;
      apply(entry);
      this.#changed();
    };
    return {
      id,
      sentBefore: same !== undefined,
      unanswered: () => { end((entry) => { entry.sending -= 1; }); },
      answered: () => { end((entry) => { entry.sending -= 1; entry.answered = true; }); },
      decided: () => { end(() => { this.#held.delete(key); }); },
    };
  }

  /** Whether `id` already stands for a request, so that other values need another one. */
  holds(id: string): boolean {
    return [...this.#held.values()].some((held) => held.id === id);
  }

  /** Takes away what is held under `id`: an answer decided it, or the person does not want it asked after any more. */
  drop(kind: OpenRequestKind, definition: DeployedDefinitionVersion, id: string): void {
    for (const [key, held] of this.#held) {
      if (held.kind === kind && held.processId === definition.processId && held.version === definition.version && held.id === id) this.#held.delete(key);
    }
    this.#changed();
  }

  /** The requests of one kind and version that have been sent and are neither on their way nor decided, the oldest sent first. */
  open(kind: OpenRequestKind, definition: DeployedDefinitionVersion): readonly OpenRequest[] {
    const asked = keyOf({ kind, processId: definition.processId, version: definition.version, digest: "" });
    let shown = this.#shown.get(asked);
    if (shown === undefined) {
      shown = [...this.#held.values()]
        .filter((held) => held.kind === kind && held.processId === definition.processId && held.version === definition.version
          && held.sending === 0 && !held.answered)
        .sort((one, other) => one.sentAt.localeCompare(other.sentAt));
      this.#shown.set(asked, shown);
    }
    return shown;
  }

  readonly watch = (changed: () => void): (() => void) => {
    this.#watchers.add(changed);
    return () => { this.#watchers.delete(changed); };
  };

  #forgetOldest(kind: OpenRequestKind): void {
    let excess = [...this.#held.values()].filter((held) => held.kind === kind).length - rememberedRequests;
    for (const [key, held] of this.#held) {
      if (excess <= 0) return;
      if (held.kind !== kind) continue;
      this.#held.delete(key);
      excess -= 1;
    }
  }

  #changed(): void {
    this.#shown.clear();
    const kept = [...this.#held.values()].filter((held) => !held.answered)
      .map(({ kind, processId, version, id, sentAt, digest }): OpenRequest => ({ kind, processId, version, id, sentAt, digest }));
    try {
      this.#storage?.setItem(storageKey, JSON.stringify(kept));
    } catch {
      // Without storage the requests last as long as the page.
    }
    for (const changed of this.#watchers) changed();
  }
}

const keyOf = ({ kind, processId, version, digest }: Pick<OpenRequest, "kind" | "processId" | "version" | "digest">): string =>
  JSON.stringify([kind, processId, version, digest]);

async function digestOf(values: string): Promise<string> {
  const digest = await globalThis.crypto.subtle.digest("SHA-256", new TextEncoder().encode(values));
  return Array.from(new Uint8Array(digest), (byte) => byte.toString(16).padStart(2, "0")).join("");
}

function readKept(storage: RequestStorage | null): readonly OpenRequest[] {
  try {
    const kept: unknown = JSON.parse(storage?.getItem(storageKey) ?? "[]");
    return Array.isArray(kept) ? kept.filter(isOpenRequest) : [];
  } catch {
    return [];
  }
}

const kinds: ReadonlySet<unknown> = new Set(Object.values(OpenRequestKind));

function isOpenRequest(kept: unknown): kept is OpenRequest {
  if (typeof kept !== "object" || kept === null) return false;
  const { kind, processId, version, id, sentAt, digest } = kept as Partial<Record<keyof OpenRequest, unknown>>;
  return kinds.has(kind) && typeof processId === "string" && typeof version === "number" && typeof id === "string"
    && typeof sentAt === "string" && typeof digest === "string";
}
