/**
 * The requests that no answer has decided: a start by hand, a start by Message, a Message to waiting instances, a Message and a Signal sent by its name, each with the
 * identity under which the same values sent again ask what became of it and do nothing twice.
 *
 * They are kept in the tab's `sessionStorage`, so a reload does not lose them, and nowhere that outlives the tab: somebody else who
 * sends the same values from the same computer means a request of their own, and must not be answered with an old instance. Where
 * several people sign in one after the other in one tab, each finds only their own. Of the
 * values only a SHA-256 digest is kept, which for a short value can be found by trying, and an ID that the person typed is kept as
 * typed. Where the browser gives no storage, they last as long as the page.
 */
import { PublicApiErrorCode, SignInKind } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import { NotAdmittedError, pagePerson } from "./page-person.ts";
import type { PagePerson } from "./page-person.ts";
import { sha256 } from "./sha256.ts";
import { refusesSubmission } from "./submission-refusal.ts";

export const OpenRequestKind = {
  Start: "start",
  MessageStart: "messageStart",
  CorrelatedMessage: "correlatedMessage",
  SentMessage: "sentMessage",
  SentSignal: "sentSignal",
} as const;

export type OpenRequestKind = typeof OpenRequestKind[keyof typeof OpenRequestKind];

/** The version that a request is for. */
export type RequestedVersion = Readonly<Pick<DeployedDefinitionVersion, "processId" | "version">>;

/** In the place of a version for what is sent by its name, which is for none. No process has an empty ID. */
export const noVersion: RequestedVersion = { processId: "", version: 0 };

/** What is kept of one request: `sentAt` is when it was first sent, `digest` stands for its values. */
export type OpenRequest = Readonly<{
  kind: OpenRequestKind;
  processId: string;
  version: number;
  id: string;
  sentAt: string;
  digest: string;
  /** The server told that the ID is used up, by another request or by this one without success, so that sending it again brings the same answer. */
  taken?: true;
}>;

export type RequestStorage = Readonly<{
  getItem: (key: string) => string | null;
  setItem: (key: string, value: string) => void;
  /** Calls `ready` once, as soon as it can hand out what it holds; absent where it can at once. */
  whenReady?: (ready: () => void) => void;
}>;

/** One sending of a request; exactly one of its five ends is called with what the answer told. */
export type Sending = Readonly<{
  id: string;
  /** Whether an earlier sending of this identity may have done something, which no answer to this one tells anything of. */
  sentBefore: boolean;
  /** No answer decided it: it stays open. */
  unanswered: () => void;
  /** An answer told that the ID is used up. It stays, since an earlier sending of it may have been this person's, which operations find by its ID. */
  taken: () => void;
  /** An answer told that nothing was done, under an identity that serves on as long as the page does. */
  answered: () => void;
  /** An answer decided what became of it. */
  decided: () => void;
  /** An answer told that nothing was done, and the identity is not held for the values. */
  unused: () => void;
}>;

/** The requests of one kind that a tab keeps; a person who has more open has lost track of them anyway. */
export const rememberedRequests = 50;

/** Under which the requests of a workspace are kept. Each has its own, since whoever writes one writes all that it knows. */
export const openRequestsKey = { definitions: "bpmnLean.openRequests", messages: "bpmnLean.openMessages" } as const;
type StorageKey = typeof openRequestsKey[keyof typeof openRequestsKey];

/** Whether an error answer to the first sending of an identity says that nothing was done under it. */
export const nothingDone = (cause: unknown, sentBefore: boolean): boolean =>
  !sentBefore && (cause instanceof NotAdmittedError || (cause instanceof DefinitionApiError && (cause.status < 500 || refusesSubmission(cause, false))));

/** Whether an error answer says that the ID is used up, which every further sending under it is told too. */
export const isTaken = (cause: unknown): boolean => cause instanceof DefinitionApiError &&
  (cause.status === 409 && cause.code === PublicApiErrorCode.Conflict || cause.code === PublicApiErrorCode.InstanceDeleted);

/**
 * What the tab keeps for the one `person` of the page; nothing where the browser refuses it, which some do with an exception. Before
 * the platform has named the person and how people sign in, it holds nothing and takes nothing, since it may hold somebody else's.
 */
export function tabStorage(person: PagePerson = pagePerson): RequestStorage | null {
  let storage: RequestStorage | undefined;
  try {
    // Typed by hand, since tests also compile this module where the types of a browser are absent.
    storage = (globalThis as typeof globalThis & Readonly<{ sessionStorage?: RequestStorage }>).sessionStorage;
  } catch {
    return null;
  }
  if (storage === undefined) return null;
  const kept = storage;
  const own = (key: string): string | null => {
    const { person: name, signIn } = person.state();
    return name === null || signIn === null ? null : signIn === SignInKind.SingleUser ? key : `${key}.${name}`;
  };
  return {
    getItem: (key) => own(key) === null ? null : kept.getItem(own(key)!),
    setItem: (key, value) => {
      if (own(key) === null) throw new Error("The page does not know yet for whom it was opened.");
      kept.setItem(own(key)!, value);
    },
    whenReady: (ready) => {
      if (own("") !== null) return;
      const end = person.watch(() => {
        if (own("") === null) return;
        end();
        ready();
      });
    },
  };
}

type Held = Omit<OpenRequest, "taken"> & {
  taken?: true;
  /** How many sendings of it are on their way. */
  sending: number;
  /** An answer told that nothing was done: it is not open, only its identity serves on. */
  answered: boolean;
  /** A sending of it got no answer, so that what another sending is told says nothing of the request. */
  unheard: boolean;
};

/** What tells that the browser shows the page again; typed by hand like the storage. */
type Pages = Readonly<{ addEventListener?: (type: string, listener: (event: object) => void) => void }>;

export class OpenRequests {
  /** By kind, version, digest and identity, the one sent last at the end. */
  readonly #held = new Map<string, Held>();
  /** Of each kind the panel that was mounted last: an earlier one is gone, and an answer that reaches it is seen by nobody. */
  readonly #panels = new Map<OpenRequestKind, object>();
  #isKept: boolean;
  readonly #storage: RequestStorage | null;
  readonly #now: () => Date;
  readonly #storageKey: StorageKey;
  readonly #watchers = new Set<() => void>();
  /** What `open` has answered since the last change, which React needs to be the same object each time. */
  readonly #shown = new Map<string, readonly OpenRequest[]>();

  constructor(
    storage: RequestStorage | null = null,
    now: () => Date = () => new Date(),
    page: Pages | undefined = (globalThis as typeof globalThis & Readonly<{ window?: Pages }>).window,
    storageKey: StorageKey = openRequestsKey.definitions,
  ) {
    this.#storage = storage;
    this.#storageKey = storageKey;
    this.#now = now;
    this.#isKept = storage !== null;
    this.#takeInKept();
    // A page without a request writes nothing.
    storage?.whenReady?.(() => { this.#takeInKept(); if (this.#held.size > 0) this.#changed(); });
    // A page that the browser shows again from its memory, as after "back", would write over what the tab has kept since.
    page?.addEventListener?.("pageshow", (event) => {
      if ((event as Readonly<{ persisted?: boolean }>).persisted !== true) return;
      this.#takeInKept();
      this.#changed();
    });
  }

  /** Whether the last change could be written to the storage, so that the requests outlive a reload. */
  isKept(): boolean {
    return this.#isKept;
  }

  /** A panel tells that it is mounted, and tells it again with the same `panel` after it was hidden. */
  show(kind: OpenRequestKind, panel: object): void {
    this.#panels.set(kind, panel);
  }

  /** No panel is mounted, as while no version is selected: an answer that comes now is seen by nobody. */
  hide(): void {
    this.#panels.clear();
  }

  /** Tells later whether the panel that is mounted now is still the last one, and so still there to show an answer. */
  stillShown(kind: OpenRequestKind): () => boolean {
    const asked = this.#panels.get(kind);
    return () => asked === this.#panels.get(kind);
  }

  /**
   * The identity under which `values` are sent now, kept before anything is sent: `chosen` where the person chose one, else that
   * of the same values where it is still held, else `draw()`.
   */
  async send(
    { kind, definition, values }: Readonly<{ kind: OpenRequestKind; definition: RequestedVersion; values: string }>,
    draw: () => string,
    chosen?: string,
  ): Promise<Sending> {
    const isStillShown = this.stillShown(kind);
    const digest = await sha256(new TextEncoder().encode(values));
    const { processId, version } = definition;
    // Of several identities of these values, the one sent last is asked after.
    const last = [...this.#held.values()].findLast((held) => held.kind === kind && held.processId === processId && held.version === version && held.digest === digest);
    const id = chosen ?? last?.id ?? draw();
    const key = keyOf({ kind, processId, version, digest, id });
    const same = this.#held.get(key);
    this.#held.delete(key);
    this.#held.set(key, { kind, processId, version, id, digest, sentAt: same?.sentAt ?? this.#now().toISOString(), sending: (same?.sending ?? 0) + 1, answered: false, unheard: same?.unheard ?? false, ...(same?.taken === undefined ? {} : { taken: same.taken }) });
    this.#forgetOldest(kind);
    this.#changed();
    const end = (apply: (entry: Held) => void): void => {
      const entry = this.#held.get(key);
      if (entry === undefined) return;
      apply(entry);
      this.#changed();
    };
    /** Whether "nothing done", told of one sending, is true of the request: no other one is on its way or got no answer. */
    const speaksForAll = (entry: Held): boolean => entry.sending === 0 && !entry.unheard;
    return {
      id,
      sentBefore: same !== undefined && !same.answered,
      unanswered: () => { end((entry) => { entry.sending -= 1; entry.unheard = true; }); },
      taken: () => { end((entry) => { entry.sending -= 1; entry.unheard = true; entry.taken = true; }); },
      answered: () => { end((entry) => { entry.sending -= 1; entry.answered = speaksForAll(entry); }); },
      // What no panel shows stays open, so that the panel mounted next does not offer it as never sent.
      decided: () => {
        end((entry) => {
          if (isStillShown()) this.#held.delete(key);
          else {
            entry.sending -= 1;
            entry.unheard = true;
          }
        });
      },
      unused: () => { end((entry) => { entry.sending -= 1; if (speaksForAll(entry)) this.#held.delete(key); }); },
    };
  }

  /** Whether `id` already stands for a request, so that other values need another one. */
  holds(id: string): boolean {
    return [...this.#held.values()].some((held) => held.id === id);
  }

  /**
   * Takes away what is held under `id`: an answer decided it, or the person does not want it asked after any more. A chosen ID
   * can stand for several values, of which `digest` names the one that is meant.
   */
  drop(kind: OpenRequestKind, definition: RequestedVersion, id: string, digest?: string): void {
    for (const [key, held] of this.#held) {
      if (held.kind === kind && held.processId === definition.processId && held.version === definition.version && held.id === id
        && (digest === undefined || held.digest === digest)) this.#held.delete(key);
    }
    this.#changed();
  }

  /** The requests of one kind and version that have been sent and are neither on their way nor decided, the oldest sent first. */
  open(kind: OpenRequestKind, definition: RequestedVersion): readonly OpenRequest[] {
    const asked = keyOf({ kind, processId: definition.processId, version: definition.version, digest: "", id: "" });
    let shown = this.#shown.get(asked);
    if (shown === undefined) {
      shown = [...this.#held.values()]
        .filter((held) => held.kind === kind && held.processId === definition.processId && held.version === definition.version
          && held.sending === 0 && !held.answered)
        .sort((one, other) => (one.sentAt < other.sentAt ? -1 : one.sentAt > other.sentAt ? 1 : 0));
      this.#shown.set(asked, shown);
    }
    return shown;
  }

  readonly watch = (changed: () => void): (() => void) => {
    this.#watchers.add(changed);
    return () => { this.#watchers.delete(changed); };
  };

  #takeInKept(): void {
    for (const kept of readKept(this.#storage, this.#storageKey)) {
      const key = keyOf(kept);
      if (!this.#held.has(key)) this.#held.set(key, { ...kept, sending: 0, answered: false, unheard: true });
    }
  }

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
      .map(({ kind, processId, version, id, sentAt, digest, taken }): OpenRequest => ({ kind, processId, version, id, sentAt, digest, ...(taken === undefined ? {} : { taken }) }));
    try {
      this.#storage?.setItem(this.#storageKey, JSON.stringify(kept));
      this.#isKept = this.#storage !== null;
    } catch {
      // Without storage the requests last as long as the page.
      this.#isKept = false;
    }
    for (const changed of this.#watchers) changed();
  }
}

const keyOf = ({ kind, processId, version, digest, id }: Pick<OpenRequest, "kind" | "processId" | "version" | "digest" | "id">): string =>
  JSON.stringify([kind, processId, version, digest, id]);

function readKept(storage: RequestStorage | null, storageKey: StorageKey): readonly OpenRequest[] {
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
  const { kind, processId, version, id, sentAt, digest, taken } = kept as Partial<Record<keyof OpenRequest, unknown>>;
  return kinds.has(kind) && typeof processId === "string" && typeof version === "number" && typeof id === "string"
    && typeof sentAt === "string" && typeof digest === "string" && (taken === undefined || taken === true);
}
