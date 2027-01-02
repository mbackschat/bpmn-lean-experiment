import type { HeldDefinition } from "@bpmn-lean/platform-engine-gateway";
import type {
  InstanceDeletion,
  PublicProcessInstanceIdentity,
  EngineRefusal,
} from "@bpmn-lean/platform-contracts";

export const ConfirmedProcessInstanceState = {
  Reserved: "reserved",
  Starting: "starting",
  Indeterminate: "indeterminate",
  Confirmed: "confirmed",
  IntegrityFailure: "integrityFailure",
  /** The engine holds another start at the address. The row is no record of that instance, and a start proven to be it takes the row's place. */
  AddressTaken: "addressTaken",
  /** The instance was confirmed and has ended, and its data is deleted or will be. The row stays as a note for 400 days at least, so that its identity begins no second instance. */
  Deleted: "deleted",
} as const;

export type ConfirmedProcessInstanceState =
  typeof ConfirmedProcessInstanceState[
    keyof typeof ConfirmedProcessInstanceState
  ];

export type ConfirmedProcessInstancePublication = Readonly<{
  instance: PublicProcessInstanceIdentity;
  /** Product 1's serialized opaque locator. It is never a public wire field. */
  locator: string;
}>;

export type DirectProcessInstanceIntent = Readonly<{
  protocol: string;
  intentSha256: string;
}>;

/**
 * Who started an instance: `person` is the name that a person or a program was signed in with, and `null` where nobody asked for this
 * start, as where a planned date, a Timer, a Signal or another process began it. A start without one says that it is not known, as of
 * an instance from before this was stored or one that was found in the engine.
 */
export type InstanceStarter = Readonly<{ person: string | null }>;

export type DirectProcessInstanceReservation =
  ConfirmedProcessInstancePublication & Readonly<{
    intent: DirectProcessInstanceIntent;
    startCommandBytes: Uint8Array;
    starter?: InstanceStarter;
  }>;

/** A start that the engine holds; both members are `null` where it is no direct one, and the command where the platform found it there. */
export type ConfirmedProcessInstanceStart =
  ConfirmedProcessInstancePublication & Readonly<{
    intent: DirectProcessInstanceIntent | null;
    startCommandBytes: Uint8Array | null;
    starter?: InstanceStarter;
  }>;

export type ConfirmedProcessInstanceRecord =
  ConfirmedProcessInstanceStart & Readonly<{
    state: ConfirmedProcessInstanceState;
    operatePending: boolean;
    workPending: boolean;
    /** There exactly where the state is `deleted`. */
    deletion?: InstanceDeletion;
  }>;

export type ConfirmedProcessInstanceReservationResult = Readonly<{
  inserted: boolean;
  record: ConfirmedProcessInstanceRecord;
}>;

export type ConfirmedProcessInstanceSubscriber = "operate" | "work";

/** Atomic persistence operations. No method spans a subscriber or host await. */
export interface ConfirmedProcessInstanceRepository {
  /** `intent` is that of a direct start whose command the platform does not know. An instance that is there keeps the starter it has. */
  confirm(
    publication: ConfirmedProcessInstancePublication,
    intent?: DirectProcessInstanceIntent | null,
    starter?: InstanceStarter,
  ): Promise<ConfirmedProcessInstanceReservationResult>;
  reserveDirect(
    reservation: DirectProcessInstanceReservation,
  ): Promise<ConfirmedProcessInstanceReservationResult>;
  get(processInstanceId: string): Promise<ConfirmedProcessInstanceRecord | null>;
  /**
   * The rows a recovery has work for, by identity alone, so that one that does not decode is found and reported by itself;
   * an identity that itself cannot be read goes to `reportUnreadable`.
   */
  listForReconciliation(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>>;
  /** Every confirmed row, by identity alone for the same reason. */
  listConfirmed(reportUnreadable: (error: unknown) => void): Promise<ReadonlyArray<string>>;
  /** Moves the row only while it is exactly `judged`, whose every field its caller may have relied on; `null` when it is another. */
  compareAndSetState(
    judged: ConfirmedProcessInstanceRecord,
    next: ConfirmedProcessInstanceState,
  ): Promise<ConfirmedProcessInstanceRecord | null>;
  /**
   * Puts `held`, a start the engine confirmed under its address, in the place of `judged`, which is not `confirmed` or is this start
   * without its command, while the row is exactly that; `null` when it is another. The row is `confirmed` with it and
   * its starter, and pending for both subscribers.
   */
  takeOver(
    judged: ConfirmedProcessInstanceRecord,
    held: ConfirmedProcessInstanceStart,
  ): Promise<ConfirmedProcessInstanceRecord | null>;
  /**
   * Ends the delivery of `delivered` to one subscriber; `null` when the row holds another start by now. Its pending markers
   * may differ, since the other subscriber's delivery ends by itself.
   */
  acknowledge(
    delivered: ConfirmedProcessInstanceRecord,
    subscriber: ConfirmedProcessInstanceSubscriber,
  ): Promise<ConfirmedProcessInstanceRecord | null>;
}

/** `businessKey` is there where the instance's start named one and the platform knows the start's command. */
export type ConfirmedProcessInstanceOperatePublication =
  ConfirmedProcessInstancePublication & Readonly<{ businessKey?: string }>;

/** Operate receives the exact public identity plus Product 1's opaque locator, and the business key. */
export interface ConfirmedProcessInstanceOperateSubscriber {
  recordConfirmedProcessInstance(
    publication: ConfirmedProcessInstanceOperatePublication,
  ): Promise<void>;
}

/** Work subscriber receives the exact public identity plus private opaque locator. */
export interface ConfirmedProcessInstanceWorkSubscriber {
  recordConfirmedProcessInstance(
    publication: ConfirmedProcessInstancePublication,
  ): Promise<void>;
}

/** Product 1 owns locator minting; Definitions persists only its opaque wire value. */
export interface ProcessWorkLocatorFactory {
  canonicalLocator(processInstanceId: string): string;
}

/**
 * `matching` only once the retained start committed; before its verdict it is `pending`, and ended uncommitted `notCommitted`.
 * It is `failing` while the engine fails again and again to carry the instance on, which says nothing of its verdict.
 */
export type DirectProcessInstanceDescription = Readonly<{
  status: "matching" | "pending" | "failing" | "notCommitted" | "missing" | "divergent" | "unavailable";
  /** With `divergent` alone: the version the start at the address runs, where it retained one. */
  held?: HeldDefinition;
  /** With `notCommitted` alone: why the engine refused the start, `null` where its chain does not tell. */
  refusal?: EngineRefusal | null;
}>;

/** What the engine tells of a start that went on: `found` that it held this very one already, and `provesStarter` beside it that the start holds the name of who asked for it now. */
export type FoundStart = Readonly<{ found?: true; provesStarter?: true }>;

export type DirectProcessInstanceDispatchResult =
  | (Readonly<{ status: "started" }> & FoundStart)
  | Readonly<{ status: "addressTaken" }>
  | Readonly<{
      status: "rejected" | "integrityFailure";
      evidence: string;
      /** Only of a start that the engine took and refused, `null` where its chain does not tell why. */
      refusal?: EngineRefusal | null;
    }>;

/**
 * `start` does nothing but send the start. `undecided` names what the deployment, and not the start, keeps back, so the row
 * stays `reserved`; the other refusals are ones the engine would meet again, so the start is never sent.
 */
export type DirectProcessInstanceReadiness =
  | Readonly<{ status: "ready"; start: () => Promise<DirectProcessInstanceDispatchResult> }>
  | Readonly<{ status: "undecided" | "rejected" | "integrityFailure"; evidence: string }>;

/** Product 1 start/describe capability over one already persisted exact intent. */
export interface DirectProcessInstanceHost {
  /**
   * Reads everything the start needs and sends nothing. A row is dispatched once only, and a failure after that right is
   * taken counts as a start that may have been sent; so whatever can fail without having sent it fails here, where a
   * thrown error leaves the row `reserved` for a later dispatch.
   */
  ready(
    reservation: DirectProcessInstanceReservation,
  ): Promise<DirectProcessInstanceReadiness>;
  describe(
    reservation: DirectProcessInstanceReservation,
  ): Promise<DirectProcessInstanceDescription>;
}

/** The engine took the start and refused it, so that nothing runs under its identity; its row ends as `integrityFailure`. */
export class ConfirmedProcessInstanceRefusedError extends Error {
  readonly refusal: EngineRefusal | null;

  constructor(processInstanceId: string, refusal: EngineRefusal | null) {
    super(`the engine refused the start of Process instance ${processInstanceId}: ${refusal === null ? "its reason is no longer known" : `${refusal.outcome} ${refusal.code ?? ""}`.trimEnd()}`);
    this.name = "ConfirmedProcessInstanceRefusedError";
    this.refusal = refusal;
  }
}

export class ConfirmedProcessInstanceIntegrityError extends Error {
  readonly processInstanceId: string;

  /** `evidence` names the observation that failed, so the operator log can tell the integrity paths apart. */
  constructor(processInstanceId: string, evidence?: string) {
    super(
      `confirmed Process instance ${processInstanceId} failed integrity validation` +
        (evidence === undefined ? "" : `: ${evidence}`),
    );
    this.name = "ConfirmedProcessInstanceIntegrityError";
    this.processInstanceId = processInstanceId;
  }
}

export class ConfirmedProcessInstanceStoredValueError extends Error {
  constructor(cause: unknown) {
    super("stored confirmed Process instance is invalid", { cause });
    this.name = "ConfirmedProcessInstanceStoredValueError";
  }
}
