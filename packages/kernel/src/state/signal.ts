/**
 * The cross-feature signal protocol, transcribed from `Kernel/State/Signal.lean`: `Signal`, the request a feature queues
 * for another feature's mechanism, which `step.ts` hands to the owning hook before any token moves, and the values only
 * it carries: the status an instance ends with (`InstanceStatus`), what a completing occurrence writes as it leaves
 * (`Outputs`) and how a write lands (`WriteRule`, `Writer`). Part of `state.ts`, which re-exports it and queues each
 * signal (`signal`).
 */
import { assertNever, type ElementId, type LocalValues } from "../il/types.js";
import type { WriteSource } from "./journal.js";
import type {
  BeginRequest, Binding, Fired, InstanceFailure, ItemKey, Leave, OccurrenceId, OccurrenceName, Origin, Raised, Resume, ScopeOccurrenceId,
  WriteEvent,
} from "./token.js";

export enum InstanceStatus { Running = "running", Completed = "completed", Cancelled = "cancelled", Failed = "failed", Terminated = "terminated" }

/**
 * How the instance ended, as its process's end listeners are marked (Lean's `InstanceStatus.endMark?`): `null` while it
 * runs, else whether it was cancelled.
 */
export function instanceStatusEndMark(status: InstanceStatus): boolean | null {
  switch (status) {
    case InstanceStatus.Running:
      return null;
    case InstanceStatus.Cancelled:
      return true;
    case InstanceStatus.Completed:
    case InstanceStatus.Failed:
    case InstanceStatus.Terminated:
      return false;
  }
  return assertNever(status);
}

/** Whether the instance still takes inputs: every other status is final. */
export function instanceStatusIsRunning(status: InstanceStatus): boolean {
  return instanceStatusEndMark(status) === null;
}

/** The status's published name. */
export function instanceStatusName(status: InstanceStatus): string {
  switch (status) {
    case InstanceStatus.Running:
      return "running";
    case InstanceStatus.Completed:
      return "completed";
    case InstanceStatus.Cancelled:
      return "cancelled";
    case InstanceStatus.Failed:
      return "failed";
    case InstanceStatus.Terminated:
      return "terminated";
  }
  return assertNever(status);
}

/** `Outputs`'s variants. */
export enum OutputsTag {
  Values = "values",
  Activity = "activity",
  Scope = "scope",
}

/**
 * What a completing occurrence writes as it leaves, resolved by `step.ts` `resolveOutputs` when the completion runs
 * (`Kernel.Outputs`).
 */
export type Outputs =
  | { readonly tag: OutputsTag.Values; readonly writes: readonly Binding[] }
  | {
      readonly tag: OutputsTag.Activity;
      readonly unconsumed: LocalValues;
      readonly installed: readonly Binding[];
      readonly values: readonly Binding[];
    }
  | { readonly tag: OutputsTag.Scope; readonly scope: ScopeOccurrenceId };

/** `Outputs.values`. */
export function outputValues(writes: readonly Binding[]): Outputs {
  return { tag: OutputsTag.Values, writes };
}

/** `Outputs.activity`. */
export function activityOutputs(unconsumed: LocalValues, installed: readonly Binding[], values: readonly Binding[]): Outputs {
  return { tag: OutputsTag.Activity, unconsumed, installed, values };
}

/** Where writes land (`feature/data.ts`). */
export enum WriteRule {
  /**
   * The innermost scope that binds the name, else the instance root when its process declares the name; any other name
   * follows `ProfileOptions.undeclaredWrite`.
   */
  Outward = "outward",
  /** The writing scope's own variables, the rule of one Multi-Instance instance's output. */
  Own = "own",
}

/** How a write lands and who makes it. */
export interface Writer {
  readonly rule: WriteRule;
  readonly source: WriteSource;
  /**
   * The names among the writes that the transaction alone holds (`State.transients`), absent for none. No site hands any on
   * yet: an input's marks are rejected (`TransientMark`, R-41).
   */
  readonly transients?: readonly string[];
  /**
   * Whether the writes are offered to Conditional items (`Hooks.written`), absent for offered. A worker's variables on a
   * failure that keeps its task are journalled but never offered: CIB delays their variable events until an atomic
   * operation that the failure's command never runs, and drops them with it (`PvmExecutionImpl.java:1981,1999-2012`,
   * CIB-EXT-0066).
   */
  readonly offered?: boolean;
}

/**
 * Guarded type: `step.ts` owns matching on it. The cross-feature protocol: a feature that needs another feature's
 * mechanism enqueues a signal, and `Step` hands it to the owning hook before any token moves.
 */
export enum SignalTag {
  Raise = "raise",
  /** Begin a flow-node occurrence without a token. */
  Begin = "begin",
  /** The occurrence is done: `Step`'s one completion pipeline runs. */
  Complete = "complete",
  /** Write without ending an occurrence (`EscalationHandler:60`, PC-SCOPE-06). */
  Write = "write",
  /** Delete variables, as seen from `scope`. */
  Remove = "remove",
  /** Begin and complete a fresh occurrence of `element` at once. */
  Occur = "occur",
  /** Cancel the occurrence wherever it stands. */
  Cancel = "cancel",
  /** Fire the open item before anything queued behind this signal (`ThrowSignalEventActivityBehavior#execute`). */
  Fire = "fire",
  /** End the process instance with `status`, recording `failure`. */
  EndInstance = "endInstance",
  /** Run the compensation handlers retained in `scope` for `trigger`. */
  Compensate = "compensate",
  /** The left handler context `context` released readiness work of the run in `scope`, run as a unit of its own (DC30). */
  CompensationReady = "compensationReady",
  /**
   * The scope occurrence `scope` is interrupted by its Event Sub-Process `element`, whose firing withdrew it and stood its
   * `asyncBefore` as a job (R-06): clear all but the jobs `element` still stands there, behind the work queued before the
   * firing (#151, `step/stale.ts`).
   */
  Interrupt = "interrupt",
  /** Re-evaluate the InputSet of the held occurrence `occurrence`, which a write may have made available (`step/release.ts`). */
  Release = "release",
}

export type Signal =
  | { readonly tag: SignalTag.Raise; readonly event: Raised; readonly origin: Origin }
  | { readonly tag: SignalTag.Begin; readonly request: BeginRequest }
  | {
      readonly tag: SignalTag.Complete;
      readonly occurrence: OccurrenceId;
      readonly leave: Leave;
      readonly outputs: Outputs;
      readonly rule: WriteRule;
    }
  | { readonly tag: SignalTag.Write; readonly scope: ScopeOccurrenceId; readonly writes: readonly Binding[]; readonly writer: Writer }
  | { readonly tag: SignalTag.Remove; readonly scope: ScopeOccurrenceId; readonly names: readonly string[]; readonly source: WriteSource }
  | {
      readonly tag: SignalTag.Occur;
      readonly element: ElementId;
      readonly scope: ScopeOccurrenceId;
      readonly leave: Leave;
      readonly writes: readonly Binding[];
      readonly rule: WriteRule;
      /**
       * The writes a raise left unoffered (`Origin.offers`), and an interrupting boundary's catch its own micro-step's
       * (`carryUnoffered`), which the caught boundary's begin offers; none elsewhere.
       */
      readonly offers?: readonly WriteEvent[];
    }
  | { readonly tag: SignalTag.Cancel; readonly occurrence: OccurrenceId }
  | { readonly tag: SignalTag.Fire; readonly item: ItemKey; readonly fired: Fired }
  | { readonly tag: SignalTag.EndInstance; readonly status: InstanceStatus; readonly failure: InstanceFailure | null }
  | {
      readonly tag: SignalTag.Compensate;
      readonly scope: ScopeOccurrenceId;
      readonly activity: ElementId | null;
      readonly trigger: OccurrenceName;
      readonly leave: OccurrenceId | null;
      readonly resume: Resume | null;
    }
  | { readonly tag: SignalTag.CompensationReady; readonly scope: ScopeOccurrenceId; readonly trigger: OccurrenceName; readonly ordinal: number }
  | { readonly tag: SignalTag.Interrupt; readonly scope: ScopeOccurrenceId; readonly element: ElementId }
  | { readonly tag: SignalTag.Release; readonly occurrence: OccurrenceId };

/** `Signal.complete`. */
export function completeSignal(occurrence: OccurrenceId, leave: Leave, outputs: Outputs, rule: WriteRule): Signal {
  return { tag: SignalTag.Complete, occurrence, leave, outputs, rule };
}
