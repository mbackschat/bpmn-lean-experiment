/**
 * Raised events and instance failures, transcribed from `Kernel/State/Raise.lean`: what a thrown event carries and
 * where its search starts, and how a process instance fails. Part of `state.ts`, which re-exports it.
 */
import { assertNever, type ElementId } from "../il/types.js";
import { type ActivationRole, type Binding, type DecidedCatch, type Issue, type OccurrenceId, type OccurrenceName, type ScopeOccurrenceId } from "./slots.js";
import type { WriteEvent } from "./fired.js";

/**
 * Guarded type: `feature/propagation` owns matching on it; `feature/subscriptions`' `catches` is the cross-owner
 * query. A thrown event that propagates to a catcher.
 */
export enum RaisedTag { Error = "error", Escalation = "escalation", Cancel = "cancel" }

export type Raised =
  | { readonly tag: RaisedTag.Error; readonly code: string; readonly message: string | null }
  | { readonly tag: RaisedTag.Escalation; readonly code: string }
  | { readonly tag: RaisedTag.Cancel };

export function raisedIsCancel(raised: Raised): boolean {
  switch (raised.tag) {
    case RaisedTag.Cancel: return true;
    case RaisedTag.Error: case RaisedTag.Escalation: return false;
  }
  return assertNever(raised);
}

/**
 * Where a raised event starts its search: the throwing element, the scope occurrence it ran in, its activation and
 * `thrower`, the key of the occurrence that threw it, which the search reads to find the thrower, never its public
 * activation; `null` for a flow's take listener, whose source occurrence has left (R-18), which `role` names. `host` is the Activity occurrence that raised it, whose boundaries are searched first; `null` for a throw
 * Event.
 */
export interface Origin {
  readonly element: ElementId;
  readonly scope: ScopeOccurrenceId;
  readonly activation: Issue;
  readonly thrower: OccurrenceId | null;
  readonly host: OccurrenceId | null;
  /**
   * The result an effect's business Error carries while `host` still runs, its mapped Error-path outputs not yet
   * written (`Propagation.raise`).
   */
  readonly patch: readonly Binding[];
  /** The catch an Error exit's re-raise takes as recorded at the throw (`DecidedCatch`), searching nothing else. */
  readonly decided: DecidedCatch | null;
  /**
   * The counter `activation` numbers on, which the thrower's public name carries (`throwerRef`): a Multi-Instance body's
   * for a take listener's raise on a flow the body left by (R-18); absent, the element's own, Lean's default.
   */
  readonly role?: ActivationRole;
  /**
   * The writes a raising listener's micro-step left unoffered, which the raise offers once its catch is decided, or hands
   * to a catcher that begins at once (`raiseCarrying`, R-18's witness 6); absent, none, Lean's default.
   */
  readonly offers?: readonly WriteEvent[];
}

/**
 * The failure of a process instance: the Error, the occurrence it surfaced at, and the named occurrences related to it
 * (a compensation failure names its trigger and handler).
 */
export interface InstanceFailure {
  readonly code: string;
  readonly message: string | null;
  readonly occurrence: OccurrenceName;
  readonly related: readonly (readonly [string, OccurrenceName])[];
}
