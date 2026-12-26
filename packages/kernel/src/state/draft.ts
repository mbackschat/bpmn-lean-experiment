/**
 * The running micro-step's draft, transcribed from `Kernel/State/Draft.lean`: the facts a micro-step records while it runs
 * and the one builder that turns them into its journal entry (`draftTransition`), so a fact the journal gains is copied in
 * one place. Part of `state.ts`, which re-exports it.
 */
import { type ElementId, type Value } from "../il/types.js";
import { type Occurrence, type OrderedMap, type ScopeOccurrence } from "./busy.js";
import {
  type Cause, type DecisionFact, type DroppedFact, type InstanceFact, type OpenedFact, type WriteFact, type OccurrenceKey, type ScopeOccurrenceId, type StartedFact, type Terminal, type Transition,
} from "./journal.js";

/**
 * A scope occurrence a removal took, with the variables it held then: the frame a cancelled occurrence's end listeners
 * still read and write in, as CIB runs them before it removes the execution (`PvmExecutionImpl.java:362-368`).
 */
export interface RemovedFrame {
  readonly entry: ScopeOccurrence;
  readonly variables: OrderedMap<string, Value>;
}

/**
 * The facts of the micro-step in progress, which `step.ts` turns into one `Transition`. `cancelled` holds the
 * occurrences cancelled whose end listeners had not raised (`State.endRaised`), for `Hooks.cancelled` after the
 * micro-step, and `frames` the scope occurrences removed with them, in removal order.
 */
export interface Draft {
  readonly started: readonly StartedFact[];
  readonly ended: readonly (readonly [OccurrenceKey, Terminal])[];
  readonly cancelled: readonly Occurrence[];
  readonly ready: readonly OccurrenceKey[];
  readonly activated: readonly OccurrenceKey[];
  /** Absent when empty, since the host encodes committed state whole; read through `instanceFacts`. */
  readonly instances?: readonly InstanceFact[];
  /** Absent when empty, as `instances`; read through `writeFacts`. */
  readonly writes?: readonly WriteFact[];
  /** Absent when empty, as `instances`. */
  readonly dropped?: readonly DroppedFact[];
  /** Absent when empty, as `instances`. */
  readonly opened?: readonly OpenedFact[];
  /** Absent when empty, as `instances`. */
  readonly decisions?: readonly DecisionFact[];
  /** Absent when empty, as `instances`. */
  readonly frames?: readonly RemovedFrame[];
  /**
   * How many of the micro-step's writes (`State.writes`, the first ones) a stage already offered to the open Conditional
   * items (`step/begin.ts#offerEntry`, `#offerBegun`) or a raise or a catch carries to its catcher (`carryUnoffered`), so
   * `step.ts#conclude` offers only the rest: a write is offered only to the items open when it was made, but for an
   * instance's delayed writes, which its root start Event's begin offers to the root's Event Sub-Process starts opened
   * after them (`step/begin.ts#offerDelayed`, CIB-INT-0100).
   */
  readonly offered: number;
}

export const emptyDraft: Draft = { started: [], ended: [], cancelled: [], ready: [], activated: [], offered: 0 };

/**
 * Lean's `Draft.transition`: the journal entry of the micro-step that drafted `draft`, which `cause` ran, at `element` where
 * it has one, in the scope occurrence `owner`. `cancelled`, `frames` and `offered` serve the running micro-step alone and are not
 * journalled.
 */
export function draftTransition(draft: Draft, cause: Cause, element: ElementId | null, owner: ScopeOccurrenceId): Transition {
  return { cause, element, owner, started: draft.started, ended: draft.ended, ready: draft.ready, activated: draft.activated,
    ...(draft.instances === undefined ? {} : { instances: draft.instances }),
    ...(draft.writes === undefined ? {} : { writes: draft.writes }),
    ...(draft.dropped === undefined ? {} : { dropped: draft.dropped }),
    ...(draft.opened === undefined ? {} : { opened: draft.opened }),
    ...(draft.decisions === undefined ? {} : { decisions: draft.decisions }) };
}
