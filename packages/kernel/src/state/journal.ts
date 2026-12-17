/**
 * The occurrence journal, transcribed from `Kernel/State/Journal.lean`: the facts each micro-step records about the
 * occurrences it began and ended, each named by its public key (`key.ts`'s `OccurrenceKey`) and the activation counter
 * that numbers a key's activation. Part of `state.ts`, which
 * re-exports it.
 */
import { type DefinitionRef, type ElementId, type FlowId } from "../il/types.js";
import { type InstanceName, type OccurrenceKey, type ScopeOccurrenceId } from "./slots.js";
import { type InputTag } from "./wait.js";
/** Re-exported for `draft.ts`, as Lean's `Kernel.State.Draft` sees the keys only through the modules it imports. */
export { type OccurrenceKey, type ScopeOccurrenceId };

export enum Terminal { Completed = "completed", Cancelled = "cancelled" }

/** What caused a micro-step. */
export enum CauseTag { Input = "input", Signal = "signal", Arrive = "arrive", Idle = "idle" }

export type Cause =
  | { readonly tag: CauseTag.Input; readonly input: InputTag }
  | { readonly tag: CauseTag.Signal; readonly name: string }
  | { readonly tag: CauseTag.Arrive; readonly flow: FlowId }
  | { readonly tag: CauseTag.Idle; readonly scope: ScopeOccurrenceId };

/**
 * An occurrence began: its key, its parent's key and its element's source type. `parent` is the occurrence that owns the
 * nearest enclosing scope occurrence, `null` at its process instance's root, written at begin (Lean's `StartedFact`).
 */
export interface StartedFact {
  readonly occurrence: OccurrenceKey;
  readonly parent: OccurrenceKey | null;
  readonly sourceType: string;
}

/**
 * A process instance began (Lean's `InstanceFact`): its name, its definition, its business key and the Call occurrence
 * that called it. The root instance's record names no definition (the program's own process) and no caller.
 */
export interface InstanceFact {
  readonly processInstanceId: InstanceName;
  readonly definition: DefinitionRef | null;
  readonly businessKey: string | null;
  readonly caller: OccurrenceKey | null;
}

/** Who wrote a variable (`WriteSource`). */
export enum WriteSourceTag { Occurrence = "occurrence", Take = "take", Instance = "instance", Command = "command" }

/**
 * Who wrote a variable, as CIB's history names it (`DefaultHistoryEventProducer.java:416-421`): a flow-node occurrence; a
 * listener at the take of a sequence flow, which has none; the process instance, for the values it begins with; or a
 * host's command.
 */
export type WriteSource =
  | { readonly tag: WriteSourceTag.Occurrence; readonly key: OccurrenceKey }
  | { readonly tag: WriteSourceTag.Take; readonly flow: FlowId; readonly scope: ScopeOccurrenceId }
  | { readonly tag: WriteSourceTag.Instance; readonly name: InstanceName }
  | { readonly tag: WriteSourceTag.Command };

/**
 * One micro-step's occurrence facts. `ready` names the occurrences the micro-step leaves in BPMN's Ready state (BPMN
 * 2.0.2 §13.3.2, Fig. 13.2): begun, their InputSet unavailable (§10.4.2); `hooks.ts#hold` is its only writer.
 * `activated` names the held occurrences the micro-step moves from Ready to Active, their InputSet available at their
 * release; `step/release.ts#recordActivation` is its only writer.
 */
export interface Transition {
  readonly cause: Cause;
  readonly element: ElementId | null;
  readonly owner: ScopeOccurrenceId;
  readonly started: readonly StartedFact[];
  readonly ended: readonly (readonly [OccurrenceKey, Terminal])[];
  readonly ready: readonly OccurrenceKey[];
  readonly activated: readonly OccurrenceKey[];
  /** Absent when empty, since the host encodes committed state whole; read through `instanceFacts`. */
  readonly instances?: readonly InstanceFact[];
}

/** Lean's `Transition.instances` and `Draft.instances`: the process-instance records, which the record omits when empty. */
export function instanceFacts(facts: { readonly instances?: readonly InstanceFact[] }): readonly InstanceFact[] {
  return facts.instances ?? [];
}
