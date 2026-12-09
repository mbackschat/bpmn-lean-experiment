/**
 * The occurrence journal, transcribed from `Kernel/State/Journal.lean`: the facts each micro-step records about the
 * occurrences it began and ended, each named by its public key (`key.ts`'s `OccurrenceKey`), the transaction-boundary
 * marks an occurrence carries and the activation counter that numbers a key's activation. Part of `state.ts`, which
 * re-exports it.
 */
import {
  type DefinitionRef, elementEnvelope, elementIncoming, elementJobAfter, elementJobBefore, elementOutgoing, programElement,
  type ElementId, type FlowId, type Program,
} from "../il/types.js";
import { activationRoleIsElement, activationRoleIsJob, type InstanceName, type OccurrenceKey, type ScopeOccurrenceId } from "./slots.js";
import { type InputTag } from "./wait.js";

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

/**
 * Lean's `marks`: the `asyncBefore` and `asyncAfter` marks of the occurrence `key` that its closure crosses: a
 * Multi-Instance Activity's envelope marks its body, and its loop characteristics mark each instance (CIB-EXT-0027,
 * `BpmnParse#parseMultiInstanceLoopCharacteristics`). A mark a job stands for (PLAN:J design D) is none, as the job's run
 * is a transaction of its own; an element with no incoming flow begins without a job, and one with no outgoing flow
 * leaves none, so their marks stay.
 */
export function marks(program: Program, key: OccurrenceKey): readonly [boolean, boolean] {
  const found = programElement(program, key.element);
  const envelope = found === null ? null : elementEnvelope(found);
  // A job's anchor carries no asynchronous mark of its element.
  if (found === null || envelope === null || activationRoleIsJob(key.role)) return [false, false];
  // CIB skips loop marks on a compensation handler (`BpmnParse.java:2416`); admission refuses a Multi-Instance handler.
  const loop = activationRoleIsElement(key.role) ? envelope.multiInstance : null;
  if (loop !== null) return [loop.asyncBefore, loop.asyncAfter];
  if (!activationRoleIsElement(key.role)) return [envelope.asyncBefore, envelope.asyncAfter];
  return [
    envelope.asyncBefore && !(elementJobBefore(found) && elementIncoming(found).length > 0),
    envelope.asyncAfter && !(elementJobAfter(found) && elementOutgoing(found).length > 0),
  ];
}
