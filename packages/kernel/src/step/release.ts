/**
 * The release of held occurrences, transcribed from `Kernel/Step/Release.lean`: a micro-step that writes a variable, a
 * deletion included, queues one `release` signal per held occurrence the write may make available, behind the
 * Conditional firings the same writes queued (`queueReleases`), and the signal's unit runs the occurrence's arrival again
 * (`releaseHeld`), BPMN 2.0.2 §10.4.2's re-evaluation of a waiting InputSet. `step.ts` applies them.
 */
import { elementActivity, elementScope, mergeSort, programElement, type ElementId, type Program } from "../il/types.js";
import { meets, releaseReads } from "../il/reads.js";
import {
  SemanticCause, SignalTag, committed, compareOccurrenceId, keyOf, occurrenceIdParts, occurrenceOf, orderedGet,
  ownedBy, semanticFailure, signal,
  type Binding, type Occurrence, type OccurrenceId, type Outcome, type State, type WriteEvent,
  activationRoleIsElement,
} from "../state.js";
import { ctxPositionLe, heldWithin, inSubtree, takeHeld, type Ctx, type Hooks } from "../hooks.js";
import { activityEntry, runStages, scopeEntry } from "./begin.js";
import { deferred } from "./jobs.js";

/** Lean's `Step.triggers`: whether a write of `name` may change the availability of a held occurrence of `element`. */
function triggers(program: Program, element: ElementId, name: string): boolean {
  const found = programElement(program, element);
  return found !== null && meets(releaseReads(program, found), { names: [name], all: false });
}

/**
 * Lean's `Step.releases`: the held occurrences the writes may release, each once, by position (DC25). A held
 * Multi-Instance body is never released: its arrival's contract reads the body's start as the draft's newest, which a
 * release cannot give (PLAN:A5b).
 */
export function releases(ctx: Ctx, writes: readonly WriteEvent[], state: State): readonly Occurrence[] {
  const found: OccurrenceId[] = [];
  for (const write of writes) {
    for (const held of heldWithin(state, write.scope)) {
      if (inSubtree(state, write.scope, held.scope) && triggers(ctx.program, occurrenceIdParts(held.occurrence).element, write.name) &&
        !found.some((id) => compareOccurrenceId(id, held.occurrence) === 0)) found.push(held.occurrence);
    }
  }
  const le = ctxPositionLe(ctx, state);
  const occurrences = found.flatMap((id) => {
    const occurrence = occurrenceOf(state, id);
    return occurrence === null || !activationRoleIsElement(occurrence.role) ? [] : [occurrence];
  });
  return mergeSort(occurrences, (a, b) => le(a.position, b.position));
}

/** Lean's `Step.queueReleases`: a `release` for each occurrence `releases` finds, behind what the micro-step queued. */
export function queueReleases(ctx: Ctx, writes: readonly WriteEvent[], state: State): State {
  return releases(ctx, writes, state).reduce((current, occurrence) => signal(current, { tag: SignalTag.Release, occurrence: occurrence.id }), state);
}

/** Lean's `Step.recordActivation`: the one writer of `Transition.activated`. */
function recordActivation(state: State, occurrence: Occurrence): State {
  return { ...state, draft: { ...state.draft, activated: [...state.draft.activated, keyOf(state, occurrence)] } };
}

/**
 * Lean's `Step.rearrive`: the begin pipeline a released occurrence runs again (`runStages`), an
 * Activity's or a Scope's, the only elements whose entry holds, so the subscriptions its entry creates are opened only
 * once it is released. A held Event Sub-Process enters with the start values `writes` its hold kept and no reservation,
 * which its hold cancelled (`feature/scopes.ts#heldStart`), so its start begins afresh; its Error stays the one the
 * state records, and an interrupting one's clearing again finds its scope occurrence cleared already (R-24).
 */
function rearrive(hooks: Hooks, ctx: Ctx, occurrence: Occurrence, writes: readonly Binding[], state: State): Outcome {
  const element = programElement(ctx.program, occurrence.element);
  const activity = element === null ? null : elementActivity(element);
  if (activity !== null) return runStages(hooks, ctx, occurrence, activityEntry(hooks, ctx, activity[0], activity[1], occurrence, state));
  const scope = element === null ? null : elementScope(element);
  if (scope === null) return semanticFailure(SemanticCause.Invariant, "held-occurrence-unarrivable");
  return runStages(hooks, ctx, occurrence,
    scopeEntry(hooks, ctx, scope[0], scope[1], occurrence, { inner: null, handled: state.handledError, locals: [] }, writes, state));
}

/**
 * Lean's `Step.releaseHeld`: the unit of `Signal.release`. An occurrence no longer held changes nothing. A held one, begun,
 * of the element role and owning no scope occurrence, runs its arrival again (`rearrive`) from the state without its
 * held entry, past the boundary its begin crossed (`deferred`): an arrival that holds it again leaves the state the unit
 * started from, so no second Ready is journalled; otherwise it is activated. Ownership is asked of the owner index
 * (`ownedBy`), one lookup, never a pass over the scope occurrences.
 */
export function releaseHeld(hooks: Hooks, ctx: Ctx, id: OccurrenceId, state: State): Outcome {
  const held = orderedGet(state.slots.held, id, compareOccurrenceId);
  if (held === undefined) return committed(state);
  const occurrence = occurrenceOf(state, id);
  if (occurrence === null) return semanticFailure(SemanticCause.Invariant, "held-occurrence-gone");
  if (!occurrence.begun || !activationRoleIsElement(occurrence.role) || ownedBy(state, id).length > 0) {
    return semanticFailure(SemanticCause.Invariant, "held-occurrence-unready");
  }
  const next = deferred(ctx.program, state, rearrive(hooks, ctx, occurrence, held.writes, takeHeld(state, id)));
  if (!next.ok) return next;
  return committed(orderedGet(next.value.slots.held, id, compareOccurrenceId) === undefined ? recordActivation(next.value, occurrence) : state);
}
