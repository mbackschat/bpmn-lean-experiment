/**
 * The compensation order of one closure's records, transcribed from `Kernel/Admission/Flow/Order.lean`.
 *
 * Under `BranchSchedule.OrderInvariant` `feature/compensation.ts`'s `completedBefore` orders two records completed in
 * one closure by the structural order of their subjects (`structurallyBefore`), never by the order the closure ran them
 * in, which no input states (COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c)). So admission refuses a model in which one
 * Compensation throw or Cancel End may meet two records of one closure whose order `precedes` needs and the structural
 * order cannot give: a subject that may complete again after itself in the closure it completed in
 * (`compensation.repeatsInClosure`), a sequential Multi-Instance Sub-Process whose instances may complete in one closure
 * (`compensation.sequentialInstancesInClosure`), and two dependent subjects that may complete in one closure unless one
 * completes after the other there and not the other way round, as the structural order has it
 * (`compensation.unorderedDependency`). Records of one closure that §13.5.5 leaves unordered, parallel instances and
 * independent subjects, stay admitted. This is a forward-compatible restriction: a later causal order may admit these
 * models by ordering their records within the closure.
 *
 * A closure begins where an input begins one: the process starting, a waiting element completing, a boundary firing,
 * an Event Sub-Process starting, a variable command writing. Its walk completes a Scope or a Call only where something in
 * it ends (`concurrency.ts` `closureOrder`), and goes on past every parked Inclusive join it may release (`settledWalk`).
 * What runs after a subject in its closure is more than what its completion begins: an Inclusive join fires at rest, after all
 * else the closure began, and again for a second token on the same flow (`laterThan`).
 * Every walk these checks read is checked (`checkedWalk`): one the checker does not accept may
 * miss what completes, and no answer built on it is conservative, since a completion more can admit a pair as well as
 * refuse one, so a check that needs it refuses with `flow.concurrentInterference`, naming the element the walk starts
 * from, as the concurrency checks refuse a closure the checker does not accept.
 */
import {
  BranchSchedule,
  assertNever,
  elementEnvelope,
  elementHeader,
  elementScope,
  programElement,
  type Element,
  type ElementId,
  type Program,
} from "../../il/types.js";
import { meets, programInterior, subjectData } from "../../il/footprint.js";
import { flowReaches, structurallyBefore } from "../../il/paths.js";
import {
  ancestors,
  handlersOf,
  subjectsOf,
  toComplete,
  type Closure,
  type Reading,
} from "./closure.js";
import { begunBy, endsAlone, inputClosures, instanceClosure, settledWalk } from "./concurrency.js";
import { inclusiveJoin, parkedAt, releasedBeside, restAt, restBeside, type Beside } from "./level.js";
import { anchorOf, enclosingAcross, passedBy } from "./occurrences.js";

/** A refusal: its code, the subject it names and the other subject of a pair. */
export type Unordered = readonly [string, ElementId, readonly ElementId[]];

/** Whether `element` names a compensation handler. */
function compensable(element: Element): boolean {
  return (elementEnvelope(element)?.compensationHandlers ?? []).length > 0;
}

/** Whether `element` is a Multi-Instance Sub-Process or Transaction, whose body keeps its instances' records. */
function multiInstanceScope(element: Element): boolean {
  return elementScope(element) !== null && (elementEnvelope(element)?.multiInstance ?? null) !== null;
}

/**
 * A Multi-Instance Sub-Process without a handler of its own holding compensable work: each instance leaves one group
 * record of the records inside it (I9).
 */
function group(program: Program, element: Element): boolean {
  return multiInstanceScope(element) && !compensable(element) && programInterior(program, element).some(compensable);
}

/** The subjects of compensation records: the compensable elements, then the groups, each in program order. */
function subjects(program: Program): Element[] {
  return [...program.elements.filter(compensable), ...program.elements.filter((element) => group(program, element))];
}

/**
 * Where `element`'s records are kept while a trigger may meet them: the nearest enclosing Scope that keeps records as
 * its children, one with a handler or a Multi-Instance body; `null` at the process level.
 */
function home(program: Program, element: Element): ElementId | null {
  const scope = ancestors(program, elementHeader(element).parent).find((entry) => compensable(entry) || multiInstanceScope(entry));
  return scope === undefined ? null : elementHeader(scope).id;
}

/**
 * Whether one Compensation throw or Cancel End may compensate records of both subjects: a group's are found through
 * the records inside it.
 */
function together(reading: Reading, program: Program, first: Element, second: Element): boolean {
  const covers = (covered: readonly ElementId[], subject: Element): boolean =>
    covered.includes(elementHeader(subject).id) ||
    (group(program, subject) && programInterior(program, subject).some((inner) => covered.includes(elementHeader(inner).id)));
  return program.elements.filter(reading.compensates).some((thrower) => {
    const covered = handlersOf(reading, program, thrower).flatMap((handlerElement) => subjectsOf(program, handlerElement));
    return covers(covered, first) && covers(covered, second);
  });
}

/** Whether `inner` lies in the Scope `outer`. */
function liesIn(program: Program, inner: Element, outer: ElementId): boolean {
  return ancestors(program, elementHeader(inner).parent).some((entry) => elementHeader(entry).id === outer);
}

/** What may run after a subject in one closure, `null` where the checker does not accept the walk. */
type Later = (subject: ElementId) => Closure | null;

/**
 * What the checks of this module walk with: where two tokens of one level may rest at once (`restBeside`), asked only where the
 * program holds an Inclusive join, and the reading whose parked joins it gives. The concurrency checks read a looser table, the
 * one their law states; here a join too many would refuse a loop whose rounds an input separates.
 */
function exactly(read: Reading, program: Program): readonly [Beside, Reading] {
  const beside: Beside = program.elements.some(inclusiveJoin) ? restBeside(program) : () => true;
  return [beside, { ...read, releases: releasedBeside(program, (join, id) => parkedAt(beside, join, id)) }];
}

/** What each closure an input begins may complete, `null` for one the checker does not accept. */
export function completions(read: Reading, program: Program): Array<readonly ElementId[] | null> {
  return inputClosures(exactly(read, program)[1], program).map(([, closure]) => (closure.checked ? closure.completed : null));
}

/**
 * Whether the Inclusive join `join` may fire for a token that rests beside the one that runs `subject` (`beside`): in some
 * level around both, two tokens may rest at once at what holds the one and at what holds the other.
 */
function firesBeside(program: Program, beside: Beside, subject: Element, join: Element): boolean {
  const around = enclosingAcross(program, subject), other = enclosingAcross(program, join);
  return around === null || other === null || [elementHeader(subject).id, ...around].some((first) =>
    [elementHeader(join).id, ...other].some((second) => first !== second && restAt(beside, first, second)));
}

/**
 * All that may run after `subject` completed, in the closure it completed in, one of `closures`: what its completion begins
 * (`begunBy`), and what each Inclusive join runs that the closure fires for another token (`firesBeside`), the subject's own
 * way there included. A join fires at rest, once nothing else the closure began is left to run (`step.ts` `settle`), so what
 * it runs comes after the subject, though no flow need lead there from it.
 */
function laterThan(reading: Reading, program: Program, closures: readonly (readonly ElementId[])[], beside: Beside,
  subject: Element): Closure | null {
  const { id } = elementHeader(subject);
  const joins = program.elements.filter((join) => inclusiveJoin(join) && firesBeside(program, beside, subject, join) &&
    closures.some((completed) => completed.includes(id) && completed.includes(elementHeader(join).id)));
  const closure = settledWalk(reading, program, [subject], [...begunBy(reading, program, subject), ...joins.map(toComplete)]);
  return closure.checked ? closure : null;
}

/**
 * The refusal of two subjects, `first` declared before `second`, when one trigger may meet their records completed in
 * one closure, `precedes` needs their order (a Sequence Flow path or a data dependency either way), and that one
 * completes after the other there and not the other way round is not what the structural order has. A walk the checker
 * does not accept refuses the pair once it depends on it.
 */
function unorderedPair(reading: Reading, program: Program,
  sameClosure: (first: ElementId, second: ElementId) => boolean, later: Later, first: Element, second: Element): Unordered | null {
  const a = elementHeader(first).id;
  const b = elementHeader(second).id;
  if (liesIn(program, first, b) || liesIn(program, second, a) || home(program, first) !== home(program, second) ||
    !together(reading, program, first, second) || !sameClosure(a, b)) return null;
  const dependent = flowReaches(program, [a], b) || flowReaches(program, [b], a) ||
    meets(subjectData(program, b).reads, subjectData(program, a).writes) ||
    meets(subjectData(program, a).reads, subjectData(program, b).writes);
  if (!dependent) return null;
  const afterFirst = later(a);
  const afterSecond = later(b);
  if (afterFirst === null || afterSecond === null) return ["flow.concurrentInterference", a, [b]];
  const ab = afterFirst.completed.includes(b) && !passedBy(reading, program, second, first);
  const ba = afterSecond.completed.includes(a) && !passedBy(reading, program, first, second);
  if ((ab && !ba && structurallyBefore(program, a, b)) || (ba && !ab && structurallyBefore(program, b, a))) return null;
  return ["compensation.unorderedDependency", a, [b]];
}

/** The first pair of `candidates` `unorderedPair` refuses. */
function unorderedPairs(reading: Reading, program: Program,
  sameClosure: (first: ElementId, second: ElementId) => boolean, later: Later, candidates: readonly Element[]): Unordered | null {
  for (let index = 0; index < candidates.length; index += 1) {
    for (const second of candidates.slice(index + 1)) {
      const refused = unorderedPair(reading, program, sameClosure, later, candidates[index]!, second);
      if (refused !== null) return refused;
    }
  }
  return null;
}

/**
 * Under `BranchSchedule.OrderInvariant`, the first refusal of a model whose records of one closure the structural order
 * cannot order where `precedes` needs it: its code, the subject it names and the other subject of a pair.
 */
export function unorderedRecords(read: Reading, program: Program): Unordered | null {
  switch (program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return null;
    case BranchSchedule.OrderInvariant: {
      const [beside, reading] = exactly(read, program);
      const walks = inputClosures(reading, program);
      for (const [begun, closure] of walks) {
        const at = closure.checked || begun[0] === undefined ? null : anchorOf(program, begun[0]);
        if (at !== null) return ["flow.concurrentInterference", elementHeader(at).id, []];
      }
      const closures = walks.map(([, closure]) => closure.completed);
      const sameClosure = (first: ElementId, second: ElementId): boolean =>
        closures.some((completed) => completed.includes(first) && completed.includes(second));
      const ran = new Map<ElementId, Closure | null>();
      const later: Later = (id) => {
        const known = ran.get(id);
        if (known !== undefined) return known;
        const found = laterThan(reading, program, closures, beside, programElement(program, id)!);
        ran.set(id, found);
        return found;
      };
      for (const subject of subjects(program)) {
        const id = elementHeader(subject).id;
        if (!endsAlone(subject)) {
          const after = later(id);
          if (after === null) return ["flow.concurrentInterference", id, []];
          if (after.begun.includes(id) && after.completed.includes(id)) return ["compensation.repeatsInClosure", id, []];
        }
        if (multiInstanceScope(subject) && reading.nextInstance(subject) && instanceClosure(reading, program, subject).completes) {
          return ["compensation.sequentialInstancesInClosure", id, []];
        }
      }
      return unorderedPairs(reading, program, sameClosure, later, subjects(program));
    }
  }
  return assertNever(program.options.branchSchedule);
}
