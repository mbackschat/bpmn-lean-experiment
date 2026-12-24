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
  type Reading,
} from "./closure.js";
import { endsAlone, following, inputClosures, instanceClosure } from "./concurrency.js";
import { anchorOf, passedBy } from "./occurrences.js";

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

/**
 * The refusal of two subjects, `first` declared before `second`, when one trigger may meet their records completed in
 * one closure, `precedes` needs their order (a Sequence Flow path or a data dependency either way), and that one
 * completes after the other there and not the other way round is not what the structural order has. A walk the checker
 * does not accept refuses the pair once it depends on it.
 */
function unorderedPair(reading: Reading, program: Program,
  sameClosure: (first: ElementId, second: ElementId) => boolean, first: Element, second: Element): Unordered | null {
  const a = elementHeader(first).id;
  const b = elementHeader(second).id;
  const enclosing = (inner: Element, outer: Element): boolean =>
    ancestors(program, elementHeader(inner).parent).some((entry) => elementHeader(entry).id === elementHeader(outer).id);
  if (enclosing(first, second) || enclosing(second, first) || home(program, first) !== home(program, second) ||
    !together(reading, program, first, second) || !sameClosure(a, b)) return null;
  const dependent = flowReaches(program, [a], b) || flowReaches(program, [b], a) ||
    meets(subjectData(program, b).reads, subjectData(program, a).writes) ||
    meets(subjectData(program, a).reads, subjectData(program, b).writes);
  if (!dependent) return null;
  const afterFirst = following(reading, program, first);
  const afterSecond = following(reading, program, second);
  if (afterFirst === null || afterSecond === null) return ["flow.concurrentInterference", a, [b]];
  const ab = afterFirst.completed.includes(b) && !passedBy(reading, program, second, first);
  const ba = afterSecond.completed.includes(a) && !passedBy(reading, program, first, second);
  if ((ab && !ba && structurallyBefore(program, a, b)) || (ba && !ab && structurallyBefore(program, b, a))) return null;
  return ["compensation.unorderedDependency", a, [b]];
}

/** The first pair of `candidates` `unorderedPair` refuses. */
function unorderedPairs(reading: Reading, program: Program,
  sameClosure: (first: ElementId, second: ElementId) => boolean, candidates: readonly Element[]): Unordered | null {
  for (let index = 0; index < candidates.length; index += 1) {
    for (const second of candidates.slice(index + 1)) {
      const refused = unorderedPair(reading, program, sameClosure, candidates[index]!, second);
      if (refused !== null) return refused;
    }
  }
  return null;
}

/**
 * Under `BranchSchedule.OrderInvariant`, the first refusal of a model whose records of one closure the structural order
 * cannot order where `precedes` needs it: its code, the subject it names and the other subject of a pair.
 */
export function unorderedRecords(reading: Reading, program: Program): Unordered | null {
  switch (program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return null;
    case BranchSchedule.OrderInvariant: {
      const walks = inputClosures(reading, program);
      for (const [begun, closure] of walks) {
        const at = closure.checked || begun[0] === undefined ? null : anchorOf(program, begun[0]);
        if (at !== null) return ["flow.concurrentInterference", elementHeader(at).id, []];
      }
      const closures = walks.map(([, closure]) => closure.completed);
      const sameClosure = (first: ElementId, second: ElementId): boolean =>
        closures.some((completed) => completed.includes(first) && completed.includes(second));
      for (const subject of subjects(program)) {
        const id = elementHeader(subject).id;
        if (!endsAlone(subject)) {
          const after = following(reading, program, subject);
          if (after === null) return ["flow.concurrentInterference", id, []];
          if (after.begun.includes(id) && after.completed.includes(id)) return ["compensation.repeatsInClosure", id, []];
        }
        if (multiInstanceScope(subject) && reading.nextInstance(subject) && instanceClosure(reading, program, subject).completes) {
          return ["compensation.sequentialInstancesInClosure", id, []];
        }
      }
      return unorderedPairs(reading, program, sameClosure, subjects(program));
    }
  }
  return assertNever(program.options.branchSchedule);
}
