/**
 * The compensation order of one closure's records, transcribed from `Kernel/Admission/Flow/Order.lean`.
 *
 * Under `BranchSchedule.OrderInvariant` `feature/compensation.ts`'s `completedBefore` orders two records completed in
 * one closure by the structural order of their subjects (`structurallyBefore`), never by the order the closure ran them
 * in, which no input states (COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c)). So these checks guarantee, for any two records
 * that one closure completes and one Compensation throw or Cancel End may meet:
 *
 * 1. Of two subjects, where the second really read a value the first wrote and nothing had replaced, in this closure or an
 *    earlier one, or a token went from the first to the second through Gateways and intermediate Events only (`flowReaches`),
 *    the structural order has the first before the second, so the second's handler finishes before the first's begins. What
 *    runs inside a subject counts as its own.
 * 2. Of one subject, neither record came about because of the other: two tokens, or two instances of a parallel
 *    Multi-Instance Sub-Process, which §13.5.5 lets compensate in parallel, may leave records without an order.
 *
 * What the checks cannot show to hold is refused: a subject that may complete again because it completed, or that may have
 * read what another occurrence of it wrote (`compensation.repeatsInClosure`), a sequential Multi-Instance Sub-Process whose
 * instances may complete in one closure (`compensation.sequentialInstancesInClosure`), and two dependent subjects unless the
 * structurally later one may follow the other and never the other way round (`compensation.unorderedDependency`). This is a
 * forward-compatible restriction: a later causal order may admit these models by ordering their records within the closure.
 *
 * Records of two closures keep the order their inputs came in, under every schedule. That order is wrong where a subject read
 * what another wrote while still open and completed before it, so such a pair is refused under every schedule (`openRead`,
 * `compensation.dependency.whileOpen`). What is left for the checks above are the reads one closure makes.
 *
 * What may follow a subject (`laterThan`) has to hold all that might, since what it leaves out is taken never to come later.
 * In the closure that completes the subject a dependency has two times: before it completes, by what its own work sets off;
 * and after it completes, when a join fires too, which waits for the closure to rest and may fire again there.
 *
 * A closure begins where an input begins one: the process starting, a waiting element completing, a boundary firing,
 * an Event Sub-Process starting, a variable command writing. Its walk completes a Scope or a Call only where something in
 * it ends (`concurrency.ts` `closureOrder`), and goes on past every parked Inclusive join it may release (`settledWalk`).
 * Every walk these checks read is checked (`checkedWalk`): one the checker does not accept may miss what completes, so a
 * check that needs it refuses with `flow.concurrentInterference`, naming the element the walk starts from, as the
 * concurrency checks refuse a closure the checker does not accept.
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
import { carriesVariables, meets, noNames, programInterior, runData, runNamed, subjectData, union } from "../../il/footprint.js";
import { flowReaches, structurallyBefore } from "../../il/paths.js";
import {
  ancestors,
  awaitsStimulus,
  handlersOf,
  mayHold,
  subjectsOf,
  toComplete,
  type Closure,
  type Reading,
  type Visit,
  VisitTag,
  takesSubscription,
  visitKey,
  visitSubscription,
} from "./closure.js";
import { checkedWalk } from "./check.js";
import { begunBy, closureOrder, endsAlone, holdsWork, inputClosures, instanceClosure, settledWalk } from "./concurrency.js";
import { inclusiveJoin, firesAtRest, parkedAt, releasedBeside, restAt, restBeside, type Beside } from "./level.js";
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

/** What may complete after a subject, or after a write of it, in one closure, `null` where the checker does not accept the walk. */
type Later = (subject: Element) => Closure | null;

/**
 * What the checks of this module walk with: where two tokens of one level may rest at once (`restBeside`), asked only where the
 * program holds an Inclusive join or keeps a record, and the reading whose parked joins it gives. The concurrency checks read a looser table, the
 * one their law states; here a join too many would refuse a loop whose rounds an input separates. The reading also has the
 * names a run chooses (`runNamed`, `carriesVariables`), which wake a Conditional too; the profiles those checks run under have none.
 */
function exactly(read: Reading, program: Program): readonly [Beside, Reading] {
  const beside: Beside = program.elements.some((element) => inclusiveJoin(element) || compensable(element)) ? restBeside(program) : () => true;
  return [beside, {
    ...read,
    releases: releasedBeside(program, (join, id) => parkedAt(beside, join, id)),
    writes: (element) => union(read.writes(element), { names: [], all: runNamed(program, element) }),
    fires: (attached) => union(read.fires(attached), { names: [], all: carriesVariables(program, attached.subscription) }),
  }];
}

/** What each closure an input begins may complete, `null` for one the checker does not accept. */
export function completions(read: Reading, program: Program): Array<readonly ElementId[] | null> {
  return inputClosures(exactly(read, program)[1], program).map(([, closure]) => (closure.checked ? closure.completed : null));
}

/**
 * Whether `other` may be open or parked beside an occurrence of `subject`, among the records one run of a trigger meets: in some
 * level around both, two tokens may rest at once (`beside`) at what holds the one and at what holds the other, or both at one
 * element, `subject` itself or a Scope around it inside the one that keeps its records (`home`).
 */
function openBeside(program: Program, beside: Beside, subject: Element, other: Element): boolean {
  const around = enclosingAcross(program, subject), over = enclosingAcross(program, other);
  if (around === null || over === null) return true;
  const { id } = elementHeader(subject), keeps = home(program, subject);
  const scopes = ancestors(program, elementHeader(subject).parent).map((scope) => elementHeader(scope).id);
  const inner = [id, ...(keeps === null ? scopes : scopes.slice(0, scopes.indexOf(keeps)))];
  return [id, ...around].some((first) => [elementHeader(other).id, ...over].some((second) =>
    (first !== second || inner.includes(first)) && restAt(beside, first, second)));
}

/** Whether `element` lies in `subject`, in an instance its Call began too. */
const liesWithin = (program: Program, element: Element, subject: Element): boolean =>
  enclosingAcross(program, element)?.includes(elementHeader(subject).id) ?? true;

/** What `closures` begin at the elements `lies` accepts. */
function begunAt(program: Program, closures: readonly Closure[], lies: (element: Element) => boolean): Visit[] {
  const found = new Set(program.elements.filter(lies).map((element) => elementHeader(element).id));
  return closures.flatMap((closure) => closure.taken.flatMap(([visit]) => {
    const at = anchorOf(program, visit);
    return at !== null && found.has(elementHeader(at).id) ? [visit] : [];
  }));
}

/**
 * All that may come about because `subject` ran in the closure that completed it, one of `walks`: what its completion begins
 * (`begunBy`), what its own work set off beside it before that, no wait its token has passed, and what each join runs that the closure fires beside it, the
 * subject's own way there included. A join fires once nothing else the closure began is left to run (`step.ts` `settle`), and
 * again for a second token on each of its flows, so what it runs comes after the subject though no flow need lead there from it.
 */
function laterThan(reading: Reading, program: Program, walks: readonly Closure[], beside: Beside, subject: Element): Closure | null {
  const { id } = elementHeader(subject);
  const own = walks.filter(({ completed }) => completed.includes(id));
  const joins = program.elements.filter((join) => firesAtRest(join) && own.some(({ completed }) => completed.includes(elementHeader(join).id)) &&
    openBeside(program, beside, subject, join));
  const within = checkedWalk(reading, program, { ...closureOrder, ascendsInto: (scope) => scope !== id },
    begunAt(program, own, (element) => liesWithin(program, element, subject)));
  const closure = settledWalk(reading, program, [subject], [...begunBy(reading, program, subject), ...joins.map(toComplete),
    ...begunAt(program, [within], (element) => !liesWithin(program, element, subject) && openBeside(program, beside, subject, element))]);
  return within.checked && closure.checked ? closure : null;
}

/**
 * The element whose wait `visit` may end, an Event Sub-Process for the Scope it starts in, whose own work it may cut short: none for
 * one that begins any other element, passes one, or completes one for what it holds.
 */
function waitOf(program: Program, visit: Visit): Element | null {
  switch (visit.tag) {
    case VisitTag.Completes:
      return holdsWork(visit.element) ? null : visit.element;
    case VisitTag.Fires:
    case VisitTag.Released:
      return anchorOf(program, visit);
    case VisitTag.Enters:
      return visitSubscription(visit) === null ? null : visit.element;
    case VisitTag.Passes:
      return null;
  }
  return assertNever(visit);
}

/** Whether `visit` fires a catch that leaves open what it catches beside: its host, or the Scope an Event Sub-Process starts in. */
const leavesOpen = (reading: Reading, visit: Visit): boolean => visitSubscription(visit) !== null && !takesSubscription(reading, visit);

/** Whether one occurrence of `element` runs its work more than once, so that it stays open between two rounds or two instances. */
function repeats(element: Element): boolean {
  const envelope = elementEnvelope(element);
  return envelope !== null && (envelope.multiInstance !== null || envelope.standardLoop !== null);
}

/** Whether an occurrence of `element` may rest: until an input, a write that releases it, or the end of the handlers it began. */
const mayRest = (reading: Reading, program: Program, element: Element): boolean =>
  awaitsStimulus(element) || mayHold(program, element) || reading.compensates(element);

/**
 * Whether `subject` may be open still once `closure` has run in it: something in it waits, which the closure began or which rests
 * beside a wait of it the closure ended, or that wait goes on beside what it caught, or comes again.
 */
function mayStayOpen(reading: Reading, program: Program, beside: Beside, closure: Closure, subject: Element): boolean {
  const { id } = elementHeader(subject);
  const inside = (element: Element): boolean => elementHeader(element).id !== id && liesWithin(program, element, subject);
  const upTo = (element: Element): readonly ElementId[] | null => {
    const around = enclosingAcross(program, element);
    return around === null ? null : [elementHeader(element).id, ...around.slice(0, around.indexOf(id))];
  };
  const waits = program.elements.filter((element) => inside(element) && mayRest(reading, program, element));
  return waits.some((wait) => closure.begun.includes(elementHeader(wait).id)) || closure.taken.some(([visit]) => {
    const ended = waitOf(program, visit);
    if (ended === null || !inside(ended)) return false;
    const around = upTo(ended);
    return leavesOpen(reading, visit) || around === null || program.elements.some((element) => around.includes(elementHeader(element).id) && repeats(element)) ||
      waits.some((wait) => {
        const over = upTo(wait);
        return over === null || around.some((first) => over.some((second) =>
          (first !== second || elementHeader(ended).id === elementHeader(wait).id) && restAt(beside, first, second)));
      });
  });
}

/** Two subjects one trigger may meet, of which the second may read what the first writes at `sites` before it completes. */
type OpenRead = Readonly<{ writer: Element; reader: Element; sites: readonly Element[] }>;

/**
 * The pairs, a subject with itself included, whose second subject may run beside the first and reads a name written inside it, or
 * by the first itself in one of several rounds or as a boundary Event it goes on beside catches.
 */
function openReads(reading: Reading, program: Program, beside: Beside): OpenRead[] {
  const all = subjects(program);
  return all.flatMap((writer) => {
    const goesOn = (elementEnvelope(writer)?.boundaries ?? []).filter(({ interrupting }) => !interrupting).map(reading.fires).reduce(union, noNames);
    const inside = programInterior(program, writer).map((element) => [element, runData(program, element).writes] as const);
    const own = [writer, repeats(writer) ? subjectData(program, elementHeader(writer).id).writes : goesOn] as const;
    return all.flatMap((reader) => {
      const { reads } = subjectData(program, elementHeader(reader).id);
      const sites = [own, ...inside].filter(([, writes]) => meets(reads, writes)).map(([element]) => element);
      return sites.length > 0 && mayMeet(reading, program, writer, reader) && openBeside(program, beside, writer, reader) ? [{ writer, reader, sites }] : [];
    });
  });
}

/**
 * The first of `pairs` whose reader may read, and complete, while the writer is open after the write. `precedes` takes the record
 * that completed last for the dependent one, but §13.5.5 has the reader's handler complete before the writer's begins whichever
 * completed first, and an Activity may produce data while it runs (§10.4.1), so the two would run at once. The writer is still
 * open where it itself writes, where it may stay open after a closure that writes (`mayStayOpen`), or where that closure also
 * fires a catch outside it, beyond the input's own, on the way to the reader. No key of a record says what its subject read,
 * so admission refuses the pair, under every schedule.
 */
function openRead(reading: Reading, program: Program, beside: Beside, pairs: readonly OpenRead[]): Unordered | null {
  if (pairs.length === 0) return null;
  const walks = inputClosures(reading, program);
  const found = pairs.find(({ writer, reader, sites }) => {
    const { id } = elementHeader(writer);
    const within = [reader, ...programInterior(program, reader)].map((element) => elementHeader(element).id);
    return sites.includes(writer) || walks.some(([begun, closure]) => {
      if (!closure.checked) return true;
      const waited = closure.taken.flatMap(([visit]) => {
        const at = waitOf(program, visit);
        return at === null ? [] : [[visit, at] as const];
      });
      const ran = sites.some((site) => closure.completed.includes(elementHeader(site).id) || waited.some(([, at]) => at === site));
      return ran && (mayStayOpen(reading, program, beside, closure, writer) || (within.some((read) => closure.completed.includes(read)) &&
        waited.some(([visit, at]) => (elementHeader(at).id === id || !liesWithin(program, at, writer)) && !begun.some((first) => visitKey(first) === visitKey(visit)))));
    });
  });
  return found === undefined ? null : ["compensation.dependency.whileOpen", elementHeader(found.writer).id, [elementHeader(found.reader).id]];
}

/** Whether `reader` reads a name `writer` may write, §13.5.5's data dependency. */
const readsFrom = (program: Program, reader: Element, writer: Element): boolean =>
  meets(subjectData(program, elementHeader(reader).id).reads, subjectData(program, elementHeader(writer).id).writes);

/** Whether one run of a trigger may meet records of both subjects, side by side. */
const mayMeet = (reading: Reading, program: Program, first: Element, second: Element): boolean =>
  !liesIn(program, first, elementHeader(second).id) && !liesIn(program, second, elementHeader(first).id) &&
  home(program, first) === home(program, second) && together(reading, program, first, second);

/**
 * The refusal of two subjects, `first` declared before `second`, when one trigger may meet their records completed in
 * one closure and `precedes` needs their order (a Sequence Flow path or a data dependency either way), unless the one the
 * structural order has later may follow the other there and the other never follows it (`later`). A walk the checker does not
 * accept refuses the pair once it depends on it.
 */
function unorderedPair(reading: Reading, program: Program,
  sameClosure: (first: ElementId, second: ElementId) => boolean, later: Later, first: Element, second: Element): Unordered | null {
  const a = elementHeader(first).id;
  const b = elementHeader(second).id;
  if (!mayMeet(reading, program, first, second) || !sameClosure(a, b)) return null;
  const dependent = flowReaches(program, [a], b) || flowReaches(program, [b], a) || readsFrom(program, second, first) || readsFrom(program, first, second);
  if (!dependent) return null;
  const order = structurallyBefore(program, a, b) ? [first, second] as const : structurallyBefore(program, b, a) ? [second, first] as const : null;
  if (order === null) return ["compensation.unorderedDependency", a, [b]];
  const [before, after] = order;
  const forward = later(before), back = later(after);
  if (forward === null || back === null) return ["flow.concurrentInterference", a, [b]];
  const follows = (closure: Closure, one: Element, other: Element): boolean =>
    closure.completed.includes(elementHeader(one).id) && !passedBy(reading, program, one, other);
  return follows(forward, after, before) && !follows(back, before, after) ? null : ["compensation.unorderedDependency", a, [b]];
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
 * The first refusal of a model whose records `precedes` cannot order as §13.5.5 asks: a value read from work still open
 * (`openRead`), and, under `BranchSchedule.OrderInvariant`, records of one closure the structural order cannot order. It gives
 * its code, the subject it names and the other subject of a pair.
 */
export function unorderedRecords(read: Reading, program: Program): Unordered | null {
  const [beside, reading] = exactly(read, program);
  const early = (): Unordered | null => openRead(reading, program, beside, openReads(reading, program, beside));
  switch (program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return early();
    case BranchSchedule.OrderInvariant: {
      const walks = inputClosures(reading, program);
      for (const [begun, closure] of walks) {
        const at = closure.checked || begun[0] === undefined ? null : anchorOf(program, begun[0]);
        if (at !== null) return ["flow.concurrentInterference", elementHeader(at).id, []];
      }
      const closures = walks.map(([, closure]) => closure);
      const sameClosure = (first: ElementId, second: ElementId): boolean =>
        closures.some(({ completed }) => completed.includes(first) && completed.includes(second));
      const once = (walk: Later): Later => {
        const ran = new Map<ElementId, Closure | null>();
        return (subject) => {
          const { id } = elementHeader(subject);
          const known = ran.get(id);
          if (known !== undefined) return known;
          const found = walk(subject);
          ran.set(id, found);
          return found;
        };
      };
      const later = once((subject) => laterThan(reading, program, closures, beside, subject));
      for (const subject of subjects(program)) {
        const id = elementHeader(subject).id;
        if (!endsAlone(subject)) {
          const after = later(subject);
          if (after === null) return ["flow.concurrentInterference", id, []];
          if (after.begun.includes(id) && after.completed.includes(id)) return ["compensation.repeatsInClosure", id, []];
        }
        if (multiInstanceScope(subject) && reading.nextInstance(subject) && instanceClosure(reading, program, subject).completes) {
          return ["compensation.sequentialInstancesInClosure", id, []];
        }
      }
      return unorderedPairs(reading, program, sameClosure, later, subjects(program)) ?? early();
    }
  }
  return assertNever(program.options.branchSchedule);
}
