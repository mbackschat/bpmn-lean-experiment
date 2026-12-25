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
 * what another wrote while still open and completed before it, so under every schedule a pair that may do so is refused unless
 * the writer is shown to complete with each such write (`openRead`, `compensation.dependency.whileOpen`). What is left for the
 * checks above are the reads one closure makes.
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
  ImplicitCompensation,
  MultiInstanceCounters,
  RaisedCallOutputs,
  assertNever,
  elementActivity,
  elementEnvelope,
  elementEvent,
  elementHeader,
  elementJobAfter,
  elementJobBefore,
  elementScope,
  eventPayloadThrow,
  multiInstanceCounterNames,
  programBoundary,
  programElement,
  programSiblings,
  scopeKindStart,
  throwView,
  workCall,
  workUser,
  type Element,
  type ElementId,
  type Header,
  type Program,
} from "../../il/types.js";
import {
  carriesVariables, mappingReads, meets, multiInstanceItemUnder, noNames, programInterior, reportsFailures, runData, runNamed, subjectData, union, type NameSet,
} from "../../il/footprint.js";
import { beginsOnce, flowReaches, structurallyBefore, transits } from "../../il/paths.js";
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
  visitKey,
  visitSubscription,
} from "./closure.js";
import { checkedWalk } from "./check.js";
import { begunBy, closureOrder, endsAlone, holdsWork, inputClosures, instanceClosure, settledWalk } from "./concurrency.js";
import { inclusiveJoin, firesAtRest, oneTokenAt, parkedAt, releasedBeside, restAt, restBeside, type Beside } from "./level.js";
import { anchorOf, enclosingAcross, leadsTo, passedBy } from "./occurrences.js";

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
 * Whether a completed `element` keeps the records inside it as the children of its own: a Scope with a handler, the body of a
 * Multi-Instance one (I9), and under `ImplicitCompensation.EverySubProcess` every Sub-Process (I5).
 */
function keepsRecords(program: Program, element: Element): boolean {
  return compensable(element) || multiInstanceScope(element) ||
    (elementScope(element) !== null && program.options.implicitCompensation === ImplicitCompensation.EverySubProcess);
}

/**
 * A Sub-Process without a handler of its own that keeps the records of the compensable work it holds: it leaves them as one
 * group record, a Multi-Instance one for each instance.
 */
function group(program: Program, element: Element): boolean {
  return keepsRecords(program, element) && !compensable(element) && programInterior(program, element).some(compensable);
}

/** The subjects of compensation records: the compensable elements, then the groups, each in program order. */
function subjects(program: Program): Element[] {
  return [...program.elements.filter(compensable), ...program.elements.filter((element) => group(program, element))];
}

/**
 * Where `element`'s records are kept while a trigger may meet them: the nearest enclosing Scope that keeps records as its
 * children (`keepsRecords`) and is no Event Sub-Process, in which a throw also meets the records of the level around it (I2);
 * `null` at the process level.
 */
function home(program: Program, element: Element): ElementId | null {
  const scope = ancestors(program, elementHeader(element).parent).find((entry) => {
    const payload = elementScope(entry);
    return keepsRecords(program, entry) && (payload === null || scopeKindStart(payload[1].kind) === null);
  });
  return scope === undefined ? null : elementHeader(scope).id;
}

/**
 * Whether one Compensation throw or Cancel End may compensate records of both subjects: a group's are found through
 * the records inside it. `reaches` leaves out throwers.
 */
function together(reading: Reading, program: Program, first: Element, second: Element, reaches: (thrower: Element) => boolean = () => true): boolean {
  const covers = (covered: readonly ElementId[], subject: Element): boolean =>
    covered.includes(elementHeader(subject).id) ||
    (group(program, subject) && programInterior(program, subject).some((inner) => covered.includes(elementHeader(inner).id)));
  return program.elements.filter((element) => reading.compensates(element) && reaches(element)).some((thrower) => {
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

/** Whether one occurrence of `element` runs its work more than once, so that it stays open between two rounds or two instances. */
function repeats(element: Element): boolean {
  const envelope = elementEnvelope(element);
  return envelope !== null && (envelope.multiInstance !== null || envelope.standardLoop !== null);
}

/**
 * What `element` itself may write while it stays open, beside what runs inside it: all it writes in one of several rounds or
 * instances, and as a Call that passes a raised Error or Escalation its outputs; what a non-interrupting boundary Event of it
 * catches; a User Task's properties, as it begins (R-51); and any name, for a worker's failed attempt (`reportsFailures`).
 */
function earlyWrites(reading: Reading, program: Program, element: Element): NameSet {
  const activity = elementActivity(element);
  const passes = activity !== null && workCall(activity[1].work) !== null && program.options.raisedCallOutputs !== RaisedCallOutputs.None;
  if (repeats(element) || passes) return runData(program, element).writes;
  const properties = activity === null ? [] : workUser(activity[1].work)?.properties ?? [];
  return (elementEnvelope(element)?.boundaries ?? []).filter(({ interrupting }) => !interrupting).map(reading.fires)
    .reduce(union, { names: properties.map(({ target }) => target), all: reportsFailures(program, element) });
}

/**
 * Whether `element` or a boundary Event of it leaves by a job, so that what comes after it waits for the job's run, or nothing
 * does and its Scope ends only then.
 */
function defersLeave(element: Element): boolean {
  return elementJobAfter(element) || (elementEnvelope(element)?.boundaries ?? []).some(({ envelope }) => envelope.asyncBefore || envelope.asyncAfter);
}

/**
 * Whether a token surely runs through `element` in the closure that brings it there. All else may keep it: a wait for an input or
 * a host, an Activity that may wait Ready, a Scope or Call, a loop, a join, a job, and the end of the handlers a throw begins.
 */
function runsThrough(reading: Reading, program: Program, element: Element): boolean {
  const activity = elementActivity(element), event = elementEvent(element);
  const thrown = event === null ? null : eventPayloadThrow(event[1]);
  return !awaitsStimulus(element) && !mayHold(program, element) && elementScope(element) === null && !repeats(element) && !firesAtRest(element) &&
    !elementJobBefore(element) && !defersLeave(element) && !reading.compensates(element) &&
    (activity === null || workCall(activity[1].work) === null) && (thrown === null || throwView(thrown).effect === null);
}

/**
 * What may run inside `subject` while it is open: all of it but the compensation handlers and what lies in them, an Event
 * Sub-Process that is one included, where nothing inside begins them. They run once what they undo has completed, so its own never does.
 */
function runsInside(reading: Reading, program: Program, subject: Element): Element[] {
  const own = elementEnvelope(subject)?.compensationHandlers ?? [];
  const inside = programInterior(program, subject).filter((element) => !own.some((id) => id === elementHeader(element).id || liesIn(program, element, id)));
  if (inside.some(reading.compensates)) return inside;
  const undoing = inside.filter((element) => handles(program, element));
  return inside.filter((element) => !undoing.some((handler) => handler === element || liesIn(program, element, elementHeader(handler).id)));
}

/** Whether `element` is a compensation handler of some element. */
const handles = (program: Program, element: Element): boolean =>
  program.elements.some((subject) => (elementEnvelope(subject)?.compensationHandlers ?? []).includes(elementHeader(element).id));

/**
 * Whether `writer` surely completes in the closure in which `site`, inside it, completes or a boundary Event of `site` fires: no
 * handlers run in it, no job stands where the token leaves (`defersLeave`), each level from `site` outward to `writer` holds one token and no Event Sub-Process, each Scope between
 * them runs once, and all the token may come to on its way out runs through.
 */
function endsWith(reading: Reading, program: Program, writer: Element, site: Element): boolean {
  if (runsInside(reading, program, writer).some(reading.compensates)) return false;
  const scopes = ancestors(program, elementHeader(site).parent);
  const out = [site, ...scopes.slice(0, scopes.findIndex((scope) => elementHeader(scope).id === elementHeader(writer).id))];
  return out.every((inner) => {
    const level = programSiblings(program, elementHeader(inner)).filter((element) => !handles(program, element));
    return !defersLeave(inner) && (inner === site || !repeats(inner)) && oneTokenAt(program, level) &&
      level.every((element) => runsThrough(reading, program, element) || !leadsTo(program, inner, elementHeader(element).id));
  });
}

/**
 * The first pair of subjects one trigger may meet and that may run beside each other, a subject with itself included, whose
 * second may read a value the first wrote, and complete, before the first's record exists. `precedes` takes the record that
 * completed last for the dependent one, but §13.5.5 has the reader's handler complete before the writer's begins whichever
 * completed first, and an Activity may produce data while it runs (§10.4.1), so the two would run at once. No key of a record
 * says what its subject read, so admission accepts a pair, under every schedule, only where each write the reader may read,
 * the writer's own as it completes aside, which its record goes with,
 *
 * 1. is none the writer or an element inside it makes while it stays open (`earlyWrites`),
 * 2. has the writer complete in its closure (`endsWith`), and
 * 3. has no closure that makes it end a wait outside the writer, beyond the input's own (`resumes`), and complete the reader.
 *
 * Two instances of one parallel Sub-Process have no order as such, which §13.5.5 lets compensate in parallel. But what one runs may
 * read what an Activity in another wrote, so the two are a pair as any other (`besideItself`), each with a record for all it runs
 * (`instanceReads`). A wait of the other instance is outside the writer then, though of the same element.
 */
function openRead(reading: Reading, program: Program, beside: Beside): Unordered | null {
  const all = subjects(program);
  let known: readonly (readonly [readonly Visit[], Closure])[] | null = null;
  const walks = (): readonly (readonly [readonly Visit[], Closure])[] => known ??= inputClosures(reading, program);
  for (const writer of all) {
    const { id } = elementHeader(writer);
    const inside = runsInside(reading, program, writer);
    const within = inside.map((element) => earlyWrites(reading, program, element)).reduce(union, noNames);
    const early = union(within, repeats(writer) ? subjectData(program, id).writes : earlyWrites(reading, program, writer));
    const sites = inside.map((element) => [element, runData(program, element).writes] as const);
    const opens = (reads: NameSet, made: NameSet, pair: () => boolean, follows: (closure: Closure, written: readonly Element[], begun: readonly Visit[]) => boolean): boolean => {
      const written = sites.filter(([, writes]) => meets(reads, writes)).map(([element]) => element);
      if ((!meets(reads, made) && written.length === 0) || !pair()) return false;
      return meets(reads, made) || written.some((site) => !endsWith(reading, program, writer, site)) ||
        walks().some(([begun, closure]) => !closure.checked || follows(closure, written, begun));
    };
    const byJob = elementEnvelope(writer)?.multiInstance?.asyncAfter ?? false;
    if (opens(instanceReads(reading, program, writer), byJob ? early : within, () => besideItself(reading, program, writer),
      (closure, written, begun) => resumes(program, () => true, written, begun, closure))) return ["compensation.dependency.whileOpen", id, [id]];
    const outside = (ended: Element): boolean => ended === writer || !liesWithin(program, ended, writer);
    const reader = all.find((other) => opens(subjectData(program, elementHeader(other).id).reads, early,
      () => mayMeet(reading, program, writer, other) && openBeside(program, beside, writer, other),
      (closure, written, begun) => closure.completed.includes(elementHeader(other).id) && resumes(program, outside, written, begun, closure)));
    if (reader !== undefined) return ["compensation.dependency.whileOpen", id, [elementHeader(reader).id]];
  }
  return null;
}

/**
 * Whether one run of a trigger may meet the records of two instances of `subject` that ran beside each other. A throw or Cancel End
 * inside an instance meets its own only, but an Error that leaves it may compensate the Scopes around it (`Reading.exitCompensates`).
 */
function besideItself(reading: Reading, program: Program, subject: Element): boolean {
  return multiInstanceScope(subject) && reading.runsAtOnce(subject) && together(reading, program, subject, subject,
    (thrower) => !liesIn(program, thrower, elementHeader(subject).id) || reading.exitCompensates(thrower));
}

/**
 * What an instance of the Multi-Instance Sub-Process `subject` may read of what the others see: what it maps and what runs in it, but
 * not the names its loop binds for it alone under the profile: a name the loop only mentions is a variable all share. The loop's
 * count and condition are none of an instance's.
 */
function instanceReads(reading: Reading, program: Program, subject: Element): NameSet {
  const envelope = elementEnvelope(subject), loop = envelope?.multiInstance ?? null;
  const item = loop === null ? null : multiInstanceItemUnder(loop, program.options.multiInstanceBinding);
  const counters: readonly string[] = program.options.multiInstanceCounters === MultiInstanceCounters.CibLocals ? multiInstanceCounterNames : [];
  const { names, all } = runsInside(reading, program, subject).map((element) => runData(program, element).reads).reduce(union, noNames);
  return union(mappingReads([...envelope?.inputs ?? [], ...envelope?.outputs ?? []]),
    { names: names.filter((name) => name !== item && !counters.includes(name)), all });
}

/** Whether `closure`, which `begun` begins, runs one of `sites` and also ends a wait that `outside` accepts, beyond the input's own. */
function resumes(program: Program, outside: (ended: Element) => boolean, sites: readonly Element[], begun: readonly Visit[], closure: Closure): boolean {
  const own = begun.map(visitKey);
  const waited = closure.taken.flatMap(([visit]) => {
    const at = waitOf(program, visit);
    return at === null ? [] : [[visitKey(visit), at] as const];
  });
  return sites.some((site) => closure.completed.includes(elementHeader(site).id) || waited.some(([, at]) => at === site)) &&
    waited.some(([key, at]) => outside(at) && !own.includes(key));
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
  const early = (): Unordered | null => openRead(reading, program, beside);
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

/**
 * BPMN 2.0.2 §13.5.5: "If a Sub-Process A has a boundary Event connected to Activity B, then compensation of B MUST be
 * performed before compensation of A if that particular Event occurred." Compensation orders B's handler first whenever
 * a path (`flowReaches`) leads from a boundary of A to B, but B's record shows only that B completed, so it shows the
 * Event occurred only when every path into B starts at a boundary of A. A path's origin is the element or boundary
 * Event it starts at, one that `transits` does not pass; a B whose origins include a boundary of A and anything else is
 * refused, since its record cannot show which arrival it stems from. Either may be compensable or a `group`, which leaves a
 * record too. So is a B that a boundary of an A leads to which may run again (`beginsOnce`): the Event occurred in one round of A, and
 * B's record does not show in which.
 */
export function boundaryDependency(program: Program, header: Header): string | null {
  const origins = program.elements
    .flatMap((element) => [elementHeader(element).id, ...(elementEnvelope(element)?.boundaries ?? []).map((boundary) => boundary.id)])
    .filter((id) => !transits(program, id) && flowReaches(program, [id], header.id));
  const hosts = origins.map((origin) => {
    const found = programBoundary(program, origin);
    return found === null ? null : elementHeader(found[0]).id;
  });
  const records = (id: ElementId): boolean => {
    const element = programElement(program, id);
    return element !== null && (compensable(element) || group(program, element));
  };
  return hosts.some((host) => host !== null && records(host) && (!beginsOnce(program, host) || hosts.some((other) => other !== host))) && records(header.id)
    ? "compensation.dependency.boundary"
    : null;
}
