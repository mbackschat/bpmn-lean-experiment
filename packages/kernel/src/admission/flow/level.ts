/**
 * The tokens of one level, transcribed from `Kernel/Admission/Flow/Level.lean`: the blocks a Parallel join closes (#163),
 * and which elements may hold tokens at once.
 *
 * A unit's walk passes every join (#162), except where a Parallel join closes the block its origin begins: there the
 * origin's branches, and two resumptions anchored in two of its regions, stop at the join (KD4, cold interpretation
 * review of 2026-12-08). `sourceBlock` and `entryBlock` recognize such a block: each region is an untrusted search
 * (`spread`), and the answer stands only once checks of the review's clauses accept it, which
 * `Kernel.Laws.Admission.Flow.Level` proves sound. A search cut short by its fuel, a failed check, an Inclusive join and a
 * branch flowing straight into the join all answer no block, so the walk passes the join as before: a forward-compatible
 * restriction, never the meaning of the join.
 *
 * The second half is the concurrency relation of a level's token game. The places are the level's elements and Sequence
 * Flows, a token waiting at a Parallel join resting on its flow, and two are beside each other when two tokens of one
 * occurrence of the level may rest on them together. Again an untrusted search finds it (`besidePairs`), and it stands
 * only once every rule closes over it (`closedPairs`), so a search cut short answers that all are. From it follows which
 * parked Inclusive joins a token leaving an element may release (`unblocks`). `restBeside` narrows it by what an Inclusive
 * join waits for, which the law's relation leaves out.
 */
import {
  elementBeginsImplicitly,
  elementEnvelope,
  elementGateway,
  elementHeader,
  elementIncoming,
  elementIsCompensationActivity,
  elementOutgoing,
  elementScope,
  elementStart,
  programBoundary,
  programChildren,
  programElement,
  programSiblings,
  programTarget,
  scopeKindStart,
  type Element,
  type ElementId,
  type Flow,
  type FlowId,
  type Program,
} from "../../il/types.js";
import { around, continuing, leavingOn, reaches, routing } from "../flow.js";

/**
 * Whether `element` begins with its level rather than by a token: a start Event, or without one an element that begins
 * implicitly (`Kernel.Laws.Flow.EnteredChildren`).
 */
export function begunOnEntry(program: Program, element: Element): boolean {
  return elementStart(element) !== null ||
    (!programSiblings(program, elementHeader(element)).some((other) => elementStart(other) !== null) && elementBeginsImplicitly(element));
}

/** A block's join and its regions, one per element its origin begins. */
type Block = readonly [ElementId, readonly (readonly ElementId[])[]];

const targetsOf = (program: Program, flows: readonly FlowId[]): ElementId[] => flows.flatMap((flow) => {
  const target = programTarget(program, flow);
  return target === null ? [] : [target];
});

/**
 * The elements a token at one of `starts` may reach one step around at a time without entering `stops`, `starts`
 * outside `stops` included: a search whose fuel bounds its rounds, answered only as far as `closedIn` accepts it.
 */
function spread(program: Program, stops: readonly ElementId[], starts: readonly ElementId[]): ElementId[] {
  let found: ElementId[] = [];
  let next: readonly ElementId[] = starts;
  for (let fuel = program.elements.length + 1; fuel > 0; fuel -= 1) {
    const fresh = [...new Set(next.filter((id) => !stops.includes(id) && !found.includes(id)))];
    if (fresh.length === 0) return found;
    found = [...found, ...fresh];
    next = targetsOf(program, fresh.flatMap((id) => around(program, id)));
  }
  return found;
}

/** Whether every step around from a member of `set` targets a member or one of `stops`. */
function closedIn(program: Program, stops: readonly ElementId[], set: readonly ElementId[]): boolean {
  return set.every((id) => around(program, id).every((flow) => {
    const target = programTarget(program, flow);
    return target === null || stops.includes(target) || set.includes(target);
  }));
}

/** Whether a token at one of `starts` may reach `target`: `false` only where a closed set holding every start lacks it. */
function mayReach(program: Program, starts: readonly ElementId[], target: ElementId): boolean {
  const found = spread(program, [], starts);
  return !(closedIn(program, [], found) && starts.every((id) => found.includes(id))) || found.includes(target);
}

/**
 * Whether a token leaving `source`, or one of its boundary Events, may reach the element `target`, or `source` is it
 * (`Kernel.Laws.Flow.Arrives`).
 */
function mayArrive(program: Program, source: Element, target: ElementId): boolean {
  const id = elementHeader(source).id;
  const leaving = [id, ...(elementEnvelope(source)?.boundaries ?? []).map((boundary) => boundary.id)];
  return id === target || mayReach(program, targetsOf(program, leaving.flatMap((from) => leavingOn(program, from))), target);
}

/**
 * Whether two tokens may arrive at `element` within one occurrence of its level (`Kernel.Laws.Flow.ArrivesTwice`), read
 * from closed sets (`mayArrive`), so a search cut short answers yes.
 */
function arrivesTwiceChecked(program: Program, element: Element): boolean {
  const id = elementHeader(element).id;
  const level = programSiblings(program, elementHeader(element));
  const started = level.some((child) => elementStart(child) !== null);
  const begun = (child: Element): boolean => elementStart(child) !== null || (!started && elementBeginsImplicitly(child));
  const leads = (flow: FlowId): boolean => {
    const next = programTarget(program, flow);
    if (next === null) return false;
    const found = programElement(program, next);
    return found === null || mayArrive(program, found, id);
  };
  return level.filter((child) => begun(child) && mayArrive(program, child, id)).length >= 2 || level.some((other) => {
    const gateway = elementGateway(other);
    return ((gateway === null || routing(gateway[1]).concurrent) && elementOutgoing(other).filter(leads).length >= 2) ||
      (elementEnvelope(other)?.boundaries ?? []).some((boundary) =>
        (!boundary.interrupting && boundary.outgoing.some(leads)) || boundary.outgoing.filter(leads).length >= 2);
  });
}

/**
 * Whether `element` may send two tokens on at once: a Parallel or Inclusive Gateway, another element with two or more
 * onward flows, a boundary with two or more flows, or one that does not interrupt and has an outflow.
 */
function emitsTwo(program: Program, element: Element): boolean {
  const gateway = elementGateway(element);
  return (gateway !== null && routing(gateway[1]).concurrent && gateway[1].outgoing.length >= 2) ||
    (gateway === null && leavingOn(program, elementHeader(element).id).length >= 2) ||
    (elementEnvelope(element)?.boundaries ?? []).some((boundary) =>
      (!boundary.interrupting && boundary.outgoing.length > 0) || boundary.outgoing.length >= 2);
}

/** Whether `element` is a Parallel join of `count` incoming flows. */
function parallelJoin(count: number, element: Element): boolean {
  const gateway = elementGateway(element);
  if (gateway === null) return false;
  const routed = routing(gateway[1]);
  return routed.concurrent && routed.conditional === null && gateway[1].incoming.length === count;
}

/** Whether the lists are pairwise disjoint. */
function disjoint(regions: readonly (readonly ElementId[])[]): boolean {
  return regions.every((first, index) => regions.slice(index + 1).every((other) => first.every((id) => !other.includes(id))));
}

/**
 * The join closing the block `anchor` begins and its regions, one per element of `firsts`, by the review's clauses
 * (`closingJoin`): each region is closed one step around except into the join and never steps onto `anchor` (single
 * exit), the regions are disjoint and each holds the source of exactly one incoming flow of the join, and the source of
 * each lies in exactly one (bijective exclusive feeding), no element outside them and `anchor` steps into them or the
 * join except `anchor` along `outs` (single entry), none begins with its level except, for a Scope's entry, the entered
 * children `firsts` the entry itself begins, every element of a region that may send two tokens either is the origin of
 * a block closed inside the region with no other flow reaching the join, or has at most one flow reaching the join (one
 * token per region), and unless `entry`, a Scope's entry, `anchor` does not arrive twice (one activation). `anchor` is
 * the origin, or for a boundary its host; `outs` are the flows it sends into the block.
 */
function closingJoin(program: Program, fuel: number, anchor: Element, outs: readonly FlowId[], entry: boolean,
  firsts: readonly ElementId[]): Block | null {
  if (fuel === 0 || firsts.length < 2) return null;
  const origin = elementHeader(anchor).id;
  const closes = (join: Element): Block | null => {
    const id = elementHeader(join).id;
    const regions = firsts.map((first) => spread(program, [origin, id], [first]));
    const inside = (target: ElementId): boolean => regions.some((region) => region.includes(target));
    const sources = (elementGateway(join)?.[1].incoming ?? []).map((flow) => program.flows.find((entry) => entry.id === flow)?.source ?? null);
    const reachesJoin = (flow: FlowId): boolean => {
      const next = programTarget(program, flow);
      return next !== null && (next === id || mayReach(program, [next], id));
    };
    const oneToken = (region: readonly ElementId[], element: Element): boolean => {
      const flows = around(program, elementHeader(element).id);
      if (!emitsTwo(program, element) || flows.filter(reachesJoin).length <= 1) return true;
      const gateway = elementGateway(element);
      if (gateway !== null && !routing(gateway[1]).concurrent) return false;
      const outgoing = elementOutgoing(element);
      const nested = closingJoin(program, fuel - 1, element, outgoing, false, targetsOf(program, outgoing));
      return nested !== null && region.includes(nested[0]) && nested[1].every((inner) => inner.every((member) => region.includes(member))) &&
        flows.filter((flow) => !outgoing.includes(flow)).every((flow) => !reachesJoin(flow));
    };
    const feeding = sources.every((source) => source !== null && regions.filter((region) => region.includes(source)).length === 1) &&
      regions.every((region) => sources.filter((source) => source !== null && region.includes(source)).length === 1);
    const entering = program.elements.every((element) => {
      const elementId = elementHeader(element).id;
      return inside(elementId) || around(program, elementId).every((flow) => {
        const target = programTarget(program, flow);
        return target === null || !(inside(target) || target === id) || (elementId === origin && outs.includes(flow));
      });
    });
    const accepted = firsts.every((first, index) => first !== origin && first !== id && regions[index]!.includes(first)) &&
      regions.every((region) => closedIn(program, [id], region)) && disjoint(regions) && feeding && entering &&
      regions.every((region) => region.every((member) => {
        const element = programElement(program, member);
        return element === null || (((entry && firsts.includes(member)) || !begunOnEntry(program, element)) && oneToken(region, element));
      })) &&
      (entry || !arrivesTwiceChecked(program, anchor));
    return accepted ? [id, regions] : null;
  };
  for (const join of program.elements) {
    if (!parallelJoin(firsts.length, join)) continue;
    const found = closes(join);
    if (found !== null) return found;
  }
  return null;
}

/**
 * The answer `find` gives for `key` of `program`, found once per program object: a program is immutable, so an answer
 * read from it alone never changes, and the answers of a program nothing holds go with it. The concurrency checks ask
 * again for every pair of elements they compare, and a search at each grows with the cube of the model
 * (`admission-cost.test.ts`). Lean keeps none: its functions answer alike however often they search.
 */
export function kept<Key, Answer>(answers: WeakMap<Program, Map<Key, Answer>>, program: Program, key: Key, find: () => Answer): Answer {
  let held = answers.get(program);
  if (held === undefined) {
    held = new Map();
    answers.set(program, held);
  }
  const answer = held.get(key);
  if (answer !== undefined) return answer;
  const found = find();
  held.set(key, found);
  return found;
}

/** The blocks `sourceBlock` found, `null` for a source that begins none. */
const sourceBlocks = new WeakMap<Program, Map<ElementId, Block | null>>();

/**
 * The block a split from `source` begins: a Parallel or Inclusive Gateway, another element with two or more outgoing
 * flows, or an interrupting boundary with two or more flows (`Kernel.Laws.Flow.Forks`).
 */
export function sourceBlock(program: Program, source: ElementId): Block | null {
  return kept(sourceBlocks, program, source, () => searchedBlock(program, source));
}

function searchedBlock(program: Program, source: ElementId): Block | null {
  const fuel = program.elements.length + 1;
  const element = programElement(program, source);
  if (element !== null) {
    const gateway = elementGateway(element);
    if (gateway !== null && !routing(gateway[1]).concurrent) return null;
    const outgoing = elementOutgoing(element);
    return closingJoin(program, fuel, element, outgoing, false, targetsOf(program, outgoing));
  }
  const attached = programBoundary(program, source);
  if (attached === null || !attached[1].interrupting) return null;
  return closingJoin(program, fuel, attached[0], attached[1].outgoing, false, targetsOf(program, attached[1].outgoing));
}

/** The block the entry of the Scope `scope` begins with its entered children. */
export function entryBlock(program: Program, scope: Element): Block | null {
  return closingJoin(program, program.elements.length + 1, scope, [], true,
    programChildren(program, elementHeader(scope).id).filter((child) => begunOnEntry(program, child)).map((child) => elementHeader(child).id));
}

/** Every block of the program: what each element's and boundary's split and each Scope's entry begins. */
function blocks(program: Program): Block[] {
  return program.elements.flatMap((element) => {
    const found: Block[] = [];
    const split = sourceBlock(program, elementHeader(element).id);
    if (split !== null) found.push(split);
    if (elementScope(element) !== null) {
      const entered = entryBlock(program, element);
      if (entered !== null) found.push(entered);
    }
    for (const boundary of elementEnvelope(element)?.boundaries ?? []) {
      const fired = sourceBlock(program, boundary.id);
      if (fired !== null) found.push(fired);
    }
    return found;
  });
}

/**
 * The join of a block holding `left` and `right` in two distinct regions, each found from the list of the elements
 * enclosing it, itself first.
 */
export function crossJoin(program: Program, left: readonly ElementId[], right: readonly ElementId[]): ElementId | null {
  for (const [join, regions] of blocks(program)) {
    const index = (place: readonly ElementId[]): number => regions.findIndex((region) => place.some((id) => region.includes(id)));
    const first = index(left);
    const second = index(right);
    if (first >= 0 && second >= 0 && first !== second) return join;
  }
  return null;
}

/** A place of a level: an element, or a Sequence Flow whose token waits for its target. */
type Place = `element:${ElementId}` | `flow:${FlowId}`;
type Pair = readonly [Place, Place];

const at = (element: Element): Place => `element:${elementHeader(element).id}`;
const on = (flow: FlowId): Place => `flow:${flow}`;
const pairKey = ([first, second]: Pair): string => JSON.stringify([first, second]);

/** Whether `element` begins beside its level's tokens, by no token of it: an Event Sub-Process or a compensation handler. */
function beginsAside(element: Element): boolean {
  const scope = elementScope(element);
  return elementIsCompensationActivity(element) || (scope !== null && scopeKindStart(scope[1].kind) !== null);
}

/** The pairs of distinct positions of `places`, each in one direction. */
const pairsOf = (places: readonly Place[]): Pair[] =>
  places.flatMap((first, index) => places.slice(index + 1).map((second): Pair => [first, second]));

/** The pairs a level's entry and one firing of each element and boundary put beside each other, each in one direction. */
function firstPairs(program: Program, level: readonly Element[]): Pair[] {
  const places = level.flatMap((element) => [at(element), ...elementOutgoing(element).map(on),
    ...(elementEnvelope(element)?.boundaries ?? []).flatMap((boundary) => boundary.outgoing.map(on))]);
  return [
    ...pairsOf(level.filter((element) => begunOnEntry(program, element)).map(at)),
    ...level.filter(beginsAside).flatMap((element) => places.map((place): Pair => [at(element), place])),
    ...level.flatMap((element) => {
      const gateway = elementGateway(element);
      return [
        ...(gateway === null || routing(gateway[1]).concurrent ? pairsOf(leavingOn(program, elementHeader(element).id).map(on)) : []),
        ...(elementEnvelope(element)?.boundaries ?? []).flatMap((boundary) => [...pairsOf(boundary.outgoing.map(on)),
          ...(boundary.interrupting ? [] : boundary.outgoing.flatMap((flow): Pair[] => [[at(element), on(flow)], [on(flow), on(flow)]]))]),
      ];
    }),
  ];
}

/**
 * Whether a non-interrupting boundary Event of `element` that no flow leaves stands a job as it ends (`JobPhaseTag.Finish`): no
 * token, but the level stays open for it.
 */
const endsByJob = (element: Element): boolean => (elementEnvelope(element)?.boundaries ?? [])
  .some(({ interrupting, outgoing, envelope }) => !interrupting && outgoing.length === 0 && envelope.asyncAfter);

/** Whether an occurrence of a level never holds anything open beside its one token: a second one, an Event Sub-Process or a job. */
export const oneTokenAt = (program: Program, level: readonly Element[]): boolean =>
  firstPairs(program, level).length === 0 && !level.some(endsByJob);

/** The flows whose tokens `element` waits for together: a Parallel join's, none for an element one token begins. */
function awaited(element: Element): readonly FlowId[] {
  const gateway = elementGateway(element);
  if (gateway === null) return [];
  const routed = routing(gateway[1]);
  return routed.concurrent && routed.conditional === null && gateway[1].incoming.length >= 2 ? gateway[1].incoming : [];
}

/** Whether `element` is a join, which fires once a closure rests (`feature/flow.ts` `parksOnly`): an Inclusive or a Parallel one. */
export const firesAtRest = (element: Element): boolean => inclusiveJoin(element) || awaited(element).length > 0;

/** The flows on which a token must rest before an element takes one, while another token rests at a place. */
type Awaits = (element: Element, place: Place) => readonly FlowId[];

/** Where the token of the pair's first place may go next while the second's stays: past its element, or into its flow's target. */
function moved(program: Program, awaits: Awaits, held: (pair: Pair) => boolean, [first, second]: Pair): Pair[] {
  if (first.startsWith("flow:")) {
    const target = programTarget(program, first.slice("flow:".length) as FlowId);
    const element = target === null ? null : programElement(program, target);
    if (element === null) return [];
    return awaits(element, second).every((flow) => held([on(flow), second])) ? [[at(element), second]] : [];
  }
  return around(program, first.slice("element:".length) as ElementId).map((flow): Pair => [on(flow), second]);
}

/** The pairs of the places of `levels` the rules reach, each in both directions: a search whose fuel bounds its rounds. */
function besidePairs(program: Program, awaits: Awaits, levels: readonly (readonly Element[])[]): ReadonlyMap<string, Pair> {
  const found = new Map<string, Pair>();
  let next: readonly Pair[] = levels.flatMap((level) => firstPairs(program, level));
  for (let fuel = (program.elements.length + program.flows.length + 1) ** 2; fuel > 0 && next.length > 0; fuel -= 1) {
    const fresh: Pair[] = [];
    for (const [first, second] of next) {
      for (const pair of [[first, second], [second, first]] as const) {
        if (found.has(pairKey(pair))) continue;
        found.set(pairKey(pair), pair);
        fresh.push(pair);
      }
    }
    next = fresh.flatMap((pair) => moved(program, awaits, (other) => found.has(pairKey(other)), pair));
  }
  return found;
}

/** Whether `found` holds the first pairs of `levels` and, with each pair, its converse and every move of it. */
const closedPairs = (program: Program, awaits: Awaits, levels: readonly (readonly Element[])[], found: ReadonlyMap<string, Pair>): boolean =>
  levels.every((level) => firstPairs(program, level).every((pair) => found.has(pairKey(pair)))) && [...found.values()].every(([first, second]) =>
    found.has(pairKey([second, first])) &&
    moved(program, awaits, (other) => found.has(pairKey(other)), [first, second]).every((pair) => found.has(pairKey(pair))));

/** Whether two tokens may rest at two places at once, or both at one. */
export type Beside = (first: Place, second: Place) => boolean;

/** At which places of `levels` tokens may rest together: the pairs found, all of them where the search was cut short. */
function besideAmong(program: Program, awaits: Awaits, levels: readonly (readonly Element[])[]): Beside {
  const found = besidePairs(program, awaits, levels);
  if (!closedPairs(program, awaits, levels, found)) return () => true;
  return (first, second) => found.has(pairKey([first, second]));
}

/** Whether two tokens may rest at the elements `first` and `second` at once, or both at one. */
export function restAt(beside: Beside, first: ElementId, second: ElementId): boolean {
  return beside(`element:${first}`, `element:${second}`);
}

/** Whether a token may be parked before the join `join`, on one of its incoming flows, while another rests at `id`. */
export function parkedAt(beside: Beside, join: Element, id: ElementId): boolean {
  return elementIncoming(join).some((flow) => beside(`flow:${flow}`, `element:${id}`));
}

/** Of which elements of `level` an occurrence may be open beside one of `element`, itself included for a second one of it. */
export function besideIn(program: Program, level: readonly Element[], element: Element): (other: Element) => boolean {
  const beside = besideAmong(program, awaited, [level]);
  return (other) => restAt(beside, elementHeader(other).id, elementHeader(element).id);
}

/**
 * Whether `element` is an Inclusive join, which parks a token while a position may still reach an empty incoming flow
 * (`feature/flow.ts` `join`).
 */
export function inclusiveJoin(element: Element): boolean {
  const gateway = elementGateway(element);
  if (gateway === null) return false;
  const routed = routing(gateway[1]);
  return routed.concurrent && routed.conditional !== null && gateway[1].incoming.length >= 2;
}

/**
 * Whether a token leaving `element` could still go to the join `join` of `level`: on by its own flows, a boundary Event's or,
 * where `element` is an arm of an Event-Based Gateway, another arm's.
 */
function mayGo(program: Program, level: readonly Element[], element: Element, join: Element): boolean {
  const { id } = elementHeader(element);
  const gateways = level.filter((other) => {
    const gateway = elementGateway(other);
    return gateway !== null && routing(gateway[1]).waits && continuing(program, other).some((arm) => elementHeader(arm).id === id);
  });
  return reaches(program, [id, ...(elementEnvelope(element)?.boundaries ?? []).map((attached) => attached.id),
    ...gateways.map((gateway) => elementHeader(gateway).id)], elementHeader(join).id);
}

/** The levels of `elements`, each once. */
function levelsOf(program: Program, elements: readonly Element[]): (readonly Element[])[] {
  const levels = new Map<ElementId, readonly Element[]>();
  for (const element of elements) {
    const level = programSiblings(program, elementHeader(element));
    levels.set(elementHeader(level[0]!).id, level);
  }
  return [...levels.values()];
}

/**
 * The Inclusive joins of its level a token leaving each element may release: a token may be parked before the join while one
 * rests at the element (`parked`), and the one that leaves could still go to the join (`mayGo`).
 */
export function releasedBeside(program: Program, parked: (join: Element, id: ElementId) => boolean): ReadonlyMap<ElementId, readonly ElementId[]> {
  const found = new Map<ElementId, ElementId[]>();
  for (const join of program.elements.filter(inclusiveJoin)) {
    const level = programSiblings(program, elementHeader(join));
    for (const element of level) {
      const { id } = elementHeader(element);
      if (parked(join, id) && mayGo(program, level, element, join)) found.set(id, [...(found.get(id) ?? []), elementHeader(join).id]);
    }
  }
  return found;
}

/** `releasedBeside` by the law's relation (`besideIn`), in which a token parked before an Inclusive join counts as one at it. */
export function unblocks(program: Program): ReadonlyMap<ElementId, readonly ElementId[]> {
  const levels = program.elements.filter(inclusiveJoin).map((join) => programSiblings(program, elementHeader(join)));
  const beside = besideAmong(program, awaited, levels);
  return releasedBeside(program, (join, id) => restAt(beside, elementHeader(join).id, id));
}

/** The incoming flows of the join `join` by which a token at the element `id` may still arrive without passing it. */
function arrivals(program: Program, join: Element, id: ElementId): FlowId[] {
  const later = new Set(spread(program, [elementHeader(join).id], [id]).flatMap((passed) => around(program, passed)));
  return elementIncoming(join).filter((flow) => later.has(flow));
}

/**
 * Whether two tokens of one occurrence may rest at two elements at once, for any two of one level. It is the level's relation
 * less what an Inclusive join waits for: the join takes no token while one rests where it may still arrive by an empty flow
 * (`feature/flow/reach.ts`), so past the join of one split no second token follows. No law rests on it.
 */
export function restBeside(program: Program): Beside {
  const known = new Map<string, readonly FlowId[]>();
  const awaits: Awaits = (element, place) => {
    if (!inclusiveJoin(element)) return awaited(element);
    const from = (id: ElementId): readonly FlowId[] => {
      const key = JSON.stringify([elementHeader(element).id, id]);
      const flows = known.get(key) ?? arrivals(program, element, id);
      known.set(key, flows);
      return flows;
    };
    if (!place.startsWith("flow:")) return from(place.slice("element:".length) as ElementId);
    const flow = place.slice("flow:".length) as FlowId;
    const target = programTarget(program, flow);
    return elementIncoming(element).includes(flow) ? [flow] : target === null ? [] : from(target);
  };
  return besideAmong(program, awaits, levelsOf(program, program.elements));
}
