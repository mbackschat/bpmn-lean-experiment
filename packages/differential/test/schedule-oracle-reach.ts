/**
 * What one run of the schedule oracle reaches of the places at which K5b's merge lemma fell (PF61,
 * `docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md`): a join that fires in several holders, one that stood through a rest, open work an event cancels. It
 * is read off the run's own ordered journal, with the program and the state its input began from, and only reads: neither a key
 * nor a verdict of `schedule-oracle.ts` depends on it.
 *
 * Joins fire only at a rest under `orderInvariant`, the ready ones of one rest each in a row of its own with no other unit
 * between them (`settle` in `step.ts`), and every firing queues a signal, which runs before the next rest. So a round is a
 * maximal block of neighbouring rows that a Gateway's `idle` cause heads, whichever Gateways those are. A multiset of the
 * rows, a run that committed nothing and the other schedule tell none of this: what they reach is unavailable, which is not
 * the same as nothing.
 *
 * A choice counts where it bears on the place: among how many units the search picked the arrival a firing took, the unit
 * that cancelled, the one that opened a wait still open, or the last on the way to a join that fired without a new arrival. An
 * instance fails with the last unit of its closure, beside which no other can stand in an admitted model, since it would run in some orders
 * alone; so any choice before it bears on a failure. The order in which one round fires its joins is drawn too, but the closure relation fixes it (`drawnRound`), so it is
 * no choice here. Where no row names the unit, the choice is `null`.
 */
import type { Element, Outcome, Program, State } from "@bpmn-lean/kernel";
// guard-exception(16): lean-law Kernel.Step.Schedule: the record reads the runs the schedule oracle makes under every schedule choice, which Lean states over its K3 schedule but its runner never runs beyond the default, so no batch entry can replay these
import { ElementTag, elementHeader, EventRoleTag, GatewayKindTag, itemList, occurrenceList, orderedEntries, parkedList, programBoundary, programElement } from "@bpmn-lean/kernel";

type Journal = State["journal"];

/** The places a run may reach. */
export const Reached = Object.freeze({
  /** One join fired in two or more holders, the scope occurrences it lies in, within one closure. */
  Holders: "holders",
  /** One join fired in two or more holders at one rest. */
  Round: "round",
  /** A join that stood through an earlier rest of the closure fired after a later arrival. */
  Fed: "fed",
  /** A join that stood through an earlier rest or the end of an earlier input fired though nothing had arrived since: something took the last way there (`freeingRow`). */
  Freed: "freed",
  /** An Inclusive join fired on arrivals of which none stood through a rest, so no row tells whether it had to wait for a way to be taken. */
  Unproven: "unproven",
  /** A begun occurrence with an open wait, job or effect was cancelled. */
  Cancelled: "cancelled",
  /** The committed state holds an open wait, job or effect of a begun occurrence. */
  Outstanding: "outstanding",
  /** The committed instance has failed. */
  Failed: "failed",
});
export type Reached = typeof Reached[keyof typeof Reached];

/** One choice among several units: how many, and the steps the closure had left (`Schedule`'s `pick`). */
export type Choice = Readonly<{ options: number; round: number }>;

/** One explored run of one input: the program it ran, the state it began from, `null` before a start, and its choices. */
export type Run = Readonly<{ program: Program; from: State | null; outcome: Outcome; choices: readonly Choice[] }>;

export type Place = Readonly<{ event: Reached; element: string | null; choice: number | null }>;
export type RunReach = Readonly<{ available: true; reached: readonly Place[] }> | Readonly<{ available: false; why: string }>;
export type Observer = (run: Run) => RunReach;

type Firing = Readonly<{ row: number; join: string; holder: State["journal"][number]["owner"] }>;
/** The joins one rest fired, in the rows from `start` up to `end`. */
export type Round = Readonly<{ start: number; end: number; firings: readonly Firing[] }>;

/** The rounds of joins in `journal`, the ordered journal of one committed `orderInvariant` closure. */
export function firingRounds(program: Program, journal: Journal): Round[] {
  const rounds: Array<{ start: number; end: number; firings: Firing[] }> = [];
  for (const [row, { cause, element, owner }] of journal.entries()) {
    if (cause.tag !== "idle" || element === null || programElement(program, element)?.tag !== ElementTag.Gateway) continue;
    const last = rounds.at(-1);
    const round = last?.end === row ? last : { start: row, end: row, firings: [] };
    if (round !== last) rounds.push(round);
    round.firings.push({ row, join: element, holder: owner });
    round.end = row + 1;
  }
  return rounds;
}

type Key = Journal[number]["started"][number]["occurrence"];
const textOf = ({ processInstanceId, element, activation, role }: Key): string =>
  JSON.stringify([processInstanceId, element, activation, role], (_, value: unknown) => (typeof value === "bigint" ? String(value) : value));

/** The public keys of `state`'s begun occurrences, by their identities. */
const keysIn = (state: State): ReadonlyMap<unknown, Key> => new Map(orderedEntries(state.refs).map(([key, id]) => [id, key]));

/**
 * The elements from which a token may still come along one of `flows`, a boundary Event's host among them; `null` where a Link lies on
 * the way, whose pair no Sequence Flow shows.
 */
function upstream(program: Program, flows: readonly string[]): ReadonlySet<string> | null {
  const found = new Set<string>();
  const into = new Map<string, string[]>();
  for (const { source, target } of program.flows) into.set(target, [...into.get(target) ?? [], source]);
  const next = program.flows.filter(({ id }) => flows.includes(id)).map(({ source }) => source);
  for (let id = next.pop(); id !== undefined; id = next.pop()) {
    if (found.has(id)) continue;
    found.add(id);
    const host = programBoundary(program, id)?.[0];
    if (host !== undefined) next.push(elementHeader(host).id);
    if (linkCatches(programElement(program, id))) return null;
    next.push(...into.get(id) ?? []);
  }
  return found;
}

/** Whether `element` is the catching Event of a Link pair. */
const linkCatches = (element: Element | null): boolean => element?.tag === ElementTag.Event && element.payload.role.tag === EventRoleTag.LinkCatch;

/** The begun occurrences of `state` that hold an open item; a subscription that has not fired has begun none. */
function atWork(state: State, keys = keysIn(state)): string[] {
  return itemList(state.openItems).flatMap(({ id }) => { const key = keys.get(id.occurrence); return key === undefined ? [] : [textOf(key)]; });
}

/** Whether `join` is an Inclusive Gateway of `program`. */
function inclusive(program: Program, join: string): boolean {
  const element = programElement(program, join);
  return element?.tag === ElementTag.Gateway && element.payload.kind.tag === GatewayKindTag.Inclusive;
}

/** An arrival at a join: the row it came in, `null` where an earlier input left it. */
type Arrival = Readonly<{ row: number | null; flow: string; join: string; holder: Firing["holder"] }>;

/** Each arrival at a join of the closure, by its occurrence. */
function arrivalsOf(program: Program, from: State | null, journal: Journal): Map<string, Arrival> {
  const arrivals = new Map<string, Arrival>();
  if (from !== null) {
    const keys = keysIn(from);
    for (const { occurrence, scope, flow } of parkedList(from.slots.parked)) {
      const key = keys.get(occurrence);
      if (key !== undefined) arrivals.set(textOf(key), { row: null, flow, join: key.element, holder: scope });
    }
  }
  for (const [row, { cause, element, owner, started }] of journal.entries()) {
    if (cause.tag !== "arrive" || element === null || programElement(program, element)?.tag !== ElementTag.Gateway) continue;
    for (const { occurrence } of started) arrivals.set(textOf(occurrence), { row, flow: cause.flow, join: element, holder: owner });
  }
  return arrivals;
}

/** The arrivals `firing` of the round at `index` took: those of its join and holder that completed before the next round. */
function takenBy(journal: Journal, rounds: readonly Round[], index: number, firing: Firing, arrivals: ReadonlyMap<string, Arrival>): Arrival[] {
  const rows = journal.slice(rounds[index]!.end, rounds[index + 1]?.start ?? journal.length);
  return rows.flatMap(({ ended }) => ended.flatMap(([occurrence, terminal]) => {
    const arrival = terminal === "completed" ? arrivals.get(textOf(occurrence)) : undefined;
    return arrival !== undefined && arrival.join === firing.join && arrival.holder === firing.holder ? [arrival] : [];
  }));
}

/** The holder of each occurrence of the closure: of `from`'s by their records, of those a token began by its row. One a signal began is left out, whose row names none. */
function holdersOf(from: State | null, journal: Journal): ReadonlyMap<string, Firing["holder"]> {
  const holders = new Map<string, Firing["holder"]>();
  if (from !== null) {
    const keys = keysIn(from);
    for (const { id, scope } of occurrenceList(from.occurrences)) { const key = keys.get(id); if (key !== undefined) holders.set(textOf(key), scope); }
  }
  for (const { cause, owner, started } of journal) if (cause.tag === "arrive") for (const { occurrence } of started) holders.set(textOf(occurrence), owner);
  return holders;
}

/**
 * The row that took the last way to the join of `firing`, which took `taken` and nothing that came in the rows from `since` up to the firing: the last of them
 * that begins or ends an occurrence from which a token could still come along a flow no arrival fills. None can stand or move there after
 * it, or the join would wait on. `null` where the rows leave it open: that occurrence could also come along a filled flow, on which no join waits,
 * its holder is not known, or a Link lies on the way.
 */
function freeingRow(program: Program, journal: Journal, holders: ReadonlyMap<string, Firing["holder"]>, firing: Firing, taken: readonly Arrival[], since: number): number | null {
  const element = programElement(program, firing.join);
  if (element?.tag !== ElementTag.Gateway) return null;
  const filled = taken.map(({ flow }) => flow);
  const [open, held] = [upstream(program, element.payload.incoming.filter((flow) => !filled.includes(flow))), upstream(program, filled)];
  if (open === null || held === null) return null;
  for (let row = firing.row - 1; row >= since; row -= 1) {
    const { started, ended } = journal[row]!;
    const near = [...started.map(({ occurrence }) => occurrence), ...ended.map(([occurrence]) => occurrence)].filter((occurrence) => open.has(occurrence.element));
    const holding = near.map((occurrence) => holders.get(textOf(occurrence)));
    if (holding.includes(undefined)) return null;
    const here = near.filter((_, index) => holding[index] === firing.holder);
    if (here.length > 0) return here.some((occurrence) => held.has(occurrence.element)) ? null : row;
  }
  return null;
}

/** The places the run reaches, or why its journal does not tell. */
export const runReach: Observer = ({ program, from, outcome, choices }) => {
  if (!outcome.ok) {
    const failure = outcome.failure.tag === "located" ? outcome.failure.failure : outcome.failure;
    return { available: false, why: failure.tag === "request" ? "request" : failure.code };
  }
  if (program.options.branchSchedule !== "orderInvariant") return { available: false, why: "declarationDepthFirst" };
  const state = outcome.value;
  const { journal } = state;
  const { closureSteps } = program.options.bounds;
  // The first unit after the input's own row runs with every step left, and each later one with one less.
  const options = new Map(choices.map((choice) => [closureSteps - choice.round + 1, choice.options]));
  const most = (rows: readonly number[]): number | null => (rows.length === 0 ? null : Math.max(...rows.map((row) => options.get(row) ?? 1)));
  const rowsOf = (arrivals: readonly Arrival[]): number[] => arrivals.flatMap(({ row }) => (row === null ? [] : [row]));

  const reached: Place[] = [];
  const rounds = firingRounds(program, journal);
  const arrivals = arrivalsOf(program, from, journal);
  const fired = rounds.map((round, index) => round.firings.map((firing) => ({ ...firing, taken: takenBy(journal, rounds, index, firing, arrivals) })));
  /** The joins `firings` hold in several holders. */
  const together = (event: Reached, firings: typeof fired[number]): void => {
    for (const join of new Set(firings.map((firing) => firing.join))) {
      const own = firings.filter((firing) => firing.join === join);
      if (new Set(own.map(({ holder }) => holder)).size > 1) reached.push({ event, element: join, choice: most(own.flatMap(({ taken }) => rowsOf(taken))) });
    }
  };
  together(Reached.Holders, fired.flat());
  const holders = holdersOf(from, journal);
  for (const [index, firings] of fired.entries()) {
    together(Reached.Round, firings);
    const rest = rounds[index - 1]?.start;
    for (const firing of firings) {
      const { join, taken } = firing;
      const stood = taken.filter(({ row }) => row === null || (rest !== undefined && row < rest));
      const since = taken.filter((arrival) => !stood.includes(arrival));
      if (stood.length > 0 && since.length === 0) {
        const freeing = freeingRow(program, journal, holders, firing, taken, rest ?? 0);
        reached.push({ event: Reached.Freed, element: join, choice: freeing === null ? null : most([freeing]) });
      }
      else if (stood.length > 0 && rest !== undefined) reached.push({ event: Reached.Fed, element: join, choice: most(rowsOf(since)) });
      else if (stood.length === 0 && since.length > 0 && inclusive(program, join)) reached.push({ event: Reached.Unproven, element: join, choice: most(rowsOf(since)) });
    }
  }

  const working = new Set(from === null ? [] : atWork(from));
  const begun = new Set<string>();
  const openedAt = new Map<string, number>();
  for (const [row, { started, ended, opened }] of journal.entries()) {
    for (const { occurrence } of started) begun.add(textOf(occurrence));
    for (const { occurrence } of opened ?? []) if (begun.has(textOf(occurrence))) { working.add(textOf(occurrence)); openedAt.set(textOf(occurrence), row); }
    for (const [occurrence, terminal] of ended) {
      if (working.delete(textOf(occurrence)) && terminal === "cancelled") reached.push({ event: Reached.Cancelled, element: occurrence.element, choice: most([row]) });
    }
  }
  const outstanding = atWork(state);
  // One an earlier input opened has no row here.
  if (outstanding.length > 0) reached.push({ event: Reached.Outstanding, element: null, choice: most(outstanding.flatMap((key) => { const row = openedAt.get(key); return row === undefined ? [] : [row]; })) });
  if (state.failure !== null) reached.push({ event: Reached.Failed, element: null, choice: most([...journal.keys()]) });
  return { available: true, reached };
};

/** One run that met a place, at the greatest choice of those that did: the picks that replay it. */
export type Witness = Readonly<{ element: string | null; choice: number | null; picks: readonly number[] }>;

/** What the runs of one input reach: how many ran, how many of them tell nothing and why, a witness of each place, and the places some run met without its choice being known. */
export type Reach = Readonly<{ runs: number; unavailable: ReadonlyMap<string, number>; reached: ReadonlyMap<Reached, Witness>; unknown: ReadonlySet<Reached> }>;

/** Gathers the reach of one input's runs. */
export class ReachTally implements Reach {
  runs = 0;
  readonly unavailable = new Map<string, number>();
  readonly reached = new Map<Reached, Witness>();
  readonly unknown = new Set<Reached>();

  add(run: RunReach, picks: readonly number[]): void {
    this.runs += 1;
    if (!run.available) { this.unavailable.set(run.why, (this.unavailable.get(run.why) ?? 0) + 1); return; }
    for (const { event, element, choice } of run.reached) {
      if (choice === null) this.unknown.add(event);
      const known = this.reached.get(event);
      if (known === undefined || (choice ?? 0) > (known.choice ?? 0)) this.reached.set(event, { element, choice, picks });
    }
  }
}
