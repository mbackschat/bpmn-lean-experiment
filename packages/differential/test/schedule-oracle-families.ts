/**
 * The families of generated shapes the schedule oracle's hosted job hunts through, and the hunt. A family is one generator with the
 * bounds its shapes run in, the share of the hunt's time it gets and what is checked beside its orders. The next shape always comes
 * from the family that has used the least of its share, and each family goes through the seeds by itself from the first one, so a
 * slow family takes no time from a fast one, and a failure replays from its family's seed.
 */
import { undoing, chainShapes } from "./schedule-oracle-chains.ts";
import { exitShapes } from "./schedule-oracle-exits.ts";
import { Action, admissionOf, checkedCodes, classify, failureOf } from "./schedule-oracle-gate.ts";
import { instanceShapes } from "./schedule-oracle-instances.ts";
import { mergeShapes } from "./schedule-oracle-merges.ts";
import { occurrenceBounds, occurrenceShapes } from "./schedule-oracle-occurrences.ts";
import { readinessShapes } from "./schedule-oracle-readiness.ts";
import { outlivingShapes } from "./schedule-oracle-outliving.ts";
import { Reached, runReach } from "./schedule-oracle-reach.ts";
import { recordShapes } from "./schedule-oracle-records.ts";
import { restShapes } from "./schedule-oracle-rests.ts";
import { resultBounds, resultShapes } from "./schedule-oracle-results.ts";
import { runShapes } from "./schedule-oracle-runs.ts";
import { contestedShapes, openedBounds, openedShapes, roundShapes, shapes, standingShapes, undoneShapes, type Shape } from "./schedule-oracle-shapes.ts";
import { atBounds, checkModel, CutCause, programOf, RaceTier, unforeseenRecords, type Bounds, type ModelVerdict } from "./schedule-oracle.ts";

export type Family = Readonly<{
  name: string;
  /** The part of the hunt's time, among the shares of all. */
  share: number;
  /** Shapes drawn of a seed before the next seed. */
  perSeed: number;
  draw: (seed: number, count: number) => readonly Shape[];
  bounds: Bounds;
  /** What else is wrong with a shape admission admits, none where it finds nothing, up to a `performance.now()` time. */
  beside?: (shape: Shape, deadline: number) => readonly string[];
}>;

const generatedBounds: Bounds = { depth: 2, cap: 720, total: 20_000 };
/** Orders of one input near a bound of its closure. */
const boundCap = 120;

/** The time one shape gets: a closure that runs on to its bound takes half a second an order (2026-12-27), so a few such shapes would use up their family's share. */
const shapeMs = 4000;

/** The first of `shape`'s sequences that begins a handler before one the data say comes first. */
const misordered = (shape: Shape): readonly string[] =>
  (shape.scripted ?? []).map((stimuli) => undoing(shape.json, stimuli).wrong).filter((wrong) => wrong !== null).slice(0, 1);

/** What the closure of `shape`'s first sequence does wrong near its bounds. */
const nearBounds = (shape: Shape, deadline: number): readonly string[] => {
  const wrong = atBounds(programOf(shape.json), shape.scripted![0]!, boundCap, deadline)?.wrong ?? null;
  return wrong === null ? [] : [wrong];
};

/** The shapes of a wide drawing (`Drawing.seldom`). */
const wide = (drawn: (seed: number, count: number, attempts: number, wide: boolean) => Shape[]): Family["draw"] => (seed, count) => drawn(seed, count, count * 20, true);

/** The broad generator gets three shares; two go to each that draws merges, readiness or host inputs and to the chains, slow to draw and mostly refused; one to each other. */
export const families: readonly Family[] = [
  { name: "generated", share: 3, perSeed: 100, draw: shapes, bounds: generatedBounds },
  { name: "rounds", share: 1, perSeed: 10, draw: roundShapes, bounds: generatedBounds },
  { name: "undone", share: 1, perSeed: 20, draw: undoneShapes, bounds: generatedBounds },
  { name: "opened", share: 1, perSeed: 10, draw: openedShapes, bounds: openedBounds },
  { name: "contested", share: 1, perSeed: 40, draw: contestedShapes, bounds: openedBounds },
  { name: "standing", share: 1, perSeed: 40, draw: standingShapes, bounds: openedBounds },
  { name: "occurrences", share: 1, perSeed: 20, draw: occurrenceShapes, bounds: occurrenceBounds },
  { name: "records", share: 1, perSeed: 20, draw: wide(recordShapes), bounds: occurrenceBounds },
  { name: "runs", share: 1, perSeed: 20, draw: wide(runShapes), bounds: occurrenceBounds },
  { name: "chains", share: 2, perSeed: 20, draw: wide(chainShapes), bounds: occurrenceBounds, beside: misordered },
  { name: "results", share: 2, perSeed: 20, draw: resultShapes, bounds: resultBounds },
  { name: "readiness", share: 2, perSeed: 10, draw: wide(readinessShapes), bounds: occurrenceBounds, beside: nearBounds },
  { name: "merges", share: 2, perSeed: 20, draw: mergeShapes, bounds: occurrenceBounds },
  { name: "rests", share: 1, perSeed: 20, draw: restShapes, bounds: occurrenceBounds },
  { name: "exits", share: 1, perSeed: 40, draw: exitShapes, bounds: occurrenceBounds },
  { name: "outliving", share: 1, perSeed: 40, draw: outlivingShapes, bounds: occurrenceBounds },
  { name: "instances", share: 1, perSeed: 40, draw: instanceShapes, bounds: occurrenceBounds },
];

/**
 * The models that reach one place (`Reached`), each in one count. Of the admitted: with a choice of orders that bears on it in a run of
 * a prefix whose orders all ran, with one only where a bound cut the prefix's orders off, with one option in every run (`single`), or
 * with no choice seen while some run does not tell whether there was one (`unknown`). Of the refused:
 * those whose orders race on a prefix a run of which reaches it. `admitted` is the first with such a choice, one of a complete search
 * before one of a cut, and `refused` the first that races, each with what replays it.
 */
export type ReachCount = { complete: number; cut: number; single: number; unknown: number; racing: number; admitted: string | null; refused: string | null };

/** Prefixes of admitted models by what an explored order shows of the kernel's own: its result found, missing though all orders ran, or unknown since a bound cut some off; `otherSteps` of the found, that no order runs the same units in the same order; `uncompared` where the kernel's own order failed at an earlier input. */
export type OwnCount = { found: number; missing: number; unknown: number; uncompared: number; otherSteps: number };

/** What a hunt covered of one family. */
export type Covered = {
  /** The last seed drawn, and how many. */
  seed: number;
  seeds: number;
  drawn: number;
  admitted: number;
  /** Refused with a code the oracle checks, how many of those race, and refused with another code, whose orders no one runs. */
  refused: number;
  racing: number;
  elsewhere: number;
  sequences: number;
  orders: number;
  /** The models whose orders a bound cut off, admitted and refused. */
  cutAdmitted: number;
  cutRefused: number;
  /** The sequences whose units no explored order runs in the kernel's own order. */
  unlisted: number;
  /** The admitted models with a choice of orders after an input, by the input's kind. */
  chosen: Map<string, number>;
  actions: Map<string, number>;
  reached: Map<Reached, ReachCount>;
  /** The explored runs of admitted models, and those whose journal tells nothing of what they reach, by reason. */
  runs: number;
  unavailable: Map<string, number>;
  /** The admitted models some prefix of which a bound cut, by the bound, one an input of which no order ran from a result of the inputs before it, and one a whole sequence of which no order ran, by the bound. */
  cuts: Map<CutCause, number>;
  unstarted: number;
  skipped: Map<CutCause, number>;
  /** The first admitted model a bound cut, with the first order not run. */
  firstCut: string | null;
  own: OwnCount;
  ms: number;
};

export type Hunt = Readonly<{ covered: ReadonlyMap<string, Covered>; failures: readonly string[]; notes: readonly string[] }>;

const bump = <K>(tally: Map<K, number>, key: K, by = 1): void => { tally.set(key, (tally.get(key) ?? 0) + by); };

/** Counts what the verdict on the model at `where` shows of the places it reaches and, of an admitted one, of its cuts and the kernel's own order. */
function record(covered: Covered, { prefixes, skipped }: ModelVerdict, admitted: boolean, where: string): void {
  for (const event of Object.values(Reached)) {
    const met = prefixes.flatMap(({ sequence, complete, tier, reach }) => {
      const witness = reach?.reached.get(event);
      return witness === undefined ? [] : [{
        complete, races: tier === RaceTier.Data || tier === RaceTier.Journal, chosen: (witness.choice ?? 0) > 1, unknown: reach!.unknown.has(event),
        told: `${where} on ${sequence}, ${witness.element ?? "the instance"}, picks [${witness.picks.join(",")}]`,
      }];
    });
    if (met.length === 0) continue;
    const count = covered.reached.get(event) ?? { complete: 0, cut: 0, single: 0, unknown: 0, racing: 0, admitted: null, refused: null };
    covered.reached.set(event, count);
    if (!admitted) {
      const racing = met.find(({ races }) => races);
      if (racing !== undefined) { count.racing += 1; count.refused ??= racing.told; }
      continue;
    }
    const whole = met.find(({ complete, chosen }) => complete && chosen);
    const some = whole ?? met.find(({ chosen }) => chosen);
    if (whole !== undefined) { if (count.complete === 0) count.admitted = whole.told; count.complete += 1; }
    else if (some !== undefined) { count.admitted ??= some.told; count.cut += 1; }
    else if (met.some(({ unknown }) => unknown)) count.unknown += 1;
    else count.single += 1;
  }
  if (!admitted) return;
  for (const { reach } of prefixes) {
    covered.runs += reach?.runs ?? 0;
    for (const [why, runs] of reach?.unavailable ?? []) bump(covered.unavailable, why, runs);
  }
  for (const cause of new Set(prefixes.flatMap(({ cut }) => (cut === null ? [] : [cut.cause])))) bump(covered.cuts, cause);
  if (prefixes.some(({ cut }) => cut !== null && cut.next === null)) covered.unstarted += 1;
  if (skipped !== null) bump(covered.skipped, skipped.cause);
  for (const { sequence, cut } of prefixes) {
    if (cut !== null) covered.firstCut ??= `${where} on ${sequence}, from [${cut.from.join(",")}] ${cut.next === null ? "no order" : `not [${cut.next.join(",")}]`}`;
  }
  for (const { own, ownRun } of prefixes) {
    if (own === undefined) { covered.own.uncompared += 1; continue; }
    covered.own[own === null ? "unknown" : own ? "found" : "missing"] += 1;
    if (own === true && ownRun === false) covered.own.otherSteps += 1;
  }
}

/** Runs shapes of `hunted` from `firstSeed` on until `deadline`, a `performance.now()` time at which the shape at hand is left as it is. */
export function hunt(hunted: readonly Family[], firstSeed: number, deadline: number): Hunt {
  const failures: string[] = [];
  const notes: string[] = [];
  const tracks = hunted.map((family) => ({ family, waiting: [] as Shape[], covered: {
    seed: firstSeed - 1, seeds: 0, drawn: 0, admitted: 0, refused: 0, racing: 0, elsewhere: 0, sequences: 0, orders: 0, cutAdmitted: 0, cutRefused: 0, unlisted: 0,
    chosen: new Map(), actions: new Map(), reached: new Map(), runs: 0, unavailable: new Map(), cuts: new Map(), unstarted: 0, skipped: new Map(), firstCut: null,
    own: { found: 0, missing: 0, unknown: 0, uncompared: 0, otherSteps: 0 }, ms: 0,
  } as Covered }));
  const examine = ({ name, bounds, beside }: Family, covered: Covered, shape: Shape): void => {
    const until = Math.min(deadline, performance.now() + shapeMs);
    const where = `${name}, seed ${String(covered.seed)}: ${shape.tag}`;
    const program = programOf(shape.json);
    const admission = admissionOf(program);
    covered.drawn += 1;
    if (admission.code !== null && !checkedCodes.includes(admission.code)) { covered.elsewhere += 1; return; }
    const verdict = checkModel(shape.json, { ...bounds, deadline: until }, shape.scripted, runReach);
    record(covered, verdict, admission.code === null, where);
    const { action, allowlisted } = classify(shape.json, admission, verdict);
    if (admission.code === null) {
      covered.admitted += 1;
      if (verdict.truncated) covered.cutAdmitted += 1;
      for (const kind of verdict.chosen.keys()) bump(covered.chosen, kind);
    } else {
      covered.refused += 1;
      if (verdict.truncated) covered.cutRefused += 1;
      if (verdict.tier === RaceTier.Data || verdict.tier === RaceTier.Journal) covered.racing += 1;
    }
    covered.sequences += verdict.sequences;
    covered.orders += verdict.orders;
    covered.unlisted += verdict.unlisted;
    bump(covered.actions, action === Action.Allowlisted ? `${action}: ${allowlisted.join(", ")}` : action);
    if (action === Action.Fail) failures.push(`${where}: ${failureOf(verdict)}`);
    if (action === Action.Report) notes.push(`report, ${where}: ${admission.code ?? ""}, no race in ${String(verdict.orders)} orders`);
    if (action === Action.ListOrder) notes.push(`list order only (#216), ${where} on ${verdict.racing ?? ""}`);
    for (const stimuli of shape.scripted ?? []) for (const pair of unforeseenRecords(program, stimuli).unforeseen) failures.push(`${where}: one closure completes ${pair} unforeseen`);
    if (admission.code === null && beside !== undefined) failures.push(...beside(shape, until).map((wrong) => `${where}: ${wrong}`));
  };
  while (performance.now() < deadline) {
    const { family, waiting, covered } = tracks.reduce((least, track) => (track.covered.ms / track.family.share < least.covered.ms / least.family.share ? track : least));
    const from = performance.now();
    if (waiting.length === 0) {
      covered.seed = (covered.seed + 1) % 0x7fffffff;
      covered.seeds += 1;
      waiting.push(...family.draw(covered.seed, family.perSeed));
    }
    const shape = waiting.shift();
    if (shape !== undefined) examine(family, covered, shape);
    covered.ms += performance.now() - from;
  }
  return { covered: new Map(tracks.map(({ family, covered }) => [family.name, covered])), failures, notes };
}

const listed = (tally: ReadonlyMap<string, number>): string => [...tally].sort(([a], [b]) => (a < b ? -1 : 1)).map(([key, count]) => `${key} ${String(count)}`).join(", ");

/** One family's coverage in a line. */
export function coverageOf(name: string, covered: Covered): string {
  return `${name}: ${String(covered.seeds)} seeds to ${String(covered.seed)}, ${String(covered.drawn)} models: ${String(covered.admitted)} admitted, ${String(covered.refused)} refused (${String(covered.racing)} race), `
    + `${String(covered.elsewhere)} refused for another reason; ${String(covered.sequences)} sequences, ${String(covered.orders)} orders; cut at a bound: ${String(covered.cutAdmitted)} admitted, ${String(covered.cutRefused)} refused; `
    + `${String(covered.unlisted)} sequences whose own order is none of these; admitted models with a choice after: ${listed(covered.chosen)}; ${(covered.ms / 1000).toFixed(1)} s`;
}

/** What one family's runs reached, a line for each place met and one that names the others, then its cuts and what is known of the kernel's own order. */
export function reachLines(name: string, { reached, runs, unavailable, cuts, unstarted, skipped, firstCut, own }: Covered): string[] {
  return [
    ...[...reached].sort(([a], [b]) => (a < b ? -1 : 1)).map(([event, { complete, cut, single, unknown, racing, admitted, refused }]) =>
      `${name}, reach ${event}: ${String(complete)} admitted with a choice in a complete search, ${String(cut)} in a cut one, ${String(single)} with one option only, ${String(unknown)} whose choice is not known; ${String(racing)} refused race there; `
      + `first admitted: ${admitted ?? "none"}; first refused: ${refused ?? "none"}`),
    `${name}, places met in none of the runs available: ${Object.values(Reached).filter((event) => !reached.has(event)).sort().join(", ") || "none"}`,
    `${name}, reach unavailable in ${String([...unavailable.values()].reduce((sum, count) => sum + count, 0))} of ${String(runs)} runs of admitted models: ${listed(unavailable) || "none"}`,
    `${name}, admitted models cut by: ${listed(cuts) || "none"}; ${String(unstarted)} with an input not run from some result; a sequence not run at all: ${listed(skipped) || "none"}; first cut: ${firstCut ?? "none"}`,
    `${name}, prefixes whose own order's result an explored order commits: ${String(own.found)}, of them ${String(own.otherSteps)} by other steps; none though all ran: ${String(own.missing)}; unknown since cut: ${String(own.unknown)}; not compared, as the own order failed at an earlier input: ${String(own.uncompared)}`,
  ];
}

/** The families of a hunt that met no admitted model with a choice of orders, or no refused one: of these a green run says little. */
export const emptyFamilies = ({ covered }: Hunt): string[] =>
  [...covered].filter(([, { admitted, refused, chosen }]) => admitted === 0 || refused === 0 || chosen.size === 0).map(([name]) => name);
