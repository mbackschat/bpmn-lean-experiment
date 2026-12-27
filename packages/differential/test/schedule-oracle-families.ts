/**
 * The families of generated shapes the schedule oracle's hosted job hunts through, and the hunt. A family is one generator with the
 * bounds its shapes run in, the share of the hunt's time it gets and what is checked beside its orders. The next shape always comes
 * from the family that has used the least of its share, and each family goes through the seeds by itself from the first one, so a
 * slow family takes no time from a fast one, and a failure replays from its family's seed.
 */
import { undoing, chainShapes } from "./schedule-oracle-chains.ts";
import { Action, admissionOf, checkedCodes, classify } from "./schedule-oracle-gate.ts";
import { mergeShapes } from "./schedule-oracle-merges.ts";
import { occurrenceBounds, occurrenceShapes } from "./schedule-oracle-occurrences.ts";
import { readinessShapes } from "./schedule-oracle-readiness.ts";
import { recordShapes } from "./schedule-oracle-records.ts";
import { resultBounds, resultShapes } from "./schedule-oracle-results.ts";
import { runShapes } from "./schedule-oracle-runs.ts";
import { contestedShapes, openedBounds, openedShapes, roundShapes, shapes, standingShapes, undoneShapes, type Shape } from "./schedule-oracle-shapes.ts";
import { atBounds, checkModel, programOf, RaceTier, unforeseenRecords, type Bounds } from "./schedule-oracle.ts";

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

/** The broad generator gets three shares; two go to each that draws merges, readiness or host inputs and to the chains, slow to draw and mostly refused; one to each other. */
export const families: readonly Family[] = [
  { name: "generated", share: 3, perSeed: 100, draw: shapes, bounds: generatedBounds },
  { name: "rounds", share: 1, perSeed: 10, draw: roundShapes, bounds: generatedBounds },
  { name: "undone", share: 1, perSeed: 20, draw: undoneShapes, bounds: generatedBounds },
  { name: "opened", share: 1, perSeed: 10, draw: openedShapes, bounds: openedBounds },
  { name: "contested", share: 1, perSeed: 40, draw: contestedShapes, bounds: openedBounds },
  { name: "standing", share: 1, perSeed: 40, draw: standingShapes, bounds: openedBounds },
  { name: "occurrences", share: 1, perSeed: 20, draw: occurrenceShapes, bounds: occurrenceBounds },
  { name: "records", share: 1, perSeed: 20, draw: recordShapes, bounds: occurrenceBounds },
  { name: "runs", share: 1, perSeed: 20, draw: runShapes, bounds: occurrenceBounds },
  { name: "chains", share: 2, perSeed: 20, draw: chainShapes, bounds: occurrenceBounds, beside: misordered },
  { name: "results", share: 2, perSeed: 20, draw: resultShapes, bounds: resultBounds },
  { name: "readiness", share: 2, perSeed: 10, draw: readinessShapes, bounds: occurrenceBounds, beside: nearBounds },
  { name: "merges", share: 2, perSeed: 20, draw: mergeShapes, bounds: occurrenceBounds },
];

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
  ms: number;
};

export type Hunt = Readonly<{ covered: ReadonlyMap<string, Covered>; failures: readonly string[]; notes: readonly string[] }>;

/** Runs shapes of `hunted` from `firstSeed` on until `deadline`, a `performance.now()` time at which the shape at hand is left as it is. */
export function hunt(hunted: readonly Family[], firstSeed: number, deadline: number): Hunt {
  const failures: string[] = [];
  const notes: string[] = [];
  const tracks = hunted.map((family) => ({ family, waiting: [] as Shape[], covered: {
    seed: firstSeed - 1, seeds: 0, drawn: 0, admitted: 0, refused: 0, racing: 0, elsewhere: 0, sequences: 0, orders: 0, cutAdmitted: 0, cutRefused: 0, unlisted: 0,
    chosen: new Map(), actions: new Map(), ms: 0,
  } as Covered }));
  const bump = (tally: Map<string, number>, key: string): void => { tally.set(key, (tally.get(key) ?? 0) + 1); };
  const examine = ({ name, bounds, beside }: Family, covered: Covered, shape: Shape): void => {
    const until = Math.min(deadline, performance.now() + shapeMs);
    const where = `${name}, seed ${String(covered.seed)}: ${shape.tag}`;
    const program = programOf(shape.json);
    const admission = admissionOf(program);
    covered.drawn += 1;
    if (admission.code !== null && !checkedCodes.includes(admission.code)) { covered.elsewhere += 1; return; }
    const verdict = checkModel(shape.json, { ...bounds, deadline: until }, shape.scripted);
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
    if (action === Action.Fail) failures.push(`${where}: ${verdict.apart === null ? `${verdict.tier} race on ${verdict.racing ?? ""}` : `the own order commits what no other does on ${verdict.apart}`}`);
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

/** One family's coverage in a line. */
export function coverageOf(name: string, covered: Covered): string {
  const listed = (tally: ReadonlyMap<string, number>): string => [...tally].sort(([a], [b]) => (a < b ? -1 : 1)).map(([key, count]) => `${key} ${String(count)}`).join(", ");
  return `${name}: ${String(covered.seeds)} seeds to ${String(covered.seed)}, ${String(covered.drawn)} models: ${String(covered.admitted)} admitted, ${String(covered.refused)} refused (${String(covered.racing)} race), `
    + `${String(covered.elsewhere)} refused for another reason; ${String(covered.sequences)} sequences, ${String(covered.orders)} orders; cut at a bound: ${String(covered.cutAdmitted)} admitted, ${String(covered.cutRefused)} refused; `
    + `${String(covered.unlisted)} sequences whose own order is none of these; admitted models with a choice after: ${listed(covered.chosen)}; ${(covered.ms / 1000).toFixed(1)} s`;
}

/** The families of a hunt that met no admitted model with a choice of orders, or no refused one: of these a green run says little. */
export const emptyFamilies = ({ covered }: Hunt): string[] =>
  [...covered].filter(([, { admitted, refused, chosen }]) => admitted === 0 || refused === 0 || chosen.size === 0).map(([name]) => name);
