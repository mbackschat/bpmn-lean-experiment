/**
 * What the schedule oracle records of the places its runs reach (`schedule-oracle-reach.ts`) and of the searches a bound cuts
 * off, each on a fixed model whose answer is known. The rounds of joins are read off the ordered journal, so the controls hold
 * the readings that would be wrong: another gateway between two firings of one, two rounds of one gateway, two idle checks beside
 * each other that fire none. Two models are where a statement about merging branches (PF61, `docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md`) fell once more: a
 * loop whose instances each pass one Parallel join at one rest, which admission admits, and an Inclusive join that one Signal
 * frees in both, which races and which admission refuses with a code the lanes do not check, so it runs here directly.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, base, boundary, catchEvent, end, flow, gateway, hears, loop, model, scope, start, throwing, throws, userWork, wired, withOptions, writer,
} from "../../kernel/test/admission-refusal-support.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import { admissionOf, checkedCodes } from "./schedule-oracle-gate.ts";
import { hunt, reachLines, type Covered, type Family } from "./schedule-oracle-families.ts";
import { firingRounds, Reached, ReachTally, runReach } from "./schedule-oracle-reach.ts";
import { checkModel, CutCause, declaringAll, everyOrder, outcomeUnder, prefixesOf, programOf, RaceTier, type Bounds, type Layers, type ModelVerdict, type Stimulus } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

const along = (...paths: readonly string[]): Json[] => paths.flatMap((path) => {
  const ids = path.split(" ");
  return ids.slice(1).map((id, index) => flow(`${ids[index]!}_${id}`, ids[index]!, id));
});
const declared = (elements: Json[], flows: Json[]): Json => wired(declaringAll(model(elements, flows)(base())));
const listed: Stimulus = { kind: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "list", value: ["a", "b"].map((value) => ({ kind: "string", value })) } }] };
const completed = (elementId: string, activation = 1): Stimulus =>
  ({ kind: "command", occurrence: { processInstanceId: "I", elementId, activation }, action: { kind: "completeUserTask", values: [] } });
const looped = (mode = "parallel"): Json => ({ multiInstance: loop({ outputDataItem: null, mode }) });
const manual = (id: string): Json => activity(id, "manual", {}, "P");
const inside = (kind: string, id: string): Json => gateway(id, kind, {}, "P");

/** `U` leads into the loop `P` over two items, whose instances run `body` along `flows` from the start `Ps`. */
const loopAfterTask = (body: readonly Json[], flows: readonly string[], mode?: string): Json => declared(
  [start("S"), activity("U", userWork()), scope("P", "embedded", {}, looped(mode)), end("E"), start("Ps", null, [], "P"), ...body, end("Pe", "none", "P")], along("S U P E", ...flows));
/** Each instance splits at `F` into `A` and `B`, which meet at the Parallel join `J`. */
const twins = (mode?: string): Json => loopAfterTask([inside("parallel", "F"), manual("A"), manual("B"), inside("parallel", "J")], ["Ps F A J Pe", "F B J"], mode);
const twice: readonly Stimulus[] = [listed, completed("U")];

/** The program of `json` and the state one order of `stimuli` commits, `pick` taken at each choice. */
function committed(json: Json, stimuli: readonly Stimulus[], pick: (options: number, round: number) => number = () => 0): Readonly<{ program: Program; state: State }> {
  const program = programOf(json);
  const outcome = outcomeUnder(program, stimuli, pick);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return { program, state: outcome.value };
}

const bounds: Bounds = { depth: 0, cap: 60, total: 200 };
const observed = (json: Json, stimuli: readonly Stimulus[], within = bounds): ModelVerdict => checkModel(json, within, [stimuli], runReach);
/** The greatest choice at which a run of the last of `stimuli` met `event`, `undefined` where none did. */
const met = (verdict: ModelVerdict, event: Reached): number | null | undefined => verdict.prefixes.find(({ inputs }) => inputs === 2)?.reach?.reached.get(event)?.choice;

test("schedule oracle reach: the journal shows two arrivals in each of two holders, then one join fired in both at one rest, and the idle checks of the holders apart from it", () => {
  const asked: Array<readonly [number, number]> = [];
  const { program, state } = committed(twins(), twice, (options, round) => { if (options > 1) asked.push([options, round]); return 0; });
  const rowsOf = (tag: string, id: string): number[] => state.journal.flatMap(({ cause, element }, row) => (cause.tag === tag && element === id ? [row] : []));
  assert.deepEqual(rowsOf("arrive", "J"), [12, 13, 14, 15]);
  const [round, ...others] = firingRounds(program, state.journal);
  assert.deepEqual(others, []);
  assert.deepEqual([round!.start, round!.end], [16, 18]);
  assert.deepEqual(round!.firings.map(({ row, join }) => [row, join]), [[16, "J"], [17, "J"]]);
  assert.equal(new Set(round!.firings.map(({ holder }) => holder)).size, 2);
  assert.deepEqual(rowsOf("idle", "P"), [24, 25]);
  // The second number a choice is asked with is the closure's remaining steps, which names the row of the unit it picks. Only the first firing of the round is drawn.
  const { closureSteps } = program.options.bounds;
  assert.deepEqual(asked.filter(([, left]) => [16, 17].includes(closureSteps - left + 1)), [[2, closureSteps - 15]]);
});

test("schedule oracle reach: another gateway fired between one join's two firings leaves them one round", () => {
  const json = loopAfterTask(
    [inside("parallel", "F"), manual("A"), manual("B"), manual("C"), manual("D"), inside("parallel", "J"), inside("parallel", "K"), end("Ke", "none", "P")],
    ["Ps F A J Pe", "F B J", "F C K Ke", "F D K"]);
  const orders = [0, 1, 2, 3].map((drawn) => committed(json, twice, (options) => Math.min(drawn, options - 1)));
  const between = orders.find(({ program, state }) => /J,K+(?:,K)*,J/u.test(firingRounds(program, state.journal)[0]!.firings.map(({ join }) => join).join(",")));
  assert.ok(between !== undefined, "no order fires K between the two firings of J");
  const [round, ...others] = firingRounds(between.program, between.state.journal);
  assert.equal(round!.firings.length, 4);
  assert.deepEqual(others, []);
  const run = runReach({ program: between.program, from: null, outcome: { ok: true, value: between.state }, choices: [] });
  assert.ok(run.available);
  assert.deepEqual(run.reached.filter(({ event }) => event === Reached.Round).map(({ element }) => element).sort(), ["J", "K"]);
});

test("schedule oracle reach: one join fired in two holders at two rests is no common round", () => {
  const { program, state } = committed(twins("sequential"), twice);
  assert.deepEqual(firingRounds(program, state.journal).map(({ firings }) => firings.map(({ join }) => join)), [["J"], ["J"]]);
  const verdict = observed(twins("sequential"), twice, { depth: 0, cap: 400, total: 1_000 });
  assert.equal(verdict.truncated, false);
  assert.ok(met(verdict, Reached.Holders)! >= 2);
  assert.equal(met(verdict, Reached.Round), undefined);
});

test("schedule oracle reach: two idle checks beside each other that fire no join are no round", () => {
  const json = loopAfterTask([manual("A")], ["Ps A Pe"]);
  const orders = [0, 1, 2].map((drawn) => committed(json, twice, (options) => Math.min(drawn, options - 1)));
  const adjacent = orders.find(({ state: { journal } }) => journal.some((unit, row) => unit.element === "P" && unit.cause.tag === "idle" && journal[row + 1]?.element === "P" && journal[row + 1]?.cause.tag === "idle"));
  assert.ok(adjacent !== undefined, "no order runs the two idle checks beside each other");
  assert.deepEqual(firingRounds(adjacent.program, adjacent.state.journal), []);
});

/** The last admitted model on which K5b's statement about merging branches fell: `twins` behind a split whose other line hears a Signal the loop leads to. */
const fallen = (): Json => declared([
  start("S"), gateway("F", "parallel"), activity("U", userWork()), scope("P1", "embedded", {}, looped()), start("S2", null, [], "P1"), gateway("F3", "parallel", {}, "P1"),
  throwing("M4", "none", "P1"), throwing("M5", "none", "P1"), gateway("J6", "parallel", {}, "P1"), end("E7", "none", "P1"), end("X8", throws("A")), catchEvent("C9", hears("A")), end("E10"),
], along("S F U P1 X8", "F C9 E10", "S2 F3 M4 J6 E7", "F3 M5 J6"));

test("schedule oracle reach: the admitted model on which the statement about merging branches fell fires one join in both holders at one rest, and the orders compared agree", () => {
  assert.equal(admissionOf(programOf(fallen())).code, null);
  const verdict = observed(fallen(), twice);
  // Its orders are more than the bound lets run here, so this says nothing of the rest.
  assert.equal(verdict.truncated, true);
  assert.equal(verdict.tier, RaceTier.None, verdict.racing ?? "");
  assert.equal(verdict.apart, null);
  assert.ok(met(verdict, Reached.Round)! >= 2);
});

/** In each instance of `P` the join `J` holds `M`'s token and waits for `R`, whose boundary the Signal A of `U` takes in both. Item `a` then waits for D, and what item `b` leaves goes on to throw it. */
const freedTwice = (): Json => {
  const itemIsA = { simpleBoolean: { body: { stringEquals: { name: "item", value: "a" } } } };
  const flows = [...along("S F U XA", "F P E", "Ps Q T Pe", "Qs F2 R J G Qe", "F2 M J", "C Qw", "Rs N Re", "BR EB"), flow("G_C", "G", "C", itemIsA)];
  return wired(withOptions({ ...base(), variables: ["x", "items"], elements: [
    start("S"), gateway("F", "parallel"), activity("U", userWork()), end("XA", throws("A")), scope("P", "embedded", {}, looped()), start("Ps", null, [], "P"), end("Pe", "none", "P"),
    scope("Q", "embedded", {}, {}, "P"), start("Qs", null, [], "Q"), end("Qe", "none", "Q"), end("Qw", "none", "Q"), gateway("F2", "parallel", {}, "Q"),
    scope("R", "embedded", {}, { boundaries: [boundary("BR", hears("A"))] }, "Q"), start("Rs", null, [], "R"), activity("N", userWork(), {}, "R"), end("Re", "none", "R"), throwing("M", "none", "Q"),
    gateway("J", { inclusive: { candidates: [], default: null } }, {}, "Q"), gateway("G", { exclusive: { candidates: ["G_C"], default: "G_Qe" } }, {}, "Q"),
    catchEvent("C", hears("D"), [], "Q"), end("EB", "none", "Q"), throwing("T", throws("D"), "P"), end("E"),
  ], flows }, { interruptedScopeEnd: "completed" }));
};

test("schedule oracle reach: the join one Signal frees in both holders races, and admission refuses it with a code the lanes leave out", () => {
  const { code } = admissionOf(programOf(freedTwice()));
  assert.equal(code, "multiInstance.concurrentInstances");
  assert.ok(!checkedCodes.includes(code));
  const verdict = observed(freedTwice(), twice);
  assert.equal(verdict.tier, RaceTier.Data);
  assert.match(verdict.racing ?? "", /^start\(items\) ; completeUserTask\(U\), picks \[[\d,]*\] against \[[\d,]*\]$/u);
  assert.ok(met(verdict, Reached.Round) !== undefined);
  // The arrival at `J` is of the first input, so the starting state tells that it waited. The Signal cancels each instance's `R`, the last way there, in a row of its own, and either may be first.
  assert.equal(met(verdict, Reached.Freed), 2);
  // Each instance's `N` was open when the Signal took its boundary.
  assert.ok(met(verdict, Reached.Cancelled) !== undefined);
  assert.ok(met(verdict, Reached.Outstanding) !== undefined);
});

/** `U` leads to two lines that meet at the Inclusive join `J`; each of `writers` is on one of them and writes `x`. */
function meeting(...writers: readonly string[]): Json {
  const lines = ["A", "B"].map((id): [Json[], Json[]] => (writers.includes(id) ? writer(id, "x", id) : [[activity(id, "manual")], []]));
  return declared([start("S"), activity("U", userWork()), gateway("F", "parallel"), ...lines.flatMap(([parts]) => parts), gateway("J", { inclusive: { candidates: [], default: null } }), activity("V", userWork()), end("E")],
    [...along("S U F A J V E", "F B J"), ...lines.flatMap(([, flows]) => flows)]);
}
const unlisted: readonly Stimulus[] = [{ ...listed, variables: [] }, completed("U")];

/** The start opens `V`, the one unit it could run, and an input that writes nothing leaves it open. */
const waitingSince = (): Json => declared([start("S"), activity("V", userWork()), end("E")], along("S V E"));
const untouched: readonly Stimulus[] = [unlisted[0]!, { kind: "command", occurrence: { processInstanceId: "I", elementId: "V", activation: 1 }, action: { kind: "setVariables", values: [] } }];

test("schedule oracle reach: a place whose choice is not known is counted apart from one with one option, and so is a run beside others that know it", () => {
  const verdict = observed(waitingSince(), untouched);
  const reach = verdict.prefixes.find(({ inputs }) => inputs === 2)!.reach!;
  assert.deepEqual([reach.reached.get(Reached.Outstanding)!.choice, reach.unknown.has(Reached.Outstanding)], [null, true]);
  const drawing = (name: string, json: Json): Family => ({ name, share: 1, perSeed: 1, draw: () => [{ json, tag: name, nodes: 0, scripted: [untouched] }], bounds });
  const ran = hunt([drawing("since", waitingSince())], 1, performance.now() + 200);
  const { complete, cut, single, unknown } = ran.covered.get("since")!.reached.get(Reached.Outstanding)!;
  assert.deepEqual([complete, cut, single], [0, 0, 0]);
  assert.ok(unknown > 0);
  const tally = new ReachTally();
  for (const choice of [null, 1]) tally.add({ available: true, reached: [{ event: Reached.Freed, element: "J", choice }] }, []);
  assert.deepEqual([tally.reached.get(Reached.Freed)!.choice, tally.unknown.has(Reached.Freed)], [1, true]);
});

/** `K` fires at the first rest and leads on to `J`, whose other line has stood there since before it. */
const fedLater = (): Json => declared(
  [start("S"), activity("U", userWork()), gateway("F", "parallel"), ...["A", "B", "C"].map((id) => activity(id, "manual")), gateway("K", "parallel"), gateway("J", "parallel"), end("E")],
  along("S U F A K J E", "F B K", "F C J"));

test("schedule oracle reach: a join that stood through a rest and fired after a later arrival is told by that arrival, and one no rest shows waiting is not", () => {
  const verdict = observed(fedLater(), unlisted);
  assert.equal(verdict.tier, RaceTier.None);
  // The feed comes from `K` alone, so the order had no choice there, though it had one before.
  assert.equal(met(verdict, Reached.Fed), 1);
  assert.equal(met(verdict, Reached.Freed), undefined);
  assert.equal(met(verdict, Reached.Unproven), undefined);
  assert.ok(met(observed(meeting("A"), unlisted), Reached.Unproven)! >= 2);
});

test("schedule oracle reach: a run that commits nothing leaves its places unavailable, not absent", () => {
  const program = programOf(twins());
  const short: Program = { ...program, options: { ...program.options, bounds: { ...program.options.bounds, closureSteps: 3 } } };
  const layers: Layers = new Map();
  everyOrder(program, [listed], 10, Infinity, layers);
  everyOrder(short, twice, 10, Infinity, layers, undefined, runReach);
  const last = prefixesOf(layers, 10).at(-1)!;
  assert.deepEqual([...last.reach!.unavailable], [["closure-bound", last.reach!.runs]]);
  assert.equal(last.reach!.reached.size, 0);
  // The first input was explored without the observer, which says nothing about it.
  assert.equal(prefixesOf(layers, 10)[0]!.reach, null);
});

test("schedule oracle reach: observing changes no verdict, and a prefix two sequences share is counted once", () => {
  for (const json of [twins(), freedTwice(), fedLater()]) {
    const sequences = [twice, [listed]];
    const [plain, seen] = [checkModel(json, bounds, sequences), checkModel(json, bounds, sequences, runReach)];
    const without = ({ prefixes, ...rest }: ModelVerdict): unknown => ({ ...rest, prefixes: prefixes.map(({ reach: _reach, ...prefix }) => prefix) });
    assert.deepEqual(without(seen), without(plain));
    assert.ok(plain.prefixes.every(({ reach }) => reach === null));
    assert.equal(seen.prefixes.reduce((sum, { reach }) => sum + reach!.runs, 0), seen.orders);
  }
});

test("schedule oracle reach: a cut names its bound and the first choice not taken, and an input no order ran is told apart", () => {
  const cuts = (within: Bounds): ModelVerdict => checkModel(twins(), within, [twice]);
  const capped = cuts({ depth: 0, cap: 2, total: 1_000 });
  const [first, second] = capped.prefixes;
  assert.deepEqual([first!.cut, first!.complete], [null, true]);
  assert.equal(second!.cut!.cause, CutCause.Cap);
  // The two runs took the first and the second option of the last choice that has one, so the next is one no run took.
  assert.ok(second!.cut!.next!.length > 0);
  assert.equal(second!.complete, false);
  assert.equal(second!.own === false, false);
  assert.equal(capped.skipped, null);

  const total = cuts({ depth: 0, cap: 400, total: 1 });
  assert.equal(total.prefixes.at(-1)!.cut?.cause ?? null, CutCause.Total);
  assert.equal(total.skipped!.cause, CutCause.Total);
  const late = cuts({ ...bounds, deadline: 0 });
  assert.deepEqual(late.prefixes, []);
  assert.deepEqual(late.skipped, { cause: CutCause.Time, sequence: "start(items) ; completeUserTask(U)" });

  // Of a time already past, the first order of each input runs, and what was left of the second is known.
  const layers: Layers = new Map();
  everyOrder(programOf(twins()), twice, 400, 0, layers);
  const timed = prefixesOf(layers, 400).at(-1)!;
  assert.equal(timed.cut!.cause, CutCause.Time);
  assert.ok(timed.cut!.next !== null);
});

test("schedule oracle reach: a result of an input from which the bound let no order run is told apart from a choice not taken", () => {
  const program = programOf(meeting("A", "B"));
  const layers: Layers = new Map();
  assert.equal(everyOrder(program, unlisted, 400, Infinity, layers).tier, RaceTier.Data);
  const results = [...layers.values()].at(-1)!.states;
  assert.ok(results.length > 1);
  everyOrder(program, [...unlisted, completed("V")], 1, Infinity, layers);
  // `V` has one order, which ran from the first result; from the second none did.
  assert.deepEqual(prefixesOf(layers, 1).at(-1)!.cut, { cause: CutCause.Cap, from: results[1]!.picks, next: null });
});

test("schedule oracle reach: a hunt counts the models that reach a place with a choice, those a bound cut apart, and those refused that race there", () => {
  const drawing = (name: string, json: Json, script: readonly Stimulus[], within: Bounds): Family =>
    ({ name, share: 1, perSeed: 1, draw: () => [{ json, tag: name, nodes: 0, scripted: [script] }], bounds: within });
  const ran = hunt([
    drawing("whole", meeting("A"), unlisted, bounds), drawing("raced", meeting("A", "B"), unlisted, bounds), drawing("cut", twins(), twice, { ...bounds, cap: 5 }),
  ], 1, performance.now() + 2_500);
  assert.deepEqual(ran.failures, []);
  const of = (name: string): Covered => ran.covered.get(name)!;
  const [whole, raced, cut] = ["whole", "raced", "cut"].map(of) as [Covered, Covered, Covered];
  assert.ok(whole.admitted > 0 && raced.refused > 0 && cut.admitted > 0);
  // The deadline may cut the last model drawn, whichever family's it is.
  assert.ok(whole.reached.get(Reached.Unproven)!.complete >= whole.admitted - 1);
  assert.ok(raced.reached.get(Reached.Unproven)!.racing >= raced.refused - 1);
  const { complete, cut: inCut } = cut.reached.get(Reached.Round)!;
  assert.equal(complete, 0);
  assert.ok(inCut >= cut.admitted - 1);
  assert.ok(cut.cuts.get(CutCause.Cap)! >= cut.admitted - 1);
  const [round] = reachLines("cut", cut).filter((line) => line.startsWith("cut, reach round"));
  assert.ok(round!.startsWith(`cut, reach round: 0 admitted with a choice in a complete search, ${String(inCut)} in a cut one, 0 with one option only, 0 whose choice is not known; 0 refused race there; first admitted: cut, seed 1: cut on `));
  assert.match(round!, /, J, picks \[[\d,]+\]; first refused: none$/u);
  assert.ok(reachLines("cut", cut).includes("cut, places met in none of the runs available: cancelled, failed, fed, freed, unproven"), reachLines("cut", cut).join("\n"));
  assert.ok(reachLines("cut", { ...cut, own: { ...cut.own, uncompared: 3 } }).at(-1)!.endsWith("; not compared, as the own order failed at an earlier input: 3"));
  assert.match(cut.firstCut ?? "", / not \[[\d,]+\]$/u);
  assert.match(raced.reached.get(Reached.Unproven)!.refused ?? "", /^raced, seed 1: raced on start\(\) ; completeUserTask\(U\), J, picks /u);
});
