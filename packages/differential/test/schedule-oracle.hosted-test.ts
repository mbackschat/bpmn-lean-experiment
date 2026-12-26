/**
 * The schedule oracle's hosted job (`test:schedule-oracle:hosted`): generated shapes from rotating seeds for a bounded
 * wall time, and every admitted `orderInvariant` scenario of the corpus under every order of its own stimuli. The gate
 * (`schedule-oracle-gate.ts`) fails an admitted model whose orders differ in data or in the journal multiset; a refused
 * model no order races in is reported unless an allowlist entry names its class. Of the shapes whose data tell the compensation order,
 * an admitted one also fails where a handler begins out of it. `SCHEDULE_ORACLE_SECONDS` bounds the
 * generated part (default 1,200) and `SCHEDULE_ORACLE_SEED` fixes its first seed, which otherwise rotates with the hosted
 * run (`GITHUB_RUN_ID`) or the clock; the seed is reported first, so a failure replays.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit } from "@bpmn-lean/kernel";
import { withScriptResults } from "@bpmn-lean/temporal-host/testing";

import { scriptTimeoutMs } from "./pipeline-target-support.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "./scenario-discovery.ts";
import { Action, admissionOf, checkedCodes, classify } from "./schedule-oracle-gate.ts";
import { checkModel, everyOrder, programOf, RaceTier, unforeseenRecords, type Bounds, type Stimulus } from "./schedule-oracle.ts";
import { chainShapes, undoing } from "./schedule-oracle-chains.ts";
import { occurrenceBounds, occurrenceShapes } from "./schedule-oracle-occurrences.ts";
import { recordShapes } from "./schedule-oracle-records.ts";
import { runShapes } from "./schedule-oracle-runs.ts";
import { contestedShapes, openedBounds, openedShapes, roundShapes, shapes, standingShapes, undoneShapes } from "./schedule-oracle-shapes.ts";

type Json = Record<string, unknown>;
const wire = (value: unknown): Json => JSON.parse(JSON.stringify(value)) as Json;

const seconds = Number(process.env.SCHEDULE_ORACLE_SECONDS ?? 1200);
const firstSeed = Number(process.env.SCHEDULE_ORACLE_SEED ?? process.env.GITHUB_RUN_ID ?? Math.floor(Date.now() / 1000)) % 0x7fffffff;
const generatedBounds: Bounds = { depth: 2, cap: 720, total: 20_000 };
/** Shapes drawn per seed before the next seed. */
const perSeed = 100;
/** Shapes drawn per seed whose joins stand ready together at one rest. */
const roundsPerSeed = 10;
/** Shapes drawn per seed that end a compensating Event Sub-Process beside its handlers. */
const undonePerSeed = 20;
/** Shapes drawn per seed that open a Conditional subscription beside a write. */
const openedPerSeed = 10;
/** Shapes drawn per seed whose handlers contest one input. */
const contestedPerSeed = 40;
/** Shapes drawn per seed with a job standing in them. */
const standingPerSeed = 40;
/** Shapes drawn per seed whose race needs two open occurrences of one element or two joins of one round. */
const occurrencesPerSeed = 20;
/** Shapes drawn per seed in which one closure completes two compensable Activities. */
const recordsPerSeed = 20;
/** Shapes drawn per seed whose records stand in several compensation runs. */
const runsPerSeed = 20;
/** Shapes drawn per seed whose data tell the compensation order. */
const chainsPerSeed = 20;
/** Orders per corpus scenario; the corpus's largest needed 1,440 (2026-12-09). */
const corpusCap = 5040;

test("schedule oracle (hosted): generated shapes from rotating seeds hold no admitted race", (t) => {
  t.diagnostic(`first seed ${String(firstSeed)}, ${String(seconds)} s`);
  const deadline = performance.now() + seconds * 1000;
  const tally = new Map<string, number>();
  const failures: string[] = [];
  let seed = firstSeed;
  let checked = 0;
  while (performance.now() < deadline) {
    const drawn = [...shapes(seed, perSeed), ...roundShapes(seed, roundsPerSeed), ...undoneShapes(seed, undonePerSeed)];
    const shallow = [...openedShapes(seed, openedPerSeed), ...contestedShapes(seed, contestedPerSeed), ...standingShapes(seed, standingPerSeed)];
    const told = chainShapes(seed, chainsPerSeed);
    for (const [shape, bounds] of [...drawn.map((shape) => [shape, generatedBounds] as const), ...shallow.map((shape) => [shape, openedBounds] as const),
      ...[...occurrenceShapes(seed, occurrencesPerSeed), ...recordShapes(seed, recordsPerSeed), ...runShapes(seed, runsPerSeed), ...told].map((shape) => [shape, occurrenceBounds] as const)]) {
      if (performance.now() >= deadline) break;
      const admission = admissionOf(programOf(shape.json));
      const { code } = admission;
      if (code !== null && !checkedCodes.includes(code)) continue;
      // The deadline stops a shape mid-enumeration, so the hunt overruns its budget by at most one order's run.
      const verdict = checkModel(shape.json, { ...bounds, deadline }, shape.scripted);
      const { action, allowlisted } = classify(shape.json, admission, verdict);
      checked += 1;
      if (verdict.truncated && performance.now() >= deadline) t.diagnostic(`deadline, seed ${String(seed)}: stopped ${shape.tag} mid-enumeration`);
      const key = action === Action.Allowlisted ? `${action}: ${allowlisted.join(", ")}` : action;
      tally.set(key, (tally.get(key) ?? 0) + 1);
      if (action === Action.Fail) failures.push(`seed ${String(seed)}: ${shape.tag}: ${verdict.tier} race on ${verdict.racing ?? ""}`);
      for (const stimuli of shape.scripted ?? []) {
        for (const pair of unforeseenRecords(programOf(shape.json), stimuli).unforeseen) failures.push(`seed ${String(seed)}: ${shape.tag}: one closure completes ${pair} unforeseen`);
      }
      if (code === null && told.includes(shape)) {
        const wrong = (shape.scripted ?? []).map((stimuli) => undoing(shape.json, stimuli).wrong).find((found) => found !== null);
        if (wrong !== undefined) failures.push(`seed ${String(seed)}: ${shape.tag}: ${wrong}`);
      }
      if (action === Action.Report) t.diagnostic(`report, seed ${String(seed)}: ${code ?? ""} refuses ${shape.tag}, no race in ${String(verdict.orders)} orders`);
      if (action === Action.ListOrder) t.diagnostic(`list order only (#216), seed ${String(seed)}: ${shape.tag} on ${verdict.racing ?? ""}`);
    }
    seed = (seed + 1) % 0x7fffffff;
  }
  t.diagnostic(`last seed ${String(seed)}, ${String(checked)} shapes checked`);
  for (const [key, count] of [...tally].sort()) t.diagnostic(`${String(count).padStart(5)}  ${key}`);
  assert.ok(checked > 0, "no generated shape reached the oracle");
  assert.deepEqual(failures, []);
});

test("schedule oracle (hosted): every admitted orderInvariant scenario commits alike under every order of its stimuli", async (t) => {
  const races: string[] = [];
  let swept = 0;
  let truncated = 0;
  let orders = 0;
  for (const scenario of await discoverScenarios()) {
    if (scenario.kind !== DiscoveredKind.Scenario) continue;
    const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
    if (input.kind === "refused") continue;
    const program = wire(input.program);
    if ((program.options as Json | undefined)?.branchSchedule !== "orderInvariant") continue;
    const decoded = programOf(program);
    if (admit(decoded) !== null) continue;
    const document = withScriptResults(program as never, wire(scenario.document) as never, { timeoutMs: scriptTimeoutMs }) as unknown as Json;
    const verdict = everyOrder(decoded, document.stimuli as Stimulus[], corpusCap);
    swept += 1;
    orders += verdict.orders;
    if (verdict.truncated) truncated += 1;
    if (verdict.tier === RaceTier.Data || verdict.tier === RaceTier.Journal) races.push(`${scenario.relativePath}: ${verdict.tier} race`);
    if (verdict.tier === RaceTier.ListOrder) t.diagnostic(`list order only (#216): ${scenario.relativePath}`);
  }
  t.diagnostic(`${String(swept)} scenarios, ${String(orders)} orders, ${String(truncated)} truncated at ${String(corpusCap)}`);
  assert.ok(swept > 0, "discovery found no admitted orderInvariant scenario");
  assert.deepEqual(races, []);
});
