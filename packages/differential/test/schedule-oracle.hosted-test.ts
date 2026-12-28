/**
 * The schedule oracle's hosted job (`test:schedule-oracle:hosted`): the families of generated shapes (`schedule-oracle-families.ts`)
 * for a bounded wall time, and every admitted `orderInvariant` scenario of the corpus under every order of its own stimuli. The gate
 * (`schedule-oracle-gate.ts`) fails an admitted model whose orders differ in data or in the journal multiset, and any whose own order
 * commits what no explored order does or a state of which breaks the rule the check's excuses rest on (`schedule-oracle-places.ts`); a refused model no order races in is reported unless an allowlist entry names its class. The
 * hunt ends with one line per family that says what it covered, then what its runs reached and what a bound cut off
 * (`reachLines`). Green says that no disallowed divergence was observed among the compared admitted cases, no more: the refused models that race,
 * a difference in list order alone ([#216]) and every order a bound left out are told beside it, not judged by it. `SCHEDULE_ORACLE_SECONDS` bounds the generated part (default 1,200)
 * and `SCHEDULE_ORACLE_SEED` fixes the seed every family starts from, which otherwise rotates with the hosted run (`GITHUB_RUN_ID`)
 * or the clock; it is reported first, and a failure names the family and the seed that replays it.
 *
 * [#216]: https://github.com/mbackschat/bpmn-lean-experiment/issues/216
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit } from "@bpmn-lean/kernel";
import { withScriptResults } from "@bpmn-lean/temporal-host/testing";

import { scriptTimeoutMs } from "./pipeline-target-support.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "./scenario-discovery.ts";
import { coverageOf, emptyFamilies, families, hunt, reachLines } from "./schedule-oracle-families.ts";
import { everyOrder, programOf, RaceTier, type Stimulus } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;
const wire = (value: unknown): Json => JSON.parse(JSON.stringify(value)) as Json;

const seconds = Number(process.env.SCHEDULE_ORACLE_SECONDS ?? 1200);
const firstSeed = Number(process.env.SCHEDULE_ORACLE_SEED ?? process.env.GITHUB_RUN_ID ?? Math.floor(Date.now() / 1000)) % 0x7fffffff;
/** Orders of one input of a corpus scenario, from every result of the inputs before it. */
const corpusCap = 5040;

test("schedule oracle (hosted): no disallowed divergence observed among the compared admitted shapes of rotating seeds", (t) => {
  t.diagnostic(`first seed ${String(firstSeed)}, ${String(seconds)} s`);
  const ran = hunt(families.filter(({ name }) => name === "instances"), firstSeed, performance.now() + seconds * 1000);
  for (const note of ran.notes) t.diagnostic(note);
  for (const [name, covered] of ran.covered) {
    t.diagnostic(coverageOf(name, covered));
    for (const line of reachLines(name, covered)) t.diagnostic(line);
    for (const [action, count] of [...covered.actions].sort()) t.diagnostic(`${String(count).padStart(7)}  ${name}, ${action}`);
  }
  // A slow family may miss either by the luck of its seeds, so only the fast lane, whose seeds are fixed, fails on it.
  t.diagnostic(`families without an admitted model that has a choice of orders, or without a refused one: ${emptyFamilies(ran).join(", ") || "none"}`);
  assert.ok([...ran.covered.values()].some(({ admitted }) => admitted > 0), "no admitted model reached the oracle");
  assert.deepEqual(ran.failures, []);
});

test("schedule oracle (hosted): every admitted orderInvariant scenario commits alike under every order of its stimuli", async (t) => {
  const races: string[] = [];
  const misplaced: string[] = [];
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
    if (verdict.misplaced !== null) misplaced.push(`${scenario.relativePath}: ${verdict.misplaced}`);
    if (verdict.tier === RaceTier.ListOrder) t.diagnostic(`list order only (#216): ${scenario.relativePath}`);
  }
  t.diagnostic(`${String(swept)} scenarios, ${String(orders)} orders, ${String(truncated)} truncated at ${String(corpusCap)}`);
  assert.ok(swept > 0, "discovery found no admitted orderInvariant scenario");
  assert.deepEqual(races, []);
  assert.deepEqual(misplaced, []);
});
