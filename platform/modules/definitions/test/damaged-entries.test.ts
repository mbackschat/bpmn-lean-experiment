/** A stored version or timer that cannot be read is counted and reported, and hides none of the others. */
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";

import { DefinitionHttpRoutes } from "@bpmn-lean/platform-definitions";

import { guide, inLocalMode, printedBlocks } from "../../../../scripts/backup-guide-commands.ts";
import { nightly, timerEngine, timerInstallation } from "./support/timer-start-platform.ts";

test("the lists of the processes, of the versions and of the timers go on without a damaged one and count it", async (context) => {
  const clock = { nowMs: Date.parse("2027-01-01T00:00:00.000Z") };
  const installation = await timerInstallation(context, clock);
  const platform = installation.open(installation.file, timerEngine(clock));
  for (const [name, id] of [["one", "A"], ["one", "B"], ["two", "B"], ["one", "C"]] as const) await platform.deploy(nightly(name, undefined, id));
  const routes = new DefinitionHttpRoutes(platform.deployment, platform.starts, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_048_576, reportInternalFailure: (failure) => { assert.fail(String(failure.error)); } });
  const read = async (path: string) => {
    const response = await routes.handle(new Request(`http://platform.example/api/v1/definitions${path}`));
    assert.equal(response?.status, 200);
    return await response.json() as { definitions?: { processId: string }[]; versions?: { version: number }[]; unnamed?: number };
  };
  const told = async () => {
    const [all, versions, timers] = [await read(""), await read("/B/versions"), await platform.service.list()];
    return [
      [all.definitions?.map(({ processId }) => processId), all.unnamed],
      [versions.versions?.map(({ version }) => version), versions.unnamed],
      [timers.timerStarts.map(({ processId }) => processId), timers.unnamed, timers.more],
    ];
  };
  const whole = [[["A", "B", "C"], undefined], [[1, 2], undefined], [["A", "B", "C"], undefined, false]];
  assert.deepEqual(await told(), whole);

  const database = new DatabaseSync(installation.file);
  context.after(() => { database.close(); });
  database.exec(`UPDATE definition_versions SET start_capabilities_json = '{"timerStarts": []}' WHERE process_id = 'B' AND version = 2`);
  database.exec("UPDATE definition_timer_starts SET engine_timer_json = 'no timer', engine_state = 'active' WHERE process_id = 'A'");
  assert.deepEqual(await told(), [[["A", "C"], 1], [[1], 1], [["B", "C"], 1, false]]);
  const [version, timer] = [{ kind: "definitionVersion", processId: "B", version: 2 }, { kind: "timerStart", processId: "A", version: 1 }];
  assert.deepEqual(platform.damaged, [version, version, timer], "each reading that lacks one names it");
});

test("the timer of a version deployed after one whose timer cannot be read goes on as the engine tells of that one, which is replaced once it can be read", async (context) => {
  const clock = { nowMs: Date.parse("2027-01-01T00:00:00.000Z") };
  const installation = await timerInstallation(context, clock);
  const engine = timerEngine(clock);
  const platform = installation.open(installation.file, engine);
  await platform.deploy(nightly("one"));
  const database = new DatabaseSync(installation.file);
  context.after(() => { database.close(); });
  database.exec("UPDATE definition_timer_starts SET engine_timer_json = 'no timer'");
  engine.calls.length = 0;

  assert.deepEqual([(await platform.deploy(nightly("two")))?.state, (await platform.service.get({ processId: "Nightly", version: 2 }))?.pending], ["active", false]);
  assert.deepEqual([engine.calls, platform.damaged], [["read Nightly/1", "active Nightly/2@0"], [{ kind: "timerStart", processId: "Nightly", version: 1 }]]);
  await assert.rejects(platform.service.get({ processId: "Nightly", version: 1 }), "nobody may take it for a version without a timer");

  const [readAnew] = await printedBlocks(guide, "Having a timer read anew", "sql");
  database.exec(inLocalMode(readAnew!));
  await platform.service.settle("Nightly");
  assert.equal((await platform.service.get({ processId: "Nightly", version: 2 }))?.pending, false);
  assert.equal((await platform.service.get({ processId: "Nightly", version: 1 }))?.state, "replaced", "it starts nothing beside the new one");
});
