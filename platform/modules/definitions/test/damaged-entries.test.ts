/** A stored version or timer that cannot be read is counted and reported, and hides none of the others. */
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";

import { DefinitionHttpRoutes } from "@bpmn-lean/platform-definitions";

import { nightly, timerEngine, timerInstallation } from "./support/timer-start-platform.ts";

test("the lists of the processes, of the versions and of the timers go on without a damaged one and count it", async (context) => {
  const clock = { nowMs: Date.parse("2027-01-01T00:00:00.000Z") };
  const installation = await timerInstallation(context, clock);
  const platform = installation.open(installation.file, timerEngine(clock));
  for (const [name, id] of [["one", "A"], ["one", "B"], ["two", "B"], ["one", "C"]] as const) await platform.deploy(nightly(name, undefined, id));
  const routes = new DefinitionHttpRoutes(platform.deployment, platform.starts, { maxSourceBytes: 1_048_576, reportInternalFailure: (failure) => { assert.fail(String(failure.error)); } });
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

test("a deployment beside an earlier timer that cannot be read is answered, and the timers of its process wait until it can", async (context) => {
  const clock = { nowMs: Date.parse("2027-01-01T00:00:00.000Z") };
  const installation = await timerInstallation(context, clock);
  const engine = timerEngine(clock);
  const platform = installation.open(installation.file, engine);
  await platform.deploy(nightly("one"));
  const database = new DatabaseSync(installation.file);
  context.after(() => { database.close(); });
  database.exec("UPDATE definition_timer_starts SET engine_timer_json = 'no timer'");
  engine.calls.length = 0;

  assert.equal((await platform.deploy(nightly("two")))?.pending, true);
  assert.deepEqual([engine.calls, platform.damaged], [[], [{ kind: "timerStart", processId: "Nightly", version: 1 }]]);
  assert.equal((await platform.service.get({ processId: "Nightly", version: 2 }))?.pending, true);
  await assert.rejects(platform.service.get({ processId: "Nightly", version: 1 }), "nobody may take it for a version without a timer");

  // The statement of the backup guide, "If a single record cannot be read": the engine is asked for all of it anew.
  database.exec(`UPDATE definition_timer_starts SET schedule_json = NULL, engine_state = NULL, engine_timer_json = NULL, next_due_epoch_ms = NULL,
    read_at_epoch_ms = NULL, confirmed = 0, writes = writes + 1 WHERE version = 1`);
  await platform.service.settle("Nightly");
  assert.equal((await platform.service.get({ processId: "Nightly", version: 2 }))?.pending, false);
  assert.equal((await platform.service.get({ processId: "Nightly", version: 1 }))?.state, "replaced", "it starts nothing beside the new one");
});
