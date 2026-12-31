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
  platform.failures.length = 0;
  assert.deepEqual(await told(), [[["A", "C"], 1], [[1], 1], [["B", "C"], 1, false]]);
  assert.equal(platform.failures.length, 3, "each reading that lacks one says why to the log");
});
