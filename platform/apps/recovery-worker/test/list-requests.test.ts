import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { EngineListRefusedError } from "@bpmn-lean/platform-engine-gateway";

const { pacedListRequests } = await import(new URL("../dist/list-requests.js", import.meta.url).href) as typeof import("../src/list-requests.ts");

type Engine = Parameters<typeof pacedListRequests>[0];

const nothing = { instances: [], foreign: 0, next: null };

function asked({ runningInstances = async () => nothing, instancesSince = async () => nothing, hasTime = true }: Partial<Pick<Engine, "runningInstances" | "instancesSince">> & { hasTime?: boolean } = {}) {
  const turns: number[] = [];
  const engine = { runningInstances, instancesSince } as Engine;
  return { turns, ...pacedListRequests(engine, { turn: async (beforeEpochMs) => { turns.push(beforeEpochMs); return hasTime; } }) };
}

test("the look and the instance search take their turns from one pace, the look before it measures", async () => {
  const { turns, look, search } = asked();
  assert.equal(await look.turn(7), true);
  assert.deepEqual(await look.listRunning("page", 7), nothing);
  assert.deepEqual([await search.instancesSince(0, null, 9, true), turns], [nothing, [7, 9]]);
});

test("the instance search asks nothing once its attempt has no time for a turn", async () => {
  const { search } = asked({ hasTime: false, instancesSince: async () => assert.fail("nobody waits for the answer") });
  await assert.rejects(search.instancesSince(0, null, 9), /no time left/u);
});

test("only the refusal of a list without room is told as such, in the log too", async () => {
  const [refused, lost] = [new EngineListRefusedError(new Error("namespace rate limit exceeded")), new Error("no connection")];
  for (const error of [refused, lost]) {
    const { look, search } = asked({ runningInstances: async () => { throw error; }, instancesSince: async () => { throw error; } });
    for (const question of [look.listRunning(null, 1), search.instancesSince(null, null, 1)]) {
      const thrown = await question.then(() => null, (cause: unknown) => cause);
      assert.equal(look.isRefusal(thrown), error === refused);
      if (error === lost) assert.equal(thrown, lost);
      else assert.ok(thrown instanceof DiagnosedFailure && thrown.diagnosis === FailureDiagnosis.InstanceListRefused);
    }
  }
});
