/** The person of a request reaches whatever works for that request, nobody else's work, and nothing once the request's work has ended. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { InvalidActorContextError, NoActorError, RequestActors } from "@bpmn-lean/platform-identity-policy";

const anna = { id: "Anna", groups: ["reviewers"] };
const bob = { id: "Bob", groups: ["accountants"] };

test("whoever asks outside the work of a request gets no person", async () => {
  const actors = new RequestActors();
  assert.throws(() => actors.resolveActor(), NoActorError);
  await actors.within(anna, async () => undefined);
  assert.throws(() => actors.resolveActor(), NoActorError);
});

test("two persons at once each stay themselves, across waits and in a reading that they share", async () => {
  const actors = new RequestActors();
  const [annaWaits, reading] = [Promise.withResolvers<void>(), Promise.withResolvers<string>()];
  let shared: Promise<string> | null = null;
  const look = async (): Promise<readonly string[]> => {
    const before = actors.resolveActor().id;
    const value = await (shared ??= reading.promise);
    return [before, value, actors.resolveActor().id];
  };
  const first = actors.within(anna, async () => { const seen = await look(); await annaWaits.promise; return [...seen, actors.resolveActor().id]; });
  const second = actors.within(bob, look);
  reading.resolve("tasks");
  assert.deepEqual(await second, ["Bob", "tasks", "Bob"]);
  annaWaits.resolve();
  assert.deepEqual(await first, ["Anna", "tasks", "Anna", "Anna"]);
});

test("the person ends with the work, so that what goes on afterwards acts as nobody", async () => {
  for (const fails of [false, true]) {
    const actors = new RequestActors();
    const ended = Promise.withResolvers<void>();
    let late: Promise<unknown> | null = null;
    const work = actors.within(anna, async () => {
      late = ended.promise.then(() => actors.resolveActor());
      if (fails) throw new RangeError("the route failed");
    });
    if (fails) await assert.rejects(work, RangeError);
    else await work;
    ended.resolve();
    await assert.rejects(late!, NoActorError);
  }
});

test("a person is taken as a copy, and one without a name is none", async () => {
  const actors = new RequestActors();
  const given = { id: "Anna", groups: ["reviewers"] };
  const seen = await actors.within(given, async () => { given.groups.push("operators"); return actors.resolveActor(); });
  assert.deepEqual(seen, anna);
  assert.ok(Object.isFrozen(seen));
  let worked = false;
  await assert.rejects(actors.within({ id: "", groups: [] }, async () => { worked = true; }), InvalidActorContextError);
  assert.equal(worked, false);
});
