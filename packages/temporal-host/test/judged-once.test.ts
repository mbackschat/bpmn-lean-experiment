/**
 * An input that a Run's validator let through goes through the kernel once (`judged-once.ts`), and a replay, which runs no
 * validator, comes to the same. The compiled Workflows, Activities and clients run on the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import type { HostConfig } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { chainOf, hosted, reached } from "./fixtures/hosted-population.ts";
import { flows, model, user } from "./fixtures/service-tasks.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { judgedOnce } = await load("judged-once") as typeof import("../src/judged-once.ts");
const { kernelPort } = await load("kernel-port") as { kernelPort: { step: (...given: never[]) => unknown } };
const { populationPort } = await load("population-port") as { populationPort: { populationReach: (...given: never[]) => unknown } };
const { chainCapacity } = await load("capacity") as { chainCapacity: { populationUpdatesPerRun: number } };
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");

type World = Awaited<ReturnType<typeof hosted>>;
const durable = { scheduling: "durable", historyEventBudget: null } as unknown as HostConfig;
const beside = () => model(user("U"), user("V"), '<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>',
  flows(["Start", "Split"], ["Split", "U"], ["Split", "V"], ["U", "Join"], ["V", "Join"], ["Join", "End"]));

/** How often the kernel took an input since, by the port's function that did. */
function counting(context: TestContext): { step: number; reach: number } {
  const counts = { step: 0, reach: 0 };
  const { step } = kernelPort;
  const { populationReach } = populationPort;
  context.after(() => { kernelPort.step = step; populationPort.populationReach = populationReach; });
  kernelPort.step = (...given) => { counts.step += 1; return step(...given); };
  populationPort.populationReach = (...given) => { counts.reach += 1; return populationReach(...given); };
  return counts;
}

/** From now on the present Run of `instanceId` hears its Updates as a replay does, without their validators. */
function withoutValidators({ temporal }: World, instanceId: string): void {
  const { handlers } = temporal.run(chainOf(instanceId))!;
  for (const [name, { run }] of handlers) handlers.set(name, { run, validator: undefined });
}

const completing = (elementId: string, commandId: string): JsonValue =>
  ({ kind: "command", commandId, occurrence: { processInstanceId: "R", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } });
/** The commands sent together, so that one Workflow Task takes them all, and what each is answered. */
async function together({ temporal }: World, commands: readonly JsonValue[]): Promise<readonly string[]> {
  const client = new ProcessClient(temporal.client(), "q");
  const answers: string[] = commands.map(() => "none");
  for (const [index, command] of commands.entries()) {
    void temporal.as("a caller", () => client.command(chainOf("R"), command, `update ${String(index)}`)).then(
      ({ outcome }) => { answers[index] = outcome; }, (error: unknown) => { answers[index] = String((error as { readonly code?: unknown }).code); });
  }
  assert.ok(await temporal.settle(() => !answers.includes("none"), { limit: 2_000 }));
  return answers;
}
/** What the chain of `R` published and what it holds. */
const left = ({ temporal }: World) => [temporal.peek(chainOf("R"), "publication", 0, 100), temporal.peek(chainOf("R"), "state", 0)];

for (const [what, commands, answers, steps] of [
  ["a completion", [completing("U", "one")], ["committed"], 1],
  ["two completions in one Workflow Task", [completing("U", "one"), completing("V", "two")], ["committed", "committed"], 2],
  ["two completions of one task in one Workflow Task", [completing("U", "one"), completing("U", "two")], ["committed", "rejected"], 2],
] as const) {
  test(`the kernel takes ${what} once for each input, and without validators the same comes out`, async (context) => {
    const ends: unknown[] = [];
    const counts = counting(context);
    for (const replays of [false, true]) {
      const world = await hosted(await beside(), { config: durable });
      if (replays) withoutValidators(world, "R");
      counts.step = 0;
      assert.deepEqual(await together(world, commands), answers);
      assert.equal(counts.step, steps);
      ends.push(left(world));
    }
    assert.deepEqual(ends[0], ends[1]);
  });
}

test("a delivery that a full Run judges before it takes it goes through the kernel once", async (context) => {
  const world = await hosted();
  const { publish, answer, temporal } = world;
  await answer(publish("first", "N"));
  const mark = chainCapacity.populationUpdatesPerRun;
  context.after(() => { chainCapacity.populationUpdatesPerRun = mark; });
  chainCapacity.populationUpdatesPerRun = 0;
  const counts = counting(context);
  assert.deepEqual(reached(await answer(publish("last", "Q"))), ["committed", "R", undefined]);
  assert.equal(temporal.run(chainOf("R"))?.status, "COMPLETED", "it ended the instance, so the full Run took it");
  assert.equal(counts.reach, 1);
});

/** Lets every step break until the function given back is called; `tried` counts them. */
function breaking(context: TestContext): { tried: number; mended: () => void } {
  const { step } = kernelPort;
  const { populationReach } = populationPort;
  const broken = { tried: 0, mended: () => { [kernelPort.step, populationPort.populationReach] = [step, populationReach]; } };
  context.after(broken.mended);
  kernelPort.step = populationPort.populationReach = () => { broken.tried += 1; throw new TypeError("no such variant"); };
  return broken;
}

test("a step that breaks as a full Run judges a delivery fails no Workflow Task, so only the Worker can tell of it, and is taken once it is mended", async (context) => {
  const world = await hosted();
  const { publish, answer, temporal } = world;
  await answer(publish("first", "N"));
  const mark = chainCapacity.populationUpdatesPerRun;
  context.after(() => { chainCapacity.populationUpdatesPerRun = mark; });
  chainCapacity.populationUpdatesPerRun = 0;
  const broken = breaking(context);
  const waits = publish("last", "Q");
  assert.equal(await temporal.settle(() => broken.tried > 2, { limit: 2_000 }), true, "the ingress sends the Message again");
  assert.deepEqual([temporal.run(chainOf("R"))?.taskFailure, waits.answer, waits.error], [null, undefined, undefined]);
  broken.mended();
  assert.deepEqual(reached(await answer(waits)), ["committed", "R", undefined]);
});

test("a step that breaks as a caller's input is judged fails no Workflow Task either, and the caller is given the error", async (context) => {
  const world = await hosted();
  const { answer, deliver, temporal } = world;
  const broken = breaking(context);
  await assert.rejects(answer(deliver("R", "First", "N")), ({ cause }: Error) => /no such variant/u.test(String(cause)));
  assert.equal(temporal.run(chainOf("R"))?.taskFailure, null);
  broken.mended();
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
});

test("a judgement counts for its Update and the state it was made of alone, and once", () => {
  let on: readonly unknown[] = ["update", 1, null];
  const once = judgedOnce<string>(() => on);
  assert.equal(once.take(), null);
  once.keep("judged");
  assert.deepEqual([once.take(), once.take()], ["judged", null]);
  for (const changed of [["another", 1, null], ["update", 2, null], ["update", 1, {}]]) {
    on = ["update", 1, null];
    once.keep("judged");
    on = changed;
    assert.equal(once.take(), null);
    on = ["update", 1, null];
    assert.equal(once.take(), null, "it is gone");
  }
});
