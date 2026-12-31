/**
 * What an instance makes up for after nobody ran its Workflow (`waiting-timers.ts`): the Signals its Timers missed go to
 * the ingress one at a time, so that the commands of others get their turn. The compiled Workflows, Activities and clients
 * run on the real kernel over the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HostConfig, HostSnapshot } from "../src/host-contract.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { firesAt } from "./fixtures/host-views.ts";
import { chainOf, hosted, reached, waitsAt } from "./fixtures/hosted-population.ts";

const { ProcessClient } = await import(new URL("../dist/client.js", import.meta.url).href) as typeof import("../src/client.ts");

const durable = { scheduling: "durable", historyEventBudget: null } as unknown as HostConfig;
const flow = (id: string, source: string, target: string): string => `<bpmn:sequenceFlow id="${id}" sourceRef="${source}" targetRef="${target}"/>`;
const ticking = (id: string, target: string): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="U" cancelActivity="false"><bpmn:timerEventDefinition id="${id}D"><bpmn:timeCycle>R/PT1S</bpmn:timeCycle></bpmn:timerEventDefinition></bpmn:boundaryEvent>${flow(`${id}F`, id, target)}`;
/** Beside the User Task `U`, `Tick` throws `S` each second, `Tock` too if `twice`, and `Check` throws nothing. */
const reminding = (twice = false) => wireProgram("message", ["N"], [
  `<bpmn:userTask id="U"/>${ticking("Tick", "Throw")}${ticking("Check", "End3")}${twice ? ticking("Tock", "Throw") : ""}`,
  `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="S"/></bpmn:intermediateThrowEvent><bpmn:endEvent id="End2"/><bpmn:endEvent id="End3"/>`,
  flow("F0", "Start", "U"), flow("F1", "U", "End"), flow("F3", "Throw", "End2"),
].join(""), "S", { key: "Reminder" });

const chain = chainOf("R");
const chainTasks = `task ${chain}`;

/** `R` of `program` and the listener `L`, once `outageMs` have passed in which no Worker ran `R`. */
async function afterOutage(program: Awaited<ReturnType<typeof reminding>>, outageMs = 50_000) {
  const world = await hosted(program, { config: durable });
  const { temporal, holds } = world;
  const begun = temporal.now;
  const pass = async (ms: number): Promise<void> => {
    let over = false;
    temporal.after(ms, "the test", "the test waited", () => { over = true; });
    assert.ok(await temporal.settle(() => over, { limit: 5_000 }));
  };
  holds(({ actor }) => actor === chainTasks);
  await pass(outageMs);
  const labels = (what: string): number => temporal.history.filter((label) => label.startsWith(what)).length;
  /** How many Signals of `R` the ingress settled. */
  const settled = (): number => labels(`answer of emitSettled ${chain}`);
  /** How many Signals `R` offered the ingress. */
  const thrown = (): number => temporal.history.filter((label) => label.startsWith(`offerEmit of ${chain}`) && label.endsWith("begins")).length;
  return {
    ...world, begun, pass,
    /** From now on the ingress takes `ms` for a Signal, in which `R` goes on as far as it can. */
    slowIngress: (ms = 450) => {
      const since = new Map<string, number>();
      holds(({ label }) => {
        if (!label.startsWith("readPopulationIntents of")) return false;
        if (!since.has(label)) {
          since.set(label, temporal.now);
          temporal.after(ms, "the ingress", "the ingress worked", () => undefined);
        }
        return temporal.now < since.get(label)! + ms;
      });
    },
    settled,
    /** Goes on until `done`, and says how many Signals of `R` were offered and not settled at the most. */
    until: async (done: () => boolean): Promise<number> => {
      let most = 0;
      assert.ok(await temporal.settle(() => {
        most = Math.max(most, thrown() - settled());
        return done();
      }, { limit: 5_000 }));
      return most;
    },
    thrown,
    /** The seconds since `R` began at which the Timer `elementId` is due next, 0 while a new Run has not told it. */
    due: (elementId: string) => {
      const page = temporal.peek(chain, "hostView", 0) as { readonly text: string } | undefined;
      if (page === undefined) return 0;
      const wait = (JSON.parse(page.text) as HostSnapshot).view!.openWaits.find(({ id }) => id.elementId === elementId);
      return (firesAt(wait) ?? assert.fail(`no ${elementId}`)) / 1_000 - Math.floor(begun / 1_000);
    },
  };
}


test("the Signals of fifty missed dates go to the ingress one at a time, and a Timer that throws nothing is on time", async () => {
  const { slowIngress, until, due, settled, thrown } = await afterOutage(await reminding());
  slowIngress();
  assert.deepEqual([due("Tick"), due("Check")], [1, 1]);
  assert.equal(await until(() => settled() === 2), 1);
  assert.ok(due("Check") > 50, "all its dates have fired");
  assert.equal(due("Tick"), 4);
  assert.equal(await until(() => due("Tick") > 60 && thrown() === due("Tick") - 1), 1, "each date throws its Signal once");
});

test("a Message for another instance waits for one of the missed Signals at most", async () => {
  const { slowIngress, until, settled, due, temporal, publish, answer } = await afterOutage(await reminding());
  slowIngress();
  await until(() => waitsAt(temporal, "L", "Last") && settled() === 3);
  assert.deepEqual(reached(await answer(publish("m", "Z"))), ["committed", "L", undefined]);
  assert.ok(settled() <= 4, String(settled()));
  assert.ok(due("Tick") < 10, "far from made up for");
});

test("a Run goes on while a Timer waits, and the next ones make up for each date once", async () => {
  const { slowIngress, until, due, thrown, temporal, rolls } = await afterOutage(await reminding());
  slowIngress();
  rolls(chainTasks);
  assert.equal(await until(() => due("Tick") > 5), 1);
  assert.ok(temporal.run(chain)!.ordinal > 1);
  rolls(null);
  assert.equal(await until(() => due("Tick") > 60 && thrown() === due("Tick") - 1), 1);
});

test("two Timers that wait take turns by their dates", async () => {
  const { slowIngress, until, due, thrown } = await afterOutage(await reminding(true));
  slowIngress();
  for (const date of [5, 10, 20]) {
    // Each was on time once, so both threw together at first.
    assert.ok(await until(() => due("Tick") > date) <= 2);
    assert.ok(Math.abs(due("Tick") - due("Tock")) <= 1);
  }
  await until(() => thrown() === due("Tick") + due("Tock") - 2);
});

test("a Timer that waits ends with its task, and the instance with it", async () => {
  const { slowIngress, until, settled, thrown, temporal } = await afterOutage(await reminding());
  slowIngress();
  await until(() => settled() === 2 && thrown() === 3);
  const completing = { kind: "command", commandId: "complete", occurrence: { processInstanceId: "R", elementId: "U", activation: 1 }, action: { kind: "completeUserTask", values: [] } };
  void temporal.as("a caller", () => new ProcessClient(temporal.client(), "q").command(chain, completing, "complete"));
  await until(() => temporal.run(chain)?.status === "COMPLETED" && settled() === 3);
  assert.equal(thrown(), 3, "the Signal thrown before is settled, and none comes after it");
});

test("a Timer set in time does not wait for the Signals before it", async () => {
  const { slowIngress, until, due, pass, begun, temporal } = await afterOutage(await reminding(), 1);
  slowIngress(10_000);
  await pass(5_500);
  assert.equal(due("Tick"), 1 + Math.floor((temporal.now - begun) / 1_000));
  assert.ok(await until(() => due("Tick") === 9) > 5);
});
