/**
 * When a Run goes on in the next one for the work that a replay of it would repeat (`capacity.ts`, `runWeightBytes`): each
 * step that it judged, taken or not, counts with its state. Nobody is held up by a call here, so the Run goes on at the
 * mark. The compiled Workflows, Activities and clients run on the real kernel over the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import type { HostConfig, HostSnapshot } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import type { PublicationPage } from "../src/publication.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { firesAt } from "./fixtures/host-views.ts";
import { chainOf, hosted, reached, waitsAt } from "./fixtures/hosted-population.ts";
import { flows, user } from "./fixtures/service-tasks.ts";
import { firstDisagreement } from "./large-values.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { chainCapacity } = await load("capacity") as { chainCapacity: { runWeightBytes: number } };
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { judgedWeightBytes } = await load("run-weight") as typeof import("../src/run-weight.ts");

const durable = { scheduling: "durable", historyEventBudget: null } as unknown as HostConfig;
const chain = chainOf("R");
/** 60,000 bytes, each text another, since the encoded state holds equal ones once. */
const large: readonly JsonValue[] = Array.from("abcdefghijklmno", (letter) => ({ name: letter, value: { kind: "string", value: letter.repeat(4_000) } }));

const boundary = (id: string, interrupts: boolean, when: string): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="U" cancelActivity="${String(interrupts)}"><bpmn:timerEventDefinition id="${id}D">${when}</bpmn:timerEventDefinition></bpmn:boundaryEvent>`;
/** After the Message `N`, the User Task `U`; `Tick` fires each second and throws nothing, and `Deadline`, if there is one, ends `U` after 49.5 seconds. */
const ticking = (deadline: boolean) => wireProgram("message", ["N"], [
  `<bpmn:intermediateCatchEvent id="First"><bpmn:messageEventDefinition id="FirstD" messageRef="N"/></bpmn:intermediateCatchEvent>`, user("U"),
  boundary("Tick", false, "<bpmn:timeCycle>R/PT1S</bpmn:timeCycle>"), `<bpmn:endEvent id="End2"/>`,
  deadline ? boundary("Deadline", true, "<bpmn:timeDuration>PT49.5S</bpmn:timeDuration>") : "",
  flows(["Start", "First"], ["First", "U"], ["U", "End"], ["Tick", "End2"], ...deadline ? [["Deadline", "End"] as const] : []),
].join(""), null, { key: "Ticking" });

/** The mark lowered for one test, so that a Run reaches it after some dozen steps. */
function markAt(context: TestContext, bytes: number): void {
  const { runWeightBytes } = chainCapacity;
  context.after(() => { chainCapacity.runWeightBytes = runWeightBytes; });
  chainCapacity.runWeightBytes = bytes;
}

/** `R` at `U`, handed `variables` by its Message. */
async function atTask(deadline: boolean, variables: readonly JsonValue[]) {
  const world = await hosted(await ticking(deadline), { config: durable });
  assert.deepEqual(reached(await world.answer(world.publish("first", "N", undefined, variables))), ["committed", "R", undefined]);
  assert.ok(waitsAt(world.temporal, "R", "U"));
  return world;
}

/** How many dates the first Run of `R` made up for, once 50 seconds had passed in which no Worker ran it. */
async function datesOfTheFirstRun(deadline: boolean, variables: readonly JsonValue[]): Promise<number> {
  const { temporal, holds } = await atTask(deadline, variables);
  const due = (): number | undefined => {
    const page = temporal.peek(chain, "hostView", 0) as { readonly text: string } | undefined;
    const waits = page === undefined ? undefined : (JSON.parse(page.text) as HostSnapshot).view?.openWaits;
    return firesAt(waits?.find(({ id }) => id.elementId === "Tick"));
  };
  const first = due()!;
  let over = false;
  holds(({ actor }) => actor === `task ${chain}`);
  temporal.after(50_000, "the test", "the test waited", () => { over = true; });
  assert.ok(await temporal.settle(() => over, { limit: 5_000 }));
  holds(() => false);
  let last = first;
  assert.ok(await temporal.settle(() => {
    const { ordinal, taskFailure } = temporal.run(chain)!;
    assert.equal(taskFailure, null);
    if (ordinal === 1) last = due() ?? last;
    return ordinal === 2;
  }, { limit: 5_000 }));
  return (last - first) / 1_000;
}

test("a Run goes on after fewer steps the larger its state is", async (context) => {
  markAt(context, 200 * 1_024);
  const [small, beside] = [await datesOfTheFirstRun(false, []), await datesOfTheFirstRun(false, large)];
  assert.ok(small < 49, `${String(small)} dates beside a small state`);
  assert.ok(beside < 0.75 * small, `${String(beside)} of ${String(small)} dates beside a large state`);
});

test("a judgement that a Run does not take counts like a step, since a replay judges it again", async (context) => {
  markAt(context, 200 * 1_024);
  const [alone, behind] = [await datesOfTheFirstRun(false, large), await datesOfTheFirstRun(true, large)];
  assert.ok(behind < 0.75 * alone, `${String(behind)} dates with a deadline that is judged after each, ${String(alone)} without`);
});

test("a Run goes on after some dozen Messages whose step the engine gives up, since a replay runs each as far again", async () => {
  const loop = `<bpmn:manualTask id="A"/><bpmn:manualTask id="B"/>`;
  const world = await hosted(await wireProgram("message", ["N"], [user("U"), loop,
    `<bpmn:boundaryEvent id="Late" attachedToRef="U" cancelActivity="false"><bpmn:messageEventDefinition id="LateD" messageRef="N"/></bpmn:boundaryEvent>`,
    flows(["Start", "U"], ["U", "End"], ["Late", "A"], ["A", "B"], ["B", "A"])].join(""), null, { key: "Looping" }), { config: durable });
  const run = () => world.temporal.run(chain)!;
  let sent = 0;
  while (run().ordinal === 1 && sent < 60) {
    sent += 1;
    assert.match(JSON.stringify(await world.answer(world.publish(`message ${String(sent)}`, "N"))), /host\.capacity\.publicationBatch/u);
  }
  assert.ok(sent > 20 && sent < 30, `the Run went on after ${String(sent)}`);
  assert.ok(waitsAt(world.temporal, "R", "U"), "nothing was changed");
});

test("a refused step weighs what a replay spends on it", () => {
  const KiB = 1_024;
  const beside = (openWaits: number, stateBytes = 0) => (refusal: { readonly code: string; readonly candidate?: { readonly stateBytes: number; readonly batchBytes: number } }) =>
    judgedWeightBytes({ stateBytes, openWaits }, { committed: false, ...refusal }) / KiB;
  const givenUp = { code: "host.capacity.publicationBatch" };
  assert.deepEqual([0, 20, 50, 400].map((waits) => beside(waits)(givenUp)), [256, 456, 756, 756], "by the waits, which each unit looks through, up to the kernel's own limit");
  assert.equal(beside(1)({ code: "closure-bound" }), 3 * KiB, "one that only the kernel's limit ends runs ten times as far");
  assert.equal(beside(1, 160 * KiB)({ ...givenUp, candidate: { stateBytes: 960 * KiB, batchBytes: 64 * KiB } }), 64 + 10 + 800, "a candidate by what it would have added");
  assert.equal(beside(1, 160 * KiB)({ ...givenUp, candidate: { stateBytes: 100 * KiB, batchBytes: 65 * KiB } }), 75, "and one that makes the state smaller as a step");
  assert.equal(beside(9, 160 * KiB)({ code: "unknown-user-task" }), 10, "a refusal at the door as a judgement alone");
  assert.equal(judgedWeightBytes({ stateBytes: 160 * KiB, openWaits: 9 }, null) / KiB, 10);
  assert.equal(judgedWeightBytes({ stateBytes: 0, openWaits: 9 }, { committed: true, stateBytes: 160 * KiB, batchBytes: 2 * KiB }) / KiB, 12);
});

test("a replay, which runs no validator, counts alike", async (context) => {
  markAt(context, 150 * 1_024);
  const taken: number[] = [];
  for (const replays of [false, true]) {
    const { temporal } = await atTask(false, large);
    if (replays) {
      const { handlers } = temporal.run(chain)!;
      for (const [name, { run }] of handlers) handlers.set(name, { run, validator: undefined });
    }
    const client = new ProcessClient(temporal.client(), "q");
    let sent = 0;
    while (temporal.run(chain)!.ordinal === 1) {
      sent += 1;
      assert.ok(sent < 60, "the mark is reached");
      let outcome: string | null = null;
      // Refused by the kernel and answered, so each Update is judged and commits nothing.
      const command = { kind: "command", commandId: `sent ${String(sent)}`, occurrence: { processInstanceId: "R", elementId: "U", activation: 1 },
        action: { kind: "setVariables", local: true, values: [{ name: "a", value: { kind: "stringList", value: ["x"] } }] } };
      void temporal.as("a caller", () => client.command(chain, command, `update ${String(sent)}`)).then((answer) => { outcome = answer.outcome; });
      assert.ok(await temporal.settle(() => outcome !== null, { limit: 2_000 }));
      assert.equal(outcome, "unsupported");
    }
    taken.push(sent);
  }
  assert.equal(taken[0], taken[1]);
});

test("an input of three pairs of batches weighs all of them, and a replay, which runs no validator, cuts it alike", async (context) => {
  const lines = `<bpmn:subProcess id="Lines"><bpmn:multiInstanceLoopCharacteristics isSequential="true"><bpmn:loopCardinality>52</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>
    <bpmn:startEvent id="Line"/><bpmn:manualTask id="Check"/><bpmn:manualTask id="Price"/><bpmn:manualTask id="Book"/><bpmn:endEvent id="Booked"/>
    ${flows(["Line", "Check"], ["Check", "Price"], ["Price", "Book"], ["Book", "Booked"]).replaceAll('id="F', 'id="G')}</bpmn:subProcess>`;
  const program = await wireProgram("message", [], [user("Enter"), lines, user("Approve"),
    flows(["Start", "Enter"], ["Enter", "Lines"], ["Lines", "Approve"], ["Approve", "End"])].join(""), null, { key: "Order" });
  const command = { kind: "command", commandId: "entered", occurrence: { processInstanceId: "R", elementId: "Enter", activation: 1 }, action: { kind: "completeUserTask", values: [] } };
  const entered = async (replays: boolean) => {
    const { temporal } = await hosted(program, { config: durable });
    assert.ok(waitsAt(temporal, "R", "Enter"));
    const { handlers } = temporal.run(chain)!;
    if (replays) for (const [name, { run }] of handlers) handlers.set(name, { run, validator: undefined });
    const client = new ProcessClient(temporal.client(), "q");
    let outcome: string | null = null;
    void temporal.as("a caller", () => client.command(chain, command, "entered")).then((answer) => { outcome = answer.outcome; });
    assert.ok(await temporal.settle(() => outcome !== null, { limit: 2_000 }));
    assert.equal(outcome, "committed");
    return temporal;
  };
  const pageAfter = async (replays: boolean) => (await entered(replays)).peek(chain, "publication", 0, 100) as PublicationPage;
  const page = await pageAfter(false);
  assert.ok(page.kind === "available");
  assert.deepEqual(page.execution.map(({ commandId }) => commandId), ["start", "entered", "entered", "entered"]);
  assert.equal(firstDisagreement(await pageAfter(true), page), null);
  // More than two pairs hold, so without the third the Run would stay below it.
  markAt(context, 145 * 1_024);
  for (const replays of [false, true]) {
    const temporal = await entered(replays);
    assert.ok(await temporal.settle(() => temporal.run(chain)!.ordinal === 2, { limit: 2_000 }), "the Run goes on in the next one");
  }
});
