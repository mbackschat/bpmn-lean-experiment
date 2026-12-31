/**
 * An instance whose Run has taken all the Updates it may stands until what it waits for is over, which can take days. Nobody
 * else waits for it: the ingress is told so of a delivery at once and goes on, and what it sends the instance by itself is no
 * Update. The population's compiled Workflows, Activities and clients run on the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import { ApplicationFailure } from "@temporalio/activity";

import type { CommandAnswer, PopulationRefusal } from "../src/population-contract.ts";
import type { HostConfig } from "../src/host-contract.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { forked } from "./fixtures/closed-receiver.ts";
import { chainOf, hosted, reached, resolutionOf, waitsAt } from "./fixtures/hosted-population.ts";
import { flows, service } from "./fixtures/service-tasks.ts";
import { serverUpdates } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { chainCapacity } = await load("capacity") as { chainCapacity: { updatesPerRun: number; populationUpdatesPerRun: number } };
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");

type World = Awaited<ReturnType<typeof hosted>>;
const fullCode = "host.capacity.updates";
const updatesOf = ({ temporal }: World, instanceId: string) => temporal.run(chainOf(instanceId))!.updates;

/** Has the Run of `instanceId` hold every Update that the server takes in one Run, of which its Workflow knows nothing. */
function fill(world: World, instanceId: string): void {
  const updates = updatesOf(world, instanceId);
  const [any] = [...updates.values()];
  for (let n = updates.size; n < serverUpdates; n += 1) updates.set(`filled ${String(n)}`, any!);
}

/** From now on the Run of `instanceId` has taken as many Updates as the population may send one, and those of others have not. */
async function atTheMark(context: TestContext, world: World, instanceId: string): Promise<void> {
  const mark = chainCapacity.populationUpdatesPerRun;
  context.after(() => { chainCapacity.populationUpdatesPerRun = mark; });
  for (let sent = 0; sent < 10; sent += 1) await world.answer(world.touch(instanceId));
  chainCapacity.populationUpdatesPerRun = updatesOf(world, instanceId).size;
}

/** The same, and callers were turned away before, so that the Run goes on in the next one as soon as nothing holds it. */
async function filled(context: TestContext, world: World, instanceId: string): Promise<void> {
  const mark = chainCapacity.updatesPerRun;
  context.after(() => { chainCapacity.updatesPerRun = mark; });
  await atTheMark(context, world, instanceId);
  chainCapacity.updatesPerRun = chainCapacity.populationUpdatesPerRun;
}

const durable = { scheduling: "durable", historyEventBudget: null } as unknown as HostConfig;
const catching = (id: string, name: string, attached: string | null = null): string =>
  `<bpmn:${attached === null ? "intermediateCatchEvent" : "boundaryEvent"} id="${id}"${attached === null ? "" : ` attachedToRef="${attached}"`}><bpmn:messageEventDefinition id="${id}D" messageRef="${name}"/></bpmn:${attached === null ? "intermediateCatchEvent" : "boundaryEvent"}>`;
/** The Service Task `S`, whose service never answers, with the Message `Cancel` at its interrupting boundary, which leads to `then`; `beside` stands in parallel. */
const cancellable = (parts: string, ...ways: readonly (readonly [string, string])[]) =>
  wireProgram("message", ["Cancel", "Other", "Q", "Q2"], [service("S"), catching("Late", "Cancel", "S"), parts, flows(...ways)].join(""), null, { key: "Cancellable" });
/** The instance `R` of `program`, whose service for `S` has been asked and does not answer. */
async function hanging(program: Awaited<ReturnType<typeof wireProgram>>): Promise<World> {
  const world = await hosted(program, { config: durable });
  assert.ok(waitsAt(world.temporal, "R", "S"));
  return world;
}

const failure = (answer: CommandAnswer | PopulationRefusal): unknown => {
  const { kind, target, code } = resolutionOf(answer) as { readonly kind: string; readonly target: { readonly processInstanceId: string }; readonly code: string };
  return [kind, target.processInstanceId, code];
};

/** An entry of a Signal's answer: a receiver that failed is named with its kind, one that was reached is an occurrence. */
type Entry = Readonly<{ kind: string; target: Readonly<{ processInstanceId?: string; occurrence?: { readonly processInstanceId: string } }> }>;
const receivers = (entries: readonly Entry[]): unknown => entries.map(({ kind, target }) => [kind, target.processInstanceId ?? target.occurrence?.processInstanceId]).sort();

const ways: readonly (readonly [name: string, fills: (context: TestContext, world: World, instanceId: string) => unknown])[] = [
  ["as many Updates as the population may send it", atTheMark],
  ["every Update that the server takes", (_context, world, instanceId) => { fill(world, instanceId); }],
];
for (const [name, fills] of ways) {
  test(`a Message to an instance whose Run took ${name} is refused, and the next instance gets its Message`, async (context) => {
    const world = await hosted(forked);
    const { temporal, publish, broadcast, answer } = world;
    await answer(broadcast("first", "S"));
    assert.ok(waitsAt(temporal, "L", "Last"));
    await fills(context, world, "R");
    const taken = updatesOf(world, "R").size;
    assert.deepEqual(failure(await answer(publish("to the full one", "Q"))), ["failed", "R", fullCode]);
    assert.ok(waitsAt(temporal, "R", "Second"), "it still waits");
    assert.equal(updatesOf(world, "R").size, taken, "the refusal took no Update");
    assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
  });

  test(`a Signal that meets an instance whose Run took ${name} reaches everybody else, and the operator is told of it`, async (context) => {
    const world = await hosted();
    const { temporal, publish, broadcast, answer, start } = world;
    await start("L2", "L");
    await fills(context, world, "L");
    const { cascade } = resolutionOf(await answer(publish("first", "N"))) as unknown as { readonly cascade: readonly Entry[] };
    assert.deepEqual(receivers(cascade), [["delivered", "L2"], ["failed", "L"]]);
    let told: Awaited<ReturnType<InstanceType<typeof PopulationClient>["standing"]>> | undefined;
    void temporal.as("an operator", () => new PopulationClient(temporal.client(), "P", { scheduling: "external" as never, historyEventBudget: null }).standing())
      .then((answered) => { told = answered; });
    await temporal.settle(() => told !== undefined);
    assert.deepEqual(told?.notices.failed.map(({ code, elementId, receiver, senderId }) => [code, elementId, receiver, senderId]),
      [[fullCode, "Heard", { kind: "waits", processInstanceId: "L" }, "R"]]);
    assert.deepEqual(told?.stands, []);
    const { entries } = resolutionOf(await answer(broadcast("again", "S"))) as unknown as { readonly entries: readonly Entry[] };
    assert.deepEqual(receivers(entries), [["failed", "L"]]);
  });
}

/** From now on the chain of `instanceId` refuses every delivery with `code`, as one that a Worker of another version runs may. */
function refusing({ temporal }: World, instanceId: string, code: string, ...details: readonly unknown[]): void {
  const { handlers } = temporal.run(chainOf(instanceId))!;
  handlers.set("populationDeliver", { ...handlers.get("populationDeliver")!,
    validator: () => { throw ApplicationFailure.create({ message: code, type: "rejected", nonRetryable: true, details: [...details] }); } });
}
const unknownRefusals: readonly (readonly [code: string, ...details: readonly unknown[]])[] = [
  ["host.capacity.ofALaterRelease", { kind: "failed", failure: { tag: "unsupported", code: "host.capacity.ofALaterRelease" }, deploymentId: 2 }],
  ["a code of a later release"],
  ["another code of a later release", { kind: "of a later release" }],
  ["a code without its failure", { kind: "failed" }],
  ["a code with a failure of a later release", { kind: "failed", failure: { tag: "ofLater", code: "later" } }],
  ["a code with a text as its failure", { kind: "failed", failure: "later" }],
  ["a code with a failure without a code", { kind: "failed", failure: { tag: "unsupported" } }],
  ["a code with a failure of too much", { kind: "failed", failure: { tag: "unsupported", code: "a code with a failure of too much", cause: { $bigint: "no digits" } }, deploymentId: "later" }],
];
for (const [code, ...details] of unknownRefusals) {
  test(`an instance that refuses a delivery with ${code}, which the ingress does not know, fails for that, and everybody else is reached`, async () => {
    const world = await hosted(forked);
    const { temporal, publish, broadcast, answer } = world;
    await answer(broadcast("first", "S"));
    refusing(world, "R", code, ...details);
    assert.deepEqual(failure(await answer(publish("refused", "Q"))), ["failed", "R", code]);
    assert.ok(waitsAt(temporal, "R", "Second"), "it still waits");
    assert.equal(temporal.history.filter((line) => line.startsWith(`populationDeliver ${chainOf("R")}`)).length, 1, "and is asked once");
    assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
  });

  test(`a Signal that an instance refuses with ${code} reaches the others, and the operator is told of it`, async () => {
    const world = await hosted();
    const { temporal, publish, answer, start } = world;
    await start("L2", "L");
    refusing(world, "L", code, ...details);
    const { cascade } = resolutionOf(await answer(publish("first", "N"))) as unknown as { readonly cascade: readonly Entry[] };
    assert.deepEqual(receivers(cascade), [["delivered", "L2"], ["failed", "L"]]);
    let told: Awaited<ReturnType<InstanceType<typeof PopulationClient>["standing"]>> | undefined;
    void temporal.as("an operator", () => new PopulationClient(temporal.client(), "P", { scheduling: "external" as never, historyEventBudget: null }).standing())
      .then((answered) => { told = answered; });
    await temporal.settle(() => told !== undefined);
    assert.deepEqual(told?.notices.failed.map((failed) => [failed.code, failed.receiver]), [[code, { kind: "waits", processInstanceId: "L" }]]);
  });
}

test("a delivery that was taken is answered as it was, with the Signals it threw, though the instance refuses its repeat with a code the ingress does not know", async () => {
  const world = await hosted();
  const { publish, answer, loses } = world;
  let lost = false;
  loses(({ label }) => {
    if (lost || !label.startsWith("answer of") || !label.includes(`populationDeliver ${chainOf("R")}`)) return false;
    refusing(world, "R", "a code of a later release");
    // As in the chain's next Run, which carries the ledger and does not hold the Update.
    updatesOf(world, "R").clear();
    return lost = true;
  });
  assert.deepEqual(reached(await answer(publish("taken", "N"))), ["committed", "R", [["delivered", "L"]]]);
  assert.equal(lost, true);
});

for (const [what, ...details] of [["no detail"], ["a detail of another shape", { revision: "later" }]] as const) {
  test(`an instance that says it owes an earlier hand-off and names it with ${what} fails for that, and everybody else is reached`, async () => {
    const world = await hosted(forked);
    const { publish, broadcast, answer } = world;
    await answer(broadcast("first", "S"));
    refusing(world, "R", "earlier-emit-owed", ...details);
    assert.deepEqual(failure(await answer(publish("refused", "Q"))), ["failed", "R", "earlier-emit-owed"]);
    assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
  });
}

test("an instance that threw a Signal and whose Run is full keeps nobody from the Message behind it", async () => {
  const world = await hosted();
  const { temporal, deliver, publish, answer, holds } = world;
  const settling = `emitSettled ${chainOf("R")}`;
  holds(({ label }) => label === settling);
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  assert.ok(await temporal.settle(() => temporal.waits(settling)), "the ingress tells R that its Signal is dealt with");
  fill(world, "R");
  holds(() => false);
  assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
  const { owed } = JSON.parse((temporal.peek(chainOf("R"), "hostView", 0) as { readonly text: string }).text) as { readonly owed: unknown };
  assert.equal(owed, null, "and R knows it");
});

test("a delivery that was taken is answered as it was, though the Run has taken its last Update since", async (context) => {
  const world = await hosted();
  const { temporal, publish, answer, loses } = world;
  await answer(publish("first", "N"));
  let lost = false;
  loses(({ label }) => {
    if (lost || !label.startsWith("answer of") || !label.includes(`populationDeliver ${chainOf("R")}`)) return false;
    chainCapacity.populationUpdatesPerRun = 0;
    return lost = true;
  });
  const mark = chainCapacity.populationUpdatesPerRun;
  context.after(() => { chainCapacity.populationUpdatesPerRun = mark; });
  assert.deepEqual(reached(await answer(publish("taken", "Q"))), ["committed", "R", undefined]);
  assert.equal(lost, true);
  assert.equal(temporal.run(chainOf("R"))?.status, "COMPLETED");
});

test("a Message that ends a full instance beside a service that never answers is taken, once", async (context) => {
  const world = await hanging(await cancellable("", ["Start", "S"], ["S", "End"], ["Late", "End"]));
  const { temporal, publish, answer } = world;
  await filled(context, world, "R");
  const taken = updatesOf(world, "R").size;
  assert.deepEqual(reached(await answer(publish("cancel", "Cancel"))), ["committed", "R", undefined]);
  assert.deepEqual([temporal.run(chainOf("R"))?.status, updatesOf(world, "R").size], ["COMPLETED", taken + 1]);
  assert.deepEqual(reached(await answer(publish("cancel", "Cancel"))), ["committed", "R", undefined], "sent again, it is told its commit");
});

test("a Message that withdraws the service a full instance waits for is taken, and the instance goes on in its next Run", async (context) => {
  const world = await hanging(await cancellable(`<bpmn:exclusiveGateway id="Again"/>`, ["Start", "Again"], ["Again", "S"], ["S", "End"], ["Late", "Again"]));
  const { temporal, publish, answer } = world;
  for (const [index, command] of ["once", "twice"].entries()) {
    await filled(context, world, "R");
    assert.deepEqual(reached(await answer(publish(command, "Cancel"))), ["committed", "R", undefined], command);
    assert.ok(await temporal.settle(() => temporal.run(chainOf("R"))?.ordinal === index + 2 && temporal.run(chainOf("R"))?.tasked === true, { limit: 2_000 }));
    assert.ok(waitsAt(temporal, "R", "S"), "the loop leads back to the service, which the next Run asks");
  }
});

test("two services that hang side by side are each withdrawn by a Message of its own, though the first leaves the full Run waiting for the other", async (context) => {
  const world = await hanging(await cancellable(`<bpmn:parallelGateway id="Split"/><bpmn:endEvent id="End2"/>${service("T")}${catching("LateT", "Other", "T")}`,
    ["Start", "Split"], ["Split", "S"], ["Split", "T"], ["S", "End"], ["Late", "End"], ["T", "End2"], ["LateT", "End2"]));
  const { temporal, publish, answer } = world;
  await filled(context, world, "R");
  const taken = updatesOf(world, "R").size;
  assert.deepEqual(reached(await answer(publish("one", "Cancel"))), ["committed", "R", undefined]);
  assert.equal(temporal.run(chainOf("R"))?.status, "RUNNING");
  assert.deepEqual(reached(await answer(publish("two", "Other"))), ["committed", "R", undefined]);
  assert.deepEqual([temporal.run(chainOf("R"))?.status, temporal.run(chainOf("R"))?.ordinal, updatesOf(world, "R").size], ["COMPLETED", 1, taken + 2]);
});

test("a Message that leaves a full instance waiting for its service is refused, and one that withdraws only that is taken", async (context) => {
  const world = await hanging(await cancellable(`<bpmn:parallelGateway id="Split"/><bpmn:endEvent id="End2"/>${catching("Beside", "Q")}`,
    ["Start", "Split"], ["Split", "S"], ["Split", "Beside"], ["S", "End"], ["Late", "End"], ["Beside", "End2"]));
  const { temporal, publish, answer } = world;
  await filled(context, world, "R");
  const taken = updatesOf(world, "R").size;
  assert.deepEqual(failure(await answer(publish("beside", "Q"))), ["failed", "R", fullCode]);
  assert.equal(temporal.history.filter((line) => line.startsWith(`populationDeliver ${chainOf("R")}`)).length, 1, "nobody waits for it by asking again");
  assert.equal(updatesOf(world, "R").size, taken);
  assert.deepEqual(reached(await answer(publish("cancel", "Cancel"))), ["committed", "R", undefined], "though another step still waits");
});

/** `R` waits beside its silent service for `event` again and again, and its Run has `left` bytes of history below the population's mark. */
async function nearTheBytes(left: number, event: string, thrown: string | null = null): Promise<World> {
  const again = `<bpmn:intermediateCatchEvent id="Beside">${event}</bpmn:intermediateCatchEvent>`;
  const world = await hanging(await wireProgram("message", ["Cancel", "Q"], [service("S"), catching("Late", "Cancel", "S"), '<bpmn:parallelGateway id="Split"/><bpmn:exclusiveGateway id="Again"/>', again,
    flows(["Start", "Split"], ["Split", "S"], ["Split", "Again"], ["Again", "Beside"], ["Beside", "Again"], ["S", "End"], ["Late", "End"])].join(""), thrown, { key: "Cancellable" }));
  world.temporal.run(chainOf("R"))!.info.historySize = populationHistoryBytes - left;
  return world;
}
const historyCode = "host.capacity.history";
const populationHistoryBytes = 32 * 1_048_576;

test("large Messages stop at 32 MiB of a Run's history while its service is silent, one that withdraws the service is taken, and the next Run takes them again", async () => {
  const world = await nearTheBytes(150_000, '<bpmn:messageEventDefinition id="BesideD" messageRef="Q"/>');
  const { temporal, publish, broadcast, answer } = world;
  const large = Array.from({ length: 15 }, (_, index) => ({ name: `text${String(index + 10)}`, value: { kind: "string", value: "x".repeat(4_000) } }));
  const sent = (command: string) => answer(publish(command, "Q", undefined, large));
  for (const command of ["one", "two", "three"]) assert.deepEqual(reached(await sent(command)), ["committed", "R", undefined], command);
  const run = temporal.run(chainOf("R"))!;
  assert.ok(run.info.historySize >= populationHistoryBytes);
  const taken = run.updates.size;
  assert.deepEqual(failure(await sent("four")), ["failed", "R", historyCode]);
  assert.deepEqual([run.updates.size, waitsAt(temporal, "R", "Beside")], [taken, true], "the refusal took nothing, and it still waits");
  const { entries } = resolutionOf(await answer(broadcast("to another", "S"))) as unknown as { readonly entries: readonly Entry[] };
  assert.deepEqual(receivers(entries), [["delivered", "L"]]);
  assert.deepEqual(reached(await answer(publish("cancel", "Cancel"))), ["committed", "R", undefined]);
  assert.ok(await temporal.settle(() => temporal.run(chainOf("R"))?.ordinal === 2 && temporal.run(chainOf("R"))?.tasked === true, { limit: 2_000 }));
  assert.deepEqual(reached(await sent("four, as a new one")), ["committed", "R", undefined]);
});

test("a Signal that meets an instance at 32 MiB of its Run's history reaches everybody else", async () => {
  const { broadcast, answer, start } = await nearTheBytes(0, '<bpmn:signalEventDefinition id="BesideD" signalRef="G"/>', "G");
  await start("R2", "R");
  const { entries } = resolutionOf(await answer(broadcast("first", "G"))) as unknown as { readonly entries: readonly (Entry & { readonly code?: string })[] };
  assert.deepEqual(receivers(entries), [["delivered", "R2"], ["failed", "R"]]);
  assert.deepEqual(entries.flatMap(({ code }) => code ?? []), [historyCode]);
});

/** `R` of `program` waits for `Q` after `Cancel` withdrew its service, in a full Run that only its own registration under way, `registered`, still holds. */
async function goingOn(context: TestContext, program?: Awaited<ReturnType<typeof wireProgram>>) {
  const world = await hanging(program ?? await cancellable(`${catching("Then", "Q")}${catching("Last", "Q2")}`, ["Start", "S"], ["S", "End"], ["Late", "Then"], ["Then", "Last"], ["Last", "End"]));
  const { promise: registered, resolve: register } = Promise.withResolvers<void>();
  world.registers((make) => registered.then(make));
  await filled(context, world, "R");
  assert.deepEqual(reached(await world.answer(world.publish("cancel", "Cancel"))), ["committed", "R", undefined]);
  assert.equal(world.temporal.run(chainOf("R"))?.ordinal, 1);
  const refusals = () => world.temporal.history.filter((line) => line.startsWith(`populationDeliver ${chainOf("R")}`)).length;
  return { ...world, register, refusals, from: refusals() };
}

test("a Message that meets a full Run which nothing holds but its own way into the next one is taken there", async (context) => {
  const { temporal, publish, answer, register, refusals, from } = await goingOn(context);
  const sent = publish("then", "Q");
  assert.ok(await temporal.settle(() => refusals() > from + 1, { limit: 2_000 }));
  register();
  assert.deepEqual(reached(await answer(sent)), ["committed", "R", undefined]);
  assert.equal(temporal.run(chainOf("R"))?.ordinal, 2);
});

test("the ingress asks such a Run again three times, within two seconds", async (context) => {
  const { temporal, publish, answer, refusals, from } = await goingOn(context);
  const began = temporal.read();
  assert.deepEqual(failure(await answer(publish("then", "Q"))), ["failed", "R", fullCode]);
  assert.deepEqual([refusals() - from, temporal.read() - began < 2_000], [4, true]);
});

test("the pauses for one Signal end after ten seconds together, whatever the number of its receivers", async (context) => {
  const waits = Array.from({ length: 10 }, (_, index) => `W${String(index)}`);
  const { broadcast, answer, temporal, refusals, from } = await goingOn(context, await wireProgram("message", ["Cancel"],
    [service("S"), catching("Late", "Cancel", "S"), '<bpmn:parallelGateway id="Split"/>',
      ...waits.map((id) => `<bpmn:intermediateCatchEvent id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="Q"/></bpmn:intermediateCatchEvent><bpmn:endEvent id="${id}E"/>`),
      flows(["Start", "S"], ["S", "End"], ["Late", "Split"], ...waits.flatMap((id) => [["Split", id], [id, `${id}E`]] as const))].join(""), "Q", { key: "Cancellable" }));
  const began = temporal.read();
  const { entries } = resolutionOf(await answer(broadcast("then", "Q"))) as unknown as { readonly entries: readonly Entry[] };
  assert.deepEqual(entries.map(({ kind }) => kind), waits.map(() => "failed"));
  assert.equal(refusals() - from, 5 * 4 + 3 + 2 + 2 + 1 + 1, "each is sent at least once");
  assert.ok(temporal.read() - began < 11_000);
});
