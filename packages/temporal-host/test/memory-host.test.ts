/**
 * The in-process `ProcessHost`: the client-visible verdicts of a chain (start once per Workflow ID, Update verdicts,
 * ended chains) over the TypeScript kernel, without a Temporal server.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { JsonValue } from "../src/port.ts";
import type { MemoryProcessHost } from "../src/memory-host.ts";
import type { CommandResult, HoldRelease, HostConfig } from "../src/protocol.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { handoffPrograms } from "./fixtures/capacity-journey.ts";
import { flows, model, retried, service, timer, user } from "./fixtures/service-tasks.ts";

const { createMemoryProcessHost, MemoryPopulation } = await import(new URL("../dist/memory-host.js", import.meta.url).href) as
  typeof import("../src/memory-host.ts");
const { Scheduling } = await import(new URL("../dist/protocol.js", import.meta.url).href) as
  typeof import("../src/protocol.ts");
const { ChainState } = await import(new URL("../dist/process-port.js", import.meta.url).href) as
  typeof import("../src/process-port.ts");
const { PageKind } = await import(new URL("../dist/publication.js", import.meta.url).href) as
  typeof import("../src/publication.ts");
const { registryShardOf } = await import(new URL("../dist/population-registry.js", import.meta.url).href) as typeof import("../src/population-registry.ts");
const { inputUpdateId, processInstanceWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");

const durable: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };

async function userTaskProgram(): Promise<JsonValue> {
  const read = await readKernelProgram({
    bytes: await readFile(new URL("../../../scenarios/user-task-preserved-notation/process.bpmn", import.meta.url)),
    overlay: null,
    profile: "test-profile",
    limits: { maxBytes: 1_048_576, parserDeadlineMs: 1_000 },
  }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

const start = { kind: "start", commandId: "start", instanceId: "I", variables: [] };
const complete = {
  kind: "command",
  commandId: "complete",
  occurrence: { processInstanceId: "I", elementId: "UserTask_Approve", activation: 1 },
  action: { kind: "completeUserTask", values: [] },
};

test("a start commits once per Workflow ID and keeps the caller's memo for describe", async () => {
  const host = createMemoryProcessHost({ taskQueue: "queue", now: () => 5_000 });
  const program = await userTaskProgram();
  const first = await host.start({ workflowId: "W", program, config: durable, start, memo: { tag: "x" } });
  assert.equal(first.outcome, "committed");
  assert.deepEqual(await host.start({ workflowId: "W", program, config: durable, start }),
    { outcome: "rejected", code: "workflow-already-started", revision: null });
  assert.deepEqual(await host.describe("W"),
    { workflowId: "W", firstRunId: "W", workflowType: "runProcess", taskQueue: "queue", chain: ChainState.Running, memo: { tag: "x" }, mark: "W:1::0", pending: [], failing: null });
  assert.equal(await host.describe("absent"), null);
});

test("a command commits through the kernel and publishes its journal; the ended chain refuses further Updates", async () => {
  const host = createMemoryProcessHost({ taskQueue: "queue", now: () => 5_000 });
  await host.start({ workflowId: "W", program: await userTaskProgram(), config: durable, start });
  const before = await host.hostView("W");
  assert.equal(before.view?.openWaits[0]?.id.elementId, "UserTask_Approve");
  const completed = await host.command("W", complete);
  assert.equal(completed.outcome, "committed");
  assert.ok((completed.revision ?? 0) > before.revision);
  assert.equal((await host.describe("W"))?.chain, ChainState.Ended);
  const page = await host.publication("W", 0);
  assert.equal(page.kind, PageKind.Available);
  assert.deepEqual(await host.command("W", complete), { outcome: "rejected", code: "workflow-closed", revision: null });
});

test("an Update to an address the host never held is workflow-unknown, not workflow-closed", async () => {
  const host = createMemoryProcessHost({ taskQueue: "queue", now: () => 5_000 });
  assert.equal(await host.describe("never-started"), null);
  assert.deepEqual(await host.command("never-started", complete), { outcome: "rejected", code: "workflow-unknown", revision: null });
  assert.deepEqual(await host.deliver("never-started", complete), { outcome: "rejected", code: "workflow-unknown", revision: null });
});

// One input's journal grows with its closure: a 2,000-step automatic loop published 2.2 MB of it, beyond Temporal's
// 2 MB query blob limit (PR #69, 2026-11-10). The publication pages carry those facts in bounded pages instead.
test("a host snapshot carries the open state without the last input's journal", async () => {
  const host = createMemoryProcessHost({ taskQueue: "queue" });
  await host.start({ workflowId: "W", program: await userTaskProgram(), config: durable, start });
  const snapshot = await host.hostView("W");
  assert.equal(snapshot.view?.openWaits[0]?.id.elementId, "UserTask_Approve");
  assert.equal(Object.hasOwn(snapshot.view ?? {}, "journal"), false);
});

test("under durable scheduling the host owns logical time: a stated time is refused, an absent one is stamped", async () => {
  const host = createMemoryProcessHost({ taskQueue: "queue", now: () => 7_000 });
  const program = await userTaskProgram();
  assert.deepEqual(await host.start({ workflowId: "W", program, config: durable, start: { ...start, at: 1 } }),
    { outcome: "rejected", code: "host-owns-logical-time", revision: null });
  await host.start({ workflowId: "V", program, config: durable, start });
  const observed = await host.observation("V") as { readonly logicalTimeMs: number };
  assert.equal(observed.logicalTimeMs, 7_000);
});

test("a stale command is rejected without a revision and changes nothing", async () => {
  const host = createMemoryProcessHost({ taskQueue: "queue" });
  await host.start({ workflowId: "W", program: await userTaskProgram(), config: durable, start });
  const head = (await host.hostView("W")).revision;
  const stale = await host.command("W", { ...complete, occurrence: { ...complete.occurrence, activation: 9 } });
  assert.equal(stale.outcome, "rejected");
  assert.equal(stale.revision, null);
  assert.equal((await host.hostView("W")).revision, head);
});

const text = (name: string, value: string): JsonValue => ({ name, value: { kind: "string", value } });
const success = { kind: "success", outputs: [] };
const twice = { kind: "success", outputs: [text("a", "1"), text("a", "2")] };
const answered = (elementId: string, outcome: JsonValue): JsonValue =>
  ({ kind: "effectResult", commandId: "answer", occurrence: { processInstanceId: "I", elementId, activation: 1 }, outcome });
const completes = (elementId: string, values: JsonValue = []): JsonValue =>
  ({ kind: "command", commandId: "complete", occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values } });
const fires = (elementId: string, logicalTimeMs: number): JsonValue =>
  ({ kind: "timerFire", commandId: "fire", occurrence: { processInstanceId: "I", elementId, activation: 1 }, logicalTimeMs });

/** An instance of `program` started at 5,000; `clock.now` is the host's clock. */
async function arrivalHost(program: JsonValue) {
  const clock = { now: 5_000 };
  const host = createMemoryProcessHost({ taskQueue: "queue", now: () => clock.now });
  assert.equal((await host.start({ workflowId: "W", program, config: durable, start })).outcome, "committed");
  const view = async () => (await host.hostView("W")).view;
  return { host, clock, halt: async () => (await host.hostView("W")).halt, waits: async () => (await view())?.openWaits.map(({ id }) => id.elementId) };
}
const serviceThenUser = () => model(service("S"), user("V"), flows(["Start", "S"], ["S", "V"], ["V", "End"]));

const release = (number: number, elementId: string, commandId: string): HoldRelease =>
  ({ life: "W", number, occurrence: { processInstanceId: "I", elementId, activation: 1 }, commandId });

for (const [name, outcome, reason] of [
  ["the codec cannot read", twice, "answerUnreadable"],
  ["the kernel refuses", { kind: "success", outputs: [text("report", "x".repeat(9_000))] }, "answerRefused"],
] as const) {
  test(`an answer ${name} holds its step while its wait is open, and a good answer is taken once the step is released`, async () => {
    const { host, halt, waits } = await arrivalHost(await serviceThenUser());
    const [before, { revision }] = [await host.state("W"), await host.hostView("W")];
    assert.deepEqual(await host.arrive("W", answered("S", outcome)), { outcome: "held", code: reason, revision });
    assert.deepEqual([await halt(), await host.state("W"), await waits()], [null, before, ["S"]], "nothing is committed");
    assert.deepEqual((await host.hostView("W")).holds, [{ number: 1, atMs: 5_000, reason, received: "answer", occurrence: release(1, "S", "").occurrence }]);
    await assert.rejects(host.arrive("W", answered("S", success)), TypeError);
    const released = { kind: "released", commandId: "r", revision };
    assert.deepEqual(await host.release("W", release(1, "S", "r"), Infinity), released);
    assert.equal((await host.arrive("W", answered("S", success))).outcome, "committed");
    assert.deepEqual(await host.release("W", release(1, "S", "r"), Infinity), released, "sent again it is told the first receipt");
    assert.deepEqual(await host.release("W", release(1, "S", "s"), Infinity), { kind: "over", commandId: "s" });
    assert.equal((await host.command("W", completes("V"))).outcome, "committed");
    assert.deepEqual(await host.release("W", release(1, "S", "r"), Infinity), released, "though the instance ended");
    assert.deepEqual(await host.release("W", release(1, "S", "s"), Infinity), { kind: "refused", code: "workflow-closed" });
    assert.deepEqual(await host.release("X", release(1, "S", "s"), Infinity), { kind: "refused", code: "workflow-unknown" });
  });
}

const scriptThenUser = () => wireProgram("message", [], `<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script>1</bpmn:script></bpmn:scriptTask>
  ${user("V")}${flows(["Start", "S"], ["S", "V"], ["V", "End"])}`);
const failures = ["script-error-thrown", "script-memory-exceeded", "script-name-unbindable", "script-process-ended", "script-process-lost", "script-time-exceeded"] as const;

test("a Script's step is held by the way it ended, is told as a Script's, and a handler that writes the same code is not believed", async () => {
  const ends = [["script-host-object", "scriptHostObject", "none"], ["script-result-unrepresentable", "scriptResult", "answer"],
    ["script-value-unrepresentable", "scriptValue", "none"], ["script-variable-unnamed", "scriptVarUnnamed", "none"], ["another", "answerRefused", "answer"]] as const;
  for (const [code, reason, received] of ends) {
    const { host } = await arrivalHost(await scriptThenUser());
    assert.deepEqual([(await host.arrive("W", answered("S", { kind: "unsupported", code }))).code, (await host.hostView("W")).holds],
      [reason, [{ number: 1, atMs: 5_000, reason, received, occurrence: release(1, "S", "").occurrence, script: true }]]);
    const handler = await arrivalHost(await serviceThenUser());
    await handler.host.arrive("W", answered("S", { kind: "unsupported", code }));
    assert.deepEqual((await handler.host.hostView("W")).holds.map((hold) => [hold.reason, hold.received, hold.script]), [["answerRefused", "answer", undefined]]);
  }
  const { host } = await arrivalHost(await scriptThenUser());
  assert.equal((await host.arrive("W", answered("S", { kind: "technicalFailure", scriptFailure: "what somebody wrote" }))).code, "answerUnreadable");
});

test("how a Script failed is the cause of its incident, or the reason of its held step where the program has no incidents", async () => {
  const causeIn = async (host: MemoryProcessHost) => (await host.observation("W") as unknown as
    { openWaits: { detail: { kind: string; cause?: string } }[] }).openWaits.map(({ detail }) => [detail.kind, detail.cause]);
  const reasons = ["scriptThrew", "scriptMemory", "scriptName", "scriptEnded", "scriptLost", "scriptTime"];
  for (const [index, scriptFailure] of failures.entries()) {
    const failed = answered("S", { kind: "technicalFailure", scriptFailure });
    const { host } = await arrivalHost(await scriptThenUser());
    for (let run = 0; run < 3 && (await causeIn(host))[0]![0] === "effect"; run += 1) assert.equal((await host.arrive("W", failed)).outcome, "committed");
    assert.deepEqual(await causeIn(host), [["incident", scriptFailure]]);
    const program = await scriptThenUser() as { readonly options: object };
    const without = await arrivalHost({ ...program, options: { ...program.options, technicalFailure: "hostFailure" } } as unknown as JsonValue);
    await without.host.arrive("W", failed);
    assert.deepEqual((await without.host.hostView("W")).holds.map((hold) => [hold.reason, hold.received, hold.script]), [[reasons[index], "failure", true]]);
  }
});

test("a held step goes with the commit that closes its wait, and only the instance goes on", async () => {
  const { host, clock, waits } = await arrivalHost(await model(service("S"), user("V"), user("Late"),
    `<bpmn:boundaryEvent id="Deadline" attachedToRef="S">${timer("PT1M")}</bpmn:boundaryEvent><bpmn:endEvent id="E2"/>`,
    flows(["Start", "S"], ["S", "V"], ["V", "End"], ["Deadline", "Late"], ["Late", "E2"])));
  assert.equal((await host.arrive("W", answered("S", twice))).outcome, "held");
  clock.now = 65_000;
  assert.equal((await host.arrive("W", fires("Deadline", 65_000))).outcome, "committed");
  assert.deepEqual([(await host.hostView("W")).holds, await waits()], [[], ["Late"]]);
  assert.deepEqual(await host.release("W", release(1, "S", "r"), Infinity), { kind: "over", commandId: "r" });
});

test("an answer whose wait a Timer closed is dropped unread, and the instance goes on", async () => {
  const { host, clock, halt, waits } = await arrivalHost(await model(service("S"), user("V"), user("Late"),
    `<bpmn:boundaryEvent id="Deadline" attachedToRef="S">${timer("PT1M")}</bpmn:boundaryEvent><bpmn:endEvent id="E2"/>`,
    flows(["Start", "S"], ["S", "V"], ["V", "End"], ["Deadline", "Late"], ["Late", "E2"])));
  clock.now = 65_000;
  assert.equal((await host.arrive("W", fires("Deadline", 65_000))).outcome, "committed");
  const before = await host.state("W");
  for (const [arrival, code] of [[answered("S", twice), "unknown-effect"], [answered("S", success), "unknown-effect"], [fires("Deadline", 65_000), "unknown-timer"]] as const) {
    assert.deepEqual(await host.arrive("W", arrival), { outcome: "rejected", code, revision: null });
  }
  assert.deepEqual([await halt(), await host.state("W"), await waits()], [null, before, ["Late"]]);
  assert.equal((await host.command("W", completes("Late"))).outcome, "committed");
});

test("a stimulus that is no arrival of the host is the test's own mistake, which throws and halts nothing", async () => {
  const { host, halt } = await arrivalHost(await serviceThenUser());
  const { logicalTimeMs: _, ...undated } = fires("S", 0) as Record<string, JsonValue>;
  for (const stimulus of [completes("S"), undated, { ...answered("S", success) as Record<string, JsonValue>, at: 5_000 }]) {
    await assert.rejects(host.arrive("W", stimulus), TypeError);
  }
  assert.equal(await halt(), null);
  assert.equal((await host.arrive("W", answered("S", success))).outcome, "committed");
});

test("a caller's input the codec cannot read is refused, and the instance takes the next one", async () => {
  const { host, halt } = await arrivalHost(await model(user("U"), user("V"), flows(["Start", "U"], ["U", "V"], ["V", "End"])));
  const before = await host.state("W");
  const refused = await host.command("W", completes("U", [text("a", "1"), { name: "b", value: { kind: "integer", value: "1" } }]));
  assert.deepEqual([refused.outcome, refused.revision], ["rejected", null]);
  assert.match(refused.code ?? "", /^malformed-stimulus: /);
  assert.deepEqual([await halt(), await host.state("W")], [null, before]);
  assert.equal((await host.command("W", completes("U"))).outcome, "committed");
});

test("work that is done while the clock has not reached its due time is applied at that time", async () => {
  const waiting = await arrivalHost(await model(`<bpmn:intermediateCatchEvent id="Wait">${timer("PT1M")}</bpmn:intermediateCatchEvent>`, user("V"),
    flows(["Start", "Wait"], ["Wait", "V"], ["V", "End"])));
  assert.equal((await waiting.host.arrive("W", fires("Wait", 65_000))).outcome, "committed");
  const retrying = await arrivalHost(await model(retried("S", "PT1M"), user("V"), flows(["Start", "S"], ["S", "V"], ["V", "End"])));
  assert.equal((await retrying.host.arrive("W", answered("S", { kind: "technicalFailure" }))).outcome, "committed");
  assert.equal((await retrying.host.arrive("W", answered("S", success))).outcome, "committed");
  for (const { host, halt, waits } of [waiting, retrying]) {
    assert.deepEqual([await halt(), await waits(), (await host.observation("W") as { readonly logicalTimeMs: number }).logicalTimeMs], [null, ["V"], 65_000]);
  }
});

/** What the Updates `timerFire` and `effectResult` of `ProcessClient` answer, whose validator refuses and leaves the instance as it is. */
test("a caller that owns the schedule is refused an input the kernel or a bound refuses, and the instance takes the next one", async () => {
  const external: HostConfig = { ...durable, scheduling: Scheduling.External };
  const host = createMemoryProcessHost({ taskQueue: "queue" });
  const program = await model(`<bpmn:intermediateCatchEvent id="Wait">${timer("PT1M")}</bpmn:intermediateCatchEvent>`, service("S"), user("V"),
    flows(["Start", "Wait"], ["Wait", "S"], ["S", "V"], ["V", "End"]));
  assert.equal((await host.start({ workflowId: "W", program, config: external, start })).outcome, "committed");
  const refuses = async (answer: Promise<CommandResult>, code: RegExp, before: JsonValue) => {
    const refused = await answer;
    assert.deepEqual([refused.outcome, refused.revision], ["rejected", null]);
    assert.match(refused.code ?? "", code);
    assert.deepEqual([await host.state("W"), (await host.hostView("W")).halt], [before, null]);
  };
  const waiting = await host.state("W");
  await refuses(host.timerFire("W", fires("Wait", 59_999)), /^timer-not-due$/, waiting);
  await refuses(host.timerFire("W", completes("V")), /^wrong-update$/, waiting);
  assert.equal((await host.timerFire("W", fires("Wait", 60_000))).outcome, "committed");
  const running = await host.state("W");
  await refuses(host.effectResult("W", answered("S", { kind: "success", outputs: [text("report", "x".repeat(9_000))] })), /^value-outside-domain$/, running);
  await refuses(host.effectResult("W", answered("S", { kind: "success", outputs: [text("report", "x".repeat(70_000))] })), /^host\.capacity\.stimulus$/, running);
  await refuses(host.effectResult("W", answered("S", twice)), /^malformed-/, running);
  const named = inputUpdateId("effectResult", answered("S", success));
  const taken = await host.effectResult("W", answered("S", success), named);
  assert.equal(taken.outcome, "committed");
  assert.deepEqual(await host.effectResult("W", answered("S", success), named), taken, "a repeat under its content's name gets the first answer");
  assert.equal((await host.effectResult("W", answered("S", success))).code, "unknown-effect");
});

test("a caller is refused the inputs the host schedules itself, which the host's own arrival still makes", async () => {
  const { host, halt } = await arrivalHost(await serviceThenUser());
  const refused = { outcome: "rejected", code: "host-scheduled-input", revision: null };
  assert.deepEqual(await host.effectResult("W", answered("S", success)), refused);
  assert.deepEqual(await host.timerFire("W", fires("S", 5_000)), refused);
  assert.equal(await halt(), null);
  assert.equal((await host.arrive("W", answered("S", success))).outcome, "committed");
});

test("a host arrival on a chain whose caller owns the schedule is the test's own mistake, which throws and changes nothing", async () => {
  const host = createMemoryProcessHost({ taskQueue: "queue" });
  await host.start({ workflowId: "W", program: await serviceThenUser(), config: { ...durable, scheduling: Scheduling.External }, start });
  const before = await host.state("W");
  await assert.rejects(host.arrive("W", answered("S", success)), TypeError);
  assert.deepEqual([await host.state("W"), (await host.hostView("W")).halt], [before, null]);
});

const catches = (id: string, name = "go"): string =>
  `<bpmn:intermediateCatchEvent id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="${name}"/></bpmn:intermediateCatchEvent>`;
/** The population `P` of `host` with `program` deployed, and the start member that puts a chain there. */
async function populated(host: MemoryProcessHost, program: JsonValue) {
  const population = host.createPopulation("P", durable);
  const deployed = await population.registerDeployment({ deploymentRequestId: "d", label: null, digest: "d", program });
  assert.ok("deploymentId" in deployed);
  return { population, member: { population: { population: "P", deploymentId: deployed.deploymentId } } };
}
const broadcast = (commandId: string) => ({ kind: "broadcast", commandId, address: { kind: "named", name: "go" }, variables: [] }) as never;

test("a halted instance gives back the addresses it registered, and another takes their room at the population's bound", async (context) => {
  const program = await wireProgram("signal", ["go", "stop"], [`<bpmn:parallelGateway id="Split"/>`, service("S"), catches("Catch"), catches("V", "stop"),
    flows(["Start", "Split"], ["Split", "S"], ["Split", "Catch"], ["S", "V"], ["V", "End"])].join(""));
  const host = createMemoryProcessHost({ taskQueue: "queue", now: () => 5_000 });
  const { population, member } = await populated(host, program);
  const committed = context.mock.method(MemoryPopulation.prototype, "committed");
  const begin = async (workflowId: string) => {
    assert.equal((await host.start({ workflowId, program, config: durable, start: { ...start, instanceId: workflowId }, ...member })).outcome, "committed");
    return (await host.hostView(workflowId)).halt?.code ?? null;
  };
  assert.equal(await begin("One"), null);
  // Chains of a shard none of the test's own are in hold every address key of the population but the one that One holds.
  const driver = committed.mock.calls[0]!.this as unknown as InstanceType<typeof MemoryPopulation>;
  const used = new Set(["One", "Two", "Three"].map((workflowId) => registryShardOf(workflowId, driver.shards.length)));
  const other = driver.shards.findIndex((_, shard) => !used.has(shard));
  const { registered } = driver.ingress;
  driver.ingress = { ...driver.ingress, registered: driver.shards.map((_, shard) =>
    shard === other ? { count: 1, keys: 65_535, version: 1 } : registered[shard] ?? { count: 0, keys: 0, version: 0 }) };
  assert.equal(await begin("Two"), "host.population.addressKeyCapacity");
  assert.equal((await host.arrive("One", { ...answered("S", success) as Record<string, JsonValue>, occurrence: { processInstanceId: "One", elementId: "S", activation: 1 } })).outcome, "committed");
  assert.equal((await host.hostView("One")).halt?.code, "host.population.addressKeyCapacity", "there is no room for its second address");
  assert.equal(await begin("Three"), null);
  assert.deepEqual((await population.command("broadcast", broadcast("b")) as unknown as { resolution: JsonValue }).resolution,
    { kind: "fanOut", entries: [{ kind: "delivered", target: { processInstanceId: "Three", elementId: "Catch", activation: 1 } }] });
});

test("a broadcast while the clock reads less than a receiver's own time reaches it at that time", async () => {
  const { receiver } = await handoffPrograms();
  const clock = { now: 5_000 };
  const host = createMemoryProcessHost({ taskQueue: "q", now: () => clock.now });
  const { population, member } = await populated(host, receiver);
  assert.equal((await host.start({ workflowId: "W", program: receiver, config: durable, start, ...member })).outcome, "committed");
  clock.now = 4_999;
  const { resolution } = await population.command("broadcast", broadcast("b")) as unknown as { resolution: JsonValue };
  assert.deepEqual(resolution, { kind: "fanOut", entries: [{ kind: "delivered", target: { processInstanceId: "I", elementId: "Catch", activation: 1 } }] });
  assert.equal((await host.observation("W") as { readonly logicalTimeMs: number }).logicalTimeMs, 5_000);
});

test("an input whose Signal another instance answers before the caller resumes is answered the same when it is sent again", async () => {
  const throws = (name: string): string =>
    `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="${name}"/></bpmn:intermediateThrowEvent>`;
  const asking = await wireProgram("signal", ["go", "back"], [`<bpmn:parallelGateway id="Split"/>`, user("U"), user("V"), catches("Catch", "back"), `<bpmn:endEvent id="E2"/>`,
    throws("go"), flows(["Start", "Split"], ["Split", "U"], ["U", "Throw"], ["Throw", "End"], ["Split", "Catch"], ["Catch", "V"], ["V", "E2"])].join(""));
  const answering = await wireProgram("signal", ["go", "back"], [catches("Catch"), throws("back"), flows(["Start", "Catch"], ["Catch", "Throw"], ["Throw", "End"])].join(""));
  const host = createMemoryProcessHost({ taskQueue: "q", now: () => 5_000 });
  const { member } = await populated(host, asking);
  for (const [workflowId, program, instanceId] of [["Answering", answering, "A"], ["W", asking, "I"]] as const) {
    assert.equal((await host.start({ workflowId, program, config: durable, start: { ...start, instanceId }, ...member })).outcome, "committed");
  }
  const named = inputUpdateId("command", completes("U"));
  const first = await host.command("W", completes("U"), named);
  assert.equal(first.outcome, "committed");
  assert.ok((await host.hostView("W")).revision > first.revision!, "the answer reached the instance before the caller resumed");
  assert.deepEqual(await host.command("W", completes("U"), named), first);
});

test("two populations of one host that derive the same kernel instance identity start two chains", async () => {
  const read = await readKernelProgram({
    bytes: await readFile(new URL("../../../scenarios/timer-start-event/process.bpmn", import.meta.url)),
    overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576, parserDeadlineMs: 1_000 },
  }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  const program = JSON.parse(JSON.stringify(read.program)) as JsonValue;
  // Each deployment registers at 5 s, so its PT1S occurrence is due at 6 s, when both fire.
  let now = 5_000;
  const host = createMemoryProcessHost({ taskQueue: "q", now: () => now });
  const firing = { commandId: "fire", deploymentId: 1, startEvent: "TimerStart_PT1S", dueMs: 6_000 };
  const chains: string[] = [];
  for (const name of ["first", "second"]) {
    now = 5_000;
    const population = host.createPopulation(name, durable);
    const deployed = await population.registerDeployment({ deploymentRequestId: "d", label: null, digest: "digest", program });
    assert.ok("deploymentId" in deployed && deployed.deploymentId === 1);
    now = 6_000;
    const answer = await population.command("timerStart", firing) as { resolution: JsonValue };
    // Both populations' kernels name the instance alike: the identity is unique only within a population.
    assert.deepEqual(answer.resolution, {
      kind: "fanOut",
      entries: [{ kind: "started", instanceId: "timer:1:1:15:TimerStart_PT1S:6000", deploymentId: 1, version: 1, startEvent: "TimerStart_PT1S" }],
    });
    chains.push(processInstanceWorkflowId(name, "timer:1:1:15:TimerStart_PT1S:6000"));
  }
  assert.notEqual(chains[0], chains[1]);
  for (const chain of chains) {
    assert.equal((await host.describe(chain))?.chain, ChainState.Running, "each population started the instance under its own chain");
  }
});

test("a population lists its registered deployments in deploy order with their programs, never a refused request", async () => {
  const read = async (body: string): Promise<JsonValue> => {
    const result = await readKernelProgram({
      bytes: new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions
        xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">${body}</bpmn:definitions>`),
      overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576, parserDeadlineMs: 1_000 },
    }, kernelProfileOptions([]));
    if (result.kind !== "read") throw new Error(`reader refused ${result.code}`);
    return JSON.parse(JSON.stringify(result.program)) as JsonValue;
  };
  const tasks = await userTaskProgram();
  // Kernel admission refuses a Call nothing carries; the refused request still takes deploy ordinal 2.
  const refused = await read(`<bpmn:process id="Caller" isExecutable="true"><bpmn:startEvent id="S"/>
    <bpmn:callActivity id="Call" calledElement="Nowhere"/><bpmn:endEvent id="E"/><bpmn:sequenceFlow id="f" sourceRef="S" targetRef="Call"/>
    <bpmn:sequenceFlow id="g" sourceRef="Call" targetRef="E"/></bpmn:process>`);
  const population = createMemoryProcessHost({ taskQueue: "q" }).createPopulation("listed", durable);
  assert.deepEqual(await population.deployments(), []);
  assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "a", label: null, digest: "a", program: tasks }));
  assert.deepEqual(await population.registerDeployment({ deploymentRequestId: "b", label: null, digest: "b", program: refused }),
    { refused: "work.call.calledProcessMissing", earlier: { refused: "work.call.calledProcessMissing" } }, "its record holds the refusal");
  assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "c", label: { of: "c" }, digest: "c", program: tasks }));
  assert.deepEqual(await population.deployments(), [{ deploymentId: 1, program: tasks }, { deploymentId: 3, program: tasks }]);
  assert.deepEqual(await population.deploymentIds(), [1, 3]);
  assert.deepEqual((await population.labelled(3))?.label, { of: "c" });
  assert.equal(await population.labelled(2), null);
});

// A caller's start names the deployment it is of, which its population may never have registered: the chain runs its own program.
test("a population reaches a chain whose start names a deployment that the population does not hold", async () => {
  const { receiver } = await handoffPrograms();
  const host = createMemoryProcessHost({ taskQueue: "q", now: () => 5_000 });
  const population = host.createPopulation("P", durable);
  assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "d", label: null, digest: "d", program: receiver }));
  assert.equal((await host.start({ workflowId: "W", program: receiver, config: durable, start, population: { population: "P", deploymentId: 99 } })).outcome, "committed");
  const answer = await population.command("broadcast", { kind: "broadcast", commandId: "b", address: { kind: "named", name: "go" }, variables: [] } as never);
  assert.deepEqual((answer as { resolution: JsonValue }).resolution,
    { kind: "fanOut", entries: [{ kind: "delivered", target: { processInstanceId: "I", elementId: "Catch", activation: 1 } }] });
});
