/**
 * A Signal broadcast and a Conditional start evaluation from outside any process: every receiver found answers with its
 * own outcome, one that fails undoes no other, and the answer's order tells nothing about who was reached first. A
 * repeated command identifier answers the recorded result and reaches nobody again; other content under it, or another
 * kind of command, is an identity conflict.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionStartStatus,
  EngineOpenWorkStatus,
  EnginePopulationCommandStatus,
  EnginePopulationResolutionKind,
  EnginePopulationResultStatus,
  broadcastEngineSignal,
  engineSignalContentSha256,
  compileBpmnDefinition,
  engineDefinitionNotDeployedCode,
  engineProcessLocatorForCanonicalProcess,
  evaluateEngineStartConditions,
  observeEnginePopulationResult,
  observeOpenWork,
  startBpmnDefinitionVersion,
  type EngineConditionEvaluationRequest,
  type EngineDefinitionIdentity,
  type EngineFanOutEntry,
  type EnginePopulationCommandAnswer,
  type EngineProfile,
  type EngineSignalBroadcastRequest,
  type EngineValue,
  type JsonValue,
} from "@bpmn-lean/engine-api";
import { EarlierUnreadError, NotTakenError, type CommandAnswer } from "@bpmn-lean/temporal-host/host";

import { cibProfile, deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation, type TestHost } from "./support.ts";

const cib = await cibProfile();

type Model = Readonly<{ path: string; processId: string; version: number; profile: EngineProfile }>;
const model = (path: string, processId: string, version = 1, profile = cib): Model => ({ path: `open-rows/${path}.bpmn`, processId, version, profile });
const till = model("signal-broadcast-population/shift-awaiting", "Process_ShiftTill");
const audit = model("signal-broadcast-population/failing-shift-catch", "Process_ShiftCatchAudit");
const shiftStarts = model("signal-start-compositions/shift-signals", "Process_ShiftSignals");
const standardStarts = model("signal-start-compositions/duplicate-signal-starts", "Process_DuplicateShift", 1, standardProfile);
const largeOrder = model("conditional-start-compositions/large-order", "Process_LargeOrder");
const largeOrder2 = model("conditional-start-population/large-order-v2", "Process_LargeOrder", 2);
const routed = model("conditional-start-compositions/routed-orders", "Process_RoutedOrders");
const failingOrder = model("conditional-start-population/failing-large-order", "Process_LargeOrderAudit");

const integer = (value: number) => ({ kind: "integer", value }) as const;
const yes = { kind: "boolean", value: true } as const;

async function stored(selected: Model) {
  const bytes = await scenarioBytes(selected.path);
  return { bytes, sourceId: selected.path, expectedSha256: await sha256(bytes), profile: selected.profile,
    expectedProcessId: selected.processId, version: selected.version, limits };
}

async function hosting(...models: readonly Model[]): Promise<TestHost> {
  const host = testHost();
  for (const selected of models) await deployed({ host, ...await stored(selected) });
  return host;
}

async function start(host: TestHost, selected: Model, processInstanceId: string): Promise<void> {
  const started = await startBpmnDefinitionVersion({ host, ...await stored(selected), processInstanceId, initialVariables: [] });
  assert.equal(started.status, EngineDefinitionStartStatus.Started);
}

async function identity(selected: Model): Promise<EngineDefinitionIdentity> {
  const { bytes, sourceId, profile } = await stored(selected);
  const compiled = await compileBpmnDefinition({ bytes, sourceId, profile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error(`not admitted: ${compiled.diagnostics[0].code}`);
  return { ...compiled.definition, ref: { ...compiled.definition.ref, version: selected.version } };
}

const tasksOf = async (host: TestHost, processInstanceId: string): Promise<readonly string[]> => {
  const work = await observeOpenWork({ host, hostingProcessInstanceId: processInstanceId,
    locator: engineProcessLocatorForCanonicalProcess(testPopulation, processInstanceId) });
  return work.status === EngineOpenWorkStatus.Open ? work.openUserTasks.map((task) => task.id.elementId) : [work.status];
};

const shiftClosed = (host: TestHost, overrides: Partial<EngineSignalBroadcastRequest> = {}): EngineSignalBroadcastRequest =>
  ({ host, commandId: "broadcast-1", signal: { kind: "name", name: "shift-closed" }, variables: [], ...overrides });

const evaluation = (host: TestHost, overrides: Partial<EngineConditionEvaluationRequest> = {}): EngineConditionEvaluationRequest =>
  ({ host, commandId: "evaluation-1", definition: null, variables: [{ name: "amount", value: integer(2_500) }], businessKey: null, ...overrides });

function fanOut(answer: EnginePopulationCommandAnswer): readonly EngineFanOutEntry[] {
  if (answer.status !== EnginePopulationCommandStatus.Resolved) throw new Error(JSON.stringify(answer));
  const { resolution } = answer.result;
  if (resolution.kind !== EnginePopulationResolutionKind.FanOut) throw new Error(JSON.stringify(resolution));
  return resolution.entries;
}

/** What each entry says of whom, sorted for reading. */
const told = (answer: EnginePopulationCommandAnswer): readonly string[] => fanOut(answer).map((entry) => {
  switch (entry.kind) {
    case "delivered":
    case "skipped":
      return `${entry.kind} ${entry.occurrence.processInstanceId}/${entry.occurrence.elementId}`;
    case "started":
      return `started ${String(entry.deploymentId)}/${entry.startEventId}`;
    case "failed":
      return `failed ${entry.receiver.kind === "start" ? entry.receiver.startEventId : entry.receiver.occurrence.processInstanceId}: ${entry.outcome} ${entry.code}`;
  }
}).sort();

const rejectedAs = (answer: EnginePopulationCommandAnswer): unknown =>
  answer.status === EnginePopulationCommandStatus.Resolved && answer.result.resolution;

test("a broadcast reaches every waiting instance and start of its Signal, and an instance that fails undoes no other", async () => {
  const host = await hosting(till, audit, shiftStarts);
  await start(host, audit, "a-fails");
  await start(host, till, "b-waits");
  await start(host, till, "c-waits");
  const answer = await broadcastEngineSignal(shiftClosed(host));
  const entries = fanOut(answer);
  assert.deepEqual(told(answer).map((entry) => entry.replace(/: .*/u, "")), [
    "delivered b-waits/CatchShiftClosed", "delivered c-waits/CatchShiftClosed", "failed a-fails", "started 3/StartShiftClosed",
  ]);
  assert.deepEqual([await tasksOf(host, "b-waits"), await tasksOf(host, "c-waits"), await tasksOf(host, "a-fails")],
    [["ReconcileTill"], ["ReconcileTill"], []]);
  const started = entries.find((entry) => entry.kind === "started");
  assert.equal(started?.kind === "started" && started.locator,
    engineProcessLocatorForCanonicalProcess(testPopulation, started?.kind === "started" ? started.processInstanceId : ""));
});

// Who came first is the engine's own choice (CIB-INT-0030), so no caller may build on it.
test("the answer is the same in whatever order the population reached its receivers", async () => {
  const host = await hosting(till, shiftStarts);
  await start(host, till, "a-waits");
  await start(host, till, "b-waits");
  const answer = await broadcastEngineSignal(shiftClosed(host));
  assert.equal(fanOut(answer).length, 3);
  const reversing: TestHost = { ...host, population: { ...host.population, command: async (kind, command) => {
    const reached = await host.population.command(kind, command) as CommandAnswer;
    const { entries, ...resolution } = reached.resolution as unknown as Readonly<{ entries: readonly JsonValue[] }>;
    return { ...reached, ordinal: 1, resolution: { ...resolution, entries: entries.toReversed() } };
  } } };
  assert.deepEqual(await broadcastEngineSignal(shiftClosed(reversing)), answer);
});

test("a repeat reaches nobody again; other content or another kind of command under the identifier is a conflict", async () => {
  const host = await hosting(till, shiftStarts, largeOrder);
  await start(host, till, "first");
  const answer = await broadcastEngineSignal(shiftClosed(host));
  assert.deepEqual(told(answer), ["delivered first/CatchShiftClosed", "started 2/StartShiftClosed"]);
  await start(host, till, "later");
  const repeated = await broadcastEngineSignal(shiftClosed(host));
  assert.deepEqual(repeated.status === EnginePopulationCommandStatus.Resolved && { ...repeated.result, ingressOrdinal: 1 },
    answer.status === EnginePopulationCommandStatus.Resolved && answer.result);
  assert.deepEqual(await tasksOf(host, "later"), [], "the wait opened since is not reached by the repeat");
  assert.deepEqual(await observeEnginePopulationResult({ host, commandId: "broadcast-1" }),
    { status: EnginePopulationResultStatus.Settled, result: answer.status === EnginePopulationCommandStatus.Resolved ? answer.result : null });
  const conflict = { status: EnginePopulationCommandStatus.IdentityConflict };
  assert.deepEqual(await broadcastEngineSignal(shiftClosed(host, { signal: { kind: "name", name: "shift-opened" } })), conflict);
  assert.deepEqual(await evaluateEngineStartConditions(evaluation(host, { commandId: "broadcast-1" })), conflict);
  assert.deepEqual(told(await broadcastEngineSignal(shiftClosed(host, { commandId: "broadcast-2" }))),
    ["delivered later/CatchShiftClosed", "started 2/StartShiftClosed"]);
});

test("the digest of a broadcast reads back its own answer, and no other content's", async () => {
  const host = await hosting(till);
  await start(host, till, "a-waits");
  const { host: _, ...broadcast } = shiftClosed(host, { variables: [{ name: "amount", value: integer(1) }] });
  await broadcastEngineSignal({ host, ...broadcast });
  const observed = async (over: Partial<typeof broadcast>) =>
    (await observeEnginePopulationResult({ host, commandId: "broadcast-1", contentSha256: engineSignalContentSha256({ ...broadcast, ...over }) })).status;
  assert.equal(await observed({}), EnginePopulationResultStatus.Settled);
  assert.equal(await observed({ variables: [] }), EnginePopulationResultStatus.OtherContent);
  assert.equal(await observed({ signal: { kind: "name", name: "shift-opened" } }), EnginePopulationResultStatus.OtherContent);
});

test("a Signal nobody waits for is answered without entries, and one without a name is no request", async () => {
  const host = await hosting(till);
  assert.deepEqual(told(await broadcastEngineSignal(shiftClosed(host))), []);
  await assert.rejects(broadcastEngineSignal(shiftClosed(host, { signal: { kind: "name", name: "" } })), TypeError);
  await assert.rejects(broadcastEngineSignal(shiftClosed(host, { commandId: "" })), TypeError);
});

test("under the standard profile a Signal is addressed by its identifier and namespace and carries no variables", async () => {
  const host = await hosting(standardStarts);
  const signal = { kind: "identifier", id: "Signal_ShiftOpened",
    namespace: "urn:bpmn-lean:scenarios:signal-start-compositions:duplicate-signal-starts" } as const;
  assert.deepEqual(rejectedAs(await broadcastEngineSignal(shiftClosed(host, { commandId: "with-data", signal, variables: [{ name: "amount", value: integer(1) }] }))),
    { kind: EnginePopulationResolutionKind.Rejected, code: "broadcast-variables-not-admitted" });
  assert.deepEqual(told(await broadcastEngineSignal(shiftClosed(host, { commandId: "elsewhere", signal: { ...signal, namespace: null } }))), []);
  assert.deepEqual(told(await broadcastEngineSignal(shiftClosed(host, { signal }))), ["started 1/StartShiftOpenedBack", "started 1/StartShiftOpenedFront"]);
});

test("an evaluation starts an instance at every Conditional start that holds, and a start that fails undoes no other", async () => {
  const host = await hosting(failingOrder, routed);
  const answer = await evaluateEngineStartConditions(evaluation(host, {
    variables: [{ name: "amount", value: integer(2_500) }, { name: "urgent", value: yes }], businessKey: "ORD-7" }));
  assert.deepEqual(told(answer).map((entry) => entry.replace(/: .*/u, "")),
    ["failed StartLargeOrder", "started 2/StartLargeOrder", "started 2/StartUrgentOrder"]);
  assert.deepEqual(told(await evaluateEngineStartConditions(evaluation(host, {
    commandId: "evaluation-2", definition: { kind: "currentVersion", definitionKey: routed.processId }, variables: [{ name: "amount", value: integer(10) }],
  }))), [], "a condition that does not hold gives no entry");
});

test("an evaluation reaches the current version of a key, or the one version it names", async () => {
  const host = await hosting(largeOrder, largeOrder2);
  const amount = [{ name: "amount", value: integer(700) }];
  assert.deepEqual(told(await evaluateEngineStartConditions(evaluation(host, { variables: amount }))), ["started 2/StartLargeOrder"]);
  assert.deepEqual(told(await evaluateEngineStartConditions(evaluation(host, {
    commandId: "old", variables: amount, definition: { kind: "version", definition: await identity(largeOrder) } }))), []);
  assert.deepEqual(told(await evaluateEngineStartConditions(evaluation(host, {
    commandId: "old-large", definition: { kind: "version", definition: await identity(largeOrder) } }))), ["started 1/StartLargeOrder"]);
});

test("an evaluation without a Conditional start in scope, of an unknown key or of an undeployed version starts nothing", async () => {
  const host = await hosting(till);
  const rejected = (code: string) => ({ kind: EnginePopulationResolutionKind.Rejected, code });
  assert.deepEqual(rejectedAs(await evaluateEngineStartConditions(evaluation(host))), rejected("no-conditional-start"));
  assert.deepEqual(rejectedAs(await evaluateEngineStartConditions(evaluation(host, {
    commandId: "unknown-key", definition: { kind: "currentVersion", definitionKey: "Process_Unknown" } }))), rejected(engineDefinitionNotDeployedCode));
  assert.deepEqual(await evaluateEngineStartConditions(evaluation(host, {
    commandId: "undeployed", definition: { kind: "version", definition: await identity(largeOrder) } })), {
    status: EnginePopulationCommandStatus.Refused,
    failure: { code: engineDefinitionNotDeployedCode, evidence: "No population registration holds the definition version." },
  });
  assert.deepEqual(await observeEnginePopulationResult({ host, commandId: "undeployed" }), { status: EnginePopulationResultStatus.Unknown });
});

test("both entries send the content they were called with, whatever becomes of the caller's objects", async () => {
  const host = await hosting(largeOrder);
  const variables = [{ name: "amount", value: integer(2_500) as EngineValue }];
  const definition = { kind: "version" as const, definition: await identity(largeOrder) };
  const sent = { ...evaluation(host, { definition }), variables };
  const answer = evaluateEngineStartConditions(sent);
  variables[0]!.value = integer(1);
  Object.assign(sent, { host: testHost(), commandId: "other", businessKey: "other" });
  assert.deepEqual(told(await answer), ["started 1/StartLargeOrder"]);
  assert.equal((await observeEnginePopulationResult({ host, commandId: "evaluation-1" })).status, EnginePopulationResultStatus.Settled);
});

test("a sending the population did not take is told by its code, and an outcome nobody knows is thrown", async () => {
  const host = await hosting(till, largeOrder);
  const code = "host.population.queueFull";
  const answering = (command: TestHost["population"]["command"]): TestHost => ({ ...host, population: { ...host.population, command } });
  const full = answering(() => Promise.reject(new NotTakenError(code)));
  const notTaken = { status: EnginePopulationCommandStatus.NotTaken, code };
  assert.deepEqual(await broadcastEngineSignal(shiftClosed(full)), notTaken);
  assert.deepEqual(await evaluateEngineStartConditions(evaluation(full)), notTaken);
  const unread = new EarlierUnreadError(code, new Error("no Worker answers"));
  const unknowing = answering(() => Promise.reject(unread));
  await assert.rejects(broadcastEngineSignal(shiftClosed(unknowing)), (error: unknown) => error === unread);
  await assert.rejects(evaluateEngineStartConditions(evaluation(unknowing)), (error: unknown) => error === unread);
  const unreadable = { kind: "date", value: "2026-11-14" } as unknown as EngineValue;
  for (const answer of [await broadcastEngineSignal(shiftClosed(host, { variables: [{ name: "day", value: unreadable }] })),
    await evaluateEngineStartConditions(evaluation(host, { variables: [{ name: "day", value: unreadable }] }))]) {
    assert.match(answer.status === EnginePopulationCommandStatus.Refused ? answer.failure.code : answer.status, /^malformed-command: /u);
  }
});

test("a number no value can hold refuses a command to several receivers before any is reached, and the corrected one takes the identifier", async () => {
  const host = await hosting(till, shiftStarts, largeOrder, routed);
  await start(host, till, "a-waits");
  await start(host, till, "b-waits");
  const negativeZero = [{ name: "amount", value: { kind: "double", bits: "9223372036854775808" } as unknown as EngineValue }];
  const refused = async (sent: Promise<EnginePopulationCommandAnswer>): Promise<void> => {
    const answer = await sent;
    assert.match(answer.status === EnginePopulationCommandStatus.Refused ? answer.failure.code : answer.status,
      /^malformed-command: .*codec\.valueOutsideDomain: .*cannot be represented; sending it again fails again/u);
  };
  const result = (commandId: string) => observeEnginePopulationResult({ host, commandId });
  const unknown = { status: EnginePopulationResultStatus.Unknown };
  // Many receivers, none, and Conditional starts that hold and do not hold.
  await refused(broadcastEngineSignal(shiftClosed(host, { variables: negativeZero })));
  await refused(broadcastEngineSignal(shiftClosed(host, { commandId: "to-nobody", signal: { kind: "name", name: "unheard" }, variables: negativeZero })));
  await refused(evaluateEngineStartConditions(evaluation(host, { variables: negativeZero })));
  assert.deepEqual([await result("broadcast-1"), await result("to-nobody"), await result("evaluation-1")], [unknown, unknown, unknown]);
  assert.deepEqual([await tasksOf(host, "a-waits"), await tasksOf(host, "b-waits")], [[], []]);
  assert.equal(told(await broadcastEngineSignal(shiftClosed(host))).length, 3);
  assert.equal(told(await evaluateEngineStartConditions(evaluation(host))).length, 2);
  // Under an identifier with a result the refusal names none, and the result stays.
  const settled = await result("broadcast-1");
  assert.equal(settled.status, EnginePopulationResultStatus.Settled);
  await refused(broadcastEngineSignal(shiftClosed(host, { variables: negativeZero })));
  assert.deepEqual(await result("broadcast-1"), settled);
});

test("a value nested deeper than the kernel decodes is refused before anything is sent, and leaves the identifier free", async () => {
  const host = await hosting(largeOrder);
  const deep = [{ name: "amount", value: Array.from({ length: 5_000 }).reduce<EngineValue>((inner) => ({ kind: "list", value: [inner] }), { kind: "null" }) }];
  await assert.rejects(broadcastEngineSignal(shiftClosed(host, { variables: deep })), /^TypeError: variables nests too many levels/u);
  await assert.rejects(evaluateEngineStartConditions(evaluation(host, { variables: deep })), /^TypeError: variables nests too many levels/u);
  assert.deepEqual(fanOut(await broadcastEngineSignal(shiftClosed(host))), []);
  assert.equal(fanOut(await evaluateEngineStartConditions(evaluation(host))).length, 1);
});
