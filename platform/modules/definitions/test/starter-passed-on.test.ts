/**
 * Whoever starts an instance stands in the variable that the model names with `camunda:initiator` (CIB-EXT-0062), by a start by hand and by a
 * Message start. The engine runs in process behind the real gateways. A start that was accepted before the name went along keeps its intent,
 * so it is sent, found and repeated as it was accepted.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  BpmnDefinitionMessageStartGateway,
  DefinitionStartDescriptionStatus,
  DefinitionStartReadinessStatus,
  messageStartPublicationCommandId,
  messageStartPublicationProcessInstanceId,
  messageStartPublicationWorkflowId,
} from "@bpmn-lean/platform-engine-gateway";
import type { DefinitionMessageStartHost, DefinitionVersionStarter } from "@bpmn-lean/platform-engine-gateway";
import {
  ConfirmedProcessInstancePublicationService,
  DefinitionStartService,
  DefinitionStartUndecidedError,
  InMemoryConfirmedProcessInstanceRepository,
  MessageStartPublicationConflictError,
  MessageStartPublicationService,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlDirectStartRecoveryStep,
  PostgresqlMessageStartRecoveryStep,
  SqliteMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";

import { decisionPlatform, text } from "./support/decision-file-platform.ts";
import { recoveryRuntime, rowRuntime, workerPass } from "./support/local-recovery-runtime.ts";

const instanceId = "the instance";
const noTrigger = "", timer = `<timerEventDefinition id="TD"><timeDuration>PT1H</timeDuration></timerEventDefinition>`;
const message = `<messageEventDefinition id="MD" messageRef="M"/>`;

const request = (trigger: string): Uint8Array => text(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t"><message id="M" name="order"/>
<process id="Request" isExecutable="true"><startEvent id="S" camunda:initiator="starter">${trigger}</startEvent><sequenceFlow id="F1" sourceRef="S" targetRef="T"/>
<userTask id="T" camunda:candidateGroups="reviewers"/><sequenceFlow id="F2" sourceRef="T" targetRef="E"/><endEvent id="E"/></process></definitions>`);

/** One engine with the model deployed, and any number of platforms over it, each with the rows its database holds. */
async function world(trigger: string) {
  const { host, engine, context, artifacts, definitions, deploy } = decisionPlatform();
  const deployed = await deploy(request(trigger), []);
  assert.equal(deployed.status, "deployed", JSON.stringify(deployed));
  const chains = async () => (await host.processes.instancesSince("decision-files", null, null)).chains;
  return {
    host, engine, context, artifacts, definitions, messageStart: deployed.definition!.startCapabilities.messageStarts[0],
    /** The starter's variable in each instance of the engine, `null` where it is empty. */
    starters: async () => await Promise.all((await chains()).map(async ({ workflowId }) => {
      const { variables } = await host.processes.observation(workflowId) as unknown as Readonly<{ variables: readonly Readonly<{ name: string; value: Readonly<{ value?: unknown }> }>[] }>;
      return variables.find(({ name }) => name === "starter")?.value.value ?? null;
    })),
  };
}
type World = Awaited<ReturnType<typeof world>>;

const confirmedIn = (rows: InMemoryConfirmedProcessInstanceRepository) => new ConfirmedProcessInstancePublicationService({
  reportFailure: () => undefined, repository: rows,
  operate: { recordConfirmedProcessInstance: async () => undefined }, work: { recordConfirmedProcessInstance: async () => undefined },
});

/** With `dies` the server dies between the row and the dispatch, so only the row tells what to start. */
class Rows extends InMemoryConfirmedProcessInstanceRepository {
  dies = false;
  override async reserveDirect(...reservation: Parameters<InMemoryConfirmedProcessInstanceRepository["reserveDirect"]>) {
    const reserved = await super.reserveDirect(...reservation);
    if (this.dies) throw new Error("the server died");
    return reserved;
  }
}

/** A platform of the version that `earlier` is did not hand the name on. `answers` stand in place of the engine's own. */
function platform({ engine, artifacts, definitions }: World, rows = new Rows(), earlier = false, answers: Partial<DefinitionVersionStarter> = {}) {
  const asBefore = <R extends Readonly<{ starter?: string | null }>>(asked: R): R => earlier ? { ...asked, starter: null } : asked;
  const starter: DefinitionVersionStarter = {
    prepareDefinitionVersion: async (asked) => await engine.prepareDefinitionVersion(asBefore(asked)),
    readyDefinitionVersionStart: async (asked) => await engine.readyDefinitionVersionStart(asBefore(asked)),
    describeDefinitionVersionStart: async (asked) => await engine.describeDefinitionVersionStart(asked),
    startDefinitionVersion: async () => assert.fail("starts only what is ready"),
    ...answers,
  };
  const confirmed = confirmedIn(rows);
  const starts = new DefinitionStartService(starter, artifacts, definitions, () => instanceId, confirmed);
  return {
    rows, starts, confirmed,
    row: async () => await rows.get(instanceId),
    start: async (person: string | null, own?: string) => await starts.start({ processId: "Request", version: 1, startId: "start" },
      { initialVariables: own === undefined ? [] : [{ name: "starter", value: { kind: "string", value: own } }] }, person),
  };
}

const outcome = (answer: Readonly<{ status: string; created?: boolean; contentCompared?: boolean; held?: unknown }>) =>
  answer.status === "started" ? [answer.status, answer.created, answer.contentCompared] : [answer.status, answer.held];

for (const [begins, trigger] of [["by hand", noTrigger], ["by hand beside its Timer", timer]] as const) {
  test(`a process that is started ${begins} knows who started it, and nobody where that is not known`, async () => {
    for (const person of ["anna", null]) {
      const one = await world(trigger);
      assert.deepEqual(outcome(await platform(one).start(person)), ["started", true, true]);
      assert.deepEqual(await one.starters(), [person]);
    }
  });
}

test("a start that says itself who started it is refused with what to do, stores nothing, and goes without that value", async () => {
  const one = await world(noTrigger);
  const { start, row } = platform(one);
  const refused = await start("anna", "ben");
  assert(refused.status === "rejected");
  assert.deepEqual(refused.failure, { code: "startStarterGiven", evidence: "This process records who started it in `starter`. Leave this value out." });
  assert.deepEqual([await row(), await one.starters()], [null, []]);
  assert.deepEqual(outcome(await start("anna")), ["started", true, true]);
  assert.deepEqual(await one.starters(), ["anna"]);
});

test("a start whose caller is not known keeps the value that it gives to the variable", async () => {
  const one = await world(noTrigger);
  assert.deepEqual(outcome(await platform(one).start(null, "ben")), ["started", true, true]);
  assert.deepEqual(await one.starters(), ["ben"]);
});

for (const own of [undefined, "ben"]) {
  const which = own === undefined ? "a start" : "a start with its own value for the starter,";
  for (const sender of ["its repeat", "the next platform", "the recovery Worker"] as const) {
    test(`${which} stored before the name went along is sent by ${sender} as it was accepted`, async () => {
      const one = await world(noTrigger);
      const before = platform(one, undefined, true);
      before.rows.dies = true;
      await assert.rejects(before.start("anna", own), /the server died/u);
      before.rows.dies = false;
      assert.deepEqual([(await before.row())?.state, (await before.row())?.starter], ["reserved", { person: "anna" }]);
      const later = platform(one, before.rows);
      if (sender === "its repeat") assert.deepEqual(outcome(await later.start("anna", own)), ["started", true, true]);
      else if (sender === "the next platform") await later.starts.reconcileProcessInstance(instanceId);
      else {
        const runtime = recoveryRuntime(before.rows);
        await workerPass(new PostgresqlDirectStartRecoveryStep({ runtime, host: later.starts.directStartRecoveryHost() }), runtime, instanceId, PostgresqlDefinitionsRecoveryStepKind.Complete);
      }
      assert.deepEqual([(await later.row())?.state, await one.starters()], ["confirmed", [own ?? null]]);
      assert.deepEqual(outcome(await later.start("anna", own)), ["started", false, true]);
    });
  }

  test(`${which} accepted before the name went along is found again after its row was lost`, async () => {
    const one = await world(noTrigger);
    const before = platform(one, undefined, true);
    await before.start("anna", own);
    const { instance, locator, intent } = (await before.row())!;
    const lost = platform(one);
    assert.equal((await lost.start("anna", own)).status, "started");
    assert.equal((await one.starters()).length, 1);
    assert.equal((await lost.row())?.starter, undefined, "whoever asks proves only that it is the same start");
    assert.equal((await platform(one).start("anna", "carl")).status, "rejected", "the engine holds another start there");
    const found = platform(one);
    await found.confirmed.takeUp({ instance, locator }, intent, false);
    assert.deepEqual(outcome(await found.start("carl", own)), ["started", false, true], "nothing tells whose it is");
    assert.deepEqual(await one.starters(), [own ?? null]);
  });
}

// The name stands in the intent, so only its person can ask for this start, and the row knows them again.
test("after its row was lost a start with a name is its person's alone, also once they asked again", async () => {
  const one = await world(noTrigger);
  const first = platform(one);
  await first.start("anna");
  const { instance, locator, intent } = (await first.row())!;
  for (const before of ["nothing is stored", "it was taken up", "another person asked"]) {
    const restored = platform(one);
    if (before === "it was taken up") await restored.confirmed.takeUp({ instance, locator }, intent, false);
    if (before !== "nothing is stored") assert.deepEqual(outcome(await restored.start("carl")), ["conflict", "otherStart"]);
    assert.deepEqual(outcome(await restored.start("anna")), ["started", before === "nothing is stored", true]);
    assert.deepEqual((await restored.row())?.starter, { person: "anna" }, before);
    assert.deepEqual(outcome(await restored.start("carl")), ["conflict", "otherPerson"], before);
    assert.deepEqual(outcome(await restored.start("anna")), ["started", false, true]);
  }
  assert.deepEqual(await one.starters(), ["anna"]);
});

test("a start that gives its starter's name as its own value is not the start of the person whom the platform named", async () => {
  const one = await world(noTrigger);
  const first = platform(one);
  await first.start("anna");
  const { instance, locator, intent } = (await first.row())!;
  for (const isTakenUp of [false, true]) {
    for (const person of ["carl", null]) {
      const restored = platform(one);
      if (isTakenUp) await restored.confirmed.takeUp({ instance, locator }, intent, false);
      const answer = await restored.start(person, "anna");
      if (person !== null && !isTakenUp) assert.equal(answer.status === "rejected" && answer.failure.code, "startStarterGiven");
      else assert.deepEqual(outcome(answer), ["conflict", "otherStart"]);
      assert.equal((await restored.start("anna")).status, "started");
      assert.deepEqual((await restored.row())?.starter, { person: "anna" });
    }
  }
  assert.deepEqual(await one.starters(), ["anna"]);
});

test("the person whom a program named as its own value before the name went along does not get the program's instance", async () => {
  const one = await world(noTrigger);
  await platform(one, undefined, true).start("portal", "anna");
  const restored = platform(one);
  assert.deepEqual(outcome(await restored.start("anna")), ["conflict", "otherStart"]);
  assert.equal((await restored.start("portal", "anna")).status, "started");
  assert.equal((await restored.row())?.starter, undefined, "nothing tells whose it is");
  assert.deepEqual(await one.starters(), ["anna"]);
});

test("where the engine cannot compare the start data any more, another person is told of the instance as not compared, until its starter asked again", async () => {
  const one = await world(noTrigger);
  const first = platform(one);
  await first.start("anna");
  const { instance, locator, intent } = (await first.row())!;
  const later = platform(one, undefined, false, {
    readyDefinitionVersionStart: async () => ({ status: DefinitionStartReadinessStatus.Rejected, failure: { code: "definitionProgramChanged", evidence: "another program" } }),
  });
  await later.confirmed.takeUp({ instance, locator }, intent, false);
  assert.deepEqual([outcome(await later.start("carl")), (await later.row())?.starter], [["started", false, false], undefined]);
  assert.deepEqual([outcome(await later.start("anna")), (await later.row())?.starter], [["started", false, true], { person: "anna" }]);
  assert.deepEqual(outcome(await later.start("carl")), ["conflict", "otherPerson"]);
});

test("a start with its own value for the starter stays open where the engine does not tell whether it holds it, and stores nothing", async () => {
  const one = await world(noTrigger);
  const { start, row } = platform(one, undefined, false, { describeDefinitionVersionStart: async () => ({ status: DefinitionStartDescriptionStatus.Unavailable }) });
  await assert.rejects(start("anna", "ben"), DefinitionStartUndecidedError);
  assert.deepEqual([await row(), await one.starters()], [null, []]);
});

for (const isNamed of [true, false]) {
  test(`the recovery Worker that finds a start ${isNamed ? "with its starter's name keeps them in the row" : "from before the name went along tells nobody as its starter"}`, async () => {
    const one = await world(noTrigger);
    await platform(one, undefined, !isNamed).start("anna");
    const restored = platform(one, undefined, !isNamed);
    restored.rows.dies = true;
    await assert.rejects(restored.start("anna"), /the server died/u);
    const runtime = recoveryRuntime(restored.rows);
    await workerPass(new PostgresqlDirectStartRecoveryStep({ runtime, host: platform(one, restored.rows).starts.directStartRecoveryHost() }), runtime, instanceId, PostgresqlDefinitionsRecoveryStepKind.Complete);
    const { state, starter } = (await restored.row())!;
    assert.deepEqual([state, starter], ["confirmed", isNamed ? { person: "anna" } : undefined]);
  });
}

/** The publications of a platform, as `platform` has the starts by hand. */
function publications({ host, context, artifacts, definitions, messageStart }: World, rows = new MessageRows(":memory:"), earlier = false) {
  const gateway = new BpmnDefinitionMessageStartGateway(context);
  const asBefore = <R extends Readonly<{ starter?: string | null }>>(asked: R): R => earlier ? { ...asked, starter: null } : asked;
  const engine: DefinitionMessageStartHost = {
    prepare: async (asked) => await gateway.prepare(asBefore(asked)), ready: async (asked) => await gateway.ready(asBefore(asked)),
    describe: async (asked) => await gateway.describe(asked),
  };
  const reader = {
    artifacts, definitions, host: engine, locators: { canonicalLocator: (instance: string) => `locator:${instance}` },
    identities: {
      processInstanceId: messageStartPublicationProcessInstanceId, commandId: messageStartPublicationCommandId,
      workflowId: (instance: string) => messageStartPublicationWorkflowId(host.population.population, instance),
    },
  };
  const service = new MessageStartPublicationService({ reportFailure: () => undefined, ...reader, publications: rows, confirmedInstances: confirmedIn(new InMemoryConfirmedProcessInstanceRepository()) });
  return {
    rows, reader, service,
    put: async (person: string | null) => {
      const { created, publication } = await service.put("one", { definition: { processId: "Request", version: 1 }, messageStart: messageStart! }, person);
      return [publication.status, created];
    },
  };
}

class MessageRows extends SqliteMessageStartPublicationRepository {
  dies = false;
  override async reserve(...reservation: Parameters<SqliteMessageStartPublicationRepository["reserve"]>) {
    const reserved = await super.reserve(...reservation);
    if (this.dies) throw new Error("the server died");
    return reserved;
  }
}

test("a process that a Message starts knows who sent it, and nobody where that is not known", async () => {
  for (const person of ["anna", null]) {
    const one = await world(message);
    const { put } = publications(one);
    assert.deepEqual([await put(person), await put(person)], [["accepted", true], ["accepted", false]]);
    assert.deepEqual(await one.starters(), [person]);
  }
});

for (const sender of ["its repeat", "the next platform", "the recovery Worker"] as const) {
  test(`a Message start stored before the name went along is sent by ${sender} as it was accepted`, async () => {
    const one = await world(message);
    const before = publications(one, undefined, true);
    before.rows.dies = true;
    await assert.rejects(before.put("anna"), /the server died/u);
    before.rows.dies = false;
    const later = publications(one, before.rows);
    if (sender === "its repeat") assert.deepEqual(await later.put("anna"), ["accepted", false]);
    else if (sender === "the next platform") await later.service.reconcilePublication("one");
    else {
      const runtime = rowRuntime(before.rows, "one");
      await workerPass(new PostgresqlMessageStartRecoveryStep({ runtime, ...later.reader }), runtime, "one", PostgresqlDefinitionsRecoveryStepKind.Complete);
    }
    assert.deepEqual([(await before.rows.get("one"))?.state, await one.starters()], ["accepted", [null]]);
  });
}

test("a Message start accepted before the name went along is found again after its row was lost, and one with a name by its person alone", async () => {
  const before = await world(message);
  await publications(before, undefined, true).put("anna");
  const lost = publications(before);
  assert.deepEqual([(await lost.put("anna"))[0], await before.starters()], ["accepted", [null]]);
  assert.equal((await lost.rows.get("one"))?.startedBy, undefined);

  const named = await world(message);
  await publications(named).put("anna");
  for (const isAskedBefore of [false, true]) {
    const restored = publications(named);
    if (isAskedBefore) await assert.rejects(restored.put("carl"), MessageStartPublicationConflictError);
    assert.equal((await restored.put("anna"))[0], "accepted");
    assert.equal((await restored.rows.get("one"))?.startedBy, "anna");
    await assert.rejects(restored.put("carl"), (error: unknown) => error instanceof MessageStartPublicationConflictError && error.held === "otherPerson");
    assert.equal((await restored.put("anna"))[0], "accepted");
  }
  assert.deepEqual(await named.starters(), ["anna"]);
});

for (const isNamed of [true, false]) {
  test(`the recovery Worker that finds a Message start ${isNamed ? "with its starter's name keeps them" : "from before the name went along tells nobody as its starter"}`, async () => {
    const one = await world(message);
    await publications(one, undefined, !isNamed).put("anna");
    const restored = publications(one, undefined, !isNamed);
    restored.rows.dies = true;
    await assert.rejects(restored.put("anna"), /the server died/u);
    const runtime = rowRuntime(restored.rows, "one");
    await workerPass(new PostgresqlMessageStartRecoveryStep({ runtime, ...publications(one, restored.rows).reader }), runtime, "one", PostgresqlDefinitionsRecoveryStepKind.Complete);
    const { state, startedBy } = (await restored.rows.get("one"))!;
    assert.deepEqual([state, startedBy], ["accepted", isNamed ? "anna" : undefined]);
  });
}
