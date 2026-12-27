/**
 * When a start is confirmed: once the instance's waits are registered and the ingress answered the Signals the start
 * threw, never because the instance is there. Whoever is told `started` or `matching` may broadcast at once and must
 * reach it. The compiled Workflow and client run on the stand-in for Temporal, whose Activities a test holds, and every
 * case is asked through both kinds of start.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionStartStatus,
  EngineStartDescriptionStatus,
  compileBpmnDefinition,
  describeBpmnDefinitionMessageStart,
  describeBpmnDefinitionVersionStart,
  engineDefinitionMessageStartWorkflowId,
  engineDeploymentScope,
  prepareBpmnDefinitionMessageStart,
  prepareBpmnDefinitionVersionStart,
  startBpmnDefinitionMessageStart,
  startPreparedBpmnDefinitionVersion,
  type EngineFailure,
  type EngineHost,
} from "@bpmn-lean/engine-api";
import { createMemoryEngineHost } from "@bpmn-lean/engine-api/testing";

import { ChainState } from "@bpmn-lean/temporal-host/host";
import { TemporalStandIn } from "../../temporal-host/test/temporal-stand-in.ts";
import { cibProfile, deployed, limits, servesEverything, sha256 } from "./support.ts";

// The host loads after the stand-in, whose hook gives its compiled modules their `@temporalio/workflow`.
const workflows = { ...await import("@bpmn-lean/temporal-host/workflow") } as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { ProcessClient } = await import("@bpmn-lean/temporal-host/client");

/** What the instance meets: a wait for a Signal; a Signal it throws before a task; its end; three tasks, of which the first and the last can be interrupted by a Signal; or a Signal it throws before two such tasks. */
type First = "waits" | "throws" | "ends" | "steps" | "throwsAndSteps";
type Kind = "direct" | "Message";
const kinds: readonly Kind[] = ["direct", "Message"];
const profile = await cibProfile();
const flow = (source: string, target: string): string => `<bpmn:sequenceFlow id="${source}To${target}" sourceRef="${source}" targetRef="${target}"/>`;
const signal = (id: string): string => `<bpmn:signalEventDefinition id="${id}D" signalRef="S"/>`;

/** A Process that a caller or the Message `M` starts, and that meets `first`. */
function model(first: First): Uint8Array {
  const body = first === "waits" ? `<bpmn:intermediateCatchEvent id="First">${signal("First")}</bpmn:intermediateCatchEvent><bpmn:userTask id="Task"/><bpmn:endEvent id="End"/>${flow("First", "Task")}${flow("Task", "End")}`
    : first === "throws" ? `<bpmn:intermediateThrowEvent id="First">${signal("First")}</bpmn:intermediateThrowEvent><bpmn:userTask id="Task"/><bpmn:endEvent id="End"/>${flow("First", "Task")}${flow("Task", "End")}`
    : first === "ends" ? `<bpmn:endEvent id="First"/>`
    : first === "throwsAndSteps" ? `<bpmn:intermediateThrowEvent id="First">${signal("First")}</bpmn:intermediateThrowEvent><bpmn:userTask id="Second"/><bpmn:userTask id="Third"/>
      <bpmn:boundaryEvent id="OnThird" attachedToRef="Third">${signal("OnThird")}</bpmn:boundaryEvent><bpmn:endEvent id="AfterThird"/><bpmn:endEvent id="End"/>
      ${flow("First", "Second")}${flow("Second", "Third")}${flow("Third", "End")}${flow("OnThird", "AfterThird")}`
    : `${["First", "Second", "Third"].map((id) => `<bpmn:userTask id="${id}"/>${id === "Second" ? "" : `<bpmn:boundaryEvent id="On${id}" attachedToRef="${id}">${signal(`On${id}`)}</bpmn:boundaryEvent><bpmn:endEvent id="After${id}"/>${flow(`On${id}`, `After${id}`)}`}`).join("")}
      <bpmn:endEvent id="End"/>${flow("First", "Second")}${flow("Second", "Third")}${flow("Third", "End")}`;
  return new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL"
    xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t"><bpmn:signal id="S" name="S"/><bpmn:message id="M" name="M"/>
    <bpmn:process id="P" isExecutable="true" camunda:historyTimeToLive="P1D"><bpmn:startEvent id="Plain"/><bpmn:startEvent id="OnMessage"><bpmn:messageEventDefinition id="OnMessageD" messageRef="M"/></bpmn:startEvent>
    ${flow("Plain", "First")}${flow("OnMessage", "First")}${body}</bpmn:process></bpmn:definitions>`);
}

/** A start of `kind` over the real Workflow, whose registration or offer a test holds. */
async function starting(kind: Kind, first: First, held: "registerPopulation" | "emitPopulation" | null) {
  let holding = held;
  let waiting: (() => void)[] = [];
  const activity = (name: string, answer: unknown) => () =>
    new Promise((resolve) => { if (holding === name) waiting.push(() => { resolve(answer); }); else resolve(answer); });
  const temporal = new TemporalStandIn({ workflows, activities: {
    registerPopulation: activity("registerPopulation", { kind: "current" }), emitPopulation: activity("emitPopulation", { kind: "accepted" }),
  } });
  const memory = createMemoryEngineHost({ served: servesEverything, taskQueue: "q", now: () => 1_000 });
  const processes = new ProcessClient(temporal.client(), "q");
  const host: EngineHost = { ...memory, processes };
  const bytes = model(first);
  const compiled = await compileBpmnDefinition({ bytes, sourceId: "s", profile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error(JSON.stringify(compiled));
  const common = { host, bytes, sourceId: "s", expectedSha256: await sha256(bytes), profile, expectedProcessId: "P", version: 1, processInstanceId: "I", limits };
  await deployed(common);
  const workflowId = engineDefinitionMessageStartWorkflowId("q", "I");
  const paths = kind === "direct" ? await (async () => {
    const request = { ...common, initialVariables: [] };
    const prepared = await prepareBpmnDefinitionVersionStart(request);
    if (prepared.status !== EngineDefinitionStartStatus.Admitted) throw new Error(JSON.stringify(prepared));
    return {
      dispatch: (at: EngineHost) => startPreparedBpmnDefinitionVersion({ ...request, host: at, expectedIntent: prepared.intent, deployment: prepared.deployment }),
      describe: (at: EngineHost) => describeBpmnDefinitionVersionStart({ host: at, processInstanceId: "I", expectedIntent: prepared.intent }),
    };
  })() : await (async () => {
    const [start] = compiled.capabilities.starts.filter(({ trigger }) => trigger.kind === "message");
    if (start === undefined || start.trigger.kind !== "message") throw new Error("the model publishes a Message start");
    const request = { ...common, expectedByteLength: bytes.byteLength, expectedStarts: compiled.capabilities.starts,
      messageStart: { startEventId: start.startEventId, channel: start.trigger.channel }, commandId: "c", workflowId };
    const prepared = await prepareBpmnDefinitionMessageStart(request);
    if (!("intent" in prepared)) throw new Error(JSON.stringify(prepared));
    const deployment = await engineDeploymentScope(host, { ...compiled.definition, ref: { ...compiled.definition.ref, version: 1 } });
    if ("code" in deployment) throw new Error(deployment.code);
    return {
      dispatch: (at: EngineHost) => startBpmnDefinitionMessageStart({ ...request, host: at, expectedIntent: prepared.intent, deployment }),
      describe: (at: EngineHost) => describeBpmnDefinitionMessageStart({ host: at, workflowId, expectedIntent: prepared.intent }),
    };
  })();
  /** What a caller hears of `asked`, its answer's status or the message it throws; `waiting` until then. */
  const heard = (actor: string, asked: () => Promise<string | Readonly<{ status: string; failure?: EngineFailure }>>): { answer: string } => {
    const caller = { answer: "waiting" };
    void temporal.as(actor, asked).then((answer) => { caller.answer = typeof answer === "string" ? answer : answer.status; },
      (error: Error) => { caller.answer = error.message; });
    return caller;
  };
  /** Makes every move there is once the caller's request reached the server: a start is compiled first, outside the stand-in. */
  const settled = async (caller: { answer: string }): Promise<string> => {
    const before = temporal.history.length;
    const deadline = Date.now() + 5_000;
    await temporal.settle();
    while (caller.answer === "waiting" && temporal.history.length === before) {
      if (Date.now() > deadline) throw new Error("the caller sent nothing");
      await new Promise((resolve) => { setTimeout(resolve, 1); });
      await temporal.settle();
    }
    return caller.answer;
  };
  return {
    temporal, workflowId, processes,
    dispatched: async (at: Partial<EngineHost> = {}) => { const caller = heard("a dispatcher", () => paths.dispatch({ ...host, ...at })); await settled(caller); return caller; },
    described: (at: Partial<EngineHost> = {}) => settled(heard("a reader", () => paths.describe({ ...host, ...at }))),
    /** Completes `elementId` and answers once nothing moves any more. */
    complete: async (elementId: string): Promise<void> => {
      void temporal.as("a user", () => processes.command(workflowId, { kind: "command", commandId: `complete-${elementId}`,
        occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } })).catch(() => undefined);
      await temporal.settle();
    },
    /** The ingress tells the instance that the Signals of its start were delivered. */
    settleSignals: async (): Promise<void> => {
      const { revision } = JSON.parse((temporal.peek(workflowId, "hostView", 0) as { text: string }).text) as { revision: number };
      void temporal.as("the ingress", () => temporal.client().workflow.getHandle(workflowId).executeUpdate("emitSettled", { args: [revision] }));
      await temporal.settle();
    },
    holdRegistrations: (): void => { holding = "registerPopulation"; },
    held: () => waiting.length,
    release: async (): Promise<void> => {
      holding = null;
      const waited = waiting;
      waiting = [];
      for (const answer of waited) answer();
      await temporal.settle();
    },
  };
}

for (const kind of kinds) {
  for (const [first, held, what] of [["waits", "registerPopulation", "its waits are registered"], ["throws", "emitPopulation", "the ingress answered its Signal"]] as const) {
    test(`a ${kind} start is confirmed to nobody before ${what}`, async () => {
      const start = await starting(kind, first, held);
      const sent = await start.dispatched();
      const again = await start.dispatched();
      assert.deepEqual([sent.answer, await start.described()], ["waiting", EngineStartDescriptionStatus.Pending]);
      assert.match(again.answer, /not confirmed yet/u, "the same start sent again");
      await start.release();
      assert.deepEqual([sent.answer, (await start.dispatched()).answer, await start.described()],
        [EngineDefinitionStartStatus.Started, EngineDefinitionStartStatus.Started, EngineStartDescriptionStatus.Matching]);
    });

    test(`a ${kind} start whose Workflow is terminated before ${what} is neither confirmed nor refused`, async () => {
      const start = await starting(kind, first, held);
      const sent = await start.dispatched();
      start.temporal.terminate(start.workflowId);
      await start.temporal.settle();
      assert.match(sent.answer, /not confirmed/u, "its own dispatcher");
      assert.match((await start.dispatched()).answer, /not confirmed yet/u);
      assert.equal(await start.described(), EngineStartDescriptionStatus.Pending);
    });
  }

  test(`a ${kind} start whose instance ended is confirmed once its Signals are answered`, async () => {
    const start = await starting(kind, "ends", null);
    assert.equal((await start.dispatched()).answer, EngineDefinitionStartStatus.Started);
    assert.deepEqual([start.temporal.run(start.workflowId)?.status, await start.described()], ["COMPLETED", EngineStartDescriptionStatus.Matching]);
  });

  test(`a ${kind} start stays confirmed while a later step registers, in its own Run and in the next`, async () => {
    const start = await starting(kind, "steps", null);
    await start.dispatched();
    const run = start.temporal.run(start.workflowId)!;
    start.holdRegistrations();
    await start.complete("First");
    assert.equal(await start.described(), EngineStartDescriptionStatus.Matching);
    await start.release();
    run.info.continueAsNewSuggested = true;
    await start.complete("Second");
    start.holdRegistrations();
    await start.complete("Third");
    assert.deepEqual([start.temporal.run(start.workflowId)!.ordinal, start.held(), await start.described()], [2, 1, EngineStartDescriptionStatus.Matching]);
  });

  for (const terminated of [false, true]) {
    test(`a ${kind} start confirmed by its Signals' delivery, their offer unanswered yet, stays confirmed ${terminated ? "once its Workflow is terminated" : "through the next step"}`, async () => {
      const start = await starting(kind, "throwsAndSteps", "emitPopulation");
      const sent = await start.dispatched();
      assert.deepEqual([sent.answer, await start.described()], ["waiting", EngineStartDescriptionStatus.Pending]);
      await start.settleSignals();
      assert.equal(sent.answer, EngineDefinitionStartStatus.Started);
      await start.complete("Second");
      assert.equal(start.held(), 1, "the offer has no answer and nothing registers the next wait");
      if (terminated) start.temporal.terminate(start.workflowId);
      assert.equal(await start.described(), EngineStartDescriptionStatus.Matching);
    });
  }

  test(`asking for a ${kind} start again and again writes nothing to its Workflow`, async () => {
    const start = await starting(kind, "waits", "registerPopulation");
    await start.dispatched();
    const run = start.temporal.run(start.workflowId)!;
    const written = () => [run.updates.size, run.info.historyLength];
    const before = written();
    for (let asked = 0; asked < 20; asked += 1) assert.equal(await start.described(), EngineStartDescriptionStatus.Pending);
    assert.deepEqual(written(), before);
  });

  for (const [first, held, verdict] of [["ends", null, EngineStartDescriptionStatus.Matching], ["waits", "registerPopulation", EngineStartDescriptionStatus.Pending]] as const) {
    test(`a ${kind} start whose Workflow ${held === null ? "completes" : "is terminated"} during the check is ${verdict}`, async () => {
      const start = await starting(kind, first, held);
      await start.dispatched();
      if (held !== null) start.temporal.terminate(start.workflowId);
      const processes = Object.assign(Object.create(start.processes) as typeof start.processes, {
        describe: async (workflowId: string) => ({ ...(await start.processes.describe(workflowId))!, chain: ChainState.Running }),
      });
      assert.equal(await start.described({ processes }), verdict);
    });
  }

  test(`a ${kind} start is not confirmed by another instance that took its address during the check`, async () => {
    const start = await starting(kind, "waits", null);
    await start.dispatched();
    const processes = Object.assign(Object.create(start.processes) as typeof start.processes, {
      describe: async (workflowId: string) => {
        const described = await start.processes.describe(workflowId);
        return described === null ? null : { ...described, firstRunId: "an earlier life" };
      },
    });
    assert.equal(await start.described({ processes }), EngineStartDescriptionStatus.Unavailable);
    assert.match((await start.dispatched({ processes })).answer, /another/u);
  });

  test(`a ${kind} start whose address is taken and shows no Workflow is undecided, neither confirmed nor refused`, async () => {
    const start = await starting(kind, "waits", null);
    await start.dispatched();
    const processes = Object.assign(Object.create(start.processes) as typeof start.processes, { describe: async () => null });
    assert.match((await start.dispatched({ processes })).answer, /not confirmed yet/u);
    assert.equal((await start.dispatched()).answer, EngineDefinitionStartStatus.Started);
  });

  test(`a ${kind} start sent again is not answered by a Workflow of another type or Task Queue`, async () => {
    const start = await starting(kind, "waits", null);
    await start.dispatched();
    for (const other of [{ workflowType: "other" }, { taskQueue: "other" }]) {
      const processes = Object.assign(Object.create(start.processes) as typeof start.processes, {
        describe: async (workflowId: string) => ({ ...(await start.processes.describe(workflowId))!, ...other }),
      });
      assert.equal(await start.described({ processes }), EngineStartDescriptionStatus.Divergent);
      assert.equal((await start.dispatched({ processes })).answer, EngineDefinitionStartStatus.IntegrityFailure);
    }
  });
}
