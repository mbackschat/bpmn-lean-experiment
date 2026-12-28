/**
 * What a caller of the engine API is told when a committed input whose answer was lost is sent again to a chain that
 * continued as new and has no room. Temporal's client repeats it by itself, as SDK 1.27.0 does (`grpc-retry.js`, the same
 * message, so the same Update ID and the same Run), and the Run that took it answers. A second submission meets the full
 * Run, where `notTaken` would let Product 2 close the action as rejected although it committed. The compiled Workflow and
 * client run on the stand-in for Temporal, whose client hands a lost answer to its caller at once; the repeat is made here.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { completeWork, engineProcessLocatorForCanonicalProcess, type EngineCommandResult, type EngineHost } from "@bpmn-lean/engine-api";

import { boundarySequence } from "../../temporal-host/test/fixtures/boundary-sequence.ts";
import { TemporalStandIn, inOrder } from "../../temporal-host/test/temporal-stand-in.ts";

// The host loads after the stand-in, whose hook gives its compiled modules their `@temporalio/workflow`.
const workflows = { ...await import("@bpmn-lean/temporal-host/workflow") } as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { ProcessClient, processInstanceWorkflowId } = await import("@bpmn-lean/temporal-host/client");

/** `chainCapacity.updatesInFlight`, one task before them and one after. */
const tasks = Array.from({ length: 10 }, (_, index) => `T${String(index)}`);
const workflowId = processInstanceWorkflowId("P", "I");

/** An instance whose completion of `T0` committed in a Run now over, its answer lost, while eight more fill the next Run. */
async function committedWithoutAnswer() {
  let losing = true;
  /** The registrations not answered yet, `null` while each is answered at once. */
  let held: (() => void)[] | null = null;
  const temporal = new TemporalStandIn({
    workflows,
    scheduler: { ...inOrder, loses: ({ label }) => losing && label.startsWith("answer of command") && !(losing = false) },
    activities: { registerPopulation: () => new Promise((resolve) => { if (held === null) resolve({ kind: "current" }); else held.push(() => { resolve({ kind: "current" }); }); }) },
  });
  const { promise: again, resolve: repeat } = Promise.withResolvers<void>();
  const broken = { query: false };
  /** What the next reading of the current Run waits for before it is answered. */
  const lookup: { describe: Promise<void> | null } = { describe: null };
  const client = temporal.client();
  const repeating = { workflow: { ...client.workflow, getHandle: (id: string, runId?: string) => {
    const handle = client.workflow.getHandle(id, runId);
    return { ...handle,
      describe: async () => {
        const waited = lookup.describe;
        lookup.describe = null;
        await waited;
        return handle.describe();
      },
      startUpdate: (...sent: Parameters<typeof handle.startUpdate>) => handle.startUpdate(...sent).catch(async (error: unknown) => {
        if (!String(error).includes("was lost")) throw error;
        await again;
        return handle.startUpdate(...sent);
      }),
      query: (...asked: Parameters<typeof handle.query>) => broken.query ? Promise.reject(new Error("no Worker answers")) : handle.query(...asked),
    };
  } } } as unknown as typeof client;
  const host = { processes: new ProcessClient(repeating, "q"), population: { population: "P" } } as unknown as EngineHost;
  /** Completes `elementId` and holds what the engine API answers or throws, `null` until it does. */
  const completing = (elementId: string, sendBeforeEpochMs = Infinity): { answer: EngineCommandResult | Error | null } => {
    const sent: { answer: EngineCommandResult | Error | null } = { answer: null };
    void temporal.as(`client of ${elementId}`, () => completeWork({ host, locator: engineProcessLocatorForCanonicalProcess("P", "I"), hostingProcessInstanceId: "I",
      completion: { commandId: `complete-${elementId}`, taskId: { processInstanceId: "I", elementId, activation: 1 }, values: [] } }, sendBeforeEpochMs))
      .then((answer) => { sent.answer = answer; }, (error: Error) => { sent.answer = error; });
    return sent;
  };
  const run = temporal.begin("runProcess", { workflowId, args: [{ kind: "start",
    program: await boundarySequence("message", true, ...tasks.map((task) => [task, [`M${task}`]] as [string, string[]])),
    config: { scheduling: "external", effectStartToCloseMs: 60_000, historyEventBudget: null }, population: { population: "P", deploymentId: 1 },
    start: { kind: "start", commandId: "start", instanceId: "I", variables: [] } }] }, null);
  await temporal.settle();
  run.info.continueAsNewSuggested = true;
  const first = completing("T0");
  await temporal.settle();
  assert.deepEqual([temporal.run(workflowId)!.ordinal, first.answer], [2, null], "the Run that took the input is over, its answer lost");
  held = [];
  const waiting = tasks.slice(1, -1).map((task) => completing(task));
  await temporal.settle();
  assert.ok(waiting.every(({ answer }) => answer === null), "every place is taken");
  return {
    first, broken, completing, lookup, temporal,
    repeat: async (): Promise<void> => { repeat(); await temporal.settle(); },
    complete: async (elementId: string) => { const sent = completing(elementId); await temporal.settle(); return sent.answer; },
    makeRoom: async (): Promise<void> => {
      const waited = held ?? [];
      held = null;
      for (const answer of waited) answer();
      await temporal.settle();
    },
  };
}
const committed = { kind: "semantic", commandId: "complete-T0", outcome: "committed", code: null };

test("a committed input the client itself repeats is answered by the Run that took it, however full the next one is", async () => {
  const { first, repeat } = await committedWithoutAnswer();
  await repeat();
  assert.deepEqual(first.answer, committed);
});

test("a committed input submitted again to a full chain is an answer still owed, never notTaken", async () => {
  const { complete, makeRoom } = await committedWithoutAnswer();
  const again = await complete("T0");
  assert.ok(again instanceof Error, `an infrastructure failure, not ${JSON.stringify(again)}`);
  assert.match(again.message, /committed.*still owed/u);
  assert.deepEqual(await complete("T9"), { kind: "notTaken", commandId: "complete-T9", code: "host.capacity.updatesInFlight" },
    "an input the chain does not remember");
  await makeRoom();
  assert.deepEqual(await complete("T0"), committed);
});

test("a full chain that cannot be asked whether the input committed is an infrastructure failure too", async () => {
  const { broken, makeRoom, complete } = await committedWithoutAnswer();
  broken.query = true;
  assert.match(String(await complete("T0")), /no Worker answers/u);
  broken.query = false;
  await makeRoom();
  assert.deepEqual(await complete("T0"), committed);
});

test("a completion its caller gave up while the Run was looked up is never sent, though the task is still open", async () => {
  const { completing, lookup, temporal, makeRoom, complete } = await committedWithoutAnswer();
  await makeRoom();
  const { promise, resolve } = Promise.withResolvers<void>();
  lookup.describe = promise;
  const abandoned = completing("T9", temporal.now + 50);
  temporal.now += 50;
  resolve();
  await temporal.settle();
  assert.ok(abandoned.answer instanceof Error, JSON.stringify(abandoned.answer));
  assert.match(abandoned.answer.message, /no longer waits/u);
  assert.deepEqual(await complete("T9"), { kind: "semantic", commandId: "complete-T9", outcome: "committed", code: null },
    "the later call is the first that arrives, not a repeat");
});
