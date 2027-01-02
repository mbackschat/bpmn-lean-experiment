/**
 * `ProcessClient.start`'s verdict and barrier. A committed start answers only once the chain's `settle` Update answered,
 * which waits for the start's registration and for the ingress's answer to the Signals it threw, so the caller's next
 * population command never overtakes them; and when that Update fails, a committed start is reported committed only if
 * the chain says that it was answered for, and is thrown otherwise. A start the chain says did not commit answers the Run's result without a Query, which would replay
 * the whole refused step on the closed Run (TD-008). The Temporal client here is a stub of the calls a start makes, so
 * this runs without a server.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure, Client, WorkflowFailedError, WorkflowNotFoundError, WorkflowUpdateFailedError, defaultPayloadConverter } from "@temporalio/client";

const { ProcessClient } = await import(new URL("../dist/client.js", import.meta.url).href) as typeof import("../src/client.ts");
const { textPage } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const { ResultKind, rejectionType } = await import(new URL("../dist/protocol.js", import.meta.url).href) as
  typeof import("../src/protocol.ts");

const committedView = { status: "running", openWaits: [], addresses: [] };

/**
 * A Temporal client over one chain whose start committed (`view`, `null` when it did not) and was answered for unless
 * `startAnswered` is false; its `settle` Update answers with `settle`, sent with the start or after it alike. The start
 * began the Run `R`, or `null` when its client was not told; `held` is the first Run that holds the Workflow ID since.
 */
function chainClient(view: object | null, settle: () => Promise<number>, { result = null as unknown, startAnswered = view !== null, queries = [] as number[], began = "R" as string | null, held = "R", sent = [] as unknown[] } = {}): Client {
  /** What answers for the Run `runId`, the Workflow ID's current one without. */
  const handle = (runId: string = held) => ({
    query: async (_query: unknown, from: number) => {
      if (runId !== held) throw new WorkflowNotFoundError("workflow not found", "W", runId);
      queries.push(from);
      return textPage({ revision: 1, view, halt: null, owed: null, firstRunId: held, startAnswered }, from);
    },
    executeUpdate: () => settle(),
    result: async () => {
      if (runId !== held) throw new WorkflowNotFoundError("workflow not found", "W", runId);
      return result;
    },
  });
  return {
    workflow: {
      start: async () => handle(),
      getHandle: (_workflowId: string, runId?: string) => handle(runId),
      // As the SDK's client answers, by a handle that names the Run or by the failure without one.
      startUpdateWithStart: (_update: unknown, options: unknown) => {
        sent.push(options);
        return began === null ? settle() : Promise.resolve({ workflowRunId: began, result: settle });
      },
    },
  } as unknown as Client;
}

const request = { workflowId: "W", program: {}, config: {} as never, start: { kind: "start" } };

// A Run's later Workflow Tasks and every Run that continues it keep the time of the start (server 1.31.2, `mutable_state_impl.go`).
test("a start gives the chain's Workflow Tasks 30 seconds", async () => {
  const sent: { readonly startWorkflowOperation: { readonly options: { readonly workflowTaskTimeout?: string } } }[] = [];
  await new ProcessClient(chainClient(committedView, async () => 1, { sent }), "queue").start(request);
  assert.equal(sent[0]?.startWorkflowOperation.options.workflowTaskTimeout, "30s");
});

test("a start's verdict waits for the ingress's answer to the Signals it threw, even once its registration is done", async () => {
  let answer: (revision: number) => void = () => undefined;
  const answered = new Promise<number>((resolve) => { answer = resolve; });
  const starting = new ProcessClient(chainClient(committedView, () => answered), "queue").start(request);
  const early = await Promise.race([starting.then(() => "answered"), new Promise((resolve) => setImmediate(() => resolve("waiting")))]);
  assert.equal(early, "waiting", "the start answered before its Signal was");
  answer(3);
  assert.deepEqual(await starting, { outcome: "committed", code: null, revision: 3 });
});

test("a committed start whose settle Update fails is committed if its chain answered for it, and unconfirmed otherwise", async () => {
  const refused = () => Promise.reject(new WorkflowUpdateFailedError("Workflow Update failed",
    ApplicationFailure.create({ message: "host.capacity.updatesInFlight", type: rejectionType, nonRetryable: true })));
  const start = (startAnswered: boolean) => new ProcessClient(chainClient(committedView, refused, { startAnswered }), "queue").start(request);
  assert.deepEqual(await start(true), { outcome: "committed", code: null, revision: 1 });
  await assert.rejects(start(false), (error: Error) => /not confirmed/u.test(error.message) && error.cause instanceof WorkflowUpdateFailedError);
});

test("a start whose settle Update fails is answered by the Run it began alone, never by another that holds its Workflow ID since", async () => {
  const failure = (message: string) => new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({ message, type: rejectionType, nonRetryable: true }));
  const refusal = { kind: ResultKind.NotStarted, outcome: "rejected", code: "of another start", populationStart: null };
  for (const [view, message] of [[committedView, "host.capacity.updatesInFlight"], [null, "host.capacity.updatesInFlight"], [null, "start-not-committed"]] as const) {
    for (const [began, held] of [["R", "another"], [null, "R"]] as const) {
      const client = chainClient(view, () => Promise.reject(failure(message)), { result: refusal, began, held });
      await assert.rejects(new ProcessClient(client, "queue").start(request), began === null ? /its Run is not known/u : WorkflowNotFoundError);
    }
  }
});

// The stand-ins answer what a test's author believes the SDK answers; here its own client names the Run a start began.
test("a start that did not commit answers the verdict of the Run the SDK's client says it began", async () => {
  const result = { kind: ResultKind.NotStarted, outcome: "rejected", code: "kernel-refusal", populationStart: null };
  const asked: unknown[] = [];
  const began = { workflowId: "W", runId: "R" };
  const client = new Client({ connection: { workflowService: {
    executeMultiOperation: async () => ({ responses: [{ startWorkflow: { runId: "R", started: true } }, { updateWorkflow: {
      stage: 3, updateRef: { workflowExecution: began },
      outcome: { failure: { message: "start-not-committed", applicationFailureInfo: { type: rejectionType, nonRetryable: true } } },
    } }] }),
    getWorkflowExecutionHistory: async ({ execution }: { readonly execution: unknown }) => {
      asked.push(execution);
      return { history: { events: [{ workflowExecutionCompletedEventAttributes: { result: { payloads: [defaultPayloadConverter.toPayload(result)] } } }] } };
    },
  } } as never });
  assert.deepEqual(await new ProcessClient(client, "queue").start(request), { outcome: "rejected", code: "kernel-refusal", revision: null });
  assert.deepEqual(asked, [began]);
});

test("a chain that Temporal ended or removed tells no verdict, and one that could not be asked is no such chain", async () => {
  const verdict = (failure: Error) => new ProcessClient({ workflow: { getHandle: () => ({ result: () => Promise.reject(failure) }) } } as unknown as Client, "queue").startVerdict("W");
  assert.equal(await verdict(new WorkflowNotFoundError("workflow not found", "W", undefined)), null);
  assert.equal(await verdict(new WorkflowFailedError("Workflow execution terminated", undefined, "NON_RETRYABLE_FAILURE")), null);
  await assert.rejects(verdict(new Error("connection refused")), /connection refused/u);
});

test("a start that did not commit answers the chain's own verdict without a Query", async () => {
  const failed = () => Promise.reject(new WorkflowUpdateFailedError("Workflow Update failed",
    ApplicationFailure.create({ message: "start-not-committed", type: rejectionType, nonRetryable: true })));
  const result = { kind: ResultKind.NotStarted, outcome: "rejected", code: "kernel-refusal", populationStart: null };
  const queries: number[] = [];
  assert.deepEqual(await new ProcessClient(chainClient(null, failed, { result, queries }), "queue").start(request),
    { outcome: "rejected", code: "kernel-refusal", revision: null });
  assert.deepEqual(queries, []);
});
