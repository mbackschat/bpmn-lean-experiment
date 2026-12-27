/**
 * A population ingress's refusal before acceptance is an answer of the population port, `{ refused }`, unless time alone
 * ends it: then the client throws that the ingress did not take the request, as any other failure propagates as the
 * infrastructure's, and the Timer firing Activity retries it. A pending command's answer is read by a Query until it
 * settled or none can come any more. The Temporal client here is a stub of the calls each makes, so this runs without a
 * server.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure, ServiceError, WorkflowNotFoundError, WorkflowUpdateFailedError, defaultPayloadConverter, type Client } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

const { AnswerLostError, PopulationClient, readCommandRecord } = await import(new URL("../dist/population-client.js", import.meta.url).href) as
  typeof import("../src/population-client.ts");
const { createPopulationActivities } = await import(new URL("../dist/population-activities.js", import.meta.url).href) as
  typeof import("../src/population-activities.ts");
const { commandRecordWorkflowId, populationCommandDigest, populationIngressWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");
const { NotTakenError } = await import(new URL("../dist/not-taken.js", import.meta.url).href) as
  typeof import("../src/not-taken.ts");
const { Scheduling, rejectionType } = await import(new URL("../dist/protocol.js", import.meta.url).href) as
  typeof import("../src/protocol.ts");

const config = { scheduling: Scheduling.Durable, effectStartToCloseMs: 1_000, historyEventBudget: null };

/**
 * A Temporal client whose every Update-with-Start fails with `failure`, and which finds nothing of an earlier request: no
 * ingress and no key shard to ask, and no record. An Activity scopes its calls under its signal.
 */
function failingClient(failure: Error): Client {
  return {
    ...recordReader("b", null),
    withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    workflow: {
      executeUpdateWithStart: () => Promise.reject(failure),
      getHandle: (workflowId: string) => ({ query: () => Promise.reject(new WorkflowNotFoundError("none", workflowId, undefined)) }),
    },
  } as unknown as Client;
}

type Payload = ReturnType<typeof defaultPayloadConverter.toPayload>;
type Codec = Client["options"]["loadedDataConverter"]["payloadCodecs"][number];

/**
 * The parts of a client that read a command's record, the Workflow of `commandId` of `P` begun with `record`, `null` for
 * none; `codecs` are the data converter's.
 */
const recordReader = (commandId: string, record: unknown, codecs: readonly Codec[] = []) => ({
  options: { namespace: "N", loadedDataConverter: { payloadConverter: defaultPayloadConverter, payloadCodecs: codecs } },
  workflowService: {
    getWorkflowExecutionHistory: async ({ namespace, execution: { workflowId } }: { namespace: string; execution: { workflowId: string } }) => {
      assert.deepEqual([namespace, workflowId], ["N", commandRecordWorkflowId("P", commandId)]);
      if (record === null) throw Object.assign(new Error("workflow not found"), { code: 5, details: "workflow not found", metadata: {} });
      let payloads: Payload[] = [defaultPayloadConverter.toPayload({ population: "P", record })];
      for (const codec of codecs) payloads = await codec.encode(payloads, { type: "workflow", namespace, workflowId });
      return { history: { events: [{ workflowExecutionStartedEventAttributes: { input: { payloads } } }] }, nextPageToken: null };
    },
  },
});

const rejected = (code: string): Error =>
  new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({ message: code, type: rejectionType, nonRetryable: true }));

const conflict = "host.population.configurationConflict";
/** What the ingress refuses only for the moment: its queue, waiting hand-offs or its room at rest or while it rolls over. */
const passing = ["host.population.queueFull", "host.population.handOffsWaiting", "host.capacity.continuation"];
const deployment = { deploymentRequestId: "d", digest: "d", program: {} };

const notTaken = (code: string) => (error: unknown): boolean => error instanceof NotTakenError && error.code === code;

test("a command or registration the ingress refuses for good answers the refusal", async () => {
  const population = new PopulationClient(failingClient(rejected(conflict)), "queue", "P", config);
  assert.deepEqual(await population.command("broadcast", { commandId: "b" }), { refused: conflict });
  assert.deepEqual(await population.registerDeployment(deployment), { refused: conflict });
});

// The ingress answers a registration's refusal after its validator as the Update's result, a command's as its failure.
test("a command or registration the ingress could not take at that moment is a not-taken error, never an answer", async () => {
  const answering = (code: string) => ({ workflow: { executeUpdateWithStart: async () => ({ refused: code }), getHandle: () => ({ query: async () => null }) } }) as unknown as Client;
  for (const code of passing) {
    const population = new PopulationClient(failingClient(rejected(code)), "queue", "P", config);
    await assert.rejects(population.command("broadcast", { commandId: "b" }), notTaken(code));
    await assert.rejects(population.registerDeployment(deployment), notTaken(code));
    await assert.rejects(new PopulationClient(answering(code), "queue", "P", config).registerDeployment(deployment), notTaken(code));
  }
  assert.deepEqual(await new PopulationClient(answering("host.population.deploymentCapacity"), "queue", "P", config)
    .registerDeployment(deployment), { refused: "host.population.deploymentCapacity" });
});

// The refusal speaks of one sending. Told as the command's, it lets its caller act as if nothing were on its way.
test("a command refused though an earlier sending was taken is answered as that one, and by no refusal while its answer is unknown", async () => {
  const answer = { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  const digest = populationCommandDigest("broadcast", { commandId: "b" });
  const [pending, unknown] = [{ kind: "pending" }, { kind: "unknown" }];
  const settled = { kind: "settled", answer };
  for (const code of [...passing, conflict]) {
    const command = (replies: readonly unknown[], { record = null as unknown, status = "RUNNING" } = {}) => {
      const left = [...replies];
      return new PopulationClient({ ...recordReader("b", record), workflow: {
        executeUpdateWithStart: () => Promise.reject(rejected(code)),
        getHandle: () => ({ describe: async () => ({ status: { name: status } }), query: async () => {
          const reply = left.length > 1 ? left.shift() : left[0];
          if (reply instanceof Error) throw reply;
          return reply;
        } }),
      } } as unknown as Client, "queue", "P", config, null, null, null, 0).command("broadcast", { commandId: "b" });
    };
    assert.deepEqual(await command([settled]), answer, "the ingress still holds the answer");
    assert.deepEqual(await command([pending, pending, settled]), answer, "queued, then settled");
    assert.deepEqual(await command([pending, unknown], { record: { digest, answer } }), answer, "settled and forgotten between two looks");
    assert.deepEqual(await command([unknown], { record: { digest, answer } }), answer, "settled and forgotten");
    const unasked = new Error("no Worker answers");
    await assert.rejects(command([unasked]), (error: unknown) => error === unasked);
    await assert.rejects(command([pending], { status: "TERMINATED" }), (error: unknown) => error instanceof AnswerLostError);
    const refusal = command([unknown], { record: { digest: "another", answer } });
    if (code === conflict) assert.deepEqual(await refusal, { refused: code });
    else await assert.rejects(refusal, notTaken(code), "the identifier's other content is another command");
  }
});

test("a registration refused though an earlier sending was taken answers that one's deployment", async () => {
  const held = { deploymentId: 7, versions: [], deployedAtMs: 1 };
  const register = (digest: string) => new PopulationClient({ workflow: {
    executeUpdateWithStart: () => Promise.reject(rejected("host.capacity.continuation")),
    getHandle: () => ({ query: async () => ({ digest, answer: held }) }),
  } } as unknown as Client, "queue", "P", config).registerDeployment(deployment);
  assert.deepEqual(await register("d"), held);
  await assert.rejects(register("another"), notTaken("host.capacity.continuation"));
});

test("a request an ending ingress Run refuses is made again until the next Run takes it, a bounded number of times", async () => {
  const nextRun = "host.population.nextRun";
  const refusing = (times: number) => {
    let calls = 0;
    const client = { workflow: { executeUpdateWithStart: async () => {
      calls += 1;
      if (calls <= times) throw rejected(nextRun);
      return { deploymentId: 1 };
    }, getHandle: () => ({ query: async () => null }) } } as unknown as Client;
    return { calls: () => calls, client: new PopulationClient(client, "queue", "P", config, null, null, null, 0) };
  };
  const taken = refusing(3);
  assert.deepEqual(await taken.client.registerDeployment(deployment), { deploymentId: 1 });
  assert.equal(taken.calls(), 4);
  const never = refusing(Infinity);
  await assert.rejects(never.client.registerDeployment(deployment), notTaken(nextRun));
  assert.equal(never.calls(), 15);
});

test("any other failure of the Update propagates, never as a refusal", async () => {
  const transport = new Error("connection lost");
  await assert.rejects(new PopulationClient(failingClient(transport), "queue", "P", config).command("broadcast", { commandId: "b" }),
    (error: unknown) => error === transport);
  const otherFailure = new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({ message: "boom", type: "Other" }));
  await assert.rejects(new PopulationClient(failingClient(otherFailure), "queue", "P", config).command("broadcast", { commandId: "b" }),
    (error: unknown) => error === otherFailure);
});

test("a pending command's client reads on past a Query the busy ingress had no room for, naming its content, and no other failure", async () => {
  const answer = { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  // The status `@grpc/grpc-js` gives a call the server refused as RESOURCE_EXHAUSTED or INTERNAL.
  const refused = (code: number) => new ServiceError("Failed to query Workflow",
    { cause: Object.assign(new Error("refused"), { code, details: "refused", metadata: {} }) });
  const pending = (replies: (() => unknown)[]) => {
    const asked: unknown[][] = [];
    const client = { workflow: {
      executeUpdateWithStart: async () => ({ kind: "pending" }),
      getHandle: () => ({ query: async (_query: unknown, ...args: unknown[]) => {
        asked.push(args);
        return replies.shift()?.();
      } }),
    } } as unknown as Client;
    const command = () => new PopulationClient(client, "queue", "P", config, null, null, null, 1).command("broadcast", { commandId: "b" });
    return { asked, command };
  };
  const failing = (error: Error) => () => {
    throw error;
  };
  const busy = pending([failing(refused(8)), () => ({ kind: "pending" }), () => ({ kind: "settled", answer })]);
  assert.deepEqual(await busy.command(), answer);
  assert.deepEqual(busy.asked, Array.from({ length: 3 }, () => ["b", populationCommandDigest("broadcast", { commandId: "b" })]));
  const internal = refused(13);
  await assert.rejects(pending([failing(internal)]).command(), (error: unknown) => error === internal);
});

test("a pending command's client notices that the ingress closed, and that its answer is gone, and submits nothing again", async () => {
  const lost = (error: unknown): boolean => error instanceof AnswerLostError;
  const answer = { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  const asking = (status: string, reply: (reads: number) => unknown, record: unknown = null) => {
    const calls = { updates: 0, reads: 0 };
    const client = { ...recordReader("b", record), workflow: {
      executeUpdateWithStart: async () => {
        calls.updates += 1;
        return { kind: "pending" };
      },
      getHandle: () => ({ describe: async () => ({ status: { name: status } }), query: async () => reply(calls.reads += 1) }),
    } } as unknown as Client;
    return { calls, answer: new PopulationClient(client, "queue", "P", config, null, null, null, 0).command("broadcast", { commandId: "b" }) };
  };
  for (const status of ["TERMINATED", "FAILED"]) {
    const closed = asking(status, () => ({ kind: "pending" }));
    await assert.rejects(closed.answer, lost);
    assert.equal(closed.calls.updates, 1);
  }
  const running = asking("RUNNING", (reads) => reads < 40 ? { kind: "pending" } : { kind: "settled", answer });
  assert.deepEqual(await running.answer, answer);
  const last = asking("TERMINATED", (reads) => reads < 9 ? { kind: "pending" } : { kind: "settled", answer });
  assert.deepEqual(await last.answer, answer, "settled before the ingress closed");
  const gone = asking("RUNNING", () => ({ kind: "unknown" }));
  await assert.rejects(gone.answer, lost);
  assert.equal(gone.calls.updates, 1);
  // The record outlives what the ingress holds, and answers for its own content only.
  const digest = populationCommandDigest("broadcast", { commandId: "b" });
  assert.deepEqual(await asking("RUNNING", () => ({ kind: "unknown" }), { digest, answer }).answer, answer);
  assert.deepEqual(await asking("FAILED", () => ({ kind: "pending" }), { digest, answer }).answer, answer);
  await assert.rejects(asking("RUNNING", () => ({ kind: "unknown" }), { digest: "another", answer }).answer, lost);
});

test("a command's result is read from its record, and from the ingress only without one", async () => {
  const answer = { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  const result = (reply: () => unknown, record: unknown) => new PopulationClient({
    ...recordReader("b", record), workflow: { getHandle: () => ({ query: async () => reply() }) },
  } as unknown as Client, "queue", "P", config).result("b");
  const unknown = () => ({ kind: "unknown" });
  const none = () => { throw new WorkflowNotFoundError("no ingress", populationIngressWorkflowId("P"), undefined); };
  const pending = () => ({ kind: "pending" });
  for (const reply of [unknown, none, pending]) assert.deepEqual(await result(reply, { digest: "d", answer }), { kind: "settled", answer });
  for (const reply of [unknown, none]) assert.deepEqual(await result(reply, null), { kind: "unknown" });
  assert.deepEqual(await result(pending, null), { kind: "pending" });
  await assert.rejects(result(unknown, undefined), /holds no answer/u, "a record that cannot be read is never taken for none");
});

test("a record written and forgotten by the ingress between the two reads of a result is found", async () => {
  const answer = { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  let settled = false;
  const reader = (record: unknown) => recordReader("b", record);
  const client = {
    options: reader(null).options,
    workflowService: { getWorkflowExecutionHistory: (request: never) => reader(settled ? { digest: "d", answer } : null).workflowService.getWorkflowExecutionHistory(request) },
    workflow: { getHandle: () => ({ query: async () => {
      settled = true;
      return { kind: "unknown" };
    } }) },
  } as unknown as Client;
  assert.deepEqual(await new PopulationClient(client, "queue", "P", config).result("b"), { kind: "settled", answer });
});

test("a record is decoded as the client's own data converter encodes a Workflow's input", async () => {
  const record = { digest: "d", answer: { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null } };
  /** Wraps each payload's data in `mark` and the Workflow it belongs to, and takes off nothing else. */
  const wrapping = (mark: string): Codec => {
    const seal = (context: unknown): Buffer => Buffer.from(`${mark}${JSON.stringify(context)}`);
    return {
      encode: async (payloads, context) => payloads.map((payload) => ({ ...payload, data: Buffer.concat([seal(context), payload.data!]) })),
      decode: async (payloads, context) => payloads.map((payload) => {
        const sealed = seal(context);
        assert.ok(Buffer.from(payload.data!).subarray(0, sealed.length).equals(sealed), `${mark} is outermost`);
        return { ...payload, data: Buffer.from(payload.data!).subarray(sealed.length) };
      }),
    };
  };
  const read = (codecs: readonly Codec[]) => readCommandRecord(recordReader("b", record, codecs) as unknown as Client, "P", "b");
  assert.deepEqual(await read([]), record);
  assert.deepEqual(await read([wrapping("inner"), wrapping("outer")]), record);
});

test("a Timer firing's Activities answer whether it is pending without waiting, and a lost answer fails it for good", async () => {
  const firing = { population: "P", config, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "firing" };
  let reply: unknown = { kind: "pending" };
  const client = {
    ...recordReader("firing", null),
    withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    workflow: {
      executeUpdateWithStart: async () => ({ kind: "pending" }),
      getHandle: () => ({ describe: async () => ({ status: { name: "TERMINATED" } }), query: async () => reply }),
    },
  } as unknown as Client;
  const { fireTimerStart, readTimerStart } = createPopulationActivities();
  const run = <A, R>(activity: (request: A) => Promise<R>, request: A) => new MockActivityEnvironment(undefined, { client }).run(activity, request);
  assert.deepEqual(await run(fireTimerStart, firing), { kind: "pending" });
  assert.deepEqual(await run(readTimerStart, { ...firing, reads: 1 }), { kind: "pending" });
  const lost = (error: unknown): boolean => error instanceof ApplicationFailure && error.type === "PopulationAnswerLost" && error.nonRetryable === true;
  await assert.rejects(run(readTimerStart, { ...firing, reads: 8 }), lost);
  reply = { kind: "unknown" };
  await assert.rejects(run(readTimerStart, { ...firing, reads: 1 }), lost);
});

test("a Timer firing retries a refusal that ends by itself and fails for good on any other", async () => {
  const firing = { population: "P", config, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "firing" };
  const fire = (code: string) => new MockActivityEnvironment(undefined, { client: failingClient(rejected(code)) })
    .run(createPopulationActivities().fireTimerStart, firing);
  // Temporal retries every error an Activity throws unless it is an ApplicationFailure marked otherwise.
  for (const code of passing) await assert.rejects(fire(code), notTaken(code));
  for (const code of [conflict, "host.capacity.stimulus"]) {
    await assert.rejects(fire(code), (error: unknown) => {
      assert.ok(error instanceof ApplicationFailure, `${code}: ${String(error)}`);
      assert.deepEqual([error.message, error.type, error.nonRetryable], [code, "PopulationRefused", true]);
      return true;
    });
  }
});
