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
const { activityRequest } = await import(new URL("../dist/run-history.js", import.meta.url).href) as
  typeof import("../src/run-history.ts");
const { EarlierUnreadError, NotTakenError } = await import(new URL("../dist/not-taken.js", import.meta.url).href) as
  typeof import("../src/not-taken.ts");
const { Scheduling, rejectionType } = await import(new URL("../dist/protocol.js", import.meta.url).href) as
  typeof import("../src/protocol.ts");

const config = { scheduling: Scheduling.Durable, effectStartToCloseMs: 1_000, historyEventBudget: null };

/**
 * A Temporal client whose every Update of the ingress fails with `failure`, and which finds nothing of an earlier request: the
 * ingress knows of none and never opened the key shard, and there is no record. An Activity scopes its calls under its signal.
 */
function failingClient(failure: Error): Client {
  return {
    ...recordReader("b", null),
    withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    workflow: {
      getHandle: (workflowId: string) => ({
        executeUpdate: () => Promise.reject(failure),
        describe: async () => described("RUNNING"),
        query: ({ name }: { readonly name: string }) => workflowId === populationIngressWorkflowId("P") ? Promise.resolve(name === "populationShard" ? false : { kind: "unknown" })
          : Promise.reject(new WorkflowNotFoundError("none", workflowId, undefined)),
      }),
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

/** What Temporal says of an ingress in its first Run. */
const described = (status: string) => ({ status: { name: status }, runId: "first", raw: { workflowExecutionInfo: { firstRunId: "first" } } });

const rejected = (code: string): Error =>
  new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({ message: code, type: rejectionType, nonRetryable: true }));

const conflict = "host.population.configurationConflict";
/** What the ingress refuses only for the moment: its queue, waiting hand-offs or its room at rest or while it rolls over. */
const passing = ["host.population.queueFull", "host.population.handOffsWaiting", "host.capacity.continuation"];
const deployment = { deploymentRequestId: "d", digest: "d", program: {} };

const notTaken = (code: string) => (error: unknown): boolean => error instanceof NotTakenError && error.code === code;

test("a command or registration the ingress refuses for good answers the refusal", async () => {
  const population = new PopulationClient(failingClient(rejected(conflict)), "P", config);
  assert.deepEqual(await population.command("broadcast", { commandId: "b" }), { refused: conflict });
  assert.deepEqual(await population.registerDeployment(deployment), { refused: conflict });
});

// The ingress answers a registration's refusal after its validator as the Update's result, a command's as its failure.
test("a command or registration the ingress could not take at that moment is a not-taken error, never an answer", async () => {
  const answering = (code: string) => ({ workflow: { getHandle: () => ({ executeUpdate: async () => ({ refused: code }), query: async () => ({ record: null }) }) } }) as unknown as Client;
  for (const code of passing) {
    const population = new PopulationClient(failingClient(rejected(code)), "P", config);
    await assert.rejects(population.command("broadcast", { commandId: "b" }), notTaken(code));
    await assert.rejects(population.registerDeployment(deployment), notTaken(code));
    await assert.rejects(new PopulationClient(answering(code), "P", config).registerDeployment(deployment), notTaken(code));
  }
  assert.deepEqual(await new PopulationClient(answering("host.population.deploymentCapacity"), "P", config)
    .registerDeployment(deployment), { refused: "host.population.deploymentCapacity" });
});

/** The status `@grpc/grpc-js` gives a Query the server refused as RESOURCE_EXHAUSTED (8) or INTERNAL (13). */
const queryRefused = (code: number) => new ServiceError("Failed to query Workflow",
  { cause: Object.assign(new Error("refused"), { code, details: "refused", metadata: {} }) });
const earlier = { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
const broadcastDigest = populationCommandDigest("broadcast", { commandId: "b" });

/**
 * A command `b` the ingress refuses with `code`, and how often the ingress was asked since: it answers `replies` in turn
 * and the last for ever, an error as a failed Query, beside `record`.
 */
function refusedCommand(code: string, replies: readonly unknown[], { record = null as unknown, status = "RUNNING" } = {}) {
  const left = [...replies];
  const asked = { times: 0 };
  const population = new PopulationClient({ ...recordReader("b", record), workflow: {
    getHandle: () => ({ executeUpdate: () => Promise.reject(rejected(code)), describe: async () => described(status), query: async () => {
      asked.times += 1;
      const reply = left.length > 1 ? left.shift() : left[0];
      if (reply instanceof Error) throw reply;
      return reply;
    } }),
  } } as unknown as Client, "P", config, 0);
  return { asked, answer: population.command("broadcast", { commandId: "b" }) };
}
const [pendingReply, unknownReply, settledReply] = [{ kind: "pending" }, { kind: "unknown" }, { kind: "settled", answer: earlier }];
const lostAnswer = (error: unknown): boolean => error instanceof AnswerLostError;

// The refusal speaks of one sending. Told as the command's, it lets its caller act as if nothing were on its way.
test("a command refused for the moment though an earlier sending was taken is answered as that one, and by no refusal while its answer is unknown", async () => {
  for (const code of passing) {
    const command = (...given: [readonly unknown[], { record?: unknown; status?: string }?]) => refusedCommand(code, ...given).answer;
    assert.deepEqual(await command([settledReply]), earlier, "the ingress still holds the answer");
    assert.deepEqual(await command([pendingReply, pendingReply, settledReply]), earlier, "queued, then settled");
    assert.deepEqual(await command([pendingReply, unknownReply], { record: { digest: broadcastDigest, answer: earlier } }), earlier, "settled and forgotten between two looks");
    assert.deepEqual(await command([unknownReply], { record: { digest: broadcastDigest, answer: earlier } }), earlier, "settled and forgotten");
    const unasked = new Error("no Worker answers");
    await assert.rejects(command([unasked]), (error: unknown) => error === unasked);
    await assert.rejects(command([pendingReply], { status: "TERMINATED" }), lostAnswer);
    await assert.rejects(command([unknownReply], { record: { digest: "another", answer: earlier } }), notTaken(code), "the identifier's other content is another command");
  }
});

test("a command refused for the moment that a look saw waiting is never told as refused once nothing holds its answer", async () => {
  for (const record of [null, { digest: "another", answer: earlier }]) {
    await assert.rejects(refusedCommand(passing[0]!, [pendingReply, unknownReply], { record }).answer, lostAnswer);
    await assert.rejects(refusedCommand(passing[0]!, [pendingReply, queryRefused(8), unknownReply], { record }).answer, lostAnswer);
  }
});

test("Queries the busy ingress has no room for are no sign of an earlier sending, and end after four in a row as their own failure", async () => {
  const busy = queryRefused(8);
  await assert.rejects(refusedCommand(passing[0]!, [busy, busy, busy, unknownReply]).answer, notTaken(passing[0]!), "a look at last found none");
  const throttled = refusedCommand(passing[0]!, [busy]);
  await assert.rejects(throttled.answer, (error: unknown) => error === busy, "whether an earlier sending waits is not known");
  assert.equal(throttled.asked.times, 4);
  const interrupted = refusedCommand(passing[0]!, [busy, busy, busy, pendingReply, busy, busy, busy, settledReply]);
  assert.deepEqual(await interrupted.answer, earlier, "an answered look between them counts anew");
});

// The settings are not in the command's digest, so the refusal of settings is no news about the command.
test("a command refused for good stays refused and tells what is known of an earlier sending, without waiting for it", async () => {
  for (const [replies, record, known] of [
    [[settledReply], null, settledReply],
    [[pendingReply], null, pendingReply],
    [[unknownReply], { digest: broadcastDigest, answer: earlier }, settledReply],
  ] as const) {
    const refused = refusedCommand(conflict, replies, { record });
    assert.deepEqual(await refused.answer, { refused: conflict, earlier: known });
    assert.equal(refused.asked.times, 1);
  }
  assert.deepEqual(await refusedCommand(conflict, [unknownReply], { record: { digest: "another", answer: earlier } }).answer, { refused: conflict });
});

/** The failure of a look behind the refusal `code`, which names both. */
const earlierUnread = (code: string, cause: unknown) => (error: unknown): boolean =>
  error instanceof EarlierUnreadError && error.code === code && error.cause === cause;

// A record answers a sending of which nothing is known. Of a refused one it only tells what an earlier one came to.
test("a refusal for good is never answered as a success, whatever the look behind it meets, and is told with its failure when that found nothing", async () => {
  const [busy, internal, unasked] = [queryRefused(8), queryRefused(13), new Error("no Worker answers")];
  const record = { digest: broadcastDigest, answer: earlier };
  for (const [reply, times] of [[settledReply, 1], [internal, 1], [unasked, 1], [busy, 4]] as const) {
    const recorded = refusedCommand(conflict, [reply], { record });
    assert.deepEqual(await recorded.answer, { refused: conflict, earlier: settledReply });
    assert.equal(recorded.asked.times, times);
  }
  for (const [cause, times] of [[internal, 1], [unasked, 1], [busy, 4]] as const) {
    for (const none of [null, { digest: "another", answer: earlier }]) {
      const unread = refusedCommand(conflict, [cause], { record: none });
      await assert.rejects(unread.answer, earlierUnread(conflict, cause));
      assert.equal(unread.asked.times, times);
    }
  }
  const undecodable = refusedCommand(conflict, [unknownReply], { record: { digest: broadcastDigest } });
  await assert.rejects(undecodable.answer, (error: unknown) => error instanceof EarlierUnreadError && error.cause instanceof TypeError);
  const registering = new PopulationClient({ workflow: {
    getHandle: () => ({ executeUpdate: () => Promise.reject(rejected(conflict)), query: () => Promise.reject(internal) }),
  } } as unknown as Client, "P", config).registerDeployment(deployment);
  await assert.rejects(registering, earlierUnread(conflict, internal));
});

test("a command of whose sending nothing is known is answered from its record, and otherwise fails as the sending did", async () => {
  const transport = new Error("connection lost");
  const command = (record: unknown) => new PopulationClient({ ...recordReader("b", record), workflow: {
    getHandle: () => ({ executeUpdate: () => Promise.reject(transport) }),
  } } as unknown as Client, "P", config).command("broadcast", { commandId: "b" });
  assert.deepEqual(await command({ digest: broadcastDigest, answer: earlier }), earlier);
  for (const record of [null, undefined, { digest: "another", answer: earlier }]) {
    await assert.rejects(command(record), (error: unknown) => error === transport);
  }
});

test("a registration refused though an earlier sending was answered gets that one's answer, or is told it beside a refusal for good", async () => {
  const held = { deploymentId: 7, versions: [], deployedAtMs: 1 };
  const register = (code: string, digest: string, answer: unknown = held) => new PopulationClient({ workflow: {
    getHandle: () => ({ executeUpdate: () => Promise.reject(rejected(code)), query: async () => ({ record: { digest, answer } }) }),
  } } as unknown as Client, "P", config).registerDeployment(deployment);
  assert.deepEqual(await register("host.capacity.continuation", "d"), held);
  await assert.rejects(register("host.capacity.continuation", "another"), notTaken("host.capacity.continuation"));
  assert.deepEqual(await register(conflict, "d"), { refused: conflict, earlier: held });
  assert.deepEqual(await register(conflict, "another"), { refused: conflict });
  const recorded = { refused: "work.call.calledProcessMissing" };
  assert.deepEqual(await register(conflict, "d", recorded), { refused: conflict, earlier: recorded }, "a recorded refusal is the request's answer too");
  assert.deepEqual(await register("host.capacity.continuation", "d", recorded), recorded);
});

test("a request an ending ingress Run refuses is made again until the next Run takes it, a bounded number of times", async () => {
  const nextRun = "host.population.nextRun";
  const refusing = (times: number) => {
    let calls = 0;
    const client = { workflow: { getHandle: () => ({ executeUpdate: async () => {
      calls += 1;
      if (calls <= times) throw rejected(nextRun);
      return { deploymentId: 1 };
    }, query: async () => ({ record: null }) }) } } as unknown as Client;
    return { calls: () => calls, client: new PopulationClient(client, "P", config, 0) };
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
  await assert.rejects(new PopulationClient(failingClient(transport), "P", config).command("broadcast", { commandId: "b" }),
    (error: unknown) => error === transport);
  const otherFailure = new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({ message: "boom", type: "Other" }));
  await assert.rejects(new PopulationClient(failingClient(otherFailure), "P", config).command("broadcast", { commandId: "b" }),
    (error: unknown) => error === otherFailure);
});

test("a pending command's client reads on past a Query the busy ingress had no room for, naming its content, and no other failure", async () => {
  const answer = { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  const pending = (replies: (() => unknown)[]) => {
    const asked: unknown[][] = [];
    const client = { workflow: {
      getHandle: () => ({ executeUpdate: async () => ({ kind: "pending" }), query: async (_query: unknown, ...args: unknown[]) => {
        asked.push(args);
        return replies.shift()?.();
      } }),
    } } as unknown as Client;
    const command = () => new PopulationClient(client, "P", config, 1).command("broadcast", { commandId: "b" });
    return { asked, command };
  };
  const failing = (error: Error) => () => {
    throw error;
  };
  const busy = pending([failing(queryRefused(8)), () => ({ kind: "pending" }), () => ({ kind: "settled", answer })]);
  assert.deepEqual(await busy.command(), answer);
  assert.deepEqual(busy.asked, Array.from({ length: 3 }, () => ["b", populationCommandDigest("broadcast", { commandId: "b" })]));
  const internal = queryRefused(13);
  await assert.rejects(pending([failing(internal)]).command(), (error: unknown) => error === internal);
});

test("a pending command's client notices that the ingress closed, and that its answer is gone, and submits nothing again", async () => {
  const lost = (error: unknown): boolean => error instanceof AnswerLostError;
  const answer = { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  const asking = (status: string, reply: (reads: number) => unknown, record: unknown = null) => {
    const calls = { updates: 0, reads: 0 };
    const client = { ...recordReader("b", record), workflow: {
      getHandle: () => ({ executeUpdate: async () => {
        calls.updates += 1;
        return { kind: "pending" };
      }, describe: async () => described(status), query: async () => reply(calls.reads += 1) }),
    } } as unknown as Client;
    return { calls, answer: new PopulationClient(client, "P", config, 0).command("broadcast", { commandId: "b" }) };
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

// The server throttles by its load, not by the count of a client's reads, but a check that a throttled read uses up may be skipped each time.
test("the check whether a pending command's ingress still runs stays due when its read or the check itself is throttled", async () => {
  const closedIngress = (query: (reads: number) => unknown, describe: (checks: number) => string) => {
    const calls = { reads: 0, checks: 0 };
    const reply = <R>(value: R | Error): R => {
      if (value instanceof Error) throw value;
      return value;
    };
    const client = { ...recordReader("b", null), workflow: {
      getHandle: () => ({
        executeUpdate: async () => ({ kind: "pending" }),
        describe: async () => described(describe(calls.checks += 1)),
        query: async () => {
          assert.ok(calls.reads < 100, "the client reads on without end");
          return reply(query(calls.reads += 1));
        },
      }),
    } } as unknown as Client;
    return { calls, answer: new PopulationClient(client, "P", config, 0).command("broadcast", { commandId: "b" }) };
  };
  const terminated = () => "TERMINATED";
  const eighth = closedIngress((reads) => reads % 8 === 0 ? queryRefused(8) : { kind: "pending" }, terminated);
  await assert.rejects(eighth.answer, lostAnswer);
  assert.deepEqual(eighth.calls, { reads: 10, checks: 1 });
  const secondLook = closedIngress((reads) => reads === 9 ? queryRefused(8) : { kind: "pending" }, terminated);
  await assert.rejects(secondLook.answer, lostAnswer);
  assert.deepEqual(secondLook.calls, { reads: 11, checks: 2 }, "the read after the check was throttled, so the check is made again");
  const throttledCheck = closedIngress(() => ({ kind: "pending" }), (checks) => {
    if (checks === 1) throw queryRefused(8);
    return "TERMINATED";
  });
  await assert.rejects(throttledCheck.answer, lostAnswer);
  assert.deepEqual(throttledCheck.calls, { reads: 10, checks: 2 });
  const running = closedIngress((reads) => reads < 40 ? { kind: "pending" } : { kind: "settled", answer: earlier }, () => "RUNNING");
  assert.deepEqual(await running.answer, earlier);
  assert.equal(running.calls.checks, 4, "a check that was made is due again after eight reads");
});

// The firing counts its reads itself, so a due read it was told nothing of must fail, which repeats that same read.
test("a Timer firing's due read that the server had no room for is made again, and any other throttled read is passed over", async () => {
  const firing = { population: "P", config, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "firing" };
  const busy = queryRefused(8);
  let throttled: "query" | "describe" | null = "query";
  const client = {
    ...recordReader("firing", null),
    withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    workflow: { getHandle: () => ({
      describe: async () => {
        if (throttled === "describe") throw busy;
        return { status: { name: "TERMINATED" } };
      },
      query: async () => {
        if (throttled === "query") throw busy;
        return { kind: "pending" };
      },
    }) },
  } as unknown as Client;
  const read = (reads: number) => new MockActivityEnvironment(undefined, { client }).run(createPopulationActivities().readTimerStart, { ...firing, reads });
  assert.deepEqual(await read(7), { kind: "pending" });
  for (const refused of ["query", "describe"] as const) {
    throttled = refused;
    // Temporal retries every error an Activity throws unless it is an ApplicationFailure marked otherwise.
    await assert.rejects(read(8), (error: unknown) => error === busy);
  }
  throttled = null;
  await assert.rejects(read(8), (error: unknown) => error instanceof ApplicationFailure && error.type === "PopulationAnswerLost");
});

test("a command's result is read from its record, and from the ingress only without one", async () => {
  const answer = { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  const result = (reply: () => unknown, record: unknown, status = "RUNNING") => new PopulationClient({
    ...recordReader("b", record), workflow: { getHandle: () => ({ describe: async () => described(status), query: async () => reply() }) },
  } as unknown as Client, "P", config).result("b");
  const unknown = () => ({ kind: "unknown" });
  const shell = () => ({ kind: "absent" });
  const pending = () => ({ kind: "pending" });
  for (const reply of [unknown, shell, pending]) assert.deepEqual(await result(reply, { digest: "d", answer }), { kind: "settled", answer });
  assert.deepEqual(await result(unknown, null), { kind: "unknown" });
  await assert.rejects(result(shell, null), { name: "PopulationGoneError", code: "host.population.absent" });
  // An ingress that ended answers its Queries as it stood, `pending` for ever.
  for (const reply of [unknown, pending]) await assert.rejects(result(reply, null, "TERMINATED"), { name: "PopulationGoneError", code: "host.population.ended" });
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
    workflow: { getHandle: () => ({ describe: async () => described("RUNNING"), query: async () => {
      settled = true;
      return { kind: "unknown" };
    } }) },
  } as unknown as Client;
  assert.deepEqual(await new PopulationClient(client, "P", config).result("b"), { kind: "settled", answer });
});

/** Wraps each payload's data in `mark` and what it belongs to, and takes off nothing else. */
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

test("a record is decoded as the client's own data converter encodes a Workflow's input", async () => {
  const record = { digest: "d", answer: { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null } };
  const read = (codecs: readonly Codec[]) => readCommandRecord(recordReader("b", record, codecs) as unknown as Client, "P", "b");
  assert.deepEqual(await read([]), record);
  assert.deepEqual(await read([wrapping("inner"), wrapping("outer")]), record);
});

test("an Activity's request is decoded as the Worker encodes it, as the Activity's and not as its Workflow's", async () => {
  const codec = wrapping("codec");
  // `activityContext` in `@temporalio/worker` 1.27.0, `workflow-codec-runner.ts`.
  const payloads = await codec.encode([defaultPayloadConverter.toPayload({ revision: 1 })],
    { type: "activity", namespace: "N", workflowId: "chain", activityId: "7", isLocal: false });
  const client = { options: { namespace: "N", loadedDataConverter: { payloadConverter: defaultPayloadConverter, payloadCodecs: [codec] } } } as unknown as Client;
  assert.deepEqual(await activityRequest(client, "chain", { activityTaskScheduledEventAttributes: { activityId: "7", input: { payloads } } }), { revision: 1 });
});

test("a Timer firing's Activities answer whether it is pending without waiting, and a lost answer fails it for good", async () => {
  const firing = { population: "P", config, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "firing" };
  let reply: unknown = { kind: "pending" };
  const client = {
    ...recordReader("firing", null),
    withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    workflow: {
      getHandle: () => ({ executeUpdate: async () => ({ kind: "pending" }), describe: async () => described("TERMINATED"), query: async () => reply }),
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
