/**
 * What the connection records of a call's transmissions, through the SDK's own request path: that an interceptor runs once
 * per request and within the call that made it is the SDK's doing, and a release that changed it would hide every repeat.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Connection } from "@temporalio/client";

const { Transmissions, recordingRetries, runIsClosing } = await import(new URL("../dist/transmissions.js", import.meta.url).href) as
  typeof import("../src/transmissions.ts");
const { gaveNoAnswer } = await import(new URL("../dist/no-answer.js", import.meta.url).href) as typeof import("../src/no-answer.ts");

const { sendingBefore, sendingOnce } = await import(new URL("../dist/send-limit.js", import.meta.url).href) as typeof import("../src/send-limit.ts");

type Listener = Readonly<{ onReceiveMessage(message: unknown): void; onReceiveStatus(status: unknown): void }>;
type Interceptor = Parameters<typeof recordingRetries>;
const [unknown, resourceExhausted, unavailable] = [2, 8, 14];

test("a request over a real connection that nobody answers is recorded within the call that made it, and in no other", async () => {
  // Nothing listens there, so every attempt fails at once and the SDK repeats it until the deadline.
  const connection = Connection.lazy({ address: "127.0.0.1:1", interceptors: [recordingRetries] });
  const [call, other] = [new Transmissions(), new Transmissions()];
  try {
    await assert.rejects(call.run(() => connection.withDeadline(Date.now() + 1_000, () => connection.workflowService.getSystemInfo({}))));
  } finally {
    await connection.close();
  }
  assert.throws(() => { call.requireWholeAnswer("refused"); }, /may still be taken/u);
  assert.throws(() => { other.requireWholeAnswer("refused"); }, /records no transmissions/u);
});

test("what Temporal did not answer for now is told from a fault of the program and from a refusal that waiting does not end", async () => {
  const connection = Connection.lazy({ address: "127.0.0.1:1", interceptors: [recordingRetries] });
  const failing = async (work: () => Promise<unknown>): Promise<unknown> => await work().then(() => assert.fail("it was answered"), (error: unknown) => error);
  const asked = () => connection.withDeadline(Date.now() + 300, () => connection.workflowService.getSystemInfo({}));
  const wrapped = (error: unknown): Error => new Error("wrapped", { cause: error });
  const status = (code: number, details = ""): Error => Object.assign(new Error("status"), { code, details, metadata: {} });
  try {
    const away = await failing(asked);
    const over = await failing(() => sendingBefore(Date.now() - 1, asked));
    // Beside those that end by themselves, all that the SDK sends again, and what the state of a Workflow or of the Namespace forbids for now.
    const passing = [1, 2, 4, 8, 9, 10, 11, 14, 15].map((code) => status(code));
    const unanswered = [away, over, ...passing, status(13, "Received RST_STREAM with code 2")];
    assert.deepEqual([...unanswered, ...unanswered.map(wrapped)].map(gaveNoAnswer), Array.from({ length: 24 }, () => true));
  } finally {
    await connection.close();
  }
  const others = [new TypeError("a fault"), new Error("refused"), ...[3, 5, 7, 12, 13, 16].map((code) => status(code)), "thrown", null];
  assert.deepEqual([...others, ...others.map(wrapped)].map(gaveNoAnswer), Array.from({ length: 20 }, () => false));
});

/** A length-delimited field of a protobuf message. */
const field = (number: number, content: Uint8Array | string): Buffer => {
  const bytes = Buffer.from(content as string);
  const length = bytes.length < 128 ? [bytes.length] : [bytes.length & 127 | 128, bytes.length >> 7];
  return Buffer.concat([Buffer.of(number << 3 | 2, ...length), bytes]);
};
const failure = "type.googleapis.com/temporal.api.errordetails.v1.ResourceExhaustedFailure";
/** A `google.rpc.Status` with one detail, by default what the server says of a Workflow that is busy (cause 5, scope 1). */
const status = ({ code = resourceExhausted as number, type = failure, value = Uint8Array.of(8, 5, 16, 1) as Uint8Array } = {}): Buffer =>
  Buffer.concat([Buffer.of(8, code), field(2, "busy"), field(3, Buffer.concat([field(1, type), field(2, value)]))]);
const typed = [status()];

type Ended = readonly [code: number, details: readonly (string | Buffer)[], message?: string];
const closing = "workflow operation can not be applied because workflow is closing";

/** Sends one request of `call` whose transmissions end with `statuses` in turn and then well, and tells what came of it. */
async function requestOf(call: InstanceType<typeof Transmissions>, ...statuses: readonly Ended[]) {
  let sent = 0;
  let ended: number | null = null;
  const deadlines: unknown[] = [];
  const nextCall = (options: Readonly<{ deadline?: unknown }>) => {
    deadlines.push(options.deadline);
    let listener: Listener;
    return {
      start: (_metadata: unknown, given: Listener) => { listener = given; },
      sendMessage: () => undefined,
      sendMessageWithContext: () => undefined,
      halfClose: () => {
        const [code, details, message = ""] = statuses[sent] ?? [0, []];
        sent += 1;
        setImmediate(() => {
          listener.onReceiveMessage({});
          listener.onReceiveStatus({ code, details: message, metadata: { get: (key: string) => key === "grpc-status-details-bin" ? details : [] } });
        });
      },
    };
  };
  await call.run(() => new Promise<void>((resolve) => {
    const request = recordingRetries({} as Interceptor[0], nextCall as unknown as Interceptor[1]);
    request.start({} as Parameters<typeof request.start>[0], { onReceiveMetadata: () => undefined, onReceiveMessage: () => undefined,
      onReceiveStatus: ({ code }) => { ended = code; resolve(); } });
    request.sendMessage({});
    request.halfClose();
  }));
  return { sent, ended, deadlines };
}

/** What `requireWholeAnswer` makes of a refusal after transmissions that ended with `statuses` in turn. */
async function refusedAfter(...statuses: readonly Ended[]): Promise<string> {
  const call = new Transmissions();
  assert.equal((await requestOf(call, ...statuses)).sent, statuses.length + 1, "the SDK repeated it as often as it does by itself");
  try {
    call.requireWholeAnswer("refused");
    return "whole";
  } catch (error) {
    return /may still be taken/u.test(String(error)) ? "in doubt" : String(error);
  }
}

test("only the server's own word that it was exhausted leaves no transmission in doubt", async (context) => {
  context.mock.method(Math, "random", () => 0);
  assert.equal(await refusedAfter(), "whole");
  assert.equal(await refusedAfter([resourceExhausted, typed]), "whole");
  assert.equal(await refusedAfter([resourceExhausted, []]), "in doubt", "a reset stream has the same status");
  assert.equal(await refusedAfter([unavailable, typed]), "in doubt");
  assert.equal(await refusedAfter([unknown, []]), "in doubt");
  assert.equal(await refusedAfter([unavailable, []], [resourceExhausted, typed]), "in doubt", "an earlier one stays in doubt");
});

test("a detail that is not the server's readable word of what was exhausted leaves the transmission in doubt", async (context) => {
  context.mock.method(Math, "random", () => 0);
  await Promise.all(([
    ["an arbitrary byte", Buffer.of(1)],
    ["no byte", Buffer.alloc(0)],
    ["a text", "busy"],
    ["a status cut short", status().subarray(0, -1)],
    ["another code", status({ code: unavailable })],
    ["another type", status({ type: "type.googleapis.com/temporal.api.errordetails.v1.QueryFailedFailure" })],
    ["another type of the same name", status({ type: "type.googleapis.com/example.ResourceExhaustedFailure" })],
    ["a failure without a cause", status({ value: Buffer.alloc(0) })],
    ["a cause this host does not know", status({ value: Buffer.of(8, 99) })],
    ["a cause that is no number", status({ value: field(1, "busy") })],
    ["a status without a detail", Buffer.of(8, resourceExhausted)],
    ["two details", Buffer.concat([status(), field(3, field(1, failure))])],
    ["two statuses", status(), status()],
  ] as const).map(async ([what, ...details]) => {
    assert.equal(await refusedAfter([resourceExhausted, details]), "in doubt", what);
  }));
});

test("a Run that is closing is not asked again by the connection, which leaves no transmission in doubt, and one that is only busy is", async (context) => {
  context.mock.method(Math, "random", () => 0);
  const call = new Transmissions();
  assert.deepEqual(await requestOf(call, [resourceExhausted, typed, closing]), { sent: 1, ended: resourceExhausted, deadlines: [undefined] });
  call.requireWholeAnswer("refused");
  for (const [what, ...ended] of [["busy", resourceExhausted, typed, "Workflow is busy."], ["the words without the server's detail", resourceExhausted, [], closing]] as const) {
    const { sent, ended: last } = await requestOf(new Transmissions(), ended);
    assert.deepEqual([sent, last], [2, 0], what);
  }
});

test("only the server's own words tell that a Run is closing", () => {
  const failed = (code: number, details: string, bytes: readonly (string | Buffer)[]): Error => new Error("the SDK's error", {
    cause: Object.assign(new Error(details), { code, details, metadata: { get: () => bytes } }) });
  assert.equal(runIsClosing(failed(resourceExhausted, closing, typed)), true);
  for (const other of [failed(resourceExhausted, "Workflow is busy.", typed), failed(resourceExhausted, closing, []), failed(unavailable, closing, typed),
    new Error(closing), null]) assert.equal(runIsClosing(other), false);
});

test("a call whose time is over sends nothing, and one that runs out of it is not repeated", async (context) => {
  context.mock.method(Math, "random", () => 0);
  let made = 0;
  await assert.rejects(new Transmissions(Date.now()).run(() => { made += 1; return Promise.resolve(); }), /no longer waits/u);
  assert.equal(made, 0);
  const ends = Date.now() + 200;
  assert.deepEqual(await requestOf(new Transmissions(ends), [resourceExhausted, typed]), { sent: 1, ended: resourceExhausted, deadlines: [ends] },
    "the SDK by itself repeats it later than that");
  const { sent, ended } = await requestOf(new Transmissions(Date.now() + 60_000), [unavailable, []]);
  assert.deepEqual([sent, ended], [2, 0]);
});

test("work that keeps its own pace has each request sent once, whatever its failure", async (context) => {
  context.mock.method(Math, "random", () => 0);
  for (const ended of [[resourceExhausted, typed], [unavailable, []]] as const) {
    const { sent, ended: code } = await sendingOnce(() => sendingBefore(Infinity, () => requestOf(new Transmissions(), ended)));
    assert.deepEqual([sent, code], [1, ended[0]]);
  }
});

test("a request that its call comes to only after its time is not sent", async () => {
  const connection = Connection.lazy({ address: "127.0.0.1:1", interceptors: [recordingRetries] });
  try {
    await assert.rejects(new Transmissions(Date.now() + 50).run(async () => {
      await new Promise((resolve) => setTimeout(resolve, 60));
      return connection.workflowService.getSystemInfo({});
    }), (error: Error) => /no longer waits/u.test(`${error.message} ${String(error.cause)}`));
  } finally {
    await connection.close();
  }
});

test("work with a time bounds every request that it comes to, a call's own time only shortens it, as does a time within it, and only what must be sent all the same has none", async (context) => {
  context.mock.method(Math, "random", () => 0);
  const now = Date.now();
  const [work, call] = [now + 60_000, now + 30_000];
  const endOf = async (limitEpochMs: number, own?: number) =>
    (await sendingBefore(limitEpochMs, () => requestOf(new Transmissions(own)))).deadlines[0];
  assert.deepEqual([await endOf(work), await endOf(work, call), await endOf(call, work)], [work, call, call]);
  assert.deepEqual([await sendingBefore(call, () => endOf(work)), await sendingBefore(work, () => endOf(call))], [call, call]);
  assert.equal(await sendingBefore(now, () => endOf(Infinity)), undefined);
  const connection = Connection.lazy({ address: "127.0.0.1:1", interceptors: [recordingRetries] });
  try {
    await assert.rejects(sendingBefore(now, () => connection.workflowService.getSystemInfo({})),
      (error: Error) => /no longer waits/u.test(`${error.message} ${String(error.cause)}`), "a request without a call's record");
  } finally {
    await connection.close();
  }
});
