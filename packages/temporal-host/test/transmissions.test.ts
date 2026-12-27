/**
 * What the connection records of a call's transmissions, through the SDK's own request path: that an interceptor runs once
 * per request and within the call that made it is the SDK's doing, and a release that changed it would hide every repeat.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Connection } from "@temporalio/client";

const { Transmissions, recordingRetries } = await import(new URL("../dist/transmissions.js", import.meta.url).href) as
  typeof import("../src/transmissions.ts");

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

/** A call whose transmissions end with `statuses` in turn; what `requireWholeAnswer` makes of a refusal after them. */
async function refusedAfter(...statuses: readonly (readonly [code: number, typed: boolean])[]): Promise<string> {
  let sent = 0;
  const nextCall = () => {
    let listener: Listener;
    return {
      start: (_metadata: unknown, given: Listener) => { listener = given; },
      sendMessage: () => undefined,
      sendMessageWithContext: () => undefined,
      halfClose: () => {
        const [code, typed] = statuses[sent] ?? [0, false];
        sent += 1;
        setImmediate(() => {
          listener.onReceiveMessage({});
          listener.onReceiveStatus({ code, details: "", metadata: { get: (key: string) => typed && key === "grpc-status-details-bin" ? [Buffer.of(1)] : [] } });
        });
      },
    };
  };
  const call = new Transmissions();
  await call.run(() => new Promise<void>((resolve) => {
    const request = recordingRetries({} as Interceptor[0], nextCall as unknown as Interceptor[1]);
    request.start({} as Parameters<typeof request.start>[0], { onReceiveMetadata: () => undefined, onReceiveMessage: () => undefined, onReceiveStatus: () => { resolve(); } });
    request.sendMessage({});
    request.halfClose();
  }));
  assert.equal(sent, statuses.length + 1, "the SDK repeated it as often as it does by itself");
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
  assert.equal(await refusedAfter([resourceExhausted, true]), "whole");
  assert.equal(await refusedAfter([resourceExhausted, false]), "in doubt", "a reset stream has the same status");
  assert.equal(await refusedAfter([unavailable, true]), "in doubt");
  assert.equal(await refusedAfter([unknown, false]), "in doubt");
  assert.equal(await refusedAfter([unavailable, false], [resourceExhausted, true]), "in doubt", "an earlier one stays in doubt");
});
