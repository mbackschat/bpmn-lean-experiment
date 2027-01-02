/**
 * The name of a handler's own Task Queue (`handler-queue.ts`): one name per engine queue, protocol and operation
 * whatever characters they hold, never one that is too long for Temporal, and what a Worker refuses to register.
 */
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { test } from "node:test";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createHostClientRuntime } = await load("host-runtime") as typeof import("../src/host-runtime.ts");
const { engineQueueOf, engineQueueRefusal, handlerKeysRefusal, handlerQueue, scriptQueue, waitingQueue } = await load("handler-queue") as typeof import("../src/handler-queue.ts");
const { chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");

/** The server's default bound on a Task Queue's name, in bytes (`limit.maxIDLength`, Temporal Server 1.31.2). */
const temporalNameLimit = 1_000;
const bytes = (text: string): number => new TextEncoder().encode(text).length;
/** What a key takes in its queue's name, brackets included. */
const keyBytes = ({ protocol, operation }: { readonly protocol: string; readonly operation: string }): number => bytes(JSON.stringify([protocol, operation]));

test("the queue's name keeps the engine queue, the protocol and the operation apart, whatever characters they hold", () => {
  assert.equal(handlerQueue("bpmn-semantic", { protocol: "urn:p", operation: "ship/order:1" }), '["bpmn-lean-effect","bpmn-semantic","urn:p","ship/order:1"]');
  const parts = ["a", "b", "a,b", 'a","b', "a\"", "\\", "ü"];
  const names = parts.flatMap((queue) => parts.flatMap((protocol) => parts.map((operation) => handlerQueue(queue, { protocol, operation }))));
  assert.equal(new Set(names).size, parts.length ** 3);
});

test("the longest admitted engine queue and handler key give a name Temporal takes", () => {
  const engineQueue = "q".repeat(255);
  assert.equal(engineQueueRefusal(engineQueue), null);
  const key = { protocol: "p".repeat(100), operation: "" };
  const longest = { ...key, operation: "o".repeat(chainCapacity.handlerKeyBytes - keyBytes(key)) };
  assert.equal(keyBytes(longest), chainCapacity.handlerKeyBytes);
  assert.equal(handlerKeysRefusal([longest]), null);
  assert.ok(bytes(handlerQueue(engineQueue, longest)) <= temporalNameLimit);
  // Characters JSON escapes count as they are written.
  const escaped = { protocol: "p", operation: '"'.repeat((chainCapacity.handlerKeyBytes - 8) / 2) };
  assert.equal(keyBytes(escaped), chainCapacity.handlerKeyBytes);
  assert.ok(bytes(handlerQueue(engineQueue, escaped)) <= temporalNameLimit);
  assert.match(engineQueueRefusal('"'.repeat(200)) ?? "", /at most 255/u, "200 quotes are written as 400 bytes");
});

test("the waiting queue's name is no handler's and no engine's, fits Temporal and gives its engine queue back", () => {
  for (const engineQueue of ["bpmn-semantic", "q".repeat(255), 'a","b', "\\", "ü", '["a"]']) {
    const waiting = waitingQueue(engineQueue);
    assert.equal(engineQueueRefusal(engineQueue), null);
    assert.ok(bytes(waiting) <= temporalNameLimit);
    assert.notEqual(engineQueueRefusal(waiting), null, "a waiting queue is no engine queue");
    assert.deepEqual([engineQueueOf(waiting), engineQueueOf(engineQueue)], [engineQueue, engineQueue]);
  }
  assert.equal(waitingQueue("bpmn-semantic"), '["bpmn-lean-waiting","bpmn-semantic"]');
  assert.match(engineQueueRefusal(waitingQueue("bpmn-semantic")) ?? "", /waiting Activities/u);
});

test("the name of the Scripts' queue is no other one's, fits Temporal and is refused as an engine's", () => {
  assert.equal(scriptQueue("bpmn-semantic"), '["bpmn-lean-script","bpmn-semantic"]');
  assert.ok(bytes(scriptQueue("q".repeat(255))) <= temporalNameLimit);
  assert.match(engineQueueRefusal(scriptQueue("bpmn-semantic")) ?? "", /that of its Scripts/u);
});

test("an engine queue that is empty, too long, no text or a handler's own is refused", () => {
  for (const [queue, reason] of [["", /nonempty/u], ["\ud800", /well-formed/u], ["q".repeat(256), /at most 255/u],
    [handlerQueue("q", { protocol: "p", operation: "o" }), /handler's own/u]] as const) {
    assert.match(engineQueueRefusal(queue) ?? "", reason, JSON.stringify(queue));
  }
});

test("an engine queue whose name the SDK reserves is refused, by the names the SDK itself reserves", () => {
  // `@temporalio/common` is no dependency of the host, so its names are read where the SDK's Worker reads them.
  const sdk = createRequire(createRequire(import.meta.url).resolve("@temporalio/worker"))("@temporalio/common/internal/internal-workflow") as {
    readonly throwIfReservedName: (type: "task queue", name: string) => void;
  } & Readonly<Record<"TEMPORAL_RESERVED_PREFIX" | "STACK_TRACE_QUERY_NAME" | "ENHANCED_STACK_TRACE_QUERY_NAME", string>>;
  const reserved = [`${sdk.TEMPORAL_RESERVED_PREFIX}engine`, sdk.TEMPORAL_RESERVED_PREFIX, sdk.STACK_TRACE_QUERY_NAME, sdk.ENHANCED_STACK_TRACE_QUERY_NAME];
  for (const name of reserved) {
    assert.throws(() => { sdk.throwIfReservedName("task queue", name); }, TypeError, name);
    assert.match(engineQueueRefusal(name) ?? "", /reserved by Temporal/u, name);
  }
  for (const name of ["__stack_trace_", "_temporal_engine", "engine__temporal_"]) {
    assert.doesNotThrow(() => { sdk.throwIfReservedName("task queue", name); }, name);
    assert.equal(engineQueueRefusal(name), null, name);
  }
});

test("a handler list with an empty part, a key that is too long or one named twice is refused, and an empty list is not", () => {
  const key = { protocol: "p", operation: "o" };
  assert.equal(handlerKeysRefusal([]), null);
  assert.equal(handlerKeysRefusal([key, { ...key, operation: "o2" }, { ...key, protocol: "p2" }]), null);
  for (const [keys, reason] of [
    [[{ ...key, protocol: "" }], /nonempty/u],
    [[{ ...key, operation: "" }], /nonempty/u],
    [[{ ...key, operation: "\udc00" }], /well-formed/u],
    [[{ ...key, operation: "o".repeat(chainCapacity.handlerKeyBytes) }], /at most 720/u],
    [[key, { ...key, operation: "o2" }, { ...key }], /twice/u],
  ] as const) assert.match(handlerKeysRefusal(keys) ?? "", reason);
});

test("a client refuses an engine queue no Worker can serve before it opens a connection", () => {
  const over = (taskQueue: string) => () => createHostClientRuntime({ address: "127.0.0.1:1", tls: null, namespace: "n", taskQueue, connectTimeoutMs: 1 });
  assert.throws(over("q".repeat(256)), /at most 255/u);
  assert.throws(over(handlerQueue("q", { protocol: "p", operation: "o" })), /handler's own/u);
});
