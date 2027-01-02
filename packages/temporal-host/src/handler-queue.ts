/**
 * The Task Queues beside the engine's: one per handler of an effect, the one of the Activities that wait for the
 * population ingress and the one of the Scripts. Each handler key, a protocol and an operation, has a queue of its own, so an
 * effect waits for a Worker that serves its handler and no other Worker takes it. The name follows from the engine queue
 * the Workflow runs on, which Continue-As-New keeps, and the key, which the committed state holds; so nothing stores or
 * configures it, and an effect that runs again goes where it went before. This is the only place that forms the name:
 * the Workflow sends to it and the Worker serves it.
 */
import { canonicalJson } from "./canonical-json.js";
import { canonicalBytes, chainCapacity } from "./capacity.js";
import type { HandlerKey } from "./handler-contract.js";

const mark = "bpmn-lean-effect";
const waitingMark = "bpmn-lean-waiting";
const scriptMark = "bpmn-lean-script";

/**
 * The bound on an engine queue's name, as JSON writes it without its quotes. With the longest key
 * (`chainCapacity.handlerKeyBytes`) a handler queue's name takes 997 bytes, within the 1,000 Temporal Server 1.31.2
 * takes by default (`limit.maxIDLength`). A server on MySQL stores 255 (`schema/mysql/v8/temporal/schema.sql`,
 * `task_queue_id`), which this does not check, since neither the Workflow nor a Worker can see the server's store.
 */
export const engineQueueBytes = 255;

export function handlerQueue(engineQueue: string, { protocol, operation }: HandlerKey): string {
  return canonicalJson([mark, engineQueue, protocol, operation]);
}

/**
 * The Task Queue of the Activities that send the population ingress an Update and wait for its answer
 * (`WaitingActivity`). The ingress answers only after Activities of its own, which it schedules on the engine's queue. On one
 * queue, enough waiting ones held every place, and the population stood.
 */
export function waitingQueue(engineQueue: string): string {
  return canonicalJson([waitingMark, engineQueue]);
}

/**
 * The Task Queue of the Scripts, of which a Worker takes no more than it has processes for them. The others wait here and hold
 * nothing. On the engine's queue, more than a hundred at once would hold every place of its Activities while they wait for a process, and
 * the population would stand as it did for `waitingQueue`'s.
 */
export function scriptQueue(engineQueue: string): string {
  return canonicalJson([scriptMark, engineQueue]);
}

/** PROBE: the Task Queue of the parts, the key and the command Workflows and of their Activities. */
export function intakeQueue(engineQueue: string): string {
  return canonicalJson(["bpmn-lean-intake", engineQueue]);
}

/** PROBE: the Task Queue of the searches alone, so that none that waits holds up the Activities which open parts. */
export function searchQueue(engineQueue: string): string {
  return canonicalJson(["bpmn-lean-search", engineQueue]);
}

/** PROBE: the Task Queue of the rooms' questions alone. Each lasts up to five seconds, and a hundred rooms that ask at once would hold every place for the steps of the healthy Messages. */
export function roomQueue(intakeQueueName: string): string {
  return canonicalJson(["bpmn-lean-rooms", intakeQueueName]);
}

/** The engine's queue of an Activity that runs on `taskQueue`: every Workflow an Activity starts runs there, never on a waiting queue, which no Worker serves Workflows from. */
export function engineQueueOf(taskQueue: string): string {
  return taskQueue.startsWith(`["${waitingMark}",`) ? (JSON.parse(taskQueue) as readonly [string, string])[1] : taskQueue;
}

/**
 * The names `Worker.create` refuses as a Task Queue, while the SDK's client takes them, so that work would wait there for
 * good. The SDK keeps them in `@temporalio/common`, which is no dependency of the host, so `handler-queue.test.ts` holds
 * these to its own.
 */
const reservedPrefix = "__temporal_";
const reservedNames: readonly string[] = ["__stack_trace", "__enhanced_stack_trace"];

/** Why `text` can be no part of a queue's name, `null` when it can. */
function textRefusal(text: string): string | null {
  return text.length === 0 ? "must be nonempty" : text.isWellFormed() ? null : "must be well-formed Unicode";
}

/** Why a Worker cannot serve `engineQueue` as the engine's own, `null` when it can; a client refuses to start work on such a queue. */
export function engineQueueRefusal(engineQueue: string): string | null {
  const text = textRefusal(engineQueue);
  if (text !== null) return `the engine's Task Queue ${text}`;
  if (canonicalBytes(engineQueue) - canonicalBytes("") > engineQueueBytes) {
    return `the engine's Task Queue must take at most ${String(engineQueueBytes)} bytes`;
  }
  if (engineQueue.startsWith(reservedPrefix) || reservedNames.includes(engineQueue)) {
    return `the engine's Task Queue must not have a name reserved by Temporal: ${engineQueue}`;
  }
  if (engineQueue.startsWith(`["${waitingMark}",`)) return "the engine's Task Queue must not be that of its waiting Activities";
  if (engineQueue.startsWith(`["${scriptMark}",`)) return "the engine's Task Queue must not be that of its Scripts";
  return engineQueue.startsWith(`["${mark}",`) ? "the engine's Task Queue must not be a handler's own" : null;
}

/**
 * Why a Worker cannot serve the handler `key`, `null` when it can. A chain asks the same before it commits an effect with
 * the key (`chain-candidate.ts`), so none commits that would wait for a Worker nobody can start.
 */
export function handlerKeyRefusal(key: HandlerKey): string | null {
  const text = textRefusal(key.protocol) ?? textRefusal(key.operation);
  if (text !== null) return text;
  return canonicalBytes([key.protocol, key.operation]) > chainCapacity.handlerKeyBytes
    ? `must take at most ${String(chainCapacity.handlerKeyBytes)} bytes` : null;
}

/** Why a Worker cannot serve `keys` together, `null` when it can; none at all is a Worker without handlers. */
export function handlerKeysRefusal(keys: readonly HandlerKey[]): string | null {
  const seen = new Set<string>();
  for (const key of keys) {
    const name = canonicalJson([key.protocol, key.operation]);
    const refusal = handlerKeyRefusal(key);
    if (refusal !== null) return `the protocol and operation of a handler ${refusal}: ${name}`;
    if (seen.has(name)) return `a handler is registered twice: ${name}`;
    seen.add(name);
  }
  return null;
}
