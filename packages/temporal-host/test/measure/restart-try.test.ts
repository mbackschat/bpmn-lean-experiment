/** What the measurement of a restart builds on, before a server depends on it. It reads only what the mainline has too. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Scheduling, processInstanceWorkflowId } from "@bpmn-lean/temporal-host/client";
import { createMemoryProcessHost } from "@bpmn-lean/temporal-host/memory-host";

import { Held, Kind, deliveredWord, lost, nobody, noticed, storedDelivery, tasksSince, word, type Asked } from "./restart-rows.ts";
import { End, runOf } from "./task-rows.ts";
import { keyOf, keyedPublicationOf, paid, publicationOf, standing, startOf } from "./throughput-model.ts";

test("a Message finds exactly its instance among others, by the business key and by a variable, and sent again it has the first answer", { timeout: 20_000 }, async () => {
  const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
  const host = createMemoryProcessHost({ taskQueue: "q" });
  const population = host.createPopulation("q", config);
  const program = await standing();
  const deployed = await population.registerDeployment({ deploymentRequestId: "waits", label: null, digest: "waits", program });
  assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
  const ids = ["w1-1", "w1-2", "w1-3"];
  for (const id of ids) assert.equal((await host.start({ workflowId: processInstanceWorkflowId("q", id), program, config, population: { population: "q", deploymentId: deployed.deploymentId }, start: startOf(id) })).outcome, "committed");
  const publish = async (command: ReturnType<typeof publicationOf>): Promise<unknown> => {
    const answer = await population.command("publish", command);
    return "resolution" in answer ? (answer.resolution as { readonly kind?: string }).kind : answer;
  };
  const states = async (): Promise<unknown[]> => Promise.all(ids.map(async (id) => (await host.hostView(processInstanceWorkflowId("q", id))).view?.status));
  for (let again = 0; again < 2; again += 1) {
    assert.equal(await publish(keyedPublicationOf("to-w1-1", paid, keyOf("w1-1"))), "committed");
    assert.equal(await publish(publicationOf("to-w1-3", paid, "w1-3")), "committed");
    assert.deepEqual(await states(), ["completed", "running", "completed"]);
  }
});

const asked = (kind: Kind, instance: string, sentMs: number, answeredMs: number | null): Asked => ({ kind, instance, sentMs, answeredMs, refusals: [], failures: new Map(), last: null });

test("what was answered and is not so is lost, and what was never answered is not", () => {
  const book = [asked(Kind.Start, "a", 0, 1), asked(Kind.Start, "b", 0, 1), asked(Kind.Message, "b", 2, 3), asked(Kind.Start, "c", 0, null), asked(Kind.Start, "d", 0, 1), asked(Kind.Message, "d", 2, null)];
  const held = (more: Readonly<Record<string, Held>>) => new Map(Object.entries({ a: Held.Waits, b: Held.Ended, d: Held.Waits, ...more }));
  assert.deepEqual(lost(book, held({})), []);
  assert.deepEqual(lost(book, held({ d: Held.Ended })), []);
  assert.deepEqual(lost(book, held({ a: Held.Ended })), ["the start of a was answered, and it ended"]);
  assert.deepEqual(lost(book, held({ b: Held.Waits })), ["the start of b was answered, and it waits", "the Message for b was answered, and it waits"]);
  assert.equal(lost(book, new Map()).length, 4);
  assert.deepEqual(lost([asked(Kind.Start, "a", 0, 1), { ...asked(Kind.Message, "a", 2, null), refusals: [nobody] }], held({})), ["the Message for a found nobody"]);
});

test("a first answer counts from the new Worker alone, and the bar is for the slower kind", () => {
  const times = { stopMs: 10_000, stoppedMs: 12_000, readyMs: 18_000 };
  const book = [asked(Kind.Start, "a", 1_000, 2_000), asked(Kind.Start, "b", 9_500, 11_000), asked(Kind.Start, "c", 13_000, 25_000), asked(Kind.Start, "d", 14_000, null)];
  assert.deepEqual(noticed(book, Kind.Start, times), { sent: 4, stopToFirstS: 15, readyToFirstS: 7, longestWaitS: 12, neverAnswered: 1 });
  assert.deepEqual(noticed(book, Kind.Message, times), { sent: 0, stopToFirstS: null, readyToFirstS: null, longestWaitS: null, neverAnswered: 0 });
  assert.equal(word([7, 30], [], true), "MET");
  assert.match(word([7, 30.1], [], true), /^MISSED: the first answer/u);
  assert.match(word([7, null], ["x"], true), /^MISSED: no answer at all; 1 lost$/u);
  assert.match(word([7, 8], [], false), /^MET \(only for comparison/u);
});

test("a Workflow Task that is open as the history is read stands there with its time so far", () => {
  const event = (eventId: number, at: number, more: object) => ({ eventId, eventTime: { seconds: at, nanos: 0 }, ...more });
  const run = runOf("one", [event(1, 0, { workflowExecutionStartedEventAttributes: { workflowTaskTimeout: { seconds: 10 } } }),
    event(2, 1, { workflowTaskScheduledEventAttributes: { attempt: 1 } }), event(3, 1, { workflowTaskStartedEventAttributes: { identity: "worker-1" } }), event(4, 2, { workflowTaskCompletedEventAttributes: {} }),
    event(5, 11, { workflowTaskScheduledEventAttributes: { attempt: 1 } }), event(6, 11, { workflowTaskStartedEventAttributes: { identity: "worker-1" } }), event(7, 21, { workflowTaskTimedOutEventAttributes: { timeoutType: 1 } }),
    event(8, 21, { workflowTaskScheduledEventAttributes: { attempt: 2 } })] as unknown as Parameters<typeof runOf>[1]);
  assert.deepEqual(tasksSince([run], 10_000, 40_000).map(({ attempt, fromS, toS, end }) => [attempt, fromS, toS, end]), [[1, 1, 11, End.Late], [2, null, 30, End.Open]]);
});

test("the history alone tells whether an answered Message is stored, and what its instance still waits for", () => {
  const told = (kind: string) => ({ success: { payloads: [{ data: new TextEncoder().encode(JSON.stringify({ outcome: { kind }, handOver: null })) }] } });
  const events = (kind: string) => [
    { eventId: 5, activityTaskScheduledEventAttributes: { activityType: { name: "registerPopulation" } } }, { eventId: 7, activityTaskCompletedEventAttributes: { scheduledEventId: 5 } },
    { eventId: 9, workflowExecutionUpdateCompletedEventAttributes: { meta: { updateId: "settle:1" }, outcome: told("other") } },
    { eventId: 14, workflowExecutionUpdateCompletedEventAttributes: { meta: { updateId: "delivery-sha256:ab" }, outcome: told(kind) } },
    { eventId: 15, activityTaskScheduledEventAttributes: { activityType: { name: "registerPopulation" } } }] as unknown as Parameters<typeof storedDelivery>[0];
  assert.deepEqual(storedDelivery(events("committed")), { word: "committed", atEvent: 14, waitsFor: ["registerPopulation"] });
  assert.deepEqual(storedDelivery(events("committed").slice(0, 3)), { word: null, atEvent: null, waitsFor: [] });
  assert.equal(storedDelivery(events("failed")).word, "failed");
  const one = (word: string | null, ended: boolean) => ({ instance: "a", word, waitsFor: [], ended });
  assert.match(deliveredWord([one("committed", true), one(null, true)]), /^LOST: 1 of 2/u);
  assert.match(deliveredWord([one("committed", true), one("committed", false)]), /^STORED, every one of 2, but 1 did not end/u);
  assert.match(deliveredWord([one("committed", true)]), /and every one ended$/u);
  assert.match(deliveredWord([]), /^NO MESSAGE/u);
});
