import assert from "node:assert/strict";
import { test } from "node:test";

import { askedOf, silentWord, type Asked, type Halves } from "./silent-rows.ts";

const data = (value: unknown) => ({ payloads: [{ data: new TextEncoder().encode(JSON.stringify(value)) }] });
const at = (ms: number) => ({ seconds: Math.floor(ms / 1_000), nanos: ms % 1_000 * 1e6 });
const search = (id: number, ms: number, worker: string, found: unknown) => [
  { eventId: id, eventTime: at(ms), activityTaskScheduledEventAttributes: { activityType: { name: "findReceivers" } } },
  { eventId: id + 1, eventTime: at(ms + 100), activityTaskStartedEventAttributes: { scheduledEventId: id, identity: worker } },
  { eventId: id + 2, eventTime: at(ms + 200), activityTaskCompletedEventAttributes: { scheduledEventId: id, result: data(found) } },
];

test("a command's history tells each search, its Worker, whom it met silent and how the command ended", () => {
  const events = [{ eventId: 1, eventTime: at(1_000) }, ...search(5, 2_000, "worker-1", { kind: "later", silent: "S" }), ...search(11, 9_000, "worker-2", { kind: "later", silent: "S" }),
    { eventId: 15, eventTime: at(10_000), workflowExecutionCompletedEventAttributes: { result: data({ kind: "refused", code: "no-answer", silent: "S" }) } }];
  assert.deepEqual(askedOf(events as never), { fromMs: 1_000, toMs: 10_000, kind: "refused", code: "no-answer", silent: "S", events: 8,
    searches: [{ startedMs: 2_100, worker: "worker-1", kind: "later", silent: "S" }, { startedMs: 9_100, worker: "worker-2", kind: "later", silent: "S" }] });
});

const refused: Asked = { fromMs: 0, toMs: 1, kind: "refused", code: "no-answer", silent: "S", events: 0, searches: [] };
const halves: Halves = { messages: [200, 200], p95Ms: [400, 500], finishedAMinute: [60, 59], lost: 0, foundNobody: 0, silentAnswered: 0, partLostTasks: 0, machinePercent: 50 };
const rule = { mostAsked: 10, refused: [refused], openMs: 601_000 };
test("each limit alone refutes, and what makes an arm say nothing does not", () => {
  const word = (more: Partial<Halves>, its: Partial<Parameters<typeof silentWord>[1] & object> = {}) => silentWord({ ...halves, ...more }, { ...rule, ...its }).word;
  assert.equal(word({}), "NOT REFUTED");
  for (const more of [{ p95Ms: [400, 901] }, { p95Ms: [4_900, 5_001] }, { finishedAMinute: [60, 53] }, { lost: 1 }, { foundNobody: 1 }] as const) assert.equal(word(more), "REFUTED", JSON.stringify(more));
  for (const its of [{ mostAsked: 11 }, { refused: [{ ...refused, silent: null }] }, { openMs: 721_000 }]) assert.equal(word({}, its), "REFUTED", JSON.stringify(its));
  for (const more of [{ messages: [179, 200] }, { silentAnswered: 1 }, { machinePercent: 91 }, { partLostTasks: 1 }] as const) assert.equal(word(more), "SAYS NOTHING", JSON.stringify(more));
  assert.equal(silentWord(halves, null).word, "NOT REFUTED");
});
