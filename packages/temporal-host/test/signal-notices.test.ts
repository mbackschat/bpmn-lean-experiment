/** What the ingress keeps of the Signals that were cut or failed, within the one room both lists have (`signal-notices.ts`). */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { SignalFailure, SignalNotices } from "../src/signal-notices.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { canonicalBytes } = await load("capacity") as typeof import("../src/capacity.ts");
const { noNotices, noticeBytes, noticesKept, widestNotices, withCutSignals, withFailedSignal } = await load("signal-notices") as typeof import("../src/signal-notices.ts");

const failure = (index: number, over: Partial<SignalFailure> = {}): SignalFailure =>
  ({ deploymentId: 1, elementId: `Catch${String(index)}`, code: "unknown-variable", atMs: 1_000 + index, senderId: "S", receiver: { kind: "waits", processInstanceId: "R" }, ...over });
const failing = (failures: readonly SignalFailure[], held: SignalNotices = noNotices): SignalNotices => failures.reduce(withFailedSignal, held);
const numbered = (count: number): readonly number[] => Array.from({ length: count }, (_, index) => index);
const steps = ({ failed }: SignalNotices) => failed.map(({ elementId }) => elementId);

test("a cause is one line however often it happens, with its number, first and last time and the newest names, and the newest line", () => {
  const { failed } = failing([failure(1), failure(2), failure(1, { atMs: 9_000, senderId: "T", receiver: { kind: "waits", processInstanceId: "Q" } })]);
  assert.deepEqual(failed.map(({ elementId, count, firstMs, lastMs, senderId, receiver }) => [elementId, count, firstMs, lastMs, senderId, receiver]), [
    ["Catch2", 1, 1_002, 1_002, "S", { kind: "waits", processInstanceId: "R" }], ["Catch1", 2, 1_001, 9_000, "T", { kind: "waits", processInstanceId: "Q" }]]);
});

test("several that failed alike at once count as many and name the last, and the next one goes on from them", () => {
  const silent = (times: number, processInstanceId: string) => failure(1, { deploymentId: null, elementId: null, receiver: { kind: "mayWait", processInstanceId }, times });
  assert.deepEqual(failing([silent(3, "Q"), silent(2, "R")]).failed.map(({ count, receiver }) => [count, receiver]), [[5, { kind: "mayWait", processInstanceId: "R" }]]);
});

test("a clock that steps back never puts the last time of a cause before its first", () => {
  assert.deepEqual(failing([failure(1), failure(1, { atMs: 400 })]).failed.map(({ firstMs, lastMs, count }) => [firstMs, lastMs, count]), [[1_001, 1_001, 2]]);
  assert.deepEqual(failing([failure(1), failure(1, { atMs: 5_000 }), failure(1, { atMs: 3_000 })]).failed.map(({ firstMs, lastMs }) => [firstMs, lastMs]), [[1_001, 5_000]]);
});

test("another deployment, step or code is another cause, and the ninth takes the place of the one that was silent longest", () => {
  assert.equal(failing([failure(1), failure(1, { deploymentId: 2 }), failure(1, { code: "closure-bound" }), failure(2)]).failed.length, 4);
  const nine = failing([...numbered(noticesKept).map((index) => failure(index)), failure(0), failure(noticesKept)]);
  assert.deepEqual(steps(nine), ["Catch2", "Catch3", "Catch4", "Catch5", "Catch6", "Catch7", "Catch0", "Catch8"]);
});

// A generated name takes 97 bytes at most, and an element and a code of an ordinary model 40.
test("with names of a hundred bytes all lines of both lists have room", () => {
  const long = (name: string, index: number, bytes = 100) => `${name}${String(index)}`.padEnd(bytes, "x");
  const { cut, failed } = failing(numbered(noticesKept).map((index) => failure(index, { deploymentId: 4_096, elementId: long("Catch", index, 40), atMs: 1_800_000_000_000,
    code: long("code", 0, 40), senderId: long("S", index), receiver: { kind: "waits", processInstanceId: long("R", index) } })),
  withCutSignals(noNotices, numbered(noticesKept).map((index) => long("T", index)), 1_800_000_000_000, []));
  assert.deepEqual([cut.length, failed.length], [noticesKept, noticesKept]);
});

test("with every name at its widest the room holds the newest two failures and the newest cut Signal, whole", () => {
  const widest = Number.MAX_SAFE_INTEGER;
  const name = (index: number) => String(index).padStart(1_024, "I");
  const failures = numbered(noticesKept).map((index) => failure(index, { deploymentId: 4_096, elementId: String(index).padStart(255, "E"), code: "c".repeat(64), atMs: widest,
    senderId: name(index), receiver: { kind: "waits", processInstanceId: name(index) } }));
  const cuts = withCutSignals(noNotices, numbered(noticesKept).map(name).reverse(), widest, []);
  for (const notices of [failing(failures, cuts), withCutSignals(failing(failures), numbered(noticesKept).map(name).reverse(), widest, [])]) {
    assert.deepEqual([notices.failed.slice(-2).map(({ senderId }) => senderId), notices.cut.at(-1)?.processInstanceId], [[name(6), name(7)], name(7)]);
    assert.ok(canonicalBytes(notices) <= noticeBytes);
  }
  assert.equal(canonicalBytes(widestNotices), noticeBytes);
});

test("a name that takes more than one may is not kept, and its line stands without it", () => {
  const escaped = "\u0001".repeat(1_024);
  const { failed: [line] } = failing([failure(1, { senderId: escaped, receiver: { kind: "start", processId: "Order" } })]);
  assert.deepEqual([line?.senderId, line?.receiver, line?.count], [null, { kind: "start", processId: "Order" }, 1]);
  assert.deepEqual(withCutSignals(noNotices, [escaped], 5, []).cut, [{ processInstanceId: null, atMs: 5, reached: 0 }]);
});
