import assert from "node:assert/strict";
import { test } from "node:test";

import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DamagedEntry } from "@bpmn-lean/platform-contracts";
import { createFailureReporter } from "@bpmn-lean/platform-failure-log";

const minute = 60_000;

type Line = Readonly<{
  event: string;
  family: string;
  repeated?: number;
  others?: number;
  error: Readonly<{ name: string; message?: string; code?: unknown; stack?: readonly string[]; entry?: unknown; processInstanceId?: string; cause?: Line["error"] }>;
}>;

function reporter() {
  const lines: string[] = [];
  const clock = { now: 0 };
  const report = createFailureReporter<"a" | "b">("recoveryFailure", { writeLine: (line) => { lines.push(line); }, now: () => clock.now });
  return { clock, report, told: () => lines.splice(0).map((line) => JSON.parse(line) as Line) };
}

/** An error that was thrown at a place of its own. */
function thrownAt(line: number): Error {
  const error = new Error(`stored value ${line}`);
  error.stack = `Error: stored value ${line}\n    at file://${import.meta.filename}:${line}:1`;
  return error;
}

test("a line names family, class and place of a failure, and never its message", () => {
  const { report, told } = reporter();
  report("a", new TypeError("the customer's name"));
  const [line, ...further] = told();
  assert.deepEqual(further, []);
  assert.deepEqual([line?.event, line?.family, line?.error.name], ["recoveryFailure", "a", "TypeError"]);
  assert.match(line?.error.stack?.[0] ?? "", /failure-reporter\.test\.ts:\d+:\d+$/u);
  assert.ok(!JSON.stringify(line).includes("customer"));
});

test("two diagnoses made at one place are two failures, each with a line of its own", () => {
  const { report, told } = reporter();
  const diagnosed = (diagnosis: FailureDiagnosis) => new DiagnosedFailure(diagnosis);
  for (const diagnosis of [FailureDiagnosis.RequestUnanswered, FailureDiagnosis.TimerStartMissed, FailureDiagnosis.RequestUnanswered]) report("a", diagnosed(diagnosis));
  assert.deepEqual(told().map(({ error }) => error.message), [FailureDiagnosis.RequestUnanswered, FailureDiagnosis.TimerStartMissed]);
});

const damaged = (entry: DamagedEntry): DiagnosedFailure => new DiagnosedFailure(FailureDiagnosis.DefinitionEntryDamaged, { entry, cause: new TypeError("the customer's name") });
const damagedInstance = (processInstanceId: string): DiagnosedFailure => new DiagnosedFailure(FailureDiagnosis.InstanceRecordDamaged, { processInstanceId });

test("each entry that cannot be read has one line that names it by its identity and tells nothing else of it", () => {
  const { clock, report, told } = reporter();
  const starts = Array.from({ length: 20 }, (_, index) => ({ kind: DamagedEntryKind.PlannedStart, processId: "Order", version: 3, scheduleId: `s${String(index)}` }));
  for (let round = 0; round < 3; round += 1) {
    for (const entry of starts) report("a", damaged({ ...entry, dueAt: "the customer's date" } as DamagedEntry));
    for (const id of ["i-1", "i-2"]) report("b", damagedInstance(id));
    clock.now += 5 * minute;
  }
  const lines = told();
  assert.deepEqual(lines.map(({ error }) => error.entry ?? error.processInstanceId), [...starts, "i-1", "i-2"]);
  assert.ok(!JSON.stringify(lines).includes("customer"));

  // It is the same entry for each family that meets it, and where it is the cause of another failure.
  report("b", damaged(starts[0]!));
  report("b", new Error("a version could not be registered", { cause: damaged(starts[1]!) }));
  assert.deepEqual(told(), []);
  report("b", new Error("a version could not be registered", { cause: damaged({ kind: DamagedEntryKind.DefinitionVersion, processId: "Order", version: 4 }) }));
  assert.deepEqual(told().map(({ error }) => error.cause?.entry), [{ kind: "definitionVersion", processId: "Order", version: 4 }]);
});

test("a damaged file of a version has one line with its checksum, and nothing that is no checksum", () => {
  const { report, told } = reporter();
  const file = (sha256: string): DiagnosedFailure => new DiagnosedFailure(FailureDiagnosis.DefinitionFileDamaged, { entry: { kind: DamagedEntryKind.DefinitionFile, processId: "Order", version: 4, sha256 } });
  for (const sha256 of ["a".repeat(64), "b".repeat(64), "a".repeat(64), "the customer's name"]) report("a", file(sha256));
  const entry = { kind: "definitionFile", processId: "Order", version: 4 };
  assert.deepEqual(told().map(({ error }) => error.entry), [{ ...entry, sha256: "a".repeat(64) }, { ...entry, sha256: "b".repeat(64) }, entry]);
});

test("a record at which the program makes a mistake has one line that says so, with the class of the error alone", () => {
  const { clock, report, told } = reporter();
  for (const family of ["a", "b"] as const) {
    for (const processInstanceId of ["i-1", "i-2"]) report(family, new DiagnosedFailure(FailureDiagnosis.RecordNotUnderstood, { processInstanceId, cause: new RangeError("the customer's name") }));
    clock.now += 5 * minute;
  }
  const lines = told();
  assert.deepEqual(lines.map(({ error }) => [error.message, error.processInstanceId, error.cause?.name]), ["i-1", "i-2"].map((id) => [FailureDiagnosis.RecordNotUnderstood, id, "RangeError"]));
  assert.ok(!JSON.stringify(lines).includes("customer"));
});

test("a past release that cannot be read has one line, by its ID", () => {
  const { clock, report, told } = reporter();
  const release = (entry: DamagedEntry) => new DiagnosedFailure(FailureDiagnosis.InstanceReleaseDamaged, { entry });
  const entry = { kind: DamagedEntryKind.InstanceRelease, releaseId: "0d9f6b54-6f0e-4a5b-9a53-000000000001" };
  report("a", release({ ...entry, actorId: "the customer" } as DamagedEntry));
  clock.now += 5 * minute;
  report("a", release(entry));
  report("a", release({ ...entry, releaseId: 5 } as unknown as DamagedEntry));
  assert.deepEqual(told().map(({ error }) => error.entry), [entry, { kind: "instanceRelease" }]);
});

test("a waiting version that does not tell its process has one line, whatever is deployed after it", () => {
  const { clock, report, told } = reporter();
  for (const version of [1, 1, 2]) {
    report("a", new Error("a version waits", { cause: new DiagnosedFailure(FailureDiagnosis.WaitingVersionNameless, { entry: { kind: DamagedEntryKind.DefinitionVersion, version } }) }));
    clock.now += 5 * minute;
  }
  assert.deepEqual(told().map(({ error }) => error.cause?.entry), [1, 2].map((version) => ({ kind: "definitionVersion", version })));
});

test("a part of an identity of another form is left out, and an unknown kind names nothing", () => {
  const { report, told } = reporter();
  report("a", damaged({ kind: DamagedEntryKind.TimerStart, processId: 5, version: "the customer" } as unknown as DamagedEntry));
  report("a", damaged({ kind: "the customer", processId: "Order" } as unknown as DamagedEntry));
  assert.deepEqual(told().map(({ error }) => error.entry), [{ kind: "timerStart" }, undefined]);
});

test("after a thousand entries that are told one by one the others share a line in five minutes", () => {
  const { clock, report, told } = reporter();
  for (let index = 0; index < 1_200; index += 1) report("a", damagedInstance(String(index)));
  assert.equal(told().length, 1_001);
  clock.now = 5 * minute;
  report("a", damagedInstance("one more"));
  assert.deepEqual(told().map(({ repeated }) => repeated), [199]);
});

test("the same failure is told again after five minutes, with the number that was not told", () => {
  const { clock, report, told } = reporter();
  const same = (code: number) => Object.assign(thrownAt(1), { code });
  report("a", same(14));
  clock.now = 5 * minute - 1;
  report("a", same(14));
  report("a", same(14));
  assert.deepEqual(told().map(({ repeated }) => repeated), [undefined]);

  report("a", same(7));
  report("a", thrownAt(2));
  report("b", same(14));
  assert.deepEqual(told().map(({ family, error }) => [family, error.code]), [["a", 7], ["a", undefined], ["b", 14]], "another code, place or family is another failure");

  clock.now = 5 * minute;
  report("a", same(14));
  assert.deepEqual(told().map(({ repeated }) => repeated), [2]);
  clock.now = 10 * minute;
  report("a", same(14));
  assert.deepEqual(told().map(({ repeated }) => repeated), [undefined]);
});

test("a family whose failures differ all the time writes 17 lines in five minutes and hides no other family's", () => {
  const { clock, report, told } = reporter();
  for (let place = 1; place <= 1_000; place += 1) report("a", thrownAt(place));
  report("b", thrownAt(1));
  const first = told();
  assert.deepEqual(first.map(({ family }) => family), [...Array<string>(17).fill("a"), "b"]);
  assert.deepEqual(first.map(({ others }) => others).slice(15), [undefined, 0, undefined]);

  clock.now = 5 * minute;
  for (let place = 2_001; place <= 3_000; place += 1) report("a", thrownAt(place));
  const second = told();
  assert.equal(second.length, 17);
  assert.equal(second.at(-1)?.others, 983, "what was not told is counted");
});

test("a sink or a clock that fails never reaches the caller", () => {
  const broken = () => { throw new Error("closed"); };
  assert.doesNotThrow(() => { createFailureReporter("event", { writeLine: broken })("a", new Error("cause")); });
  assert.doesNotThrow(() => { createFailureReporter("event", { writeLine: () => undefined, now: broken })("a", new Error("cause")); });
});

test("a damaged file's line says that its repair brings a new version into use", () => {
  assert.match(FailureDiagnosis.DefinitionFileDamaged, /deploy the same files again, which repairs them.*makes a new version, which is in use at once and ends the timer of the one before.*"Repairing a stored file"/u);
});
