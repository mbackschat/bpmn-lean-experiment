import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { createStderrInternalFailureReporter } from "@bpmn-lean/platform-server";

const report = {
  route: "DefinitionHttpRoutes",
  method: "POST",
  path: "/api/v1/definitions/Process_1/versions/1/start",
} as const;

test("writes exactly one JSON line per report with the error's class, codes and throw sites", () => {
  const lines: string[] = [];
  const reporter = createStderrInternalFailureReporter((line) => lines.push(line));

  reporter({ ...report, error: new TypeError("store unavailable") });

  assert.equal(lines.length, 1);
  assert.equal(lines[0]!.endsWith("\n"), true);
  assert.equal(lines[0]!.slice(0, -1).includes("\n"), false);
  const record = JSON.parse(lines[0]!) as Record<string, unknown>;
  assert.deepEqual(Object.keys(record), ["event", "route", "method", "path", "error"]);
  assert.deepEqual({ ...record, error: undefined }, {
    event: "internalFailure",
    ...report,
    error: undefined,
  });
  const rendered = record.error as Record<string, unknown>;
  assert.deepEqual(Object.keys(rendered), ["name", "stack"]);
  assert.equal(rendered.name, "TypeError");
  assert.match((rendered.stack as readonly string[])[0]!, /^file:.*internal-failure-stderr-reporter\.test\.ts:\d+:\d+$/u);
});

test("renders the cause chain with our own diagnosis, so a wrapped failure is still told", () => {
  const lines: string[] = [];
  const reporter = createStderrInternalFailureReporter((line) => lines.push(line));
  const cyclic = new Error("cycle");
  (cyclic as { cause?: unknown }).cause = cyclic;
  const error = new DiagnosedFailure(FailureDiagnosis.OpenTasksUnreadable, {
    processInstanceId: "host-1",
    cause: new DiagnosedFailure(FailureDiagnosis.TaskAssignee, { cause: cyclic }),
  });

  reporter({ ...report, error });

  type Rendered = { name?: string; message?: string; processInstanceId?: string; cause?: Rendered };
  const rendered = (JSON.parse(lines[0]!) as { error: Rendered }).error;
  assert.deepEqual([rendered.name, rendered.message, rendered.processInstanceId], [
    "DiagnosedFailure", "The Process instance has open tasks that cannot be read", "host-1",
  ]);
  assert.equal(rendered.cause?.message, "The User Task carries an assignee, which the Work contract cannot present");
  assert.equal(rendered.cause.processInstanceId, undefined);
  let depth = 0;
  for (let link: Rendered | undefined = rendered; link !== undefined; link = link.cause) depth += 1;
  assert.equal(depth, 9);
});

test("tells the codes a dependency's failure carries", () => {
  const lines: string[] = [];
  const reporter = createStderrInternalFailureReporter((line) => lines.push(line));
  class DatabaseError extends Error {}
  const database = new DatabaseSync(":memory:");
  let refused: unknown;
  try {
    database.exec("CREATE TABLE t (a UNIQUE) STRICT");
  } catch (error: unknown) {
    refused = error;
  } finally {
    database.close();
  }

  for (const error of [
    Object.assign(new Error("connect"), { code: "ECONNREFUSED" }),
    Object.assign(new DatabaseError("invalid input"), { code: "22P02" }),
    Object.assign(new Error("unavailable"), { code: 14 }),
    refused,
    Object.assign(new RangeError("too large"), { code: "ERR_OUT_OF_RANGE" }),
    new Error("none"),
  ]) reporter({ ...report, error });

  assert.deepEqual(lines.map((line) => {
    const { error } = JSON.parse(line) as { error: { name: string; code?: unknown; errcode?: unknown } };
    return [error.name, error.code, error.errcode];
  }), [
    ["Error", "ECONNREFUSED", undefined],
    ["DatabaseError", "22P02", undefined],
    ["Error", 14, undefined],
    ["Error", "ERR_SQLITE_ERROR", 1],
    ["RangeError", "ERR_OUT_OF_RANGE", undefined],
    ["Error", undefined, undefined],
  ]);
});

test("tells where in the platform and in Node's modules an error was thrown", () => {
  const lines: string[] = [];
  const reporter = createStderrInternalFailureReporter((line) => lines.push(line));
  let thrown: unknown;
  try {
    readFileSync("/nowhere/at-all");
  } catch (error: unknown) {
    thrown = error;
  }

  reporter({ ...report, error: thrown });

  const { code, stack } = (JSON.parse(lines[0]!) as { error: { code: string; stack: readonly string[] } }).error;
  assert.equal(code, "ENOENT");
  assert.match(stack[0]!, /^node:fs:\d+:\d+$/u);
  assert.ok(stack.some((site) => /^file:.*internal-failure-stderr-reporter\.test\.ts:\d+:\d+$/u.test(site)));
});

test("tells of a thrown non-Error only its type", () => {
  const lines: string[] = [];
  const reporter = createStderrInternalFailureReporter((line) => lines.push(line));

  reporter({ ...report, error: "plain string" });
  reporter({ ...report, error: Object.create(null) });

  assert.deepEqual(lines.map((line) => (JSON.parse(line) as { error: unknown }).error), [{ name: "string" }, { name: "object" }]);
});

test("never throws into the request path when the sink fails", () => {
  const reporter = createStderrInternalFailureReporter(() => {
    throw new Error("stderr closed");
  });

  assert.doesNotThrow(() => reporter({ ...report, error: new Error("cause") }));
});
