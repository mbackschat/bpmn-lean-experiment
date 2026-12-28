import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { AuditSearchService, SqliteAuditRepository } from "@bpmn-lean/platform-audit";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import { IncidentHttpRoutes, PostgresqlIncidentSnapshotReader } from "@bpmn-lean/platform-operate";
import { createStderrInternalFailureReporter } from "@bpmn-lean/platform-server";
import { WorkHttpRoutes } from "@bpmn-lean/platform-work";

import { registration } from "../../../modules/operate/test/execution-publication-fixture.ts";

const marker = "PRIVATE204";

/** The lines the reporter writes while `use` runs, as the container log receives them. */
async function linesOf(use: (reporter: InternalFailureReporter) => unknown): Promise<readonly string[]> {
  const lines: string[] = [];
  await use(createStderrInternalFailureReporter((line) => lines.push(line)));
  return lines;
}

const report = { route: "Routes", method: "GET", path: "/api/v1/x" } as const;

test("a stored SQLite value never reaches the log line of the request it fails", async () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-log-privacy-"));
  const databaseFile = join(directory, "audit.sqlite");
  try {
    const first = new SqliteAuditRepository(databaseFile);
    await first.record({
      ordinal: 1,
      event: {
        eventId: "event-1",
        actorId: "actor-1",
        recordedAt: "2026-08-17T12:00:00.000Z",
        hostingProcessInstanceId: "host-1",
        taskId: { processInstanceId: "host-1", elementId: "Review", activation: 1 },
        action: { kind: "claim", actionId: "claim-1", outcome: "claimed" },
      },
    });
    first.close();
    const database = new DatabaseSync(databaseFile);
    // It names the actor the search filters by, so the search gets as far as reading it.
    database.prepare("UPDATE work_audit_events SET event_json = ?").run(`{"actorId":"actor-1","${marker}":?}`);
    database.close();
    const repository = new SqliteAuditRepository(databaseFile);
    try {
      const service = new AuditSearchService(repository);
      const lines = await linesOf(async (reportInternalFailure) => {
        const response = await new WorkHttpRoutes({
          tasks: {} as never,
          audit: { search: async (request) => await service.search({ ...request, actorId: "actor-1" } as never) },
          outbox: { reconcileAll: async () => undefined },
          hasUnrecordedInstances: async () => false,
          reportInternalFailure,
        }).handle(new Request("http://platform.test/api/v1/work-audit"));
        assert.equal(response?.status, 500);
        assert.equal((await response!.text()).includes(marker), false);
      });
      assertPrivate(lines, ["AuditStoredValueError", "SyntaxError"]);
    } finally {
      repository.close();
    }
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("a stored PostgreSQL value never reaches the log line of the snapshot it makes unavailable", async () => {
  const { instance } = registration;
  const columns = {
    ordinal: 1,
    process_instance_id: Buffer.from(instance.processInstanceId),
    process_id: Buffer.from(instance.definition.processId),
    definition_version: 1,
    source_sha256: instance.definition.source.sha256,
    public_identity_json: JSON.stringify(instance),
    process_locator: Buffer.from("locator"),
    observation: "active",
  };
  const row = {
    ...columns,
    ...Object.fromEntries(Object.entries(columns).map(([name, value]) => [`expected_${name}`, value])),
    valid: true,
    now_epoch_ms: 1_000,
    population_head: 1,
    completed_generation: 1,
    incident_count: 1,
    generation_state: "completed",
    target_population_head: 1,
    materialized_through: 1,
    succeeded_count: 1,
    closed_count: 0,
    item_count: 1,
    registration_count: 1,
    uncovered_count: 0,
    open_item_count: 1,
    not_read_yet_count: 0,
    not_read_yet: null,
    closed_content_count: 0,
    actual_settled_count: 1,
    actual_observed_after_at: null,
    item_state: "succeeded",
    item_population_ordinal: 1,
    current_population_ordinal: 1,
    item_observed_at: new Date(999),
    item_process_instance_id: columns.process_instance_id,
    unsupported_incidents_json: "[]",
    held_steps_json: "[]",
    untaken_steps_json: null,
    unread_cause: null,
    unread_since_at: null,
    incident_json: `{"${marker}":?}`,
  };
  const reader = new PostgresqlIncidentSnapshotReader({
    runtime: { query: async () => ({ rows: [row] }) } as never,
    maxAgeMs: 1_000,
    maxProcesses: 10,
    maxIncidents: 10,
    maxIncidentsPerProcess: 10,
  });
  const lines = await linesOf(async (reportInternalFailure) => {
    const response = await new IncidentHttpRoutes({
      actors: { resolveActor: () => ({ id: "operator-1", groups: [] }) },
      authorization: { decide: () => "permitted" },
      aggregation: { currentSnapshot: async () => await reader.read() },
      mutations: {},
      audit: {},
      outbox: { reconcileAll: async () => undefined },
      reportInternalFailure,
    } as never).handle(new Request("http://platform.test/api/v1/incidents"));
    assert.equal(response?.status, 503);
  });
  assertPrivate(lines, ["IncidentSnapshotUnavailableError", "SyntaxError"]);
});

test("nothing a thrown value says of itself reaches the line, however it is thrown", async () => {
  const assigned = (values: Readonly<Record<string, unknown>>): Error => Object.assign(new Error(marker), values);
  const aFrame = `${marker}\n    at ${marker} (file:///${marker}.js:1:1)\n    at file:///${marker}.js:1:1`;
  const rewritten = new Error(aFrame);
  rewritten.message = "another message";
  const emptied = new Error(aFrame);
  emptied.message = "";
  /** An error whose stack still holds the lines its message lost. */
  const shortened = (line: string): Error => {
    const error = new Error(`header\n${line}`);
    void error.stack;
    error.message = "header";
    return error;
  };
  const installation = new URL("../../../..", import.meta.url).href;
  const unreadable = Object.defineProperty(new Error("x"), "cause", { get: () => { throw new Error(marker); } });
  const values: readonly unknown[] = [
    marker,
    { toString: () => marker, message: marker, name: marker, stack: marker },
    Symbol(marker),
    { [marker]: marker },
    null,
    undefined,
    Object.create(null),
    new Error(aFrame),
    rewritten,
    emptied,
    shortened(`    at /${marker}:1:2`),
    shortened(`    at file:///${marker}.js:1:2`),
    shortened(`    at ${installation}${marker}.js:1:2`),
    shortened(`    at ${installation}platform/../../${marker}.js:1:2`),
    shortened(`    at node:${marker}:1:2`),
    ...[`?${marker}`, `#${marker}`, `/${marker}/..`].map((foreign) => shortened(`    at ${installation}package.json${foreign}:1:2`)),
    shortened(`    at ${installation}${marker}/../package.json:1:2`),
    shortened(`    at file:///%${marker}:1:2`),
    assigned({ code: `ERR_${marker.replaceAll(/\d/gu, "")}_MARKER` }),
    Object.assign(new (class DatabaseError extends Error {})("x"), { code: "PRIVA" }),
    assigned({ name: marker }),
    assigned({ code: marker }),
    assigned({ code: "PRIVA" }),
    assigned({ stack: `Error: ${marker}\n    at ${marker} (file:///${marker}.js:1:1)`, message: "x" }),
    assigned({ constructor: { name: marker } }),
    assigned({ diagnosis: marker, processInstanceId: marker }),
    new AggregateError([new Error(marker)], marker),
    unreadable,
    Object.assign(new DiagnosedFailure(FailureDiagnosis.OpenTasksUnreadable), { diagnosis: marker }),
  ];
  for (const thrown of values) {
    for (const error of [thrown, new Error(marker, { cause: thrown }), new DiagnosedFailure(FailureDiagnosis.OpenTasksUnreadable, { cause: thrown })]) {
      const lines = await linesOf((reporter) => reporter({ ...report, error }));
      assert.equal(lines.length, 1);
      assert.equal(lines[0]!.includes(marker), false, lines[0]);
      assert.equal(lines[0]!.includes("PRIVA"), false, lines[0]);
      if (thrown !== unreadable) assert.equal(lines[0]!.includes("unreadable"), false, lines[0]);
    }
  }
});

test("only a file counts as the place an error was thrown at", async () => {
  const stackOf = async (location: string): Promise<unknown> => {
    const error = new Error(`header\n    at ${location}:1:2`);
    void error.stack;
    error.message = "header";
    const [line] = await linesOf((reporter) => reporter({ ...report, error }));
    return (JSON.parse(line!) as { error: { stack: readonly string[] } }).error.stack[0];
  };
  const here = new URL(import.meta.url).href;
  assert.equal(await stackOf(here), `${here}:1:2`);
  for (const other of [new URL(".", here).href, new URL(".", here).href.slice(0, -1), `${here}/`, `${here}/x`, new URL("%00", here).href]) {
    assert.notEqual(await stackOf(other), `${other}:1:2`, other);
    assert.match(String(await stackOf(other)), /internal-failure-log-privacy\.test\.ts:\d+:\d+$/u, other);
  }
});

/** Asserts one line that names each error class of the chain, tells where each was thrown and holds no stored value. */
function assertPrivate(lines: readonly string[], classes: readonly string[]): void {
  assert.equal(lines.length, 1);
  assert.equal(lines[0]!.includes(marker), false, lines[0]);
  const named: unknown[] = [];
  type Rendered = Readonly<{ name: string; stack?: readonly string[]; cause?: Rendered }>;
  for (let link: Rendered | undefined = (JSON.parse(lines[0]!) as { error: Rendered }).error; link !== undefined; link = link.cause) {
    named.push(link.name);
    assert.ok((link.stack ?? []).some((site) => /^file:.*\.js:\d+:\d+$/u.test(site)), `${link.name} tells no throw site`);
  }
  assert.deepEqual(named, classes);
}
