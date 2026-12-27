import assert from "node:assert/strict";
import { test } from "node:test";

import { serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import {
  ExecutionPublicationHttpRoutes,
  PostgresqlExecutionProjectionReader,
} from "@bpmn-lean/platform-operate";

import { firstPage, identity, registration, secondPage } from "./execution-publication-fixture.ts";

const path = "/api/v1/process-instances/Instance_1/execution";
const canonical = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));

const { instance } = registration;
/** The columns one row repeats, of a healthy instance whose head is at revision 3. */
const context = {
  now_epoch_ms: "1000",
  population_head: "1",
  registration_count: "1",
  registration_ordinal: "1",
  population_ordinal: "1",
  process_instance_id: Buffer.from(instance.processInstanceId),
  process_id: Buffer.from(instance.definition.processId),
  definition_version: "1",
  source_sha256: instance.definition.source.sha256,
  public_identity_json: JSON.stringify(instance),
  process_locator: Buffer.from("locator"),
  observation: "active",
  identity_json: canonical(identity),
  status: "healthy",
  head_revision: "3",
  producer_head_revision: "3",
  current_json: canonical(secondPage().current),
  last_complete_observed_at_epoch_ms: "999",
  current_process_status: "running",
  occurrence_identity_json: JSON.stringify(identity),
  occurrence_status: "healthy",
  occurrence_head_revision: "3",
  occurrence_producer_head_revision: "3",
  occurrence_observed_at_epoch_ms: "999",
  occurrence_open_count: "1",
  cursor_inside_batch: false,
} as const;
const noBatch = {
  from_revision: null, through_revision: null, command_id: null, batch_json: null,
  revision: null, batch_from_revision: null, record_json: null,
} as const;

type Row = Readonly<Record<string, unknown>>;

/** The rows the statement gives for the batches it selects: one for each transition, or one without a batch. */
function rowsOf(batches: ExecutionPublicationPage["batches"], changed: Row = {}): readonly Row[] {
  const rows = batches.flatMap((batch) => batch.transitions.map((transition) => ({
    from_revision: String(batch.fromRevision),
    through_revision: String(batch.throughRevision),
    command_id: Buffer.from(batch.commandId),
    batch_json: canonical(batch),
    revision: String(transition.revision),
    batch_from_revision: String(batch.fromRevision),
    record_json: canonical(transition),
  })));
  return (rows.length === 0 ? [noBatch] : rows).map((row) => ({ ...context, ...row, ...changed }));
}

const [first] = firstPage().batches;
const [second] = secondPage().batches;

async function answer(rows: readonly Row[], target: string): Promise<readonly [status: number | undefined, reports: number]> {
  const recorded = recordingInternalFailures();
  const response = await new ExecutionPublicationHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator-1", groups: [] }) },
    authorization: { decide: () => "permitted" },
    projectedReads: new PostgresqlExecutionProjectionReader({ runtime: { query: async () => ({ rows }) } as never, maxAgeMs: 1_000 }),
    reportInternalFailure: recorded.reporter,
  } as never).handle(new Request(`http://platform.test${target}`));
  return [response?.status, recorded.reports.length];
}

test("serves a healthy projection from its retained batches", async () => {
  assert.deepEqual(await answer(rowsOf([first!, second!]), `${path}?afterRevision=0`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([first!, second!]), `${path}/export`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([second!]), `${path}?afterRevision=2`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([]), `${path}?afterRevision=3`), [200, 0]);
});

test("blames the caller for a cursor past the head or inside a batch, the last batch too", async () => {
  assert.deepEqual(await answer(rowsOf([]), `${path}?afterRevision=4`), [400, 0]);
  assert.deepEqual(await answer(rowsOf([second!], { cursor_inside_batch: true }), `${path}?afterRevision=1`), [400, 0]);
  const last = { head_revision: "2", producer_head_revision: "2", occurrence_head_revision: "2", occurrence_producer_head_revision: "2",
    current_json: canonical(firstPage().current), cursor_inside_batch: true };
  assert.deepEqual(await answer(rowsOf([], last), `${path}?afterRevision=1`), [400, 0]);
});

test("reports a missing batch as retained corruption, for the export and any page", async () => {
  assert.deepEqual(await answer(rowsOf([second!]), `${path}/export`), [503, 1]);
  assert.deepEqual(await answer(rowsOf([second!]), `${path}?afterRevision=0`), [503, 1]);
  assert.deepEqual(await answer(rowsOf([]), `${path}?afterRevision=0`), [503, 1]);
  assert.deepEqual(await answer(rowsOf([]), `${path}?afterRevision=2`), [503, 1], "the batch at a boundary of the retained prefix");
});

test("reports a drifted projection and stays quiet about one that is only not current", async () => {
  for (const drift of [
    { registration_count: "2" },
    { population_head: null },
    { current_process_status: "completed" },
    { occurrence_identity_json: "{}" },
    { current_json: "{" },
  ]) {
    assert.deepEqual(await answer(rowsOf([first!, second!], drift), `${path}/export`), [503, 1], JSON.stringify(drift));
  }
  const absent = (prefix: string): Row => Object.fromEntries(Object.keys(context).filter((name) => name.startsWith(prefix)).map((name) => [name, null]));
  for (const ordinary of [
    { status: "gap" },
    { status: null, identity_json: null, head_revision: null, producer_head_revision: null, current_json: null,
      last_complete_observed_at_epoch_ms: null, current_process_status: null },
    { ...absent("occurrence_"), occurrence_open_count: "0" },
    { producer_head_revision: "4" },
    { now_epoch_ms: "9000" },
    { occurrence_head_revision: "2" },
    { observation: "closed", current_process_status: "completed" },
  ]) {
    assert.deepEqual(await answer(rowsOf([first!, second!], ordinary), `${path}/export`), [503, 0], JSON.stringify(ordinary));
  }
});
