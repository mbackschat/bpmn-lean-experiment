/**
 * The stamps of whole observations (`last_complete_observed_at_epoch_ms`): every writer sets them by one rule, and the
 * flow-node metrics need none of a finished instance, whose rows may be older than the stamps.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import {
  PostgresqlExecutionPublicationRepository,
  PostgresqlFlowNodeMetricsReader,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { failedPage, firstPage, identity, registration } from "./execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage, startEventOccurrence, taskOccurrence } from "./flow-node-occurrence-fixture.ts";

const canonical = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));
const { instance } = registration;
const digest = instance.definition.source.sha256;

type Row = Readonly<Record<string, unknown>>;

/** The parameters with which `write` leaves the projection's header, over a session that reads `row`. */
async function headerOf(table: string, row: Row, write: (runtime: PostgresqlRuntime) => Promise<unknown>): Promise<readonly unknown[]> {
  const headers: (readonly unknown[])[] = [];
  const session = {
    query: async ({ text, values }: PostgresqlQuery) => {
      if (text.includes(`INSERT INTO bpmn_platform.${table} (`)) headers.push(values ?? []);
      return { rows: [row], rowCount: 1 };
    },
  };
  await write({ ...session, transaction: async (run: (value: typeof session) => Promise<unknown>) => await run(session) } as never);
  assert.equal(headers.length, 1);
  return headers[0]!;
}

test("both ways to write an execution stamp exactly a whole one", async () => {
  const registered = {
    registration_ordinal: 1, registration_process_instance_id: Buffer.from(instance.processInstanceId),
    registration_process_id: Buffer.from(instance.definition.processId), registration_definition_version: 1, registration_source_sha256: digest,
    registration_identity_json: JSON.stringify(instance), registration_locator: Buffer.from(registration.locator), registration_observation: "active",
    identity_json: null, status: null, head_revision: null, producer_head_revision: null, current_json: null, from_revision: null,
    through_revision: null, command_id: null, batch_json: null, revision: null, batch_from_revision: null, record_json: null,
  };
  const stamped = async (write: (repository: PostgresqlExecutionPublicationRepository) => Promise<unknown>) =>
    (await headerOf("operate_execution_publications", registered, async (runtime) => await write(new PostgresqlExecutionPublicationRepository(runtime))))[6];
  assert.equal(await stamped((repository) => repository.applyPage(registration, firstPage())), true);
  assert.equal(await stamped((repository) => repository.applyPage(registration, firstPage(3))), false, "behind its producer");
  assert.equal(await stamped((repository) => repository.applyPage(registration, { ...firstPage(), current: null })), false, "no state read");
  assert.equal(await stamped((repository) => repository.replaceFromPages(registration, [firstPage()])), true);
});

/** The one row of a finished instance, as the metrics statement gives it. */
const finished: Row = (() => {
  const batches = [...firstPage().batches, ...failedPage().batches];
  const suffix = occurrenceSecondPage().batches[0]!;
  const occurrenceBatches = [...occurrenceFirstPage().batches, { ...suffix, commandId: "command-failure",
    transitions: [{ revision: 3, started: [], ended: [{ occurrence: taskOccurrence, terminal: "cancelled" }] }] }];
  const stored = (batch: Readonly<{ fromRevision: number; throughRevision: number; commandId: string }>) => ({
    from_revision: String(batch.fromRevision), through_revision: String(batch.throughRevision),
    command_id_hex: Buffer.from(batch.commandId).toString("hex"),
  });
  return {
    now_epoch_ms: "1000", population_head: "1", registration_count: "1", exact_population_count: "1", registration_ordinal: "1", population_ordinal: "1",
    process_instance_id: Buffer.from(instance.processInstanceId), process_id: Buffer.from(instance.definition.processId), definition_version: "1",
    source_sha256: digest, public_identity_json: JSON.stringify(instance), process_locator: Buffer.from(registration.locator), observation: "closed",
    execution_identity_json: canonical(identity), execution_status: "healthy", execution_head_revision: "3", execution_producer_head_revision: "3",
    execution_current_json: canonical(failedPage().current), execution_observed_at_epoch_ms: "900", current_process_status: "failed",
    occurrence_identity_json: JSON.stringify(identity), occurrence_status: "healthy", occurrence_head_revision: "3", occurrence_producer_head_revision: "3",
    occurrence_observed_at_epoch_ms: "900",
    execution_batches: batches.map((batch) => ({ ...stored(batch), batch_json: canonical(batch) })),
    execution_records: batches.flatMap((batch) => batch.transitions.map((record) => ({
      revision: String(record.revision), batch_from_revision: String(batch.fromRevision), record_json: canonical(record) }))),
    occurrence_batches: occurrenceBatches.map((batch) => ({ ...stored(batch), batch_json: JSON.stringify(batch) })),
    occurrence_rows: [[startEventOccurrence, 1, "startEvent", "completed"], [taskOccurrence, 2, "userTask", "cancelled"]].map(([occurrence, startRevision, sourceType, terminal]) => ({
      start_revision: String(startRevision), start_index: "0", occurrence_json: JSON.stringify({ occurrence, startRevision, startIndex: 0, sourceType, terminal }) })),
  };
})();

test("the metrics count a finished instance that nobody observed since the schema has the stamps, and no other", async () => {
  const read = async (changed: Row) => await new PostgresqlFlowNodeMetricsReader({
    runtime: { query: async () => ({ rows: [{ ...finished, ...changed }] }) } as never, maxAgeMs: 1_000,
  }).read(instance.definition);
  const unstamped = { execution_observed_at_epoch_ms: null, occurrence_observed_at_epoch_ms: null };
  const stamped = await read({});
  assert.equal(stamped.kind === "available" ? stamped.read.freshness?.observedAfterEpochMs : stamped.kind, 1_000);
  assert.deepEqual(await read(unstamped), stamped);
  assert.equal((await read({ ...unstamped, observation: "active" })).kind, "unavailable");
  assert.equal((await read({ observation: "active" })).kind, "available");
});
