/** The export of a long history as a stream: what it holds, what it reads and how it ends where it cannot be whole. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { executionPublicationExportFormat, serializeExecutionPublicationExport } from "@bpmn-lean/platform-contracts";
import type { CurrentCommittedExecution } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { ExecutionPublicationHttpRoutes, PostgresqlExecutionProjectionReader } from "@bpmn-lean/platform-operate";

import { identity } from "./execution-publication-fixture.ts";
import { exportDatabase } from "./export-database-fixture.ts";
import type { StoredHistory } from "./export-database-fixture.ts";
import { longExecution } from "./long-history-fixture.ts";

const long = longExecution(250);

/** `long` whose every second step can no longer be reached. */
const holed: StoredHistory = {
  headRevision: 250,
  batches: long.batches.filter((_, index) => index % 2 === 0),
  gaps: long.batches.filter((_, index) => index % 2 === 1).map(({ fromRevision, throughRevision }) => ({ afterRevision: fromRevision, throughRevision, noticedAtEpochMs: 5_000 })),
};

/** `long` with a text whose bytes are more than its characters. */
const worded: StoredHistory = { headRevision: 250, batches: long.batches.map((batch, index) => index === 150 ? { ...batch, commandId: "command-Prüfung-🚀" } : batch) };

/** The bytes of the export of `history` as the file format has them. */
function whole({ batches, headRevision, gaps = [], instance = {} }: StoredHistory): Uint8Array {
  const current: CurrentCommittedExecution = longExecution(headRevision).current!;
  return serializeExecutionPublicationExport({
    format: executionPublicationExportFormat, ...identity, headRevision, batches, gaps,
    current: instance.status === "released" ? { ...current, released: true } : current,
  }, identity);
}

async function download(history: StoredHistory, signal?: AbortSignal) {
  const database = exportDatabase(history);
  const recorded = recordingInternalFailures();
  const routes = new ExecutionPublicationHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator-1", groups: [] }) },
    authorization: { decide: () => "permitted" },
    projectedReads: new PostgresqlExecutionProjectionReader({ runtime: database.runtime, maxAgeMs: 1_000 }),
    reportInternalFailure: recorded.reporter,
  } as never);
  const request = new Request("http://platform.test/api/v1/process-instances/Instance_1/execution/export", signal === undefined ? {} : { signal });
  return { database, recorded, answer: async () => (await routes.handle(request))! };
}

/** Takes all the client gets, and the failure that ended it. */
async function taken(response: Response): Promise<Readonly<{ bytes: Uint8Array; failure: unknown }>> {
  const parts: Uint8Array[] = [];
  let failure: unknown = null;
  try {
    for await (const part of response.body as unknown as AsyncIterable<Uint8Array>) parts.push(part);
  } catch (cause: unknown) {
    failure = cause;
  }
  return { bytes: new Uint8Array(Buffer.concat(parts)), failure };
}

test("the download is byte for byte the whole export, read a hundred batches at a time, and its length is told first", async () => {
  const gapsAlone: StoredHistory = { headRevision: 3, batches: [], gaps: [{ afterRevision: 0, throughRevision: 3, noticedAtEpochMs: 5_000 }] };
  for (const [name, history, portions] of [
    ["250 batches", long, [0, 100, 200]],
    ["a gap at every second step", holed, [0, 200]],
    ["gaps without a batch", gapsAlone, [0]],
    ["released", { ...long, instance: { status: "released" } }, [0, 100, 200]],
    ["a text beyond ASCII", worded, [0, 100, 200]],
  ] as const) {
    const { database, recorded, answer } = await download(history);
    const response = await answer();
    const expected = whole(history);
    assert.deepEqual([response.status, response.headers.get("content-length")], [200, String(expected.length)], name);
    const { bytes, failure } = await taken(response);
    assert.equal(failure, null, name);
    assert.deepEqual(bytes, expected, name);
    assert.deepEqual([database.portions, recorded.reports], [portions, []], name);
  }
});

test("a portion is read only when the client takes more, and a batch appended meanwhile is not in the file", async () => {
  const { database, answer } = await download(long);
  const reader = (await answer()).body!.getReader();
  const parts: Uint8Array[] = [];
  const asked: number[][] = [[...database.portions]];
  for (let part = await reader.read(); !part.done; part = await reader.read()) {
    parts.push(part.value);
    asked.push([...database.portions]);
    if (parts.length === 1) database.stored.push(...longExecution(251).batches.slice(250));
  }
  assert.deepEqual(asked, [[0], [0], [0], [0, 100], [0, 100, 200], [0, 100, 200]]);
  assert.deepEqual(new Uint8Array(Buffer.concat(parts)), whole(long));
});

test("damage that a later portion holds ends the download with an error, never as a shorter file that looks whole", async () => {
  for (const [name, spoil] of [
    ["a batch of another form", (database: ReturnType<typeof exportDatabase>) => { database.damage.set(150, { batch_json: "{}" }); }],
    ["a record that differs", (database: ReturnType<typeof exportDatabase>) => { database.damage.set(230, { record_json: "{}" }); }],
    ["a batch that is gone since the head was read", (database: ReturnType<typeof exportDatabase>) => { database.stored.splice(150, 1); }],
    ["the last batches are gone", (database: ReturnType<typeof exportDatabase>) => { database.stored.splice(220, 30); }],
  ] as const) {
    const { database, answer } = await download(long);
    const response = await answer();
    spoil(database);
    const { bytes, failure } = await taken(response);
    assert.ok(failure instanceof Error, name);
    assert.ok(bytes.length < Number(response.headers.get("content-length")), name);
    assert.throws(() => { JSON.parse(new TextDecoder().decode(bytes)); }, SyntaxError, name);
  }
});

test("damage in the first portion, and a lost batch or record wherever it lies, are answered before the download begins", async () => {
  const lost = { ...long, batches: long.batches.filter((_, index) => index !== 150) };
  const first = await download(long);
  first.database.damage.set(5, { batch_json: "{}" });
  for (const [name, { database, answer, recorded }, portions] of [
    ["damage in the first portion", first, 1],
    ["a lost batch far from the start", await download(lost), 0],
    ["a lost record", await download({ ...long, instance: { export_records: "249" } }), 0],
  ] as const) {
    const response = await answer();
    assert.deepEqual([response.status, recorded.reports.length, database.portions.length], [503, 1, portions], name);
  }
});

test("a download that nobody waits for any more, as where the server stops, ends and reads no further", async () => {
  const stopping = new AbortController();
  const { database, answer } = await download(long, stopping.signal);
  const reader = (await answer()).body!.getReader();
  await reader.read();
  stopping.abort();
  await assert.rejects(reader.read(), /nobody waits for it/u);
  assert.deepEqual(database.portions, [0]);
});
