/** The export of a history as a stream: the head of the file, the stored texts of its batches a portion at a time, and its end. */
import { serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { CommittedTransitionBatch, ExecutionPublicationExport } from "@bpmn-lean/platform-contracts";

import { readOnWithGaps } from "./execution-publication-projection.js";
import { PostgresqlProjectionReadKind, unavailableProjectionRead } from "./postgresql-projection-read.js";
import type { UnavailableProjectionRead } from "./postgresql-projection-read.js";

/** What one statement tells of an export: all of it but the batches, how many those are and the bytes of their stored texts. */
export type ExecutionExportHead = Readonly<{
  envelope: Omit<ExecutionPublicationExport, "batches">;
  batchCount: number;
  batchBytes: number;
}>;

/** Batches that follow each other, each checked, with its stored text, or why they cannot be had. */
export type ExecutionExportPortionRead =
  | Readonly<{
      kind: typeof PostgresqlProjectionReadKind.Available;
      portion: readonly Readonly<{ batch: CommittedTransitionBatch; text: string }>[];
    }>
  | UnavailableProjectionRead;

export type ExecutionExportDownload =
  | Readonly<{ kind: typeof PostgresqlProjectionReadKind.Available; byteLength: number; body: ReadableStream<Uint8Array> }>
  | UnavailableProjectionRead;

const encoder = new TextEncoder();

/**
 * The file has the bytes of `serializeExecutionPublicationExport` and is made of one portion at a time, whatever a later kind of
 * record holds: only its batches are checked and passed on. `readPortion` answers the batches from a revision on, below the head of
 * `head`. Stored batches and gaps are never changed, and removed an hour after their instance was deleted at the earliest, so what is read later belongs to the same history.
 *
 * The first portion is read here, so that damage in it is answered as any other. Damage that a later one holds ends the stream with
 * an error although `byteLength` is told already, and the end of the file is written only once every batch of the head was passed
 * on, so that a download that was cut is never a whole file. `signal` ends it, as a server that stops does.
 */
export async function openExecutionExport(
  { envelope, batchCount, batchBytes }: ExecutionExportHead,
  readPortion: (fromRevision: number) => Promise<ExecutionExportPortionRead>,
  signal: AbortSignal,
): Promise<ExecutionExportDownload> {
  // Canonical JSON sorts the names, so only a member before `batches` that held an empty `batches` itself could mislead this.
  const empty = new TextDecoder().decode(serializeCanonicalExecutionPublicationValue({ ...envelope, batches: [] }));
  const at = empty.indexOf('"batches":[]') + '"batches":['.length;
  const [start, end] = [encoder.encode(empty.slice(0, at)), encoder.encode(empty.slice(at))];
  const { headRevision, gaps } = envelope;
  /** The bytes of the batches with the commas between them. */
  const textBytes = batchBytes + Math.max(batchCount - 1, 0);

  let [revision, passedGaps, batches, bytes] = [0, 0, 0, 0];
  const take = (read: ExecutionExportPortionRead): Uint8Array => {
    if (read.kind !== PostgresqlProjectionReadKind.Available) throw new Error("a portion of the execution history cannot be read", { cause: read.cause });
    const { throughRevision, passed } = readOnWithGaps(revision, read.portion.map(({ batch }) => batch), gaps);
    const listed = read.portion.map(({ text }) => `,${text}`).join("");
    const text = encoder.encode(batches === 0 ? listed.slice(1) : listed);
    revision = throughRevision;
    passedGaps += passed.length;
    batches += read.portion.length;
    bytes += text.length;
    return text;
  };

  const first = await readPortion(0);
  if (first.kind !== PostgresqlProjectionReadKind.Available) return first;
  let firstText: Uint8Array;
  try {
    firstText = take(first);
  } catch (error: unknown) {
    return unavailableProjectionRead(error);
  }

  async function* parts(): AsyncGenerator<Uint8Array, void> {
    yield start;
    for (let text = firstText; text.length > 0;) {
      if (bytes > textBytes) break;
      yield text;
      if (revision >= headRevision) break;
      signal.throwIfAborted();
      text = take(await readPortion(revision));
    }
    if (revision !== headRevision || passedGaps !== gaps.length || batches !== batchCount || bytes !== textBytes) {
      throw new Error("the retained execution batches are not those of the export that was told");
    }
    yield end;
  }

  const source = parts();
  return {
    kind: PostgresqlProjectionReadKind.Available,
    byteLength: start.length + textBytes + end.length,
    body: new ReadableStream<Uint8Array>({
      start(controller) {
        const left = (): void => { controller.error(new Error("the download of the execution history ended, since nobody waits for it any more", { cause: signal.reason })); };
        if (signal.aborted) left();
        else signal.addEventListener("abort", left, { once: true });
      },
      async pull(controller) {
        const { value, done } = await source.next();
        if (done) controller.close();
        else controller.enqueue(value);
      },
      async cancel() { await source.return(); },
    }, { highWaterMark: 0 }),
  };
}
