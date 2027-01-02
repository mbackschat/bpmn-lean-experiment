/** The rows of the lists that go on without an entry that cannot be read, for both stores. */
import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type { DamagedEntry } from "@bpmn-lean/platform-contracts";

/** Told which entry of a list cannot be read and why, which the list then goes on without. */
export type PassOver = (damaged: DiagnosedFailure) => void;

/** What a list does without a `PassOver`. */
export const failTheList: PassOver = (damaged) => { throw damaged; };

/** What a reading of one version does with the others of its process, of which only an earlier one says nothing about it. */
export const passOverBefore = (version: number): PassOver => (damaged) => {
  if (damaged.entry?.version === undefined || damaged.entry.version >= version) throw damaged;
};

type Row = Readonly<Record<string, unknown>>;

/** What `read` gives without the entries that cannot be read, of each of which `report` is told, and how many those are. */
export async function countingDamaged<Read>(report: PassOver, read: (passOver: PassOver) => Promise<Read>): Promise<Readonly<{ readable: Read; unnamed: number }>> {
  let unnamed = 0;
  const readable = await read((damaged) => {
    unnamed += 1;
    report(damaged);
  });
  return { readable, unnamed };
}

/**
 * The entries of `rows` that can be read; `passOver` is told of each other one by `kind` and its identity. Any other failure than of a
 * stored value fails the whole: a mistake in a decoder must not pass for damage in as many rows as there are.
 */
export function readableEntries<Stored extends Row, Entry>(kind: DamagedEntryKind, rows: Iterable<Stored>, decode: (row: Stored) => Entry, passOver: PassOver): readonly Entry[] {
  const entries: Entry[] = [];
  for (const row of rows) {
    try {
      entries.push(decode(row));
    } catch (error: unknown) {
      if (!(error instanceof UndecodableValueError)) throw error;
      passOver(damagedEntry(kind, row, error));
    }
  }
  return entries;
}

/** `readableEntries` of the versions that the engine has not taken. One that does not tell its process may be the earlier version of any, so none is taken before it. */
export function waitingEntries<Stored extends Row, Entry>(rows: Iterable<Stored>, decode: (row: Stored) => Entry, passOver: PassOver): readonly Entry[] {
  return readableEntries(DamagedEntryKind.DefinitionVersion, rows, decode, (damaged) => {
    const { entry, cause } = damaged;
    passOver(entry === undefined || entry.processId !== undefined ? damaged : new DiagnosedFailure(FailureDiagnosis.WaitingVersionNameless, { entry, cause }));
  });
}

export function damagedEntry(kind: DamagedEntryKind, row: Row, cause: unknown): DiagnosedFailure {
  return new DiagnosedFailure(FailureDiagnosis.DefinitionEntryDamaged, { entry: { kind, ...identityOf(row) }, cause });
}

/** As much of the identity as `row` still tells, from the columns that both stores name alike. */
function identityOf(row: Row): Omit<DamagedEntry, "kind"> {
  const [processId, scheduleId] = [textOf(row.exact_process_id ?? row.process_id), textOf(row.schedule_id)];
  const version = Number(row.version);
  return { ...(processId === null ? {} : { processId }), ...(Number.isSafeInteger(version) && version > 0 ? { version } : {}), ...(scheduleId === null ? {} : { scheduleId }) };
}

function textOf(stored: unknown): string | null {
  if (typeof stored === "string") return stored === "" ? null : stored;
  if (!(stored instanceof Uint8Array) || stored.length === 0) return null;
  try {
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(stored);
  } catch {
    return null;
  }
}
