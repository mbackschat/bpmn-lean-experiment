import { existsSync } from "node:fs";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { LocalStoreFile } from "@bpmn-lean/platform-contracts";

import { namingFile } from "./local-store-damage.js";

/** A local store as its owner tells which earlier forms of it this release can open. */
export type LocalStoreSchema = Readonly<{
  readableEpochs: readonly number[];
  resetRequired: () => Error;
  /** Its tables that hold a row before anything is stored. */
  filledWhenMade?: readonly string[];
}>;

/**
 * Refuses a data directory one of whose stores this release cannot open, before any store is opened. The stores belong
 * together, and opening one may bring it to the present epoch in place: a refusal after that would leave a directory
 * neither release can open.
 *
 * A start makes every store before it writes a row to any, and every release whose stores this one opens had all of them.
 * So a missing or empty file is a store still to be made only where none holds data. Beside data it is lost, and a new
 * one would not fit the others: an audit store that begins anew never takes the next event, so no history could be shown again.
 * A store that a later release adds is missing in every sound directory, so that release must except it here for as long
 * as another store has an epoch from before.
 */
export function requireSoundLocalStores(dataDirectory: string, stores: readonly (readonly [file: LocalStoreFile, schema: LocalStoreSchema])[]): void {
  const made = stores.map(([file, schema]) => namingFile(file, () => requireReadable(join(dataDirectory, file), schema)));
  const lost = stores[made.indexOf(false)];
  if (lost === undefined) return;
  const holdsData = stores.some(([file, { filledWhenMade = [] }], index) => made[index] && namingFile(file, () => hasRows(join(dataDirectory, file), filledWhenMade)));
  if (holdsData) throw new DiagnosedFailure(FailureDiagnosis.LocalFileMissing, { file: lost[0] });
}

/** Whether `file` is a store that was made; one that is missing or has no table is not. */
function requireReadable(file: string, { readableEpochs, resetRequired }: LocalStoreSchema): boolean {
  if (!existsSync(file)) return false;
  return withDatabase(file, (database) => {
    const epoch = database.prepare("PRAGMA user_version").get()?.user_version;
    if (epoch === 0 && database.prepare("SELECT 1 FROM sqlite_schema LIMIT 1").get() === undefined) return false;
    if (typeof epoch !== "number" || !readableEpochs.includes(epoch)) throw resetRequired();
    return true;
  });
}

function hasRows(file: string, filledWhenMade: readonly string[]): boolean {
  return withDatabase(file, (database) => database.prepare("SELECT name FROM sqlite_schema WHERE type = 'table' AND name NOT LIKE 'sqlite_%'").all()
    .some(({ name }) => !filledWhenMade.includes(String(name)) && database.prepare(`SELECT 1 FROM "${String(name)}" LIMIT 1`).get() !== undefined));
}

/** Not read-only: that fails on a store whose last write was interrupted. */
function withDatabase<Answer>(file: string, ask: (database: DatabaseSync) => Answer): Answer {
  const database = new DatabaseSync(file);
  try {
    return ask(database);
  } finally {
    database.close();
  }
}
