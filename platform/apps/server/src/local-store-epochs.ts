import { existsSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";

/** A local store as its owner tells which earlier forms of it this release can open. */
export type LocalStoreSchema = Readonly<{
  readableEpochs: readonly number[];
  resetRequired: () => Error;
}>;

/**
 * Refuses a data directory one of whose stores this release cannot open, before any store is opened. The stores belong
 * together, and opening one may bring it to the present epoch in place: a refusal after that would leave a directory
 * neither release can open. A missing or empty file is a store still to be made.
 */
export function requireReadableLocalStores(stores: readonly (readonly [file: string, schema: LocalStoreSchema])[]): void {
  for (const [file, { readableEpochs, resetRequired }] of stores) {
    if (!existsSync(file)) continue;
    // Not opened read-only: that fails on a store whose last write was interrupted.
    const database = new DatabaseSync(file);
    try {
      const epoch = database.prepare("PRAGMA user_version").get()?.user_version;
      const readable = epoch === 0
        ? database.prepare("SELECT 1 FROM sqlite_schema LIMIT 1").get() === undefined
        : typeof epoch === "number" && readableEpochs.includes(epoch);
      if (!readable) throw resetRequired();
    } finally {
      database.close();
    }
  }
}
