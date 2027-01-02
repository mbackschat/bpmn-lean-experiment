/** A migrated database of its own for one test file, for the tests of every platform application. */
import { createHash, randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";

const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));

/** Applies the migrations up to `last` to the database of `connectionString`. */
async function migrateTo(connectionString: string, last: number): Promise<void> {
  const prefix = await mkdtemp(join(tmpdir(), "migrations-"));
  try {
    for (const directory of migrationDirectories) for (const file of await readdir(directory)) {
      if (Number(file.slice(0, 4)) <= last) await copyFile(join(directory, file), join(prefix, file));
    }
    await runPostgresqlMigrations({ connectionString, migrationDirectories: [prefix] });
  } finally { await rm(prefix, { recursive: true, force: true }); }
}

/** A database of its own beside the one of `baseUrl`, empty until it is created and migrated. */
export function migratedDatabase(baseUrl: string, name: string) {
  const databaseName = `bpmn_${name.replaceAll("-", "_")}_${randomUUID().replaceAll("-", "")}`;
  const addressOf = (database: string): string => Object.assign(new URL(baseUrl), { pathname: `/${database}` }).toString();
  const connectionString = addressOf(databaseName);
  const connect = (target: string, applicationName: string, maxConnections: number) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, `${name}-admin`, 1);
  const runtime = connect(connectionString, name, 12);
  /** The name of the migrated database that the files copy, since a copy takes a fraction of all migrations. The first file makes it, and it goes with the server. */
  const original = async (): Promise<string> => {
    // The name of a migration has the digest of its content.
    const files = (await Promise.all(migrationDirectories.map(async (directory) => await readdir(directory)))).flat().toSorted();
    const migrated = `bpmn_migrated_${createHash("sha256").update(JSON.stringify(files)).digest("hex").slice(0, 16)}`;
    const { rows } = await admin.query({ text: "SELECT 1 FROM pg_database WHERE datname = $1", values: [migrated] });
    if (rows.length > 0) return migrated;
    // It has its name only once it is whole, so that nobody copies one whose migrations failed.
    const unfinished = `bpmn_unfinished_${randomUUID().replaceAll("-", "")}`;
    await admin.query({ text: `CREATE DATABASE "${unfinished}"` });
    await migrateTo(addressOf(unfinished), Number.MAX_SAFE_INTEGER);
    await admin.query({ text: `ALTER DATABASE "${unfinished}" RENAME TO "${migrated}"` });
    return migrated;
  };
  return {
    runtime,
    connectionString,
    create: async () => { await admin.query({ text: `CREATE DATABASE "${databaseName}"` }); },
    /** Creates it with all migrations applied. */
    createMigrated: async () => { await admin.query({ text: `CREATE DATABASE "${databaseName}" TEMPLATE "${await original()}"` }); },
    /** Applies the migrations up to `last`, by default all of them. */
    migrate: async (last = Number.MAX_SAFE_INTEGER) => { await migrateTo(connectionString, last); },
    drop: async () => {
      try { await runtime.close(); } finally {
        try { await admin.query({ text: `DROP DATABASE IF EXISTS "${databaseName}" WITH (FORCE)` }); }
        finally { await admin.close(); }
      }
    },
  };
}
