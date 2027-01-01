import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

import {
  SqliteAuditRepository,
  SqliteIncidentAuditRepository,
} from "@bpmn-lean/platform-audit";
import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";

import { inLocalMode } from "../../../../scripts/backup-guide-commands.ts";
import { registerAuditRepositoryContract } from "./support/audit-repository-contract.ts";

registerAuditRepositoryContract("SQLite audit repositories", async () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-audit-contract-"));
  const work = new SqliteAuditRepository(join(directory, "work.sqlite"));
  const incident = new SqliteIncidentAuditRepository(join(directory, "incident.sqlite"));
  return {
    work,
    incident,
    publishWork: async () => undefined,
    publishIncident: async () => undefined,
    // The local files name the tables of the history in another order of words.
    ask: async (statement) => {
      const local = inLocalMode(statement).replace(/audit_(work|incident)_/u, "$1_audit_").replace("VALUES (true,", "VALUES (1,");
      const database = new DatabaseSync(join(directory, local.includes("work_audit_") ? "work.sqlite" : "incident.sqlite"));
      try {
        return database.prepare(local).all();
      } finally {
        database.close();
      }
    },
    dispose: async () => {
      work.close();
      incident.close();
      rmSync(directory, { recursive: true, force: true });
    },
  };
}, FailureDiagnosis.ActionHistoryDisagrees);
