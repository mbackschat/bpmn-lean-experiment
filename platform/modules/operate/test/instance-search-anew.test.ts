/** The backup guide's repair of the search for instances in local mode, over a file as the server has it. */
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

import { SqliteInstanceSearchRepository, SqliteProcessInstanceRepository } from "@bpmn-lean/platform-operate";

import { inLocalMode } from "../../../../scripts/backup-guide-commands.ts";
import { registerSearchAnewContract } from "./support/instance-search-anew-contract.ts";

registerSearchAnewContract("the local store", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-search-anew-"));
  const file = join(root, "operate.sqlite");
  const [repository, instances] = [new SqliteInstanceSearchRepository(file), new SqliteProcessInstanceRepository(file)];
  return {
    repository,
    run: async (statement) => {
      const database = new DatabaseSync(file);
      try {
        database.exec(inLocalMode(statement));
      } finally {
        database.close();
      }
    },
    close: async () => {
      repository.close();
      instances.close();
      await rm(root, { recursive: true, force: true });
    },
  };
});
