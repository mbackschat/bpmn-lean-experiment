/** The pages of the open tasks as `pages-of-tasks-contract.ts` asks, over the real database. */
import { after, before, beforeEach, test } from "node:test";

import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { emptyTables } from "../../support/open-lists.ts";
import { pagesOfTasksContract } from "../../support/pages-of-tasks-contract.ts";
import { searchedTasksContract } from "../../support/searched-tasks-contract.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the pages of the open tasks require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "pages-of-tasks");
  const { runtime } = database;
  before(async () => { await database.createMigrated(); });
  after(async () => { await database.drop(); });
  beforeEach(async () => { await runtime.query({ text: emptyTables }); });
  for (const [name, exercise] of Object.entries({ ...pagesOfTasksContract, ...searchedTasksContract })) test(name, async () => { await exercise(runtime); });
}
