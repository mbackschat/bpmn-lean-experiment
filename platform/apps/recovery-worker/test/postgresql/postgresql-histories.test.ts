/** The histories as `histories-contract.ts` asks, over the real database. */
import { after, before, beforeEach, test } from "node:test";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { historiesContract } from "../support/histories-contract.ts";
import { emptyTables } from "../support/open-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the histories require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "histories");
  const { runtime } = database;
  before(async () => {
    await database.create();
    await database.migrate();
  });
  after(async () => { await database.drop(); });
  beforeEach(async () => { await runtime.query({ text: emptyTables }); });
  for (const [name, exercise] of Object.entries(historiesContract)) test(name, async () => { await exercise(runtime); });
}
