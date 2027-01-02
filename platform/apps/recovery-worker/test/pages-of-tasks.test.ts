import { test } from "node:test";

import { pagesOfTasksContract } from "./support/pages-of-tasks-contract.ts";
import { sqlitePlatform } from "./support/sqlite-platform.ts";

for (const [name, exercise] of Object.entries(pagesOfTasksContract)) {
  test(name, async () => {
    const runtime = await sqlitePlatform();
    try {
      await exercise(runtime);
    } finally {
      await runtime.close();
    }
  });
}
