import { test } from "node:test";

import { openListsContract } from "./support/open-lists-contract.ts";
import { sqlitePlatform } from "./support/sqlite-platform.ts";

for (const [name, exercise] of Object.entries(openListsContract)) {
  test(name, async () => {
    const runtime = await sqlitePlatform();
    try {
      await exercise(runtime);
    } finally {
      await runtime.close();
    }
  });
}
