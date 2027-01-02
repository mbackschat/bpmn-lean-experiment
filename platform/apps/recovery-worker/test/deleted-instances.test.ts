import { test } from "node:test";

import { deletedInstancesContract } from "./support/deleted-instances-contract.ts";
import { sqlitePlatform } from "./support/sqlite-platform.ts";

for (const [name, exercise] of Object.entries(deletedInstancesContract)) {
  test(name, async () => {
    const runtime = await sqlitePlatform();
    try {
      await exercise(runtime);
    } finally {
      await runtime.close();
    }
  });
}
