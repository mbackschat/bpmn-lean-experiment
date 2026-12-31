import assert from "node:assert/strict";
import { test } from "node:test";

import { listedBusinessKeyLines, nothingFoundText, typedBusinessKey } from "../src/business-key-search.ts";

test("a typed key loses the spaces around it and keeps those inside, and spaces alone are no key", () => {
  assert.deepEqual([" 4711\n", "A  1", ""].map(typedBusinessKey), ["4711", "A  1", undefined]);
  assert.throws(() => typedBusinessKey("  "), { message: "The business key has only spaces. Leave the field empty to search without one." });
});

test("the list says whose key it shows", () => {
  const called = { processId: "Items", businessKey: "4711-2" };
  assert.deepEqual(listedBusinessKeyLines({ processInstanceId: "order", businessKey: "4711", called }), ["Business key · 4711", "Called process · Items · 4711-2"]);
  assert.deepEqual(listedBusinessKeyLines({ processInstanceId: "order", called }), ["Called process · Items · 4711-2"]);
  assert.deepEqual(listedBusinessKeyLines(undefined), []);
});

test("nothing found by a key tells of the instances from before the update, and by the other filters says nothing of keys", () => {
  assert.equal(nothingFoundText({ processId: "Order" }), "No process instances match these filters.");
  assert.equal(nothingFoundText({ businessKey: "4711", limit: 2 }),
    "No process instance has exactly this business key. Capital and small letters count. Process instances started before the update have no business key here. That of a called process is found once the platform has read the steps of its instance.");
  assert.match(nothingFoundText({ businessKey: "4711", version: 3 }), /this business key and matches the other filters\. /u);
});
