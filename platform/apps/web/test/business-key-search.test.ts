import assert from "node:assert/strict";
import { test } from "node:test";

import { listedBusinessKeyLines, nothingFound, typedBusinessKey } from "../src/business-key-search.ts";

test("a typed key loses the spaces around it and keeps those inside, and spaces alone are no key", () => {
  assert.deepEqual([" 4711\n", "A  1", ""].map(typedBusinessKey), ["4711", "A  1", undefined]);
  assert.throws(() => typedBusinessKey("  "), { message: "The business key has only spaces. Leave the field empty to search without one." });
});

test("the list says whose key it shows", () => {
  const called = { processId: "Items", businessKey: "4711-2" };
  assert.deepEqual(listedBusinessKeyLines({ processInstanceId: "order", businessKey: "4711", called }), ["Business key · 4711", "Matched in called process · Items · 4711-2"]);
  assert.deepEqual(listedBusinessKeyLines({ processInstanceId: "order", called }), ["Matched in called process · Items · 4711-2"]);
  assert.deepEqual(listedBusinessKeyLines(undefined), []);
});

test("nothing found by a key says why a match might be missing, and by the other filters says nothing of keys", () => {
  assert.deepEqual(nothingFound({ version: 3 }), { sentences: ["No process instances match these filters."], reasons: [] });
  assert.deepEqual(nothingFound({ processId: "Order" }).sentences,
    ["No process instances match these filters.", "An instance that another process called is listed under the process that was started."]);
  const { sentences, reasons } = nothingFound({ businessKey: "4711", limit: 2 });
  assert.deepEqual(sentences, ["No matches found for this business key."]);
  assert.deepEqual(reasons, [
    "Keys from called processes appear after the platform reads their steps.",
    "Instances started before the update have no searchable business key here.",
    "A key that ends in “…” in the task list is cut there. Search for the full key.",
  ]);
  const others = "No matches found for this business key and the other filters.";
  assert.deepEqual(nothingFound({ businessKey: "4711", version: 3 }).sentences, [others]);
  assert.deepEqual(nothingFound({ businessKey: "4711", processId: "Items" }).sentences, [others, "Process ID applies to the starting process. Try clearing it."]);
});
