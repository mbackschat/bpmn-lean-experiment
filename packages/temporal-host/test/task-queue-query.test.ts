/** How the server is asked for the Workflows on one Task Queue ([module](../src/task-queue-query.ts)). */
import assert from "node:assert/strict";
import { test } from "node:test";

const { onTaskQueue } = await import(new URL("../dist/task-queue-query.js", import.meta.url).href) as typeof import("../src/task-queue-query.ts");

test("a name is asked for exactly only where the server compares it as it is, and otherwise up to what the server changes", () => {
  assert.equal(onTaskQueue("bpmn-semantic", "A", "B"), 'TaskQueue = "bpmn-semantic" AND A AND B');
  assert.equal(onTaskQueue("100 % für alle_1!"), 'TaskQueue = "100 % für alle_1!"');
  for (const changed of ['"', "'", "\\", "?", "\n", "\t", "\b", "\u0000", "\u007f"]) assert.equal(onTaskQueue(`q${changed}r`, "A"), 'TaskQueue STARTS_WITH "q" AND A', JSON.stringify(changed));
  assert.equal(onTaskQueue('"q"', "A", "B"), "A AND B");
  assert.equal(onTaskQueue("'q'"), "");
});
