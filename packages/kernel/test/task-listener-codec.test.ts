/**
 * A User Task's task listeners on the wire (#398): every form CIB parses, a handler with its field injections, a script, a
 * timeout's identifier and Timer, and the forms CIB refuses deploying (no event, no implementation), encodes back to the JSON
 * it decoded from, and Lean decodes the same text (lean-paired.ts).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, encodeProgram } from "./lean-paired.ts";
import { activity, base, replace, text, userWork, wired } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const timer = (value: string, exclusive: boolean | null = null): Json => ({ schedule: { duration: { value: text(value) } }, exclusive });

const listeners: Json[] = [
  { event: "create", id: null, timer: null, implementation: { handler: { payload: {
    family: "javaClass", text: "org.example.Created", delegateRoot: null,
    fields: [{ name: "to", stringValue: "ops", expression: null }, { name: "cc", stringValue: null, expression: "${cc}" }],
  } } } },
  { event: "assignment", id: null, timer: null, implementation: { script: { payload: { format: "javascript", source: "task.x = 1", resource: null } } } },
  { event: "timeout", id: "Late", timer: timer("PT1H", true), implementation: { handler: { payload: {
    family: "expression", text: "${task.setVariable('late', true)}", delegateRoot: "task", fields: [] } } } },
  { event: "timeout", id: null, timer: timer("PT2H"), implementation: null },
  { event: "timeout", id: "NoTimer", timer: null, implementation: null },
  { event: null, id: null, timer: null, implementation: null },
];

const program = (): Json => wired(replace(base(), "T", activity("T", userWork({ taskListeners: listeners }))));

test("a User Task's task listeners of every form encode back to the JSON they decoded from", () => {
  const json = program();
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.deepEqual(encodeProgram(decoded.value), json);
});
