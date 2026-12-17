/**
 * Every variable write names its writer (`WriteSource`, R-33), as CIB's history names the activity instance of a variable
 * event (`DefaultHistoryEventProducer.java:416-421`). The test reads what the kernel hands `Hooks.writeOutputs`, whose
 * body applies the write.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hooks, step, stimulusFromJson } from "@bpmn-lean/kernel";
import type { State } from "@bpmn-lean/kernel";

import {
  activity, append, base, end, flow, literalValue, mapping, message, replace, scope, start, subscription, text, userWork, variable, withFlows,
  withOptions, wired,
} from "../../kernel/test/admission-refusal-support.ts";
import type { Json } from "../../kernel/test/admission-refusal-support.ts";
import { chain, compensateAll, complete, instance, parts, userTask } from "../../kernel/test/compensation-support.ts";

const str = (value: string): Json => ({ kind: "string", value });
const undeclared = { undeclaredWrite: "atInstanceRoot" };
const begin: Json = { kind: "start", instanceId: instance, variables: [] };

/** `[name, writer]` of every write of the run, in order: an occurrence by its element, any other by its tag. */
function writers(json: Json, ...stimuli: Json[]): (readonly [string, string])[] {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const written: (readonly [string, string])[] = [];
  const observed: typeof hooks = { ...hooks,
    writeOutputs: (ctx, target, writes, writer, state) => {
      const source = writer.source as Record<string, any>;
      const named = source.tag === "occurrence" ? source.key.element : source.tag;
      written.push(...writes.map(([name]) => [name, named] as const));
      return hooks.writeOutputs(ctx, target, writes, writer, state);
    } };
  let state: State | null = null;
  for (const [index, raw] of [begin, ...stimuli].entries()) {
    const parsed = stimulusFromJson({ commandId: `c${index}`, ...raw });
    assert.ok(parsed.ok, parsed.ok ? "" : parsed.refusal);
    const stepped = step(observed, decoded.value, state, parsed.value[1]);
    assert.ok(stepped.ok, JSON.stringify(stepped));
    state = stepped.value;
  }
  return written;
}

test("a Task's output names the Task", () => {
  const program = chain([activity("A", userWork(), { outputs: [mapping("x", literalValue(str("a")))] })], "none", parts(), undeclared);
  assert.deepEqual(writers(program, complete("A")), [["x", "A"]]);
});

test("an Event Sub-Process start's value names the Event Sub-Process, and its Scope's output names the Scope", () => {
  const reply = message({ messageRef: "M", name: text("M") });
  const noted = [mapping("note", variable("Out"), "dataAssociation")];
  const shaped = append(replace(base(), "T", activity("T", userWork())), scope("H", { eventSubProcess: { start: subscription(reply, noted), interrupting: false } },
    {}, { outputs: [mapping("y", literalValue(str("h")))] }), start("HS", reply, noted, "H"), end("HE", "none", "H"));
  const program = wired(withOptions(withFlows(shaped, flow("h1", "HS", "HE")), undeclared));
  const deliver = { kind: "deliver", occurrence: { processInstanceId: instance, elementId: "HS", activation: 1 },
    trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, payload: str("sent") };
  assert.deepEqual(writers(program, deliver), [["note", "H"], ["y", "H"]]);
});

test("a compensation handler's output names the handler", () => {
  const handler = activity("HA", userWork(), { incoming: [], outgoing: [], forCompensation: true, outputs: [mapping("z", literalValue(str("undone")))] });
  const program = chain([userTask("A", "HA")], compensateAll, parts({ elements: [handler], flows: [] }), undeclared);
  assert.deepEqual(writers(program, complete("A"), complete("HA")), [["z", "HA"]]);
});

test("a variable command's write names the command", () => {
  const write = { kind: "command", occurrence: { processInstanceId: instance, elementId: "A", activation: 1 },
    action: { kind: "setVariables", values: [{ name: "v", value: str("set") }], local: false } };
  assert.deepEqual(writers(chain([userTask("A")], "none", parts(), undeclared), write), [["v", "command"]]);
});
