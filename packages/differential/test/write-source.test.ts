/**
 * Every variable write names its writer (`WriteSource`, R-33), as CIB's history names the activity instance of a variable
 * event (`DefaultHistoryEventProducer.java:416-421`). The test reads the writes each committed input publishes, each
 * with its writer (`writeSourceJson`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, runStimuli } from "../../kernel/test/lean-paired.ts";

import {
  activity, append, base, end, flow, literalValue, mapping, message, replace, scope, start, subscription, text, userWork, variable, withFlows,
  withOptions, wired,
} from "../../kernel/test/admission-refusal-support.ts";
import type { Json } from "../../kernel/test/admission-refusal-support.ts";
import { chain, compensateAll, complete, instance, parts, userTask } from "../../kernel/test/compensation-support.ts";

const str = (value: string): Json => ({ kind: "string", value });
const undeclared = { undeclaredWrite: "atInstanceRoot" };
const begin: Json = { kind: "start", instanceId: instance, variables: [] };

/** `[name, writer]` of every write the run publishes, in order: an occurrence by its element, any other by its kind. */
function writers(json: Json, ...stimuli: Json[]): (readonly [string, string])[] {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const run = runStimuli(decoded.value, [begin, ...stimuli].map((raw, index) => ({ commandId: `c${index}`, ...raw }))) as Json;
  const commands = (run.trace as Json[]).filter((entry) => entry.kind === "command");
  assert.deepEqual(commands.map((entry) => entry.outcome), commands.map(() => "committed"), JSON.stringify(run.trace));
  type Published = Readonly<{ name: string; source: Readonly<{ kind: string; occurrence?: Readonly<{ elementId: string }> }> }>;
  return (run.hostViews as ReadonlyArray<Readonly<{ writes?: readonly Published[] }>>).flatMap((view) => (view.writes ?? []).map((write) =>
    [write.name, write.source.occurrence?.elementId ?? write.source.kind] as const));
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
