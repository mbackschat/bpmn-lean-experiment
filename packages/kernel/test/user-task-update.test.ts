/**
 * R-N4: a host's update of an open User Task (`updateUserTask`), each as CIB's `TaskService` call of its name. The
 * assignee is BPMN's actual owner, set by a claim or an assignment (CIB-INT-0099); the owner, the delegation and the
 * task's own variables are CIB's additions (CIB-EXT-0065), published only once set and ended with the task. The standards
 * profile refuses every update. A suspended instance's rejection is `Laws.Work.updatedTask_suspended`'s, since no input
 * suspends an instance yet. Each run goes through lean-paired.ts, so the Lean kernel answers it too.
 *
 * `S → T → E`; the oracle is each command's outcome and the task's published detail after the last one.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { runScenario } from "./lean-paired.ts";
import { activity, base, end, flow, start, userWork, wired, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const scenario = JSON.parse(readFileSync(
  new URL("../../../scenarios/exclusive-gateway-simple-boolean/scenario.json", import.meta.url), "utf8")) as Json;

const standards = (): Json => wired({
  ...base(), elements: [start("S"), activity("T", userWork()), end("E")], flows: [flow("f1", "S", "T"), flow("f2", "T", "E")],
});
const service = (): Json => withOptions(standards(), { taskOperations: "taskService" });

const task = { processInstanceId: "I", elementId: "T", activation: 1 };
const update = (body: Json): Json => ({ kind: "command", occurrence: task, action: { kind: "updateUserTask", update: body } });
const text = (name: string, value: string): Json => ({ name, value: { kind: "string", value } });

type Run = Readonly<{ outcomes: readonly string[]; detail: Json | null; root: readonly Json[] }>;

/** Each command's outcome after the start, and the task's detail and the root variables after the last command. */
function run(program: Json, stimuli: readonly Json[]): Run {
  const steps = [{ kind: "start", instanceId: "I", variables: [] }, ...stimuli]
    .map((raw, index) => ({ commandId: `c${index}`, ...raw }));
  const trace = (runScenario(program, { ...scenario, stimuli: steps }) as { trace: Json[] }).trace;
  const outcomes = trace.filter((entry) => entry["kind"] === "command").slice(1)
    .map((entry) => entry["code"] === undefined ? String(entry["outcome"]) : `${String(entry["outcome"])}:${String(entry["code"])}`);
  const last = trace.findLast((entry) => entry["kind"] === "state");
  const waits = (last?.["openWaits"] as Json[] | undefined) ?? [];
  return { outcomes, detail: (waits[0]?.["detail"] as Json | undefined) ?? null, root: (last?.["variables"] as Json[] | undefined) ?? [] };
}

/** The members an update sets, of a published task detail. */
const changed = (detail: Json | null): Json => {
  const { assignee, owner, delegationState, locals } = detail ?? {};
  return { assignee, owner, delegationState, locals };
};

test("a task no host changed publishes neither owner, delegation nor locals", () => {
  const detail = run(service(), []).detail!;
  assert.deepEqual(["owner", "delegationState", "locals"].filter((member) => Object.hasOwn(detail, member)), []);
});

test("a claim sets an unassigned task's assignee, the holder's claim keeps it, another user's is rejected, a release clears it", () => {
  const claimed = run(service(), [update({ kind: "claim", user: "ann" }), update({ kind: "claim", user: "ann" }), update({ kind: "claim", user: "bob" })]);
  assert.deepEqual(claimed.outcomes, ["committed", "committed", "rejected:task-claimed"]);
  assert.equal(claimed.detail!["assignee"], "ann");
  const released = run(service(), [update({ kind: "claim", user: "ann" }), update({ kind: "claim" }), update({ kind: "claim", user: "bob" })]);
  assert.deepEqual(released.outcomes, ["committed", "committed", "committed"]);
  assert.equal(released.detail!["assignee"], "bob");
});

test("an assignment sets the assignee whoever holds the task, and clears it without a user", () => {
  const assigned = run(service(), [update({ kind: "claim", user: "ann" }), update({ kind: "assign", user: "bob" })]);
  assert.deepEqual([assigned.outcomes, assigned.detail!["assignee"]], [["committed", "committed"], "bob"]);
  assert.equal(run(service(), [update({ kind: "assign", user: "bob" }), update({ kind: "assign" })]).detail!["assignee"], null);
});

test("an owner is set by name and an owner of null is rejected", () => {
  const owned = run(service(), [update({ kind: "setOwner", user: "olga" }), update({ kind: "setOwner" })]);
  assert.deepEqual(owned.outcomes, ["committed", "rejected:task-owner-null"]);
  assert.deepEqual(changed(owned.detail), { assignee: null, owner: "olga", delegationState: undefined, locals: undefined });
});

test("a delegation makes the assignee the owner and assigns the delegate; a resolution assigns the owner back", () => {
  const delegated = run(service(), [update({ kind: "claim", user: "ann" }), update({ kind: "delegate", user: "dan" })]);
  assert.deepEqual(changed(delegated.detail), { assignee: "dan", owner: "ann", delegationState: "pending", locals: undefined });
  const resolved = run(service(), [update({ kind: "claim", user: "ann" }), update({ kind: "delegate", user: "dan" }), update({ kind: "resolve" })]);
  assert.deepEqual(changed(resolved.detail), { assignee: "ann", owner: "ann", delegationState: "resolved", locals: undefined });
});

test("a delegation keeps an owner already set", () => {
  const delegated = run(service(), [update({ kind: "setOwner", user: "olga" }), update({ kind: "claim", user: "ann" }), update({ kind: "delegate", user: "dan" })]);
  assert.deepEqual(changed(delegated.detail), { assignee: "dan", owner: "olga", delegationState: "pending", locals: undefined });
});

test("a resolution with variables is refused and changes nothing", () => {
  const refused = run(service(), [update({ kind: "delegate", user: "dan" }), update({ kind: "resolve", variables: [text("v", "x")] })]);
  assert.deepEqual(refused.outcomes, ["committed", "unsupported:task-resolve-variables"]);
  assert.equal(refused.detail!["delegationState"], "pending");
});

test("the task's own variables are set, overwritten and removed on the task and end with it", () => {
  const locals = run(service(), [
    update({ kind: "setLocals", values: [text("a", "1"), text("b", "2")] }), update({ kind: "setLocals", values: [text("a", "3")] }),
    update({ kind: "removeLocals", names: ["b"] }),
  ]);
  assert.deepEqual(locals.detail!["locals"], [text("a", "3")]);
  assert.deepEqual(locals.root, []);
  const completed = run(service(), [
    update({ kind: "setLocals", values: [text("a", "1")] }),
    { kind: "command", occurrence: task, action: { kind: "completeUserTask", values: [] } },
  ]);
  assert.deepEqual([completed.outcomes, completed.detail, completed.root], [["committed", "committed"], null, []]);
});

test("the standards profile refuses every update", () => {
  // An unsupported outcome ends the scenario run, so each update runs on its own.
  const updates: Json[] = [
    { kind: "assign", user: "ann" }, { kind: "claim", user: "ann" }, { kind: "setOwner", user: "olga" }, { kind: "delegate", user: "dan" },
    { kind: "resolve" }, { kind: "setLocals", values: [text("a", "1")] }, { kind: "removeLocals", names: ["a"] },
  ];
  assert.deepEqual(updates.map((body) => run(standards(), [update(body)]).outcomes), updates.map(() => ["unsupported:task-operations"]));
});

test("an update of an occurrence that is no open User Task is rejected", () => {
  const stray = { kind: "command", occurrence: { ...task, activation: 2 }, action: { kind: "updateUserTask", update: { kind: "claim", user: "ann" } } };
  assert.deepEqual(run(service(), [stray]).outcomes, ["rejected:unknown-user-task"]);
});
