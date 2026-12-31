/**
 * What a Script Task is handed of the variables it can see
 * ([script semantics](../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), item 4): each with its value while the request
 * keeps to the host's bound, and above it only those with their values whose names the source writes out. The kernel's
 * snapshot, which the instance publishes, is every variable in any case.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { ScriptRequest } from "../src/host-machine.ts";
import type { Binding, JsonValue, WaitView } from "../src/port.ts";
import * as fx from "./fixtures/capacity-journey.ts";
import { effectOf, firesAt } from "./fixtures/host-views.ts";
import { flows, model, service, timer, user } from "./fixtures/service-tasks.ts";

const load = (name: string): Promise<unknown> => import(new URL(`../dist/${name}.js`, import.meta.url).href);
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { effectRun, hostWork, WorkKind } = await load("host-machine") as typeof import("../src/host-machine.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { evaluateScript } = await load("script-handler") as typeof import("../src/script-handler.ts");

const workflowId = "W";
const text = (name: string): Binding => ({ name, value: { kind: "string", value: "x".repeat(8_000) } });
const price: Binding = { name: "price", value: { kind: "integer", value: 6 } };
/** Nine texts, which are together over the bound, beside a number. */
const large = [price, ...Array.from({ length: 9 }, (_, index) => text(`t${String(index + 1)}`))];
const small = [price, ...large.slice(1, 4)];
const detour = "var o = Object.prototype; o.__defineGetter__('g', o.valueOf); ";

/** The answer to the input that leads to the Script `source`, which can see `variables`, and the request that is then made. */
async function reach(source: string, variables: readonly Binding[]) {
  const program = await model(user("U"), `<bpmn:scriptTask id="S" scriptFormat="javascript" camunda:resultVariable="result"><bpmn:script><![CDATA[${source}]]></bpmn:script></bpmn:scriptTask>`,
    flows(["Start", "U"], ["U", "S"], ["S", "End"]));
  const host = createMemoryProcessHost({ taskQueue: "script-variables", now: () => 5_000 });
  // No one input may take all the texts, so the task brings the last of them.
  const start = { kind: "start", commandId: "s", instanceId: fx.instanceId, variables: variables.slice(0, 6) } as unknown as JsonValue;
  assert.equal((await host.start({ workflowId, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null }, start })).outcome, "committed");
  const answer = await host.command(workflowId, fx.completeTask("complete", "U", 1, variables.slice(6) as unknown as JsonValue[]));
  const wait = (await host.hostView(workflowId)).view?.openWaits.find(({ id }) => id.elementId === "S");
  return { host, answer, wait, request: wait === undefined ? null : requestOf(wait, source) };
}

function requestOf(wait: WaitView, source: string): ScriptRequest {
  const work = hostWork(wait);
  assert.ok(work?.kind === WorkKind.Effect);
  const run = effectRun(wait, work, () => ({ format: "javascript", source, resultVariable: "result", resultBounds: { textBytes: 8_192, canonicalBytes: 16_384 } }));
  assert.ok(run.activity === "evaluateScript");
  return run.request;
}

const evaluated = (request: ScriptRequest | null) => {
  assert.ok(request !== null);
  const answer = evaluateScript(request, { timeoutMs: 500 });
  return answer.kind === "success" ? answer.outputs[0]?.value ?? null : { ...answer };
};
const integer = (value: number) => ({ kind: "integer", value });
const valued = ({ context }: ScriptRequest) => context.filter((variable) => "value" in variable).map(({ name }) => name);
const named = ({ context }: ScriptRequest) => context.map(({ name }) => name);

test("beside more text than a request takes, a Script that writes out the names of what it reads runs, and is handed those values alone", async () => {
  for (const [source, result, values] of [["1 + 1", 2, []], ["price * 2", 12, ["price"]], ["t1.length", 8_000, ["t1"]], ["'a\\nb'.length", 3, []]] as const) {
    const { answer, request, wait } = await reach(source, large);
    assert.equal(answer.outcome, "committed", `${source}: ${JSON.stringify(answer)}`);
    assert.ok(request !== null && wait !== undefined);
    assert.ok(canonicalBytes(request) <= chainCapacity.effectRequestBytes, source);
    assert.deepEqual([valued(request), named(request)], [values, large.map(({ name }) => name)], source);
    assert.deepEqual(evaluated(request), integer(result), source);
    assert.deepEqual(effectOf(wait)!.arguments, large, "the snapshot an instance publishes is every variable with its value");
  }
});

test("a Script that finds a variable without writing out its name is told of it above the bound and reads it below", async () => {
  const unnamed = { kind: "unsupported", code: "script-variable-unnamed" };
  for (const [read, below, above] of [
    ["g['t' + '1'].length", integer(8_000), unnamed],
    ["try { g['t' + '1'] } catch (e) {} 1", integer(1), unnamed],
    ["var c = 'const' + 'ructor'; [][c][c]('return t' + '1')().length", integer(8_000), unnamed],
    ["('t' + '1') in g", { kind: "boolean", value: true }, { kind: "boolean", value: true }],
  ] as const) {
    assert.deepEqual(evaluated((await reach(detour + read, small)).request), below, read);
    assert.deepEqual(evaluated((await reach(detour + read, large)).request), above, read);
  }
});

test("a request that keeps to the bound is what it was before, to the last byte, and one byte more leaves out the values the source does not name", async () => {
  const open = await reach("1", small);
  const wait = open.wait!;
  const withText = (length: number): WaitView => ({ ...wait, ends: { ...wait.ends, effect: { ...effectOf(wait), arguments: [...large.slice(0, 8), { name: "u", value: { kind: "string", value: "x".repeat(length) } }] } } }) as WaitView;
  const bytesOf = (view: WaitView, source: string): number => canonicalBytes({ ...requestOf(view, source), context: effectOf(view)!.arguments });
  const length = chainCapacity.effectRequestBytes - bytesOf(withText(0), "price");
  const exact = withText(length);
  assert.equal(bytesOf(exact, "price"), chainCapacity.effectRequestBytes);
  assert.deepEqual(requestOf(exact, "price"), { key: requestOf(exact, "price").key, occurrence: wait.id, script: requestOf(exact, "price").script, context: effectOf(exact)!.arguments });
  assert.deepEqual(valued(requestOf(withText(length + 1), "price")), ["price"]);
});

test("a Script that names too much, or could name anything, is refused with the input that leads to it, which changes nothing", async () => {
  const all = large.slice(1).map(({ name }) => name).join(" + ");
  for (const source of [all, "this['pri' + 'ce']", "globalThis['pri' + 'ce']", "eval('pri' + 'ce')", "Function('return pri' + 'ce')()", "[].constructor.name", "pri\\u0063e"]) {
    const { host, answer, request } = await reach(source, large);
    assert.deepEqual([answer, request], [{ outcome: "rejected", code: "host.capacity.scriptRequest", revision: null }, null], source);
    assert.deepEqual((await host.hostView(workflowId)).view?.openWaits.map(({ id }) => id.elementId), ["U"], source);
    if (source !== all) assert.equal((await reach(source, small)).answer.outcome, "committed", source);
  }
});

test("a Timer or a Service Task that leads to a Script that names too much is held with a reason that says so", async () => {
  for (const [id, element, received] of [["Wait", `<bpmn:intermediateCatchEvent id="Wait">${timer("PT1M")}</bpmn:intermediateCatchEvent>`, "none"], ["Call", service("Call"), "answer"]] as const) {
    const program = await model(user("U"), element, `<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script>1 // in this order</bpmn:script></bpmn:scriptTask>`,
      flows(["Start", "U"], ["U", id], [id, "S"], ["S", "End"]));
    const host = createMemoryProcessHost({ taskQueue: "script-variables", now: () => 5_000 });
    const start = { kind: "start", commandId: "s", instanceId: fx.instanceId, variables: large.slice(0, 6) } as unknown as JsonValue;
    await host.start({ workflowId, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null }, start });
    assert.equal((await host.command(workflowId, fx.completeTask("complete", "U", 1, large.slice(6) as unknown as JsonValue[]))).outcome, "committed");
    const wait = (await host.hostView(workflowId)).view!.openWaits.find((open) => open.id.elementId === id)!;
    await host.arrive(workflowId, { commandId: "the host's", occurrence: wait.id as unknown as JsonValue,
      ...(id === "Wait" ? { kind: "timerFire", logicalTimeMs: firesAt(wait)! } : { kind: "effectResult", outcome: { kind: "success", outputs: [] } }) });
    const { holds, view } = await host.hostView(workflowId);
    assert.deepEqual([holds.map(({ reason, received: brought, occurrence }) => [reason, brought, occurrence.elementId]), view?.openWaits.map((open) => open.id.elementId)],
      [[["tooMuchForScript", received, id]], [id]]);
  }
});
