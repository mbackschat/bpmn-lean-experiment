/**
 * A population command's tenant selector (R-N2): CIB's correlation, Signal and condition builders take `tenantId` or
 * `withoutTenantId` (`MessageCorrelationBuilderImpl.java:214-228`, `SignalEventReceivedBuilderImpl.java:69-84`,
 * `ConditionEvaluationBuilderImpl.java:107-118`). The population has one tenant, so a publication, a broadcast and a
 * Conditional evaluation that carry either are `unsupported command-tenant-selector` before any receiver, after a
 * transient mark's rejection (CIB-LIM-0033); no retained CIB answer exists, because the runner sets no tenant.
 *
 * `Start -> T -> End`, `T` a Signal catch named `S`, deployed once as `d`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { runPopulation } from "./lean-paired.ts";

import { base, catchEvent, signal, task, wired, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const program = wired(withOptions(task(catchEvent("T", signal()))(base()), { deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot" }));
const named = { ...program, identity: { ...(program.identity as Json), processId: "P", sourceSha256: "sha" } };

function populate(commands: Json[]): Json[] {
  const steps: Json[] = [{ kind: "deploy", definitionRef: "d", at: 0 }, ...commands];
  const scenario = { kind: "populationScenario", id: "tenant-selector", profile: "bpmn-2.0.2",
    definitions: [{ definitionRef: "d", bpmn: { id: "d", relativePath: "scenarios/d.bpmn", sha256: "sha", sourceOverlay: null } }], steps };
  const result = runPopulation([named], scenario, steps.map((entry) => JSON.stringify(entry))) as { steps: Json[] };
  return result.steps.filter((entry) => "resolution" in entry && entry.commandId !== undefined).map((entry) => entry.resolution as Json);
}

const publish = (commandId: string, over: Json): Json =>
  ({ kind: "publish", commandId, address: { channel: { kind: "directMessage", messageId: "M" } }, criteria: [], variables: [], mode: "any", ...over });
const broadcast = (commandId: string, over: Json): Json => ({ kind: "broadcast", commandId, address: { name: "S" }, variables: [], ...over });
const evaluate = (commandId: string, over: Json): Json => ({ kind: "evaluateConditions", commandId, variables: [], ...over });

const tenantA = { tenant: { tenantId: "a" } };
const withoutTenant = { tenant: { withoutTenantId: true } };
const unsupported = { kind: "unsupported", code: "command-tenant-selector" };

test("a publication, a broadcast and a Conditional evaluation naming a tenant or none are unsupported before any receiver", () => {
  assert.deepEqual(populate([
    publish("p1", tenantA), publish("p2", withoutTenant), broadcast("b1", tenantA), broadcast("b2", withoutTenant),
    evaluate("e1", tenantA), evaluate("e2", withoutTenant),
  ]), Array(6).fill(unsupported));
});

test("a transient mark is rejected before the tenant selector, and a command without one reaches its receivers", () => {
  const marks = { transients: [{ name: "go" }], variables: [{ name: "go", value: { kind: "boolean", value: true } }] };
  assert.deepEqual(populate([publish("p", { ...tenantA, ...marks }), broadcast("b", { ...tenantA, ...marks })]),
    Array(2).fill({ kind: "rejected", code: "transient-variables-not-admitted" }));
  assert.notDeepEqual(populate([broadcast("b", {})]), [unsupported]);
});

test("a tenant selector names one tenant or none", () => {
  for (const tenant of [{}, { tenantId: "a", withoutTenantId: true }, { withoutTenantId: false }]) {
    assert.throws(() => populate([broadcast("b", { tenant })]), /population-tenant-selector/u);
  }
});
