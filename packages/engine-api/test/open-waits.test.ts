/** The reader of an observation's open waits takes exactly what the engine's published schema takes. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { Ajv2020 } from "ajv/dist/2020.js";

import { EngineObservationIntegrityError, engineObservation } from "@bpmn-lean/engine-api/testing";

const id = { processInstanceId: "instance", elementId: "Step", activation: 1 };
const definition = { key: "Called", version: 2, versionTag: null, deployment: 0, tenant: null, sourceSha256: "a".repeat(64) };
const bindings = [
  { name: "none", value: { kind: "null" } },
  { name: "typed", value: { kind: "null", type: "integer", carrier: "long" } },
  { name: "flag", value: { kind: "boolean", value: true } },
  { name: "short", value: { kind: "integer", value: -7, carrier: "short" } },
  { name: "int", value: { kind: "integer", value: 7, carrier: "integer" } },
  { name: "text", value: { kind: "string", value: "" } },
  { name: "texts", value: { kind: "stringList", value: ["a"] } },
  { name: "price", value: { kind: "decimal", coefficient: "-125", scale: 2 } },
  { name: "ratio", value: { kind: "double", bits: "4607182418800017408" } },
  { name: "day", value: { kind: "date", epochMs: "-1" } },
  { name: "file", value: { kind: "opaque", type: "file", digest: "", size: 0 } },
  { name: "nested", value: { kind: "map", value: [{ name: "", value: { kind: "list", value: [{ kind: "string", value: "b" }, { kind: "date", epochMs: "0" }] } }] } },
];
const userTask = {
  kind: "userTask", name: "Review", description: "text", assignee: "ada", candidateUsers: ["ada"], candidateGroups: ["reviewers"],
  formKey: null, formFields: [{ key: "approved", type: "boolean" }], dueDate: null, followUpDate: null, priority: "-50",
  inputs: bindings, owner: "bob", delegationState: "pending", locals: [],
};
const incident = { kind: "incident", generation: 1, cancellable: true };
const effect = { protocol: "demo", operation: "invoke", arguments: bindings.slice(0, 1), failures: 1, send: { recipient: null, correlation: [] } };
const shown = [
  { id, definition: null, input: "command", detail: userTask },
  { id: { ...id, role: "job" }, definition, input: "command", detail: { ...incident, effect, cause: "refused" } },
  { id, definition: null, input: "command", detail: { ...incident, job: { phase: "after", flow: "Flow", dueMs: 0 } } },
  { id, definition: null, input: "command", detail: { ...incident, job: { phase: "before", flow: null, dueMs: 0 } } },
  { id, definition: null, input: "command", detail: { ...incident, timer: { deadlineMs: 1, recurrence: { periodMs: 5, cron: null, remaining: 2 } } } },
];
/** The waits no Product 2 list shows, of which only the envelope and the form are read. */
const others = [
  { id, definition: null, input: "deliver", detail: { kind: "message", channel: { kind: "message", name: "m" }, payload: false, criteria: [] } },
  { id, definition: null, input: "deliver", detail: { kind: "signal", name: "s", payload: false } },
  { id, definition: null, input: null, detail: { kind: "conditional", variableName: null, variableEvents: [], lastValue: null } },
  { id, definition: null, input: "timerFire", detail: { kind: "timer", deadlineMs: 1, recurrence: null } },
  { id, definition: null, input: "effectResult", detail: { kind: "effect", protocol: "p", operation: "o", arguments: [], failures: 0, send: null } },
  { id, definition: null, input: "timerFire", detail: { kind: "job", phase: "before", flow: null, dueMs: 0 } },
];

const replacements: readonly unknown[] = [
  null, true, 0, 1, -1, 1.5, 40_000, 2_147_483_648, Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER + 1, "", "x", "10", "-0", "1".repeat(21),
  "x".repeat(1_025), "x".repeat(8_193), "null", "string", "integer", "after", "job", "command", "\u{1f600}".repeat(1_024), "\u{1f600}".repeat(8_192), [], {}, [null], Array.from({ length: 33 }, () => "x"),
];

/** `value` with one member or item left out, replaced or added, for every place in it. */
function* damaged(value: unknown): Generator<unknown> {
  yield* replacements;
  if (Array.isArray(value)) {
    for (const [index, item] of value.entries()) {
      for (const changed of damaged(item)) yield value.with(index, changed);
    }
  } else if (typeof value === "object" && value !== null) {
    yield { ...value, unexpected: null };
    for (const [key, item] of Object.entries(value)) {
      const { [key]: _, ...rest } = value as Record<string, unknown>;
      yield rest;
      for (const changed of damaged(item)) yield { ...value, [key]: changed };
    }
  }
}

function reads(wait: unknown): boolean {
  try {
    engineObservation({ status: "running", openWaits: [wait] });
    return true;
  } catch (error: unknown) {
    assert.ok(error instanceof EngineObservationIntegrityError, String(error));
    return false;
  }
}

async function publishedWait() {
  const ajv = new Ajv2020({ strict: false });
  for (const name of ["scenario", "canonical-result"]) {
    ajv.addSchema(JSON.parse(await readFile(new URL(`../../../contracts/schemas/${name}.schema.json`, import.meta.url), "utf8")));
  }
  const validate = ajv.compile({ $ref: "https://bpmn-lean.local/schemas/canonical-result.schema.json#/$defs/openWait" });
  return (wait: unknown): boolean => validate(wait);
}

test("a User Task and an incident are read exactly when the published schema takes the whole wait", async () => {
  const published = await publishedWait();
  for (const wait of shown) {
    assert.ok(published(wait) && reads(wait), JSON.stringify(wait));
    let refused = 0;
    for (const changed of damaged(wait)) {
      const taken = published(changed);
      // Another wait's form is the other test's: of such a wait the reader judges less than the schema does.
      const kind = (changed as { detail?: { kind?: unknown } } | null)?.detail?.kind;
      if (kind !== wait.detail.kind && !taken) continue;
      assert.equal(reads(changed), taken, JSON.stringify(changed));
      if (!taken) refused += 1;
    }
    assert.ok(refused > 100);
  }
});

test("a wait no list shows is read by its envelope and form, and one of no known form is damage", async () => {
  const published = await publishedWait();
  for (const wait of others) {
    assert.ok(reads(wait), JSON.stringify(wait));
    for (const [key, changes] of [["id", damaged(id)], ["definition", damaged(definition)], ["input", replacements]] as const) {
      for (const changed of changes) {
        const damagedWait = { ...wait, detail: { kind: "timer", deadlineMs: 1, recurrence: null }, input: "timerFire", [key]: changed };
        assert.equal(reads(damagedWait), published(damagedWait), JSON.stringify(damagedWait));
      }
    }
    for (const detail of [null, {}, { ...wait.detail, kind: undefined }, { ...wait.detail, kind: "weather" }, "userTask"]) {
      assert.equal(reads({ ...wait, detail }), false, JSON.stringify(detail));
    }
  }
});

test("a state is read only with a published status and a list of waits", () => {
  for (const status of ["running", "completed", "cancelled", "failed", "terminated"]) {
    assert.equal(engineObservation({ status, openWaits: [] }).status, status);
  }
  for (const state of [undefined, "running", {}, { openWaits: [] }, { status: "weather", openWaits: [] }, { status: "running" }, { status: "running", openWaits: {} }]) {
    assert.throws(() => engineObservation(state), EngineObservationIntegrityError);
  }
});

test("the refusal names the place of the damage and no value", () => {
  const wait = structuredClone(shown[0]!) as { detail: { candidateGroups: unknown[] } };
  wait.detail.candidateGroups = ["secret", 7];
  assert.throws(() => engineObservation({ status: "running", openWaits: [wait] }), (error: unknown) =>
    error instanceof EngineObservationIntegrityError && error.message.includes("openWaits[0].detail.candidateGroups[1]") &&
      !error.message.includes("secret"));
});
