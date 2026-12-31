/**
 * What the HTTP answer of a task's detail says for every value the engine can publish for a form's variable: a value the
 * form cannot show makes its field incompatible and never the task unreadable, and only damage is a failure.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import type { PublicStructuredTaskFormV1, StructuredFieldV1 } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import {
  computeStructuredFormCompletion,
  WorkHttpRoutes,
  WorkTaskDetailService,
} from "@bpmn-lean/platform-work";

const { formValueVersion, publicFormValueOf } = await import(new URL("../dist/engine-form-value.js", import.meta.url).href) as typeof import("../src/engine-form-value.ts");

type Tagged = Readonly<{ kind: string }>;
type EngineValue = Tagged & Readonly<Record<string, unknown>>;

const unsupported = { kind: "unsupported" };
const integer = (value: number, carrier?: string) => ({ kind: "integer", value, ...(carrier === undefined ? {} : { carrier }) });
const text = (value: string) => ({ kind: "string", value });
const texts = (...value: readonly string[]) => ({ kind: "stringList", value });
const same = (value: EngineValue): readonly [EngineValue, Tagged] => [value, value];

/** Each published form of a value, what the form contract says of it, and the kinds of field that can show it. */
const published: ReadonlyArray<readonly [value: EngineValue, shown: Tagged, fields: readonly string[]]> = [
  ...[{}, ...["boolean", "double", "string", "date", "integer"].map((type) => ({ type })),
    ...["integer", "long", "short"].map((carrier) => ({ type: "integer", carrier }))]
    .map((type) => [{ kind: "null", ...type }, { kind: "null" }, ["text", "boolean", "integer", "date", "singleChoice", "multipleChoice"]] as const),
  [...same({ kind: "boolean", value: false }), ["boolean"]],
  [...same(integer(5)), ["integer"]],
  [integer(5, "integer"), integer(5), ["integer"]],
  [integer(3_000_000_000, "long"), integer(3_000_000_000), ["integer"]],
  [integer(-Number.MAX_SAFE_INTEGER, "long"), integer(-Number.MAX_SAFE_INTEGER), ["integer"]],
  [integer(-7, "short"), integer(-7), ["integer"]],
  [...same(text("low")), ["text", "singleChoice"]],
  [...same(text("2026-12-28")), ["text", "date"]],
  [...same(text("")), []],
  [...same(text("x".repeat(9_000))), []],
  [...same(texts("high", "low")), ["multipleChoice"]],
  [...same(texts("low", "high")), []],
  [...same(texts()), ["multipleChoice"]],
  [...same(texts("ä".repeat(4_096))), []],
  [texts("ä".repeat(4_097)), unsupported, []],
  [texts(...Array<string>(32).fill("x".repeat(1_024))), unsupported, []],
  [{ kind: "decimal", coefficient: "125", scale: 1 }, unsupported, []],
  [{ kind: "decimal", coefficient: "5", scale: 0 }, unsupported, []],
  [{ kind: "double", bits: "4612811918334230528" }, unsupported, []],
  [{ kind: "date", epochMs: "1798416000000" }, unsupported, []],
  [{ kind: "list", value: [text("high"), text("low")] }, unsupported, []],
  [{ kind: "map", value: [{ name: "low", value: text("low") }] }, unsupported, []],
  ...["file", "bytes", "json", "xml"].map((type) => [{ kind: "opaque", type, digest: "d", size: 1 }, unsupported, []] as const),
];

const damaged: readonly unknown[] = [
  1, null, {}, { kind: 1 }, { kind: "duration" }, { kind: "duration", value: "P1D" }, { kind: "string" }, { kind: "string", value: 5 }, { kind: "boolean", value: "true" },
  { kind: "integer", value: "5" }, { kind: "integer", value: 1.5 }, { kind: "integer", value: 2 ** 53 },
  { kind: "stringList", value: "high" }, { kind: "stringList", value: ["high", 1] },
];

const base = { label: "Field", helpText: null, defaultValue: null, visibleForActions: "all", requiredForActions: [] } as const;
const options = [{ value: "high", label: "High" }, { value: "low", label: "Low" }];
const structuredFields = [
  { ...base, key: "text", kind: "text", multiline: false, minLength: 1, maxLength: 200 },
  { ...base, key: "boolean", kind: "boolean" },
  { ...base, key: "integer", kind: "integer", minimum: 0, maximum: 100 },
  { ...base, key: "date", kind: "date" },
  { ...base, key: "singleChoice", kind: "singleChoice", options },
  { ...base, key: "multipleChoice", kind: "multipleChoice", options, maxItems: 2 },
];

const definition = {
  processId: "Review_Process",
  version: 1,
  source: { kind: "bpmnSource", id: "review.bpmn", sha256: "a".repeat(64), byteLength: 42, declaredEncoding: null, decodedAs: "UTF-8" },
  semanticProfile: "profile-1",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
};
const taskDefinition = {
  elementId: "Review",
  description: "Review the request.",
  worklistPriority: 75,
  form: {
    schemaVersion: "bpmn-lean-structured-form/v1",
    fields: structuredFields,
    actions: [
      { id: "approve", label: "Approve", intent: "primary", resolutionValue: "approved" },
      { id: "abort", label: "Abort", intent: "destructive", resolutionValue: "aborted" },
    ],
    resolutionVariable: "resolution",
  },
};
const assignment = { candidates: [{ kind: "group", id: "reviewers" }] };

/** The answer to the detail of one claimed task whose variables hold `values`, and what was reported on the way. */
async function answer(form: "structured" | "string" | "boolean", values: Readonly<Record<string, unknown>>) {
  const structured = form === "structured";
  const task = {
    id: { processInstanceId: "host-1", elementId: "Review", activation: 1 },
    name: "Review",
    state: "active",
    metadata: structured ? { assignment } : { assignment, form: { fields: [{ key: "field", type: form }] } },
  };
  const hostingInstance = { processInstanceId: "host-1", definition };
  const claim = { claimGeneration: 1, claim: { actorId: "demo-user", generation: 1 } };
  const { sourceSha256, ...identity } = {
    processId: definition.processId, version: 1, sourceSha256: definition.source.sha256, semanticProfile: definition.semanticProfile,
  };
  const tasks = new WorkTaskDetailService({
    work: {
      findVisibleTask: async () => ({
        registration: { instance: hostingInstance, locator: "private:host-1", observation: "active" },
        task,
        claim,
        structuredTask: structured ? { catalogIdentity: { ...identity, sourceSha256 }, taskDefinition } : null,
        publicTask: {
          task, hostingInstance, ...claim, claimableByCurrentActor: false,
          ...(structured ? { catalogPresentation: { worklistPriority: 75 } } : {}),
        },
      }),
      readStructuredTask: async () => null,
    } as never,
    gateway: {
      readWorkDetail: async () => ({
        status: "found",
        detail: { task, inputVariables: Object.entries(values).map(([name, value]) => ({ name, value })) },
      }) as never,
    },
  });
  const failures = recordingInternalFailures();
  const routes = new WorkHttpRoutes({
    tasks, audit: {}, outbox: { reconcileAll: async () => undefined }, reportInternalFailure: failures.reporter,
  } as never);
  const response = await routes.handle(new Request("http://platform.test/api/v1/work-tasks/host-1/Review/1"));
  assert.ok(response !== null);
  return { status: response.status, body: await response.json() as any, failures: failures.reports };
}

test("the cases name every kind the engine publishes", async () => {
  const schema = JSON.parse(await readFile(new URL("../../../../contracts/schemas/scenario.schema.json", import.meta.url), "utf8"));
  const kinds = schema.$defs.variableValue.oneOf.map((form: any) =>
    (form.$ref === undefined ? form : schema.$defs[form.$ref.split("/").at(-1)]).properties.kind.const);
  assert.deepEqual([...new Set(published.map(([value]) => value.kind))].sort(), kinds.sort());
});

for (const field of structuredFields) {
  test(`a structured ${field.kind} field says of every published value whether it can show it`, async () => {
    for (const [value, shown, compatible] of published) {
      const compatibility = compatible.includes(field.kind) ? "compatible" : "incompatible";
      const { status, body } = await answer("structured", { [field.key]: value });
      const label = JSON.stringify(value).slice(0, 80);
      assert.equal(status, 200, label);
      const form = body.form as PublicStructuredTaskFormV1;
      assert.deepEqual(form.fields.find(({ key }) => key === field.key), { key: field.key, currentValue: shown, compatibility }, label);
      const completion = computeStructuredFormCompletion(form.taskDefinition, form.fields, {
        schemaVersion: "bpmn-lean-structured-work-completion/v1", taskId: body.workTask.task.id,
        expectedClaimGeneration: 1, resolutionActionId: "approve", fields: {},
      }, "action");
      const left = completion.kind === "accepted" ? completion.submittedValues.find(({ key }) => key === field.key)?.value : completion.issues;
      if (compatibility === "incompatible") assert.deepEqual(left, { kind: "kept" }, label);
    }
  });
}

for (const type of ["string", "boolean"] as const) {
  test(`a generated ${type} field says of every published value whether it can show it`, async () => {
    for (const [value, shown] of published) {
      const compatibility = shown.kind === "null" || shown.kind === type ? "compatible" : "incompatible";
      const { status, body } = await answer(type, { field: value });
      const label = JSON.stringify(value).slice(0, 80);
      assert.equal(status, 200, label);
      assert.deepEqual(body.form.fields, [{ key: "field", type, currentValue: shown, compatibility }], label);
    }
  });
}

test("each other value that a person can tell apart has another version, also where the form cannot show it", async () => {
  const versionOf = async (value: unknown) => (await answer("structured", value === undefined ? {} : { text: value })).body.form.valueVersions[0] as string;
  const versions = new Map<string, unknown>();
  for (const [value] of published) {
    const version = await versionOf(value);
    assert.match(version, /^[\w-]{22}$/u);
    assert.equal(await versionOf(structuredClone(value)), version, JSON.stringify(value).slice(0, 80));
    versions.set(version, value);
  }
  // An Integer's Java class and a null's type are no other value, and neither is an item without a value.
  const told = (value: any) => value.kind === "null" ? "null" : value.kind === "integer" ? String(value.value) : JSON.stringify(value);
  assert.equal(versions.size, new Set(published.map(([value]) => told(value))).size);
  assert.equal(await versionOf(undefined), await versionOf({ kind: "null" }));
});

test("a proposed value has the version of the same value once it is stored", () => {
  for (const [value, stored, other] of [
    ["low", { kind: "string", value: "low" }, "high"], [5, { kind: "integer", value: 5 }, 6], [false, { kind: "boolean", value: false }, true],
    [["high", "low"], { kind: "stringList", value: ["high", "low"] }, ["high"]],
  ] as const) {
    const proposed = formValueVersion({ kind: "absent" }, undefined, value as StructuredFieldV1["defaultValue"]);
    assert.equal(proposed, formValueVersion(publicFormValueOf(stored), stored, value as StructuredFieldV1["defaultValue"]));
    assert.notEqual(proposed, formValueVersion({ kind: "absent" }, undefined, other as StructuredFieldV1["defaultValue"]));
    assert.notEqual(proposed, formValueVersion({ kind: "null" }, { kind: "null" }, value as StructuredFieldV1["defaultValue"]), "null is no proposal");
  }
});

test("a damaged value is a reported failure of the platform and no incompatible field", async () => {
  for (const value of damaged) {
    for (const [form, key] of [["structured", "integer"], ["string", "field"]] as const) {
      const { status, failures } = await answer(form, { [key]: value });
      assert.deepEqual([status, failures.length], [503, 1], `${form} ${JSON.stringify(value)}`);
    }
  }
});
