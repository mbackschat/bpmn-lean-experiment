import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { Ajv2020 } from "ajv/dist/2020.js";

const projectRoot = fileURLToPath(new URL("../", import.meta.url));

const definition = {
  ref: { definitionKey: "Process_1", version: 1, sha256: "a".repeat(64) },
  profile: "profile-publication",
  sourceOverlay: null,
} as const;

const occurrence = {
  processInstanceId: "Instance_1",
  elementId: "StartEvent_1",
  activation: 1,
  role: "element",
} as const;

function page() {
  return {
    definition,
    processInstanceId: "Instance_1",
    requestedAfterRevision: 0,
    pageThroughRevision: 2,
    headRevision: 2,
    batches: [{
      commandId: "command-start",
      fromRevision: 0,
      throughRevision: 1,
      transitions: [{
        revision: 1,
        started: [{ occurrence, parent: null, sourceType: "startEvent" }],
        ended: [{ occurrence, terminal: "completed" }],
        instances: [{ processInstanceId: "Instance_1", definition: null, businessKey: null, caller: null }],
      }],
    }, {
      commandId: "command-again",
      fromRevision: 1,
      throughRevision: 2,
      transitions: [],
    }],
  } as const;
}

test("validates the strict request, page, and five closed result arms", async () => {
  const validate = await validator();
  const validPage = page();
  const [first] = validPage.batches;
  const held = (ready: unknown) =>
    ({ ...validPage, batches: [{ ...first, transitions: [{ revision: 1, started: [{ occurrence, parent: null, sourceType: "userTask" }], ended: [], ready }] }] });
  const released = (activated: unknown) =>
    ({ ...validPage, batches: [{ ...first, transitions: [{ revision: 1, started: [], ended: [], activated }] }] });
  const nested = (parent: unknown) =>
    ({ ...validPage, batches: [{ ...first, transitions: [{ revision: 1, started: [{ occurrence, parent, sourceType: "task" }], ended: [] }] }] });
  const begun = (instances: unknown) =>
    ({ ...validPage, batches: [{ ...first, transitions: [{ revision: 1, started: [], ended: [], instances }] }] });
  const overtaken = (dropped: unknown) =>
    ({ ...validPage, batches: [{ ...first, transitions: [{ revision: 1, started: [], ended: [], dropped }] }] });
  const definitionRef = {
    key: "Called", namespace: null, version: 1, versionTag: null, deployment: 0, tenant: null, sourceSha256: "b".repeat(64),
  };
  const called = { processInstanceId: "call:1:Instance_1:1:Call:1", definition: definitionRef, businessKey: "B", caller: occurrence };
  for (const document of [
    { afterRevision: 0 },
    { afterRevision: Number.MAX_SAFE_INTEGER, limit: 100 },
    validPage,
    held([occurrence]),
    released([occurrence]),
    nested({ ...occurrence, elementId: "SubProcess_1" }),
    begun([called]),
    overtaken([{ occurrence, interruptedBy: { ...occurrence, elementId: "Boundary_1" } }]),
    { kind: "available", page: validPage },
    { kind: "notFound" },
    { kind: "unavailable" },
    { kind: "gap" },
    { kind: "integrityFailure" },
  ]) {
    assert.equal(validate(document), true, JSON.stringify(validate.errors));
  }
  for (const malformed of [
    // PD2's Ready list has one representation: absent when a step holds nothing, never empty.
    held([]),
    held([{ ...occurrence, owner: 0 }]),
    // A5's activated list likewise: absent when a step releases nothing.
    released([]),
    released([{ ...occurrence, owner: 0 }]),
    // S13: a started fact always names its parent, null at a root; a step that begins no instance omits the list.
    { ...validPage, batches: [{ ...first, transitions: [{ revision: 1, started: [{ occurrence, sourceType: "task" }], ended: [] }] }] },
    nested({ ...occurrence, owner: 0 }),
    begun([]),
    overtaken([]),
    overtaken([{ occurrence }]),
    begun([{ ...called, owner: 0 }]),
    begun([{ ...called, definition: { ...definitionRef, profile: "x" } }]),
    begun([{ ...called, definition: { key: "Called" } }]),
    begun([{ processInstanceId: "Instance_1", definition: null, businessKey: null }]),
    { afterRevision: 0, limit: 0 },
    { afterRevision: 0, limit: 101 },
    { ...validPage, privateAnchor: "forbidden" },
    { ...validPage, currentOpen: [] },
    { ...validPage, headRevision: Number.MAX_SAFE_INTEGER + 1 },
    { ...validPage, batches: [{ ...first, committedAtEpochMs: 0 }] },
    { ...validPage, batches: [{ ...first, transitions: [{ revision: 1, started: [{ occurrence: { ...occurrence, role: "body" }, parent: null, sourceType: "task" }], ended: [] }] }] },
    { kind: "notReady" },
    { kind: "partial", page: validPage },
  ]) {
    assert.equal(validate(malformed), false, JSON.stringify(malformed));
  }
});

test("covers safe integers, terminal kinds, the kernel's occurrence roles, and forbids position identities", async () => {
  const [schema, kernelJournal, kernelKey] = await Promise.all([
    readSchema("flow-node-occurrence-publication.schema.json"),
    readFile(`${projectRoot}/packages/kernel/src/state/journal.ts`, "utf8"),
    readFile(`${projectRoot}/packages/kernel/src/state/key.ts`, "utf8"),
  ]);
  const text = JSON.stringify(schema);
  for (const expected of [
    ...inlineEnumValues(kernelJournal, "Terminal"),
    ...publishedRoles(kernelKey),
    "available",
    "notFound",
    "unavailable",
    "gap",
    "integrityFailure",
  ]) {
    assert.ok(text.includes(`\"${expected}\"`), `schema omits ${expected}`);
  }
  assert.doesNotMatch(text, /startRevision|startIndex|transitionIndex|localIndex/u);
  for (const integer of collectIntegerSchemas(schema)) {
    assert.equal(typeof integer.maximum, "number");
    assert.ok(Number(integer.maximum) <= Number.MAX_SAFE_INTEGER);
  }
});

test("the role check fails for a publishable role the schema omits, and asks nothing of a role publication drops", async () => {
  const [schema, kernelKey] = await Promise.all([
    readSchema("flow-node-occurrence-publication.schema.json"),
    readFile(`${projectRoot}/packages/kernel/src/state/key.ts`, "utf8"),
  ]);
  const text = JSON.stringify(schema);
  const omitted = (source: string): ReadonlyArray<string> =>
    publishedRoles(source).filter((role) => !text.includes(`"${role}"`));
  assert.deepEqual(omitted(kernelKey), []);
  assert.ok(!publishedRoles(kernelKey).includes("job"));
  assert.ok(!publishedRoles(kernelKey).includes("errorExit"));
  // A seeded role that the flow-node owner answers true for is published, so the schema must list it.
  const seeded = kernelKey
    .replace('ErrorExit = "errorExit" }', 'ErrorExit = "errorExit", Loop = "loop" }')
    .replace(/(export function activationRoleIsFlowNode[\s\S]*?switch \(role\) \{\n)/u, "$1    case ActivationRole.Loop:\n");
  assert.deepEqual(omitted(seeded), ["loop"]);
});

/**
 * The roles publication carries, read from their kernel owner `activationRolePublished` in `state/key.ts`: its body
 * returns, or negates, one boolean owner of that module, an exhaustive `switch` whose `case` groups say which enum
 * members answer `true`. A body of any other form, or a member the switch does not answer, fails the read.
 */
function publishedRoles(keySource: string): ReadonlyArray<string> {
  const body = /export function activationRolePublished\(role: ActivationRole\): boolean \{\s*return (!?)(\w+)\(role\);\s*\}/u
    .exec(keySource);
  assert.ok(body?.[2] !== undefined, "activationRolePublished is not one owner's answer, or its negation");
  const owner = new RegExp(`export function ${body[2]}\\(role: ActivationRole\\): boolean \\{\\s*switch \\(role\\) \\{([\\s\\S]*?)\\n  \\}`, "u")
    .exec(keySource);
  assert.ok(owner?.[1] !== undefined, `${body[2]} is not a switch over ActivationRole`);
  const answers = new Map<string, boolean>();
  let pending: string[] = [];
  for (const line of owner[1].split("\n")) {
    const member = /case ActivationRole\.(\w+):/u.exec(line)?.[1];
    if (member !== undefined) pending.push(member);
    const answer = /return (true|false);/u.exec(line)?.[1];
    if (answer !== undefined) {
      for (const name of pending) answers.set(name, answer === "true");
      pending = [];
    }
  }
  const members = new Map([...(/export enum ActivationRole \{([^}]*)\}/u.exec(keySource)?.[1] ?? "")
    .matchAll(/(\w+) = "(\w+)"/gu)].map((member) => [member[1] ?? "", member[2] ?? ""] as const));
  assert.ok(members.size > 0, "ActivationRole is not declared as a one-line enum");
  return [...members].flatMap(([name, value]) => {
    const answer = answers.get(name);
    assert.ok(answer !== undefined, `${body[2]} answers nothing for ActivationRole.${name}`);
    return answer !== (body[1] === "!") ? [value] : [];
  });
}

/** The members of a one-line TypeScript string enum, as the kernel declares its small vocabularies. */
function inlineEnumValues(source: string, enumName: string): ReadonlyArray<string> {
  const match = new RegExp(`export enum ${enumName} \\{([^}]*)\\}`, "u").exec(source);
  assert.ok(match?.[1] !== undefined, `${enumName} is not declared as a one-line enum`);
  return [...match[1].matchAll(/[A-Za-z0-9_]+ = "([A-Za-z0-9_]+)"/gu)].map((member) => member[1] ?? "");
}

async function validator() {
  const publication = await readSchema("flow-node-occurrence-publication.schema.json");
  const ajv = new Ajv2020({ strict: true, strictTuples: false });
  return ajv.compile(publication);
}

async function readSchema(name: string): Promise<Record<string, unknown>> {
  return JSON.parse(
    await readFile(`${projectRoot}/contracts/schemas/${name}`, "utf8"),
  ) as Record<string, unknown>;
}

function collectIntegerSchemas(value: unknown): Array<{ maximum?: unknown }> {
  if (Array.isArray(value)) {
    return value.flatMap(collectIntegerSchemas);
  }
  if (typeof value !== "object" || value === null) {
    return [];
  }
  const record = value as Record<string, unknown>;
  return [
    ...(record.type === "integer" ? [record] : []),
    ...Object.values(record).flatMap(collectIntegerSchemas),
  ];
}
