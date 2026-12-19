import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { fileURLToPath } from "node:url";

/**
 * The occurrence references' `role` enums against the kernels' owners of a role's wire spelling (CS F3 of stage C's
 * review, 2026-12-19). An output reference spells every role but the element's own (Lean's `ActivationRole.spelled?`,
 * TypeScript's `roleMember`), an Error exit's compensation-run trigger's `errorExit` included, which a handler failure
 * names among the failure's `related`; an input reference only the roles a stimulus addresses (the stimulus codecs'
 * role tables), since a trigger numbers no occurrence. The two enums are mirrors of a kernel vocabulary outside guard 3's
 * kernel scan, so this test reads them against the owners and fails when they diverge.
 */

const projectRoot = fileURLToPath(new URL("../", import.meta.url));
const read = (relative: string): Promise<string> => readFile(`${projectRoot}/${relative}`, "utf8");

const outputSchemas = ["canonical-result", "engine-population-result", "cibseven-population-evidence"] as const;
const inputReference = "https://bpmn-lean.local/schemas/scenario.schema.json#/$defs/occurrenceId";

/** The wire value of each member of the TypeScript kernel's one-line `ActivationRole` enum. */
function roleValues(keySource: string): ReadonlyMap<string, string> {
  const body = /export enum ActivationRole \{([^}]*)\}/u.exec(keySource)?.[1];
  assert.ok(body !== undefined, "ActivationRole is not declared as a one-line enum");
  return new Map([...body.matchAll(/(\w+) = "(\w+)"/gu)].map((member) => [member[1] ?? "", member[2] ?? ""] as const));
}

/** The roles `roleMember` spells: each case group answers `{}` (unspelled) or `{ role }`; every member is answered. */
function spelledByTypeScript(keySource: string): readonly string[] {
  const members = roleValues(keySource);
  const body = /export function roleMember\(role: ActivationRole\): \{ readonly role\?: NamedRole \} \{\s*switch \(role\) \{([\s\S]*?)\n  \}/u.exec(keySource)?.[1];
  assert.ok(body !== undefined, "roleMember is not a switch over ActivationRole");
  const answers = new Map<string, boolean>();
  let pending: string[] = [];
  for (const line of body.split("\n")) {
    const member = /case ActivationRole\.(\w+):/u.exec(line)?.[1];
    if (member !== undefined) pending.push(member);
    const answer = /return (\{\}|\{ role \});/u.exec(line)?.[1];
    if (answer !== undefined) {
      for (const name of pending) answers.set(name, answer !== "{}");
      pending = [];
    }
  }
  return [...members].flatMap(([name, value]) => {
    const spelled = answers.get(name);
    assert.ok(spelled !== undefined, `roleMember answers nothing for ActivationRole.${name}`);
    return spelled ? [value] : [];
  }).sort();
}

/** The names Lean's `ActivationRole.spelled?` gives its arms that spell a role. */
function spelledByLean(keySource: string): readonly string[] {
  const body = /def ActivationRole\.spelled\? : ActivationRole → Option String\n((?: {2}\| .*\n)+)/u.exec(keySource)?.[1];
  assert.ok(body !== undefined, "ActivationRole.spelled? is not a match of one arm per line");
  return [...body.matchAll(/\| \.\w+ => some "(\w+)"/gu)].map((arm) => arm[1] ?? "").sort();
}

/** The roles the TypeScript stimulus codec's `occurrenceRoles` table decodes, by wire value. */
function addressedByTypeScript(stimulusSource: string, keySource: string): readonly string[] {
  const members = roleValues(keySource);
  const table = /const occurrenceRoles = kindTable<[^(]*\(\{([\s\S]*?)\}\);/u.exec(stimulusSource)?.[1];
  assert.ok(table !== undefined, "occurrenceRoles is not a kindTable");
  return [...table.matchAll(/\[ActivationRole\.(\w+)\]:/gu)].map((entry) => {
    const value = members.get(entry[1] ?? "");
    assert.ok(value !== undefined, `occurrenceRoles names no ActivationRole member ${entry[1] ?? ""}`);
    return value;
  }).sort();
}

/** The role names Lean's `occurrenceFromJson` decodes. */
function addressedByLean(codecSource: string): readonly string[] {
  const body = /def occurrenceFromJson[\s\S]*?\n {2}pure \{/u.exec(codecSource)?.[0];
  assert.ok(body !== undefined, "occurrenceFromJson is not found");
  return [...body.matchAll(/\| some "(\w+)" => pure \./gu)].map((arm) => arm[1] ?? "").sort();
}

function roleEnum(schema: unknown, definition: string): readonly string[] {
  const role = (schema as { $defs?: Record<string, { properties?: { role?: { enum?: unknown } } }> }).$defs?.[definition]
    ?.properties?.role?.enum;
  assert.ok(Array.isArray(role), `${definition} has no role enum`);
  return (role as string[]).toSorted();
}

const kernels = async (): Promise<{ key: string; keyLean: string; stimulus: string; stimulusLean: string }> => {
  const [key, keyLean, stimulus, stimulusLean] = await Promise.all([
    read("packages/kernel/src/state/key.ts"), read("Kernel/State/Key.lean"),
    read("packages/kernel/src/il/codec/stimulus.ts"), read("Kernel/IL/Codec/Stimulus.lean"),
  ]);
  return { key, keyLean, stimulus, stimulusLean };
};

test("both kernels spell the same roles on a reference and decode the same roles from a stimulus", async () => {
  const { key, keyLean, stimulus, stimulusLean } = await kernels();
  assert.deepEqual(spelledByTypeScript(key), spelledByLean(keyLean));
  assert.deepEqual(addressedByTypeScript(stimulus, key), addressedByLean(stimulusLean));
  assert.ok(spelledByTypeScript(key).includes("errorExit"));
  assert.ok(!addressedByTypeScript(stimulus, key).includes("errorExit"));
});

test("an output reference admits every role a reference spells, and an input reference every role a stimulus addresses", async () => {
  const { key, stimulus } = await kernels();
  const scenario = JSON.parse(await read("contracts/schemas/scenario.schema.json")) as unknown;
  assert.deepEqual(roleEnum(scenario, "publishedOccurrenceId"), spelledByTypeScript(key));
  assert.deepEqual(roleEnum(scenario, "occurrenceId"), addressedByTypeScript(stimulus, key));
});

test("no output schema names an occurrence by the input reference, whose roles exclude a trigger's", async () => {
  for (const name of outputSchemas) {
    const text = await read(`contracts/schemas/${name}.schema.json`);
    assert.ok(!text.includes(`"${inputReference}"`), `${name} names an occurrence by the input reference`);
  }
});

test("the role checks fail for a role a kernel spells that the output enum omits", async () => {
  const { key } = await kernels();
  const scenario = JSON.parse(await read("contracts/schemas/scenario.schema.json")) as unknown;
  // A seeded role that `roleMember` spells is published, so the output enum must list it.
  const seeded = key
    .replace('ErrorExit = "errorExit" }', 'ErrorExit = "errorExit", Loop = "loop" }')
    .replace("    case ActivationRole.ErrorExit:\n      return { role };", "    case ActivationRole.ErrorExit:\n    case ActivationRole.Loop:\n      return { role };");
  assert.notDeepEqual(roleEnum(scenario, "publishedOccurrenceId"), spelledByTypeScript(seeded));
  assert.ok(spelledByTypeScript(seeded).includes("loop"));
});
