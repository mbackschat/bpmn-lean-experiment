/**
 * The field paths of the CIB observation policy's tables, read from the schemas at schema depth: each `$ref` is followed
 * and each `oneOf` arm expanded, so one path covers every arm that carries it. Each path also lists the arms that carry
 * it, by the `kind` each object on the way requires, whether a `oneOf` arm or a single referenced definition fixes it, so a check can build an observation that holds the path. The recursive
 * portable member type (`businessValue`) is not expanded: expanding it never terminates, so its members take the
 * classification of the field that carries them.
 */
import assert from "node:assert/strict";

export type JsonSchema = Readonly<{
  $ref?: string;
  const?: unknown;
  oneOf?: ReadonlyArray<JsonSchema>;
  properties?: Readonly<Record<string, JsonSchema>>;
  items?: JsonSchema;
}>;

export type SchemaDocument = JsonSchema & Readonly<{
  $id: string;
  $defs: Readonly<Record<string, JsonSchema>>;
}>;

/** The schema files a field can reference, keyed by `$id`; a reference stays within one of them. */
export type SchemaSet = ReadonlyMap<string, SchemaDocument>;

/** The `kind` an arm requires of the object at a path, as `[path, kind]`; a path's arm lists one per enclosing arm. */
export type ArmKinds = ReadonlyArray<readonly [string, string]>;

export const fidelityHeading = "## Canonical CIB observation fidelity";
export const populationHeading = "## Population evidence";
const recursiveMemberDefinition = "businessValue";

export const fidelityClasses = ["engine-observed", "adapter-derived", "adapter-decided", "not-claimed"] as const;
export type Fidelity = typeof fidelityClasses[number];

export function requiredDefinition(schema: SchemaDocument, name: string): JsonSchema {
  const definition = schema.$defs[name];
  if (definition === undefined) throw new Error(`schema ${schema.$id} omits definition ${name}`);
  return definition;
}

/**
 * Resolves a `#/$defs/<name>` or `<schema id>#/$defs/<name>` reference to its schema file and definition; null for a
 * reference into a schema outside `schemas`, which the caller classifies as a leaf.
 */
function resolveReference(
  schemas: SchemaSet,
  owner: SchemaDocument,
  reference: string,
): Readonly<{ document: SchemaDocument; name: string }> | null {
  const [id, fragment] = reference.split("#") as [string, string];
  const prefix = "/$defs/";
  const document = id === "" ? owner : schemas.get(id);
  if (document === undefined) return null;
  if (!fragment.startsWith(prefix)) throw new Error(`unsupported schema reference ${reference}`);
  return { document, name: fragment.slice(prefix.length) };
}

/** The node a chain of references ends at, with its schema file; null past `schemas` or at the recursive member. */
function dereferenced(
  schemas: SchemaSet,
  owner: SchemaDocument,
  node: JsonSchema,
): Readonly<{ document: SchemaDocument; node: JsonSchema }> | null {
  let current = { document: owner, node };
  while (current.node.$ref !== undefined) {
    const resolved = resolveReference(schemas, current.document, current.node.$ref);
    if (resolved === null || resolved.name === recursiveMemberDefinition) return null;
    current = { document: resolved.document, node: requiredDefinition(resolved.document, resolved.name) };
  }
  return current;
}

/** Every field path below `node`, each with the arm lists that carry it. */
export function collectFieldArms(
  schemas: SchemaSet,
  owner: SchemaDocument,
  node: JsonSchema,
  path = "",
  arms: ArmKinds = [],
  fields = new Map<string, ArmKinds[]>(),
): ReadonlyMap<string, ReadonlyArray<ArmKinds>> {
  const resolved = dereferenced(schemas, owner, node);
  if (resolved === null) return fields;
  const { document, node: definition } = resolved;
  const kind = definition.properties?.["kind"]?.const;
  const carried: ArmKinds = typeof kind === "string" ? [...arms, [path, kind]] : arms;
  // An arm of an object whose own `kind` is fixed (an incident's subject) re-declares members of that object.
  for (const variant of definition.oneOf ?? []) collectFieldArms(schemas, document, variant, path, carried, fields);
  if (definition.items !== undefined) collectFieldArms(schemas, document, definition.items, `${path}[]`, arms, fields);
  for (const [name, property] of Object.entries(definition.properties ?? {})) {
    const propertyPath = path.length === 0 ? name : `${path}.${name}`;
    fields.set(propertyPath, [...fields.get(propertyPath) ?? [], carried]);
    collectFieldArms(schemas, document, property, propertyPath, carried, fields);
  }
  return fields;
}

/** The rows of a policy section, each path exactly once, with its fidelity class. */
export function classifiedRows(policy: string, heading: string): ReadonlyMap<string, Fidelity> {
  const sectionStart = policy.indexOf(heading);
  assert.notEqual(sectionStart, -1, `CIB-OBSERVATION-POLICY must own the section ${heading}`);
  const nextHeading = policy.indexOf("\n## ", sectionStart + 1);
  const section = policy.slice(sectionStart, nextHeading === -1 ? undefined : nextHeading);
  const rows = Array.from(section.matchAll(new RegExp(`^\\| \`([^\`]+)\` \\| \`(${fidelityClasses.join("|")})\` \\|`, "gmu")));
  const classified = new Map(rows.map((row) => [row[1]!, row[2] as Fidelity]));
  assert.equal(classified.size, rows.length, `each field path of ${heading} must have exactly one fidelity row`);
  return classified;
}
