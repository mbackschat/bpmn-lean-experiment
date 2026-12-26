/**
 * The section variables in scope at a declaration: the `variable` binders, the `include`d names and the `omit`ted
 * patterns the enclosing sections and namespaces and a preceding `… in` leave, read from the command lines.
 *
 * Scoping follows Lean's: `section` and `namespace` open a scope that starts as a copy of its parent's, `end` drops it,
 * and a command ending in `in` holds for the next declaration only. A `variable` line with a type declares its names
 * (a later declaration of a name replaces the earlier); one without a type, `variable {b}`, changes the bracket kind of
 * the variable already declared under that name. This module imports nothing from the Lean text model so that the
 * model can build scopes while it parses.
 */

/** A section variable: its name (empty for an anonymous instance binder), bracket (`(`, `{`, `[` or `⦃`) and type text. */
export type SectionVariable = Readonly<{ name: string; open: string; type: string }>;

/** The variables in scope, the names `include` added, and the keys `omit` removed (a name, or `[type]` for an instance). */
export type VariableScope = Readonly<{
  variables: ReadonlyArray<SectionVariable>;
  included: ReadonlyArray<string>;
  omitted: ReadonlyArray<string>;
}>;

export const emptyScope: VariableScope = { variables: [], included: [], omitted: [] };

const openChars = new Set(["(", "{", "[", "⦃", "⟨"]);
const closeChars = new Set([")", "}", "]", "⦄", "⟩"]);
const identifier = /[\p{L}_][\p{L}\p{N}_']*/gu;

const squash = (text: string): string => text.replace(/\s+/gu, " ").trim();

/** A type with each dotted name cut to its last component, so `[Std.LawfulEqOrd κ]` and `[LawfulEqOrd κ]` compare equal. */
export const looseType = (type: string): string => squash(type).replace(/(?<![\p{L}\p{N}_'.])(?:[\p{L}\p{N}_']+\.)+([\p{L}\p{N}_']+)/gu, "$1");

/** The text inside the bracket group opening at `at`, and the index after its closer. */
export function bracketGroup(text: string, at: number): [string, number] {
  let depth = 0;
  for (let i = at; i < text.length; i += 1) {
    const c = text[i] as string;
    if (openChars.has(c)) depth += 1;
    else if (closeChars.has(c)) {
      depth -= 1;
      if (depth === 0) return [text.slice(at + 1, i), i + 1];
    }
  }
  return [text.slice(at + 1), text.length];
}

/** The index of the first `:` at the top of `text` that does not start `:=`, or -1. */
export function topColon(text: string): number {
  let depth = 0;
  for (let i = 0; i < text.length; i += 1) {
    const c = text[i] as string;
    if (openChars.has(c)) depth += 1;
    else if (closeChars.has(c)) depth -= 1;
    else if (c === ":" && depth === 0 && text[i + 1] !== "=") return i;
  }
  return -1;
}

/** The key a variable is omitted and listed under: its name, or `[type]` for an anonymous instance binder. */
export const variableKey = (v: SectionVariable): string => (v.name !== "" ? v.name : `[${looseType(v.type)}]`);

/** Whether an `omit` key names this variable, or for an instance matches its type. */
export const omits = (key: string, v: SectionVariable): boolean => key === v.name || (v.open === "[" && key === `[${looseType(v.type)}]`);

/** The scope after a `variable` command's binders: a typed binder declares its names, an untyped one updates their bracket. */
export function withVariables(scope: VariableScope, binders: string): VariableScope {
  let variables = [...scope.variables];
  for (let i = 0; i < binders.length; i += 1) {
    const open = binders[i] as string;
    if (!["(", "{", "[", "⦃"].includes(open)) continue;
    const [inner, next] = bracketGroup(binders, i);
    i = next - 1;
    const colon = topColon(inner);
    const names = [...inner.slice(0, colon < 0 ? undefined : colon).matchAll(identifier)].map((hit) => hit[0]);
    if (open === "[") {
      const named = colon >= 0 && names.length === 1;
      const type = squash(named ? inner.slice(colon + 1) : inner);
      const declared: SectionVariable = { name: named ? (names[0] as string) : "", open, type };
      variables = [...variables.filter((v) => variableKey(v) !== variableKey(declared)), declared];
    } else if (colon >= 0) {
      const type = squash(inner.slice(colon + 1));
      variables = [...variables.filter((v) => !names.includes(v.name)), ...names.map((name) => ({ name, open, type }))];
    } else {
      variables = variables.map((v) => (names.includes(v.name) ? { ...v, open } : v));
    }
  }
  return { ...scope, variables };
}

/** The scope after `include a b`: those names join the included ones and stop being omitted. */
export const withIncluded = (scope: VariableScope, names: ReadonlyArray<string>): VariableScope =>
  ({ ...scope, included: [...scope.included, ...names], omitted: scope.omitted.filter((key) => !names.includes(key)) });

/** The scope after `omit …`: each key joins the omitted ones, and an included name it names is dropped. */
export function withOmitted(scope: VariableScope, keys: ReadonlyArray<string>): VariableScope {
  const gone = (name: string): boolean => keys.some((key) => scope.variables.some((v) => v.name === name && omits(key, v)) || key === name);
  return { ...scope, omitted: [...scope.omitted, ...keys], included: scope.included.filter((name) => !gone(name)) };
}

/** The identifiers of an `include` command's argument text. */
export const includeNames = (text: string): string[] => [...text.matchAll(identifier)].map((hit) => hit[0]);

/** The keys of an `omit` command's argument text: each identifier, and each `[type]` pattern as `[loose type]`. */
export function omitKeys(text: string): string[] {
  const keys: string[] = [];
  for (let i = 0; i < text.length; i += 1) {
    const c = text[i] as string;
    if (c === "[") {
      const [inner, next] = bracketGroup(text, i);
      const colon = topColon(inner);
      const named = colon >= 0 && /^\s*[\p{L}_][\p{L}\p{N}_']*\s*$/u.test(inner.slice(0, colon));
      keys.push(named ? inner.slice(0, colon).trim() : `[${looseType(inner)}]`);
      i = next - 1;
    } else if (/[\p{L}_]/u.test(c) && !/[\p{L}\p{N}_'.]/u.test(text[i - 1] ?? " ")) {
      const word = /^[\p{L}\p{N}_']+/u.exec(text.slice(i))?.[0] as string;
      keys.push(word);
      i += word.length - 1;
    }
  }
  return keys;
}
