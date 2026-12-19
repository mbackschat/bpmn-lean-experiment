/**
 * The types a declaration's own text gives to the variables it projects from, for a field name that several structures
 * share (`closed`, `issued`): a `x.field` whose receiver `x` the declaration binds at a type counts as a use of that
 * type's field, and one whose receiver it does not type is ambiguous.
 *
 * The evidence is what the declaration writes: a binder `(x : T …)`, `∀`, `∃` and `fun` annotations, `have x : T`,
 * `let x : T` and `set x : T`, and `have x := f …` where `f`'s declared result type names a type; and a section variable
 * the declaration takes (`hub-census-inclusion.ts`), unless a tactic, pattern or lambda in the declaration introduces a
 * name of the same spelling, which the text cannot tell from the variable. A variable that only
 * `intro`, `rcases` or `obtain` introduces, a section variable the declaration does not take, a receiver that is an expression (`(f x).field`, `h.1.field`, `(·.field)`)
 * and a name bound at two types are not told. A type that is an `abbrev` or Prop-valued `def` of another type also counts
 * as that type, to depth three.
 */
import { includedVariables } from "./hub-census-inclusion.ts";
import { lastComponent, rx, type Decl, type Model } from "./hub-census-lean.ts";
import { bracketGroup } from "./hub-census-variables.ts";

/** The type sets a variable's bindings name, one set per binding (a binding names its type and what the type unfolds to). */
export type Receivers = ReadonlyMap<string, ReadonlyArray<ReadonlySet<string>>>;

const operatorAtTop = new Set(["→", "×", "∧", "∨", "↔", "=", "≠", "<", ">", "≤", "≥", "∈", "∉", "¬", "∀", "∃", ",", ":", "∘", "|"]);
const typeHeadRe = rx(String.raw`^[A-Za-z_][\w'.]*`);
const bracketBinderRe = rx(String.raw`[(\{⦃\[]\s*([A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)\s*:(?!=)`, "g");
const quantifierBinderRe = rx(String.raw`(?:∀|∃|fun|λ)\s+([A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)\s*:(?!=)\s*([^,\n]*?)\s*(?:,|=>|↦)`, "g");
const localTypedRe = rx(String.raw`\b(?:have|haveI|let|letI|set)\s+([A-Za-z_][\w']*)\s*:(?!=)\s*([^\n]*?)\s*(?::=|\bby\b|$)`, "gm");
const localCalledRe = rx(String.raw`\b(?:have|haveI|let|letI|set)\s+([A-Za-z_][\w']*)\s*:=\s*([A-Za-z_][\w'.]*)`, "g");
const openChars = new Set(["(", "{", "[", "⟨", "⦃"]);
const closeChars = new Set([")", "}", "]", "⟩", "⦄"]);

/** The head of a type written as a name applied to arguments, or none when an operator at the top makes it another kind of term. */
function typeHead(expression: string): string | undefined {
  const text = expression.trim();
  let depth = 0;
  for (const c of text) {
    if (openChars.has(c)) depth += 1;
    else if (closeChars.has(c)) depth -= 1;
    else if (depth === 0 && operatorAtTop.has(c)) return undefined;
  }
  return typeHeadRe.exec(text)?.[0];
}

/** What a type name stands for: itself and, for an alias, the type its body names, to depth three. */
function unfoldings(m: Model, full: string, depth = 0): Set<string> {
  const out = new Set([full]);
  const type = m.types.get(full);
  if (type === undefined || depth >= 3 || !(type.kind === "abbrev" || type.prop)) return out;
  const body = type.decl.text.slice(type.decl.text.indexOf(":=") + 2);
  const head = typeHead(body);
  const known = head === undefined ? undefined : m.resolve(head.split("."), type.decl.ns, type.decl.opens);
  if (known !== undefined && m.types.has(known.full) && known.full !== full) for (const name of unfoldings(m, known.full, depth + 1)) out.add(name);
  return out;
}

/** The type a head names where `d` is written, with what it unfolds to, or none when it names no kernel type. */
function typesOfHead(m: Model, d: Decl, head: string): Set<string> | undefined {
  const known = m.resolve(head.split("."), d.ns, d.opens);
  return known !== undefined && known.rest.length === 0 && m.types.has(known.full) ? unfoldings(m, known.full) : undefined;
}

/**
 * The type evidence of every variable `d` binds, by variable name. `resultTypes` maps a declaration's full name to the
 * kernel type its result type names (`resultHeads`), which a `have x := f …` takes for `x`.
 */
export function receiverTypes(m: Model, d: Decl, resultTypes: ReadonlyMap<string, string>): Receivers {
  const out = new Map<string, Array<Set<string>>>();
  const note = (variable: string, types: Set<string> | undefined): void => {
    if (types !== undefined) out.set(variable, [...(out.get(variable) ?? []), types]);
  };
  const { text } = d;
  for (const binder of text.matchAll(bracketBinderRe)) {
    const head = typeHead(bracketGroup(text, binder.index)[0].slice(binder[0].length - 1));
    const types = head === undefined ? undefined : typesOfHead(m, d, head);
    for (const variable of (binder[1] as string).split(/\s+/u)) note(variable, types);
  }
  for (const binder of text.matchAll(quantifierBinderRe)) {
    const head = typeHead(binder[2] as string);
    const types = head === undefined ? undefined : typesOfHead(m, d, head);
    for (const variable of (binder[1] as string).split(/\s+/u)) note(variable, types);
  }
  for (const local of text.matchAll(localTypedRe)) {
    const head = typeHead(local[2] as string);
    note(local[1] as string, head === undefined ? undefined : typesOfHead(m, d, head));
  }
  for (const local of text.matchAll(localCalledRe)) {
    const callee = m.resolve((local[2] as string).split("."), d.ns, d.opens);
    const result = callee === undefined || callee.rest.length > 0 ? undefined : resultTypes.get(callee.full);
    note(local[1] as string, result === undefined ? undefined : unfoldings(m, result));
  }
  const rebound = introducedNames(text);
  for (const variable of includedVariables(d)) {
    if (variable.name === "" || variable.open === "[" || rebound.has(variable.name)) continue;
    const head = typeHead(variable.type);
    note(variable.name, head === undefined ? undefined : typesOfHead(m, d, head));
  }
  return out;
}

const introducing = [
  rx(String.raw`\b(?:intros?|rintro|rename_i|next)\b([^\n;]*)`, "g"),
  rx(String.raw`⟨([^⟩\n]*)⟩`, "g"),
  rx(String.raw`\b(?:rcases|cases'?|obtain|induction|match)\b[^\n]*?\bwith\b([^\n]*)`, "g"),
  rx(String.raw`(?:\bfun|λ)\s+([^=↦\n]*?)\s*(?:=>|↦)`, "g"),
  rx(String.raw`^\s*\|\s*([^\n=]*?)\s*=>`, "gm"),
];

/** The names a tactic, a pattern or a lambda in `text` introduces, which hide a section variable of the same name. */
function introducedNames(text: string): Set<string> {
  const out = new Set<string>();
  for (const pattern of introducing) for (const hit of text.matchAll(pattern)) for (const word of (hit[1] as string).matchAll(/[\p{L}_][\p{L}\p{N}_']*/gu)) out.add(word[0]);
  return out;
}

/** A `.name` projection: the variable it projects from when that is a bare identifier, none when it is any other expression. */
export type Projection = Readonly<{ name: string; at: number; receiver: string | undefined }>;

const projectionRe = rx(String.raw`(?<=[\w')\]⟩·}])\.([\w']+)`, "g");
const receiverRunRe = rx(String.raw`[\w'.]+$`);

/** The projections of `d` by one of `names`, each with its receiver. */
export function projectionsNamed(d: Decl, names: ReadonlySet<string>): Projection[] {
  const out: Projection[] = [];
  for (const hit of d.text.matchAll(projectionRe)) {
    const name = hit[1] as string;
    if (!names.has(name)) continue;
    const run = receiverRunRe.exec(d.text.slice(Math.max(0, hit.index - 80), hit.index))?.[0];
    const bare = run !== undefined && run !== "" && !run.includes(".") && !/^\p{Nd}/u.test(run) ? run : undefined;
    out.push({ name, at: hit.index, receiver: bare });
  }
  return out;
}

/** How a projection's receiver stands to a structure: it is that type, is another type, or its binding does not say. */
export type Standing = "is" | "other" | "ambiguous";

export function standing(receivers: Receivers, receiver: string | undefined, structure: string): Standing {
  const evidence = receiver === undefined ? undefined : receivers.get(receiver);
  if (evidence === undefined || evidence.length === 0) return "ambiguous";
  const holding = evidence.filter((types) => types.has(structure)).length;
  return holding === evidence.length ? "is" : holding === 0 ? "other" : "ambiguous";
}

/** Whether `receiver.name` is a fully qualified name (`Committed.closed`) a name token already resolves. */
export function qualifiedName(m: Model, d: Decl, receiver: string, name: string): boolean {
  const known = m.resolve([receiver, name], d.ns, d.opens);
  return known !== undefined && known.rest.length === 0 && lastComponent(known.full) === name;
}
