/**
 * What a type is made of and what a law theorem assumes, as text, so the census's delta can show a change that moves no
 * consumer count.
 *
 * A type's shape is its header and, by kind, its constructors, its fields with their types, or its definition body, each
 * with whitespace collapsed and comments already blanked. A law theorem's signature is its binders, name by name with
 * their bracket kind and type, and its conclusion. Both are compared by the text the declaration is written in: a
 * change that a `def` unfolds to, or a binder's type reached through an abbreviation, shows only where it is written.
 */
import { fieldTypes, headerOf, openers, closers, resultTail, rx, topGroup, words, withoutKernel, compareText, type Decl, type Model } from "./hub-census-lean.ts";

const squash = (text: string): string => text.replace(/\s+/gu, " ").trim();

/** A type's shape: its parts by name in declaration order, and its whole text. */
export type TypeShape = Readonly<{ parts: ReadonlyMap<string, string>; whole: string }>;

const constructorStartRe = rx(String.raw`^\s*\|\s*([A-Za-z_][\w']*)`);
const attributeLineRe = rx(String.raw`^\s*@\[.*\]\s*$`);

/** A declaration's text without the attribute lines that precede the next declaration. */
function ownText(d: Decl): string {
  const lines = d.text.split("\n");
  while (lines.length > 0 && ((lines[lines.length - 1] as string).trim() === "" || attributeLineRe.test(lines[lines.length - 1] as string))) lines.pop();
  return lines.join("\n");
}

/** The constructors of an inductive with each one's text, which runs to the next constructor or `deriving`. */
function constructorParts(text: string): Array<[string, string]> {
  const out: Array<[string, string]> = [];
  for (const line of text.split("\n").slice(1)) {
    const start = constructorStartRe.exec(line);
    if (start !== null) out.push([`ctor ${start[1]}`, line]);
    else if (line.trim().startsWith("deriving")) out.push(["deriving", line]);
    else if (out.length > 0 && line.trim() !== "") (out[out.length - 1] as [string, string])[1] += `\n${line}`;
  }
  return out;
}

function shapeOf(d: Decl, kind: string): TypeShape {
  const text = ownText(d);
  const header = headerOf(d);
  const parts: Array<[string, string]> = [["head", header]];
  if (kind === "inductive") parts.push(...constructorParts(text));
  else if (kind === "structure" || kind === "class") {
    parts.push(...fieldTypes(d).map(([field, type]) => [`field ${field}`, type] as [string, string]));
    const deriving = /^\s*deriving\b.*$/mu.exec(text)?.[0];
    if (deriving !== undefined) parts.push(["deriving", deriving]);
  } else parts.push(["body", text.slice(header.length)]);
  return { parts: new Map(parts.map(([name, value]) => [name, squash(value)])), whole: squash(text) };
}

/** The shape of every kernel type, by full name. */
export function typeShapes(m: Model): Map<string, TypeShape> {
  const out = new Map<string, TypeShape>();
  for (const [full, t] of m.types) out.set(full, shapeOf(t.decl, t.kind));
  return out;
}

const partKinds = ["ctor", "field"] as const;
const kindOf = (name: string): string => name.slice(0, name.indexOf(" "));

/**
 * How a type's shape changed, as groups joined by `;`: `+ctor a,b` and `+field c` for added parts, `-` for removed ones,
 * `~` for a part whose text changed (a field's type, a constructor's arguments), then `head`, `body` or `deriving`. A
 * change none of these names (a reordering, a layout the parts miss) is `reordered` or `changed`. Empty when unchanged.
 */
export function shapeChange(before: TypeShape, after: TypeShape): string {
  if (before.whole === after.whole) return "";
  const named = (shape: TypeShape, kind: string): string[] => [...shape.parts.keys()].filter((name) => name.startsWith(`${kind} `));
  const groups: string[] = [];
  const marked = (mark: string, kind: string, names: string[]): void => {
    if (names.length > 0) groups.push(`${mark}${kind} ${names.map((name) => name.slice(kind.length + 1)).join(",")}`);
  };
  for (const kind of partKinds) marked("+", kind, named(after, kind).filter((name) => !before.parts.has(name)));
  for (const kind of partKinds) marked("-", kind, named(before, kind).filter((name) => !after.parts.has(name)));
  for (const kind of partKinds) marked("~", kind, named(after, kind).filter((name) => before.parts.has(name) && before.parts.get(name) !== after.parts.get(name)));
  for (const name of ["head", "body", "deriving"]) if (before.parts.get(name) !== after.parts.get(name)) groups.push(name);
  if (groups.length > 0) return groups.join(";");
  const order = (shape: TypeShape): string => [...shape.parts.keys()].join(",");
  return order(before) !== order(after) ? "reordered" : "changed";
}

/** A law theorem's signature: its binders by name (bracket kind and type), its conclusion, and who calls it. */
export type LawSignature = Readonly<{
  binders: ReadonlyMap<string, string>;
  result: string;
  callers: ReadonlyArray<string>;
  callFiles: number;
}>;

const bracketCloser: Record<string, string> = { "(": ")", "{": "}", "[": "]", "⦃": "⦄" };

/** The text of the bracket group opening at `at`: the group's inner text and the index after its closer. */
function groupFrom(text: string, at: number): [string, number] {
  let depth = 0;
  for (let i = at; i < text.length; i += 1) {
    const c = text[i] as string;
    if (openers.has(c) || c === "⦃") depth += 1;
    else if (closers.has(c) || c === "⦄") {
      depth -= 1;
      if (depth === 0) return [text.slice(at + 1, i), i + 1];
    }
  }
  return [text.slice(at + 1), text.length];
}

/** The index of the first `:` at the top of `text` that does not start `:=`, or -1. */
function topColon(text: string): number {
  let depth = 0;
  for (let i = 0; i < text.length; i += 1) {
    const c = text[i] as string;
    if (openers.has(c) || c === "⦃") depth += 1;
    else if (closers.has(c) || c === "⦄") depth -= 1;
    else if (c === ":" && depth === 0 && text[i + 1] !== "=") return i;
  }
  return -1;
}

/** A declaration's binders by name and its conclusion, read off its header. */
function signatureOf(d: Decl): { binders: Map<string, string>; result: string } {
  const header = headerOf(d);
  const binders = new Map<string, string>();
  let i = header.indexOf(d.name) + d.name.length;
  for (; i < header.length;) {
    const c = header[i] as string;
    if (/\s/u.test(c)) { i += 1; continue; }
    if (!(c in bracketCloser)) break;
    const [inner, next] = groupFrom(header, i);
    const colon = topColon(inner);
    const type = `${c}${squash(colon < 0 ? "" : inner.slice(colon + 1))}`;
    if (colon < 0) binders.set(`instance ${squash(inner)}`, c);
    else for (const name of words(inner.slice(0, colon))) binders.set(name, type);
    i = next;
  }
  return { binders, result: squash(resultTail(d) ?? "") };
}

/**
 * The theorems of Laws and Proofs with their signatures and their callers. `resolvedBy` maps a declaration to the names its
 * text resolves, so a caller is a declaration other than the theorem whose text names it.
 */
export function lawSignatures(m: Model, resolvedBy: ReadonlyMap<number, ReadonlySet<string>>): Map<string, LawSignature> {
  const laws = new Map<string, Decl>();
  for (const d of m.decls) {
    if (["theorem", "lemma"].includes(d.kind) && d.name !== "" && ["Laws", "Proofs"].includes(topGroup(d.file)) && !laws.has(d.full)) laws.set(d.full, d);
  }
  const callers = new Map<string, Decl[]>();
  for (const [id, names] of resolvedBy) {
    const caller = m.decls[id] as Decl;
    for (const name of names) if (laws.has(name) && caller.full !== name) callers.set(name, [...(callers.get(name) ?? []), caller]);
  }
  const out = new Map<string, LawSignature>();
  for (const [full, d] of laws) {
    const calling = callers.get(full) ?? [];
    out.set(full, {
      ...signatureOf(d),
      callers: [...new Set(calling.map((caller) => withoutKernel(caller.full)))].sort(compareText),
      callFiles: new Set(calling.map((caller) => caller.file)).size,
    });
  }
  return out;
}

/** The binders whose bracket kind or type changed (`name`), appeared (`+name`) or went (`-name`), in that order, for the premise delta. */
export function premiseChange(before: LawSignature, after: LawSignature): string[] {
  const changed = [...after.binders].filter(([name, type]) => before.binders.has(name) && before.binders.get(name) !== type).map(([name]) => name);
  const added = [...after.binders.keys()].filter((name) => !before.binders.has(name)).map((name) => `+${name}`);
  const gone = [...before.binders.keys()].filter((name) => !after.binders.has(name)).map((name) => `-${name}`);
  return [...changed, ...added, ...gone];
}
