/**
 * The Lean source model of the hub census: declarations segmented out of `.lean` text with their namespace and opens,
 * the kernel's types, and name resolution over the whole kernel.
 *
 * It reads text, not elaborated terms: a declaration starts at a declaration keyword at the start of a line and runs to
 * the next one or the next `namespace`, `section`, `end`, `open` or similar line, comments blanked. Names resolve
 * through the enclosing namespaces and `open`s only. Every census count built on this model is a lower bound, as the
 * census states in [hub-census.ts](hub-census.ts).
 */
import { emptyScope, includeNames, omitKeys, withIncluded, withOmitted, withVariables, type VariableScope } from "./hub-census-variables.ts";

const wordChars = String.raw`\p{L}\p{N}_`;

/**
 * Compiles a pattern written with Python `re` semantics. Python's `\w`, `\b` and `\d` are Unicode-aware while
 * JavaScript's are ASCII, and Lean identifiers carry Greek letters and subscripts, so the three are rewritten rather
 * than ported by eye; a pattern that differs from the validated analysis in only its spelling keeps its counts.
 */
export function rx(source: string, flags = ""): RegExp {
  let out = "";
  let inClass = false;
  for (let i = 0; i < source.length; i += 1) {
    const c = source[i] as string;
    if (c !== "\\") {
      if (c === "[" && !inClass) inClass = true;
      else if (c === "]" && inClass) inClass = false;
      out += c;
      continue;
    }
    i += 1;
    const next = source[i] ?? "";
    if (next === "w") out += inClass ? wordChars : `[${wordChars}]`;
    else if (next === "d") out += String.raw`\p{Nd}`;
    else if (next === "b" && !inClass) out += `(?:(?<=[${wordChars}])(?![${wordChars}])|(?<![${wordChars}])(?=[${wordChars}]))`;
    else if (next === "'") out += "'";
    else out += `\\${next}`;
  }
  return new RegExp(out, `${flags}u`);
}

/**
 * Text for the patterns built from an identifier at run time: every non-ASCII letter or digit becomes an ASCII word
 * spelling of its code point. ASCII `\w` and `\b` then classify the text as Python's Unicode ones do, and the
 * patterns skip the Unicode classes, whose native code V8 sizes at 75 to 400 KB per pattern: the census compiles
 * thousands of them and exhausts V8's code space. A literal `_u3b1_` in the source would collide with `α`.
 */
export const foldWords = (text: string): string =>
  text.replace(/(?![\x00-\x7f])[\p{L}\p{N}]/gu, (char) => `_u${char.codePointAt(0)?.toString(16)}_`);

const foldedTexts = new WeakMap<Decl, string>();
export function foldedText(d: Decl): string {
  let folded = foldedTexts.get(d);
  if (folded === undefined) { folded = foldWords(d.text); foldedTexts.set(d, folded); }
  return folded;
}

const dynamicPatterns = new Map<string, RegExp>();

/** Compiled patterns kept before the cache restarts, so a run cannot fill V8's native code space. */
const dynamicPatternLimit = 2_000;

/** An ASCII pattern for folded text, built from an identifier at run time and compiled once per distinct source. */
export function dyn(source: string, flags = ""): RegExp {
  const key = `${flags}/${source}`;
  let pattern = dynamicPatterns.get(key);
  if (pattern === undefined) {
    if (dynamicPatterns.size >= dynamicPatternLimit) dynamicPatterns.clear();
    pattern = new RegExp(source, flags);
    dynamicPatterns.set(key, pattern);
  }
  return pattern;
}

export function escapeRe(text: string): string {
  return text.replace(/[\\^$.*+?()[\]{}|]/gu, "\\$&");
}

export const lastComponent = (full: string): string => full.slice(full.lastIndexOf(".") + 1);

export const words = (text: string): string[] => text.split(/\s+/u).filter((word) => word.length > 0);

export function bump(counts: Map<string, number>, key: string, by = 1): void {
  counts.set(key, (counts.get(key) ?? 0) + by);
}

function addTo<K, V>(map: Map<K, Set<V>>, key: K, value: V): void {
  const set = map.get(key);
  if (set === undefined) map.set(key, new Set([value]));
  else set.add(value);
}

/** A top-level Lean declaration, its text with comments blanked, and the scope its names resolve in. */
export type Decl = Readonly<{
  id: number;
  file: string;
  kind: string;
  name: string;
  full: string;
  start: number;
  text: string;
  ns: string;
  opens: ReadonlyArray<string>;
  /** The section variables, `include`s and `omit`s in force where the declaration starts. */
  scope: VariableScope;
}>;

function stripComments(src: string): string {
  const out: string[] = [];
  const n = src.length;
  let i = 0;
  let depth = 0;
  let inString = false;
  while (i < n) {
    const c = src[i] as string;
    if (depth > 0) {
      if (src.startsWith("/-", i)) { depth += 1; out.push("  "); i += 2; continue; }
      if (src.startsWith("-/", i)) { depth -= 1; out.push("  "); i += 2; continue; }
      out.push(c === "\n" ? "\n" : " ");
      i += 1;
      continue;
    }
    if (inString) {
      out.push(c);
      if (c === "\\" && i + 1 < n) { out.push(src[i + 1] as string); i += 2; continue; }
      if (c === '"') inString = false;
      i += 1;
      continue;
    }
    if (src.startsWith("/-", i)) { depth = 1; out.push("  "); i += 2; continue; }
    if (src.startsWith("--", i)) {
      while (i < n && src[i] !== "\n") { out.push(" "); i += 1; }
      continue;
    }
    if (c === '"') inString = true;
    out.push(c);
    i += 1;
  }
  return out.join("");
}

const declKeywords = String.raw`theorem|lemma|def|structure|abbrev|instance|inductive|class|example|opaque|axiom|macro_rules|macro|syntax|notation|elab|initialize`;
export const declRe = rx(
  String.raw`^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|partial|unsafe|nonrec|meta)\s+)*(${declKeywords})\b\s*([^\s:({\[⟨]*)`,
  "d",
);
const openInRe = rx(
  String.raw`^open\s+.*\bin\s+((?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|partial)\s+)*(?:theorem|lemma|def|structure|abbrev|instance|inductive)\b.*)$`,
);
const boundaryRe = rx(String.raw`^(namespace|end|section|public section|open|variable|include|omit|universe|set_option|import|public import|module|mutual|attribute|export)\b`);
const commandRe = rx(String.raw`^(variable|include|omit)\b\s*(.*)$`);
const namespaceRe = rx(String.raw`^namespace\s+(\S+)`);
const sectionRe = rx(String.raw`^(?:public\s+)?section\b\s*(\S*)`);
const endRe = rx(String.raw`^end\b\s*(\S*)`);
const openRe = rx(String.raw`^open\s+(.*)$`);
const trailingInRe = rx(String.raw`\bin\s*$`);
const openSplitRe = rx(String.raw`\bhiding\b|\brenaming\b|\(`);
const namespaceNameRe = rx(String.raw`^[A-Za-z_][\w.']*$`);

function parseOpens(line: string): { names: string[]; inline: boolean } {
  const m = openRe.exec(line);
  if (m === null) return { names: [], inline: false };
  const rest = m[1] ?? "";
  const kept = rest.replace(trailingInRe, "").split(openSplitRe)[0] ?? "";
  const names = words(kept).filter((word) => word !== "scoped" && namespaceNameRe.test(word));
  return { names, inline: trailingInRe.test(rest) };
}

type DeclStart = Omit<Decl, "id" | "text">;

export function parseDecls(file: string, raw: string, nextId: () => number): Decl[] {
  const lines = stripComments(raw).split("\n");
  const decls: Decl[] = [];
  const stack: Array<{ kind: "ns" | "sec" | "mut"; name: string }> = [];
  const opensStack: string[][] = [[]];
  const scopes: VariableScope[] = [emptyScope];
  let pending: string[] = [];
  let pendingScope: VariableScope | undefined;
  let cur: DeclStart | undefined;
  const close = (endLine: number): void => {
    if (cur !== undefined) decls.push({ ...cur, id: nextId(), text: lines.slice(cur.start, endLine).join("\n") });
    cur = undefined;
  };
  const namespaceNow = (): string => stack.filter((entry) => entry.kind === "ns").map((entry) => entry.name).join(".");
  const allOpens = (extra: ReadonlyArray<string>): string[] => [...opensStack.flat(), ...extra];
  const scopeNow = (): VariableScope => {
    const scope = pendingScope ?? (scopes[scopes.length - 1] as VariableScope);
    pendingScope = undefined;
    return scope;
  };
  /** A `variable`, `include` or `omit` command with the indented lines that continue it, as the scope change it makes. */
  const readCommand = (at: number): { change: (scope: VariableScope) => VariableScope; inline: boolean } => {
    const parts = [lines[at] as string];
    for (let j = at + 1; j < lines.length && /^\s+\S/u.test(lines[j] as string); j += 1) parts.push(lines[j] as string);
    const match = commandRe.exec(parts.join(" ")) as RegExpExecArray;
    const argument = (match[2] ?? "").replace(trailingInRe, "");
    const change = match[1] === "variable" ? (scope: VariableScope) => withVariables(scope, argument)
      : match[1] === "include" ? (scope: VariableScope) => withIncluded(scope, includeNames(argument))
      : (scope: VariableScope) => withOmitted(scope, omitKeys(argument));
    return { change, inline: trailingInRe.test(match[2] ?? "") };
  };
  for (let i = 0; i < lines.length; i += 1) {
    const line = lines[i] as string;
    const m = declRe.exec(line);
    if (m !== null) {
      close(i);
      const name = m[2] ?? "";
      const ns = namespaceNow();
      const full = name.startsWith("_root_.") ? name.slice(7) : name === "" ? "" : ns === "" ? name : `${ns}.${name}`;
      cur = { file, kind: m[1] as string, name, full, start: i, ns, opens: allOpens(pending), scope: scopeNow() };
      pending = [];
      continue;
    }
    const inline = openInRe.exec(line);
    if (inline !== null) {
      close(i);
      const { names } = parseOpens(line.split(" in ")[0] ?? "");
      const head = declRe.exec(inline[1] as string) as RegExpExecArray;
      const name = head[2] ?? "";
      const ns = namespaceNow();
      cur = { file, kind: head[1] as string, name, full: ns !== "" && name !== "" ? `${ns}.${name}` : name, start: i, ns, opens: allOpens(names), scope: scopeNow() };
      continue;
    }
    if (!boundaryRe.test(line)) continue;
    close(i);
    const namespaceMatch = namespaceRe.exec(line);
    if (namespaceMatch !== null) {
      stack.push({ kind: "ns", name: namespaceMatch[1] as string });
      opensStack.push([]);
      scopes.push(scopes[scopes.length - 1] as VariableScope);
      pendingScope = undefined;
    } else if (sectionRe.test(line) && !line.startsWith("end") && !line.startsWith("export")) {
      stack.push({ kind: "sec", name: sectionRe.exec(line)?.[1] ?? "" });
      opensStack.push([]);
      scopes.push(scopes[scopes.length - 1] as VariableScope);
      pendingScope = undefined;
    } else if (line.startsWith("mutual")) {
      stack.push({ kind: "mut", name: "" });
      opensStack.push([]);
      scopes.push(scopes[scopes.length - 1] as VariableScope);
    } else if (endRe.test(line)) {
      if (stack.length > 0) { stack.pop(); opensStack.pop(); scopes.pop(); }
      pendingScope = undefined;
    } else if (commandRe.test(line)) {
      const { change, inline } = readCommand(i);
      if (inline) pendingScope = change(pendingScope ?? (scopes[scopes.length - 1] as VariableScope));
      else scopes[scopes.length - 1] = change(scopes[scopes.length - 1] as VariableScope);
    } else if (line.startsWith("open")) {
      const { names, inline: isInline } = parseOpens(line);
      if (isInline) pending = [...pending, ...names];
      else (opensStack[opensStack.length - 1] as string[]).push(...names);
    }
  }
  close(lines.length);
  return decls;
}

export const groupOf = (rel: string): string => {
  const parts = rel.slice("Kernel/".length).replace(/\.lean$/u, "").split("/");
  const top = parts[0] as string;
  if (["Laws", "Proofs", "Feature", "Admission"].includes(top) && parts.length >= 2) {
    if (top === "Laws" && parts[1] === "Admission" && parts.length >= 3) return `Laws/Admission/${parts[2]}`;
    return `${top}/${parts[1]}`;
  }
  return top;
};

/** The owner group and its own Laws, Admission and Feature counterparts: where a type's own family reads it. */
export function familyGroups(group: string): Set<string> {
  const family = new Set([group]);
  const second = group.split("/")[1] ?? "";
  const add = (...names: string[]): void => names.forEach((name) => family.add(name));
  if (group.startsWith("Laws/Admission/")) {
    const f = group.split("/")[2] ?? "";
    add(`Admission/${f}`, `Laws/Admission/${f}`, `Feature/${f}`, `Laws/${f}`);
  } else if (group.startsWith("Laws/")) add(second, `Feature/${second}`, `Admission/${second}`, `Laws/Admission/${second}`);
  else if (group.startsWith("Feature/") || group.startsWith("Admission/")) {
    add(`Feature/${second}`, `Admission/${second}`, `Laws/${second}`, `Laws/Admission/${second}`);
  } else if (!group.startsWith("Proofs/")) add(`Laws/${group}`);
  return family;
}

export const openers = new Set(["(", "[", "{", "⟨"]);
export const closers = new Set([")", "]", "}", "⟩"]);

const headerCache = new WeakMap<Decl, string>();

/** A declaration's text up to its first top-level `:=`, ` where` or `\n  | `: the signature, roughly. */
export function headerOf(d: Decl): string {
  const cached = headerCache.get(d);
  if (cached !== undefined) return cached;
  const { text } = d;
  let depth = 0;
  let end = text.length;
  for (let i = 0; i < text.length; i += 1) {
    const c = text[i] as string;
    if (openers.has(c)) depth += 1;
    else if (closers.has(c)) depth -= 1;
    else if (depth === 0 && text.startsWith(":=", i)) { end = i; break; }
    else if (depth === 0 && text.startsWith("where", i) && (i === 0 || !/[\p{L}\p{N}]/u.test(text[i - 1] as string))) { end = i; break; }
    else if (depth === 0 && text.startsWith("\n  | ", i)) { end = i; break; }
  }
  const header = text.slice(0, end);
  headerCache.set(d, header);
  return header;
}

function lastTopLevelColon(header: string): number {
  let depth = 0;
  let last = -1;
  for (let i = 0; i < header.length; i += 1) {
    const c = header[i] as string;
    if (openers.has(c)) depth += 1;
    else if (closers.has(c)) depth -= 1;
    else if (c === ":" && depth === 0 && !header.startsWith(":=", i)) last = i;
  }
  return last;
}

export function resultTail(d: Decl): string | undefined {
  const header = headerOf(d);
  const colon = lastTopLevelColon(header);
  return colon < 0 ? undefined : header.slice(colon + 1);
}

export function isProp(d: Decl): boolean {
  const tail = resultTail(d)?.trim();
  return tail !== undefined && (tail === "Prop" || tail.startsWith("Prop "));
}

function isTypelikeAbbrev(d: Decl): boolean {
  if (d.name === "" || !/^\p{Uppercase}/u.test(d.name)) return false;
  const tail = resultTail(d)?.trim();
  if (tail === undefined) return true;
  return tail.startsWith("Type") || tail.startsWith("Sort") || tail === "Prop";
}

const constructorRe = rx(String.raw`^\s*\|\s*([A-Za-z_][\w']*)`);
export const whereLineRe = rx(String.raw`\bwhere\b\s*$`);
const structureFieldRe = rx(String.raw`^\s*(?:\(|\{|\[)?\s*([A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)\s*:(?!:)`);

function constructorsOf(d: Decl): string[] {
  const out: string[] = [];
  for (const line of d.text.split("\n").slice(1)) {
    const m = constructorRe.exec(line);
    if (m !== null) out.push(m[1] as string);
  }
  return out;
}

export const indentOf = (line: string): number => line.length - line.trimStart().length;

function fieldsOf(d: Decl): string[] {
  const lines = d.text.split("\n");
  const whereAt = lines.findIndex((line) => whereLineRe.test(line));
  if (whereAt < 0) return [];
  const fields: string[] = [];
  let indent: number | undefined;
  for (const line of lines.slice(whereAt + 1)) {
    if (line.trim() === "") continue;
    indent ??= indentOf(line);
    if (indentOf(line) !== indent) continue;
    if (line.trim().startsWith("deriving")) break;
    const m = structureFieldRe.exec(line);
    if (m !== null && m[1] !== "mk") fields.push(...words(m[1] as string));
  }
  return fields;
}

const typedFieldRe = rx(String.raw`^\s*([A-Za-z_][\w']*)\s*:(?!:)\s*(.*)$`);

/** A structure's fields with their types, a field's type continuing over the more indented lines under it. */
export function fieldTypes(d: Decl): Array<[string, string]> {
  const lines = d.text.split("\n");
  const whereAt = lines.findIndex((line) => whereLineRe.test(line));
  if (whereAt < 0) return [];
  const out: Array<[string, string]> = [];
  let indent: number | undefined;
  for (const line of lines.slice(whereAt + 1)) {
    if (line.trim() === "") continue;
    indent ??= indentOf(line);
    const field = indentOf(line) === indent ? typedFieldRe.exec(line) : null;
    const last = out[out.length - 1];
    if (field !== null) out.push([field[1] as string, field[2] as string]);
    else if (last !== undefined && indentOf(line) > indent) last[1] += ` ${line.trim()}`;
  }
  return out;
}

export type TypeInfo = Readonly<{
  file: string;
  line: number;
  kind: string;
  prop: boolean;
  short: string;
  full: string;
  ctors: ReadonlyArray<string>;
  fields: ReadonlyArray<string>;
  decl: Decl;
}>;

function collectTypes(decls: ReadonlyArray<Decl>): TypeInfo[] {
  const types: TypeInfo[] = [];
  for (const d of decls) {
    if (!["inductive", "structure", "class", "abbrev", "def"].includes(d.kind) || d.name === "") continue;
    const prop = isProp(d);
    if (d.kind === "abbrev" && !(isTypelikeAbbrev(d) || prop)) continue;
    if (d.kind === "def" && !prop) continue;
    types.push({
      file: d.file, line: d.start + 1, kind: d.kind, prop, short: lastComponent(d.name), full: d.full,
      ctors: d.kind === "inductive" ? constructorsOf(d) : [],
      fields: d.kind === "structure" || d.kind === "class" ? fieldsOf(d) : [],
      decl: d,
    });
  }
  return types;
}

export type Known = Readonly<{ kind: "decl" | "type" | "ctor" | "field"; parent: string | undefined }>;
type Resolved = Readonly<{ full: string; rest: ReadonlyArray<string> }>;

const coreConstructors = [
  "none", "some", "nil", "cons", "inl", "inr", "true", "false", "zero", "succ", "mk", "ok", "error", "refl", "intro", "left", "right",
  "elim", "lt", "gt", "eq", "le", "ge", "unit", "pair",
];
const commonFields = [
  "id", "name", "val", "size", "length", "get", "key", "value", "values", "data", "fst", "snd", "1", "2", "left", "right", "property",
  "mk", "toList", "map", "kind", "element", "scope", "index", "count", "payload", "request", "items", "list", "entries", "state",
  "program", "result", "source", "target", "origin", "reason", "code", "message", "detail", "ms", "at", "atMs",
];
const libraryNames = [
  "insert", "erase", "find?", "contains", "foldl", "filter", "any", "all", "head", "tail", "isEmpty", "keys", "toArray", "getD", "get?",
  "toList", "mk", "rec", "casesOn", "noConfusion", "ctorIdx", "below", "brecOn", "binductionOn", "recOn",
];
/** Names too common to attribute to one type when written bare. */
export const coreNames = new Set([...coreConstructors, ...commonFields, ...libraryNames]);

export const tokenRe = /(?<![A-Za-z0-9_'.])[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*/gu;
export const firstTokenRe = new RegExp(tokenRe.source, "u");

export type Model = Readonly<{
  decls: ReadonlyArray<Decl>;
  typeList: ReadonlyArray<TypeInfo>;
  types: ReadonlyMap<string, TypeInfo>;
  known: ReadonlyMap<string, Known>;
  declKind: ReadonlyMap<string, string>;
  declNames: ReadonlySet<string>;
  ctorOwner: ReadonlyMap<string, ReadonlySet<string>>;
  fieldOwner: ReadonlyMap<string, ReadonlySet<string>>;
  resolve: (comps: ReadonlyArray<string>, ns: string, opens: ReadonlyArray<string>) => Resolved | undefined;
}>;

/** The first candidate qualified by an enclosing namespace or an open, longest name first, that `has` accepts. */
export function resolveWith(
  has: (full: string) => boolean, comps: ReadonlyArray<string>, ns: string, opens: ReadonlyArray<string>,
): { full: string; used: number } | undefined {
  const nsParts = ns === "" ? [] : ns.split(".");
  const inNamespaces = (name: string, prefix?: string): string | undefined => {
    for (let k = nsParts.length; k >= 0; k -= 1) {
      const candidate = [...nsParts.slice(0, k), ...(prefix === undefined ? [] : [prefix]), name].join(".");
      if (has(candidate)) return candidate;
    }
    return undefined;
  };
  for (let j = comps.length; j > 0; j -= 1) {
    const name = comps.slice(0, j).join(".");
    const direct = inNamespaces(name);
    if (direct !== undefined) return { full: direct, used: j };
    for (const open of opens) {
      const viaOpen = inNamespaces(name, open) ?? (has(`${open}.${name}`) ? `${open}.${name}` : undefined);
      if (viaOpen !== undefined) return { full: viaOpen, used: j };
    }
  }
  return undefined;
}

export function buildModel(decls: ReadonlyArray<Decl>): Model {
  const typeList = collectTypes(decls);
  const types = new Map<string, TypeInfo>();
  for (const t of typeList) if (!types.has(t.full)) types.set(t.full, t);
  const known = new Map<string, Known>();
  const declKind = new Map<string, string>();
  const declNames = new Set<string>();
  for (const d of decls) {
    if (d.full === "") continue;
    if (!known.has(d.full)) known.set(d.full, { kind: "decl", parent: undefined });
    if (!declKind.has(d.full)) declKind.set(d.full, d.kind);
    declNames.add(d.full);
  }
  const ctorOwner = new Map<string, Set<string>>();
  const fieldOwner = new Map<string, Set<string>>();
  for (const [full, t] of types) {
    known.set(full, { kind: "type", parent: full });
    for (const c of t.ctors) { known.set(`${full}.${c}`, { kind: "ctor", parent: full }); addTo(ctorOwner, c, full); }
    for (const f of t.fields) { known.set(`${full}.${f}`, { kind: "field", parent: full }); addTo(fieldOwner, f, full); }
  }
  const memo = new Map<string, Resolved | undefined>();
  const resolve = (comps: ReadonlyArray<string>, ns: string, opens: ReadonlyArray<string>): Resolved | undefined => {
    const key = `${comps.join(".")}\u0000${ns}\u0000${opens.join("\u0001")}`;
    if (memo.has(key)) return memo.get(key);
    const hit = resolveWith((full) => known.has(full), comps, ns, opens);
    const result = hit === undefined ? undefined : { full: hit.full, rest: comps.slice(hit.used) };
    memo.set(key, result);
    return result;
  };
  return { decls, typeList, types, known, declKind, declNames, ctorOwner, fieldOwner, resolve };
}

/** The first declared head of each declaration's result type, resolved over declarations and types only. */
export function resultHeads(m: Model): Map<number, string | undefined> {
  const heads = new Map<number, string | undefined>();
  for (const d of m.decls) {
    if (!["theorem", "lemma", "def", "instance", "abbrev", "example"].includes(d.kind)) continue;
    const tail = resultTail(d);
    const head = tail === undefined ? undefined : firstTokenRe.exec(tail)?.[0];
    if (head !== undefined) heads.set(d.id, resolveWith((full) => m.declNames.has(full), head.split("."), d.ns, d.opens)?.full);
  }
  return heads;
}

export type Target = Readonly<{ type: string; how: "type" | "ctor" | "field" | "lemma" }>;

/** The kernel type a resolved name belongs to: itself, its constructor or field, or a lemma namespaced under it. */
export function targetType(m: Model, full: string): Target | undefined {
  const known = m.known.get(full) as Known;
  if (known.kind === "type") return { type: full, how: "type" };
  if (known.kind === "ctor" || known.kind === "field") return { type: known.parent as string, how: known.kind };
  const parts = full.split(".");
  for (let k = parts.length - 1; k > 0; k -= 1) {
    const prefix = parts.slice(0, k).join(".");
    if (m.types.has(prefix)) return { type: prefix, how: "lemma" };
  }
  return undefined;
}

export const uniqueField = (m: Model, field: string, owner: string): boolean => {
  const owners = m.fieldOwner.get(field);
  return owners !== undefined && owners.size === 1 && owners.has(owner) && !coreNames.has(field);
};

export const lineStartBefore = (text: string, end: number): number => (end <= 0 ? -1 : text.lastIndexOf("\n", end - 1));

export const skippedKinds = new Set(["macro", "macro_rules", "syntax", "notation", "elab", "initialize"]);
export const countNewlines = (text: string, end: number): number => {
  let count = 0;
  for (let i = 0; i < end; i += 1) if (text.charCodeAt(i) === 10) count += 1;
  return count;
};
export const topGroup = (rel: string): string => groupOf(rel).split("/")[0] as string;

export function compareText(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0;
}

export const withoutKernel = (name: string): string => name.replaceAll("Kernel.", "");

/**
 * The identifier runs of a declaration by the position they stand in, extracted once. Asking whether `.ctor`, `.field`,
 * `x.field` or `field :=` occurs is then a set lookup, because each of those patterns holds exactly when the maximal
 * identifier run at that position equals the name. A compiled pattern per name would not fit V8's code space: the
 * kernel has thousands of distinct names.
 */
export type Runs = "words" | "bare" | "projected" | "projectedAfterBracket" | "assigned" | "pairs";

const runPatterns: Record<Runs, RegExp> = {
  words: rx(String.raw`(?<![\w'.])[\w']+`, "g"),
  bare: rx(String.raw`(?<![\w'.)\]⟩])\.([\w']+)`, "g"),
  projected: rx(String.raw`(?<=[\w')\]⟩·])\.([\w']+)`, "g"),
  projectedAfterBracket: rx(String.raw`(?<=[\w')\]⟩])\.([\w']+)`, "g"),
  assigned: rx(String.raw`(?<![\w'.])([\w']+)\s*:=`, "g"),
  pairs: rx(String.raw`(?<![\w'.])([\w']+\.[\w']+)`, "g"),
};

const runsCache = new WeakMap<Decl, Map<Runs, Set<string>>>();

export function runsOf(d: Decl, kind: Runs): Set<string> {
  let byKind = runsCache.get(d);
  if (byKind === undefined) { byKind = new Map(); runsCache.set(d, byKind); }
  let runs = byKind.get(kind);
  if (runs === undefined) {
    runs = new Set([...d.text.matchAll(runPatterns[kind])].map((hit) => hit[1] ?? hit[0]));
    byKind.set(kind, runs);
  }
  return runs;
}
