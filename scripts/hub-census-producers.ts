/**
 * The producers of the hub census's fourth form: the `Signal` constructors and the State operations that produce an item,
 * an occurrence, a scope occurrence or a queued signal, and the Laws and Proofs record fields whose type applies one.
 *
 * The State operations are derived from the text of `Kernel/State.lean` and `Kernel/State/*.lean`, never listed by hand.
 * An operation is a `def` of the `State` namespace there that takes a `State` first and returns one. It is a producer
 * when its body inserts into, or replaces an entry of, a content field: a field of `State` whose type (abbreviations
 * expanded) holds an `OpenItem`, `Occurrence`, `ScopeOccurrence` or `Signal`, or any field of `FeatureSlots`, which
 * keeps the entries the features add (a parked arrival, a held occurrence, a compensation run); or when it calls such a
 * producer. An operation that writes a content field by neither an insertion nor an erasure, or calls one that does,
 * cannot be classified by text: it is listed for review and is not a producer. The text cannot see an operation that
 * reaches a content field through a helper outside the State files.
 */
import {
  escapeRe,
  fieldTypes,
  groupOf,
  headerOf,
  lastComponent,
  openers,
  closers,
  resultTail,
  rx,
  tokenRe,
  topGroup,
  compareText,
  words,
  withoutKernel,
  type Decl,
  type Model,
  type TypeInfo,
} from "./hub-census-lean.ts";

export type ProducerClass = "direct" | "via" | "review";
export type ProducerRow = Readonly<{ producer: string; class: ProducerClass; evidence: string; at: string }>;
export type FanInRow = Readonly<{ producer: string; fields: ReadonlyArray<string>; records: number; files: number }>;

/** The kinds of entry a content field of `State` holds. */
const producedKinds = new Set(["OpenItem", "Occurrence", "ScopeOccurrence", "Signal"]);

const insertion = /\.insert\b|\.insertIfNew\b|\.modify\b|\.alter\b|::|\+\+|\.push\b|\.cons\b/u;
const erasure = /\.erase\b|\.filter\b|\.drop\b|\.remove\b|:=\s*∅|:=\s*\[\]/u;
const stateFirst = rx(String.raw`^[^(\[{]*\(\s*[\w']+\s*:\s*(?:Kernel\.)?State\b`);
const stateWord = rx(String.raw`\bState\b`);

/** The identifiers of a type expression, with the bodies of the abbreviations it names expanded. */
function typeWords(m: Model, text: string, ns: string, opens: ReadonlyArray<string>, depth = 0): Set<string> {
  const out = new Set<string>();
  for (const token of text.matchAll(tokenRe)) {
    const parts = token[0].split(".");
    out.add(lastComponent(token[0]));
    const known = m.resolve(parts, ns, opens);
    const type = known === undefined ? undefined : m.types.get(known.full);
    if (type?.kind !== "abbrev" || depth >= 4) continue;
    const body = type.decl.text.slice(headerOf(type.decl).length);
    for (const word of typeWords(m, body, type.decl.ns, type.decl.opens, depth + 1)) out.add(word);
  }
  return out;
}

/** The fields of `State` that hold produced entries, and every field of `FeatureSlots`. */
function contentFields(m: Model): Set<string> {
  const state = m.types.get("Kernel.State");
  const fields = new Set<string>();
  if (state !== undefined) {
    for (const [field, type] of fieldTypes(state.decl)) {
      if ([...typeWords(m, type, state.decl.ns, state.decl.opens)].some((word) => producedKinds.has(word))) fields.add(field);
    }
  }
  for (const field of m.typeList.find((t) => t.short === "FeatureSlots")?.fields ?? []) fields.add(field);
  return fields;
}

/** What a declaration's body assigns to a field in a record update, each assignment ending at the next one. */
function assignedTo(body: string, field: string): string[] {
  const out: string[] = [];
  for (const hit of body.matchAll(new RegExp(String.raw`(?<![\w'.])${escapeRe(field)}\s*:=`, "gu"))) {
    const rest = body.slice(hit.index + hit[0].length);
    const next = rest.search(/\n\s*[\w']+\s*:=|,\s*[\w']+\s*:=/u);
    out.push(next < 0 ? rest : rest.slice(0, next));
  }
  return out;
}

type Operation = Readonly<{ decl: Decl; short: string; inserts: ReadonlyArray<string>; unclassified: ReadonlyArray<string>; calls: ReadonlySet<string> }>;

function operations(m: Model, content: ReadonlySet<string>): Map<string, Operation> {
  const shapes = m.decls.filter((d) =>
    d.kind === "def" && d.name !== "" && groupOf(d.file) === "State" && d.full.startsWith("Kernel.State.")
    && stateWord.test(resultTail(d) ?? "") && stateFirst.test(headerOf(d)));
  const byShort = new Map<string, string[]>();
  for (const d of shapes) byShort.set(lastComponent(d.full), [...(byShort.get(lastComponent(d.full)) ?? []), d.full]);
  const out = new Map<string, Operation>();
  for (const d of shapes) {
    const body = d.text.slice(headerOf(d).length);
    const inserts: string[] = [];
    const unclassified: string[] = [];
    for (const field of content) {
      const assigned = assignedTo(body, field);
      if (assigned.some((expression) => insertion.test(expression))) inserts.push(field);
      else if (assigned.length > 0 && !assigned.some((expression) => erasure.test(expression))) unclassified.push(field);
    }
    const calls = new Set<string>();
    for (const token of body.matchAll(tokenRe)) {
      for (const callee of byShort.get(lastComponent(token[0])) ?? []) {
        const resolved = m.resolve(token[0].split("."), d.ns, d.opens)?.full;
        if (callee !== d.full && (token[0].includes(".") || resolved === callee)) calls.add(callee);
      }
    }
    out.set(d.full, { decl: d, short: lastComponent(d.full), inserts: inserts.sort(compareText), unclassified: unclassified.sort(compareText), calls });
  }
  return out;
}

/** The State operations that produce, directly or through another producer, and those the text cannot classify. */
export function stateProducers(m: Model, signal: TypeInfo | undefined): ProducerRow[] {
  const ops = operations(m, contentFields(m));
  const constructors = new Set(signal?.ctors ?? []);
  const classes = new Map<string, ProducerClass>();
  const evidence = new Map<string, string>();
  const named = (names: Iterable<string>): string => [...names].map((full) => lastComponent(full)).sort(compareText).join(",");
  for (const [full, op] of ops) {
    if (op.inserts.length > 0 && !constructors.has(op.short)) { classes.set(full, "direct"); evidence.set(full, op.inserts.join(",")); }
  }
  for (let grew = true; grew;) {
    grew = false;
    for (const [full, op] of ops) {
      const producing = [...op.calls].filter((callee) => ["direct", "via"].includes(classes.get(callee) ?? ""));
      if (classes.has(full) || producing.length === 0 || constructors.has(op.short)) continue;
      classes.set(full, "via");
      evidence.set(full, named(producing));
      grew = true;
    }
  }
  for (let grew = true; grew;) {
    grew = false;
    for (const [full, op] of ops) {
      if (classes.has(full)) continue;
      const unclear = [...op.calls].filter((callee) => classes.get(callee) === "review");
      const reason = constructors.has(op.short) ? `shares the name of Signal.${op.short}`
        : op.unclassified.length > 0 ? `writes ${op.unclassified.join(",")} by neither insertion nor erasure`
        : unclear.length > 0 ? `calls ${named(unclear)}` : undefined;
      if (reason === undefined) continue;
      classes.set(full, "review");
      evidence.set(full, reason);
      grew = true;
    }
  }
  return [...classes].map(([full, producerClass]) => {
    const op = ops.get(full) as Operation;
    return { producer: op.short, class: producerClass, evidence: evidence.get(full) as string, at: `${op.decl.file}:${op.decl.start + 1}` };
  }).sort((a, b) => compareText(a.producer, b.producer));
}

/** The arguments a constructor takes, counted from the binder groups of its `| name (a b : T) …` line. */
function constructorArities(signal: TypeInfo | undefined): Map<string, number> {
  const arities = new Map<string, number>();
  for (const ctor of signal?.ctors ?? []) {
    const line = new RegExp(String.raw`\|\s*${escapeRe(ctor)}\b((?:(?!\n\s*\|)[\s\S])*)`, "u").exec(signal?.decl.text ?? "")?.[1] ?? "";
    arities.set(ctor, [...line.matchAll(/\(\s*([^():]+?)\s*:/gu)].reduce((sum, group) => sum + words(group[1] as string).length, 0));
  }
  return arities;
}

const argumentStops = new Set([",", ":=", "→", "∈", "=", "∧", "∨", "↔", ":", "|", "≠", "∉", "++", "×", "::"]);

/** The arguments written after a bare `.name` up to the first closing bracket or relation, bracket groups counting once. */
function argumentsAfter(text: string, from: number): number {
  let count = 0;
  let depth = 0;
  let inWord = false;
  for (let i = from; i < text.length; i += 1) {
    const c = text[i] as string;
    if (openers.has(c)) { if (depth === 0) count += 1; depth += 1; inWord = false; continue; }
    if (closers.has(c)) { if (depth === 0) break; depth -= 1; continue; }
    if (depth > 0) continue;
    if (/\s/u.test(c)) { inWord = false; continue; }
    if (argumentStops.has(c) || argumentStops.has(text.slice(i, i + 2))) break;
    if (!inWord) { count += 1; inWord = true; }
  }
  return count;
}

/**
 * Whether a field's type applies a producer: `Signal.name` or `State.name`, a bare `.name` that is not a projection and,
 * for a constructor shared with another type, written with at least the constructor's arguments, or a State primitive
 * called as `state.name`. A longer identifier never matches. The patterns compile once per producer.
 */
function applier(producer: string, constructorArity: number | undefined): (text: string) => boolean {
  const name = escapeRe(producer);
  const qualified = new RegExp(String.raw`(?<![\w'.])(?:Kernel\.)?(?:Signal|State)\.${name}(?![\w'])`, "u");
  const bareSource = String.raw`(?<![\w')\]⟩.])\.${name}(?![\w'])`;
  const bare = new RegExp(bareSource, "gu");
  const bareOnce = new RegExp(bareSource, "u");
  const projected = new RegExp(String.raw`(?<=[\w')\]⟩])\.${name}(?![\w'])`, "u");
  return (text) => {
    if (qualified.test(text)) return true;
    if (constructorArity === undefined) return projected.test(text) || bareOnce.test(text);
    for (const hit of text.matchAll(bare)) if (argumentsAfter(text, hit.index + hit[0].length) >= constructorArity) return true;
    return false;
  };
}

/**
 * Per producer, the Laws and Proofs record fields whose type applies it: a new fact keyed on the producer's arguments
 * costs one premise per such field. The producers are `Signal`'s constructors and the derived State producers.
 */
export function fanInRows(m: Model, state: ReadonlyArray<ProducerRow>): FanInRow[] {
  const arities = constructorArities(m.types.get("Kernel.Signal"));
  const producers = [...new Set([...arities.keys(), ...state.filter((row) => row.class !== "review").map((row) => row.producer)])];
  const appliers = producers.map((producer) => [producer, applier(producer, arities.get(producer))] as const);
  const byProducer = new Map<string, { fields: string[]; records: Set<string>; files: Set<string> }>();
  for (const t of m.typeList) {
    if (!["Laws", "Proofs"].includes(topGroup(t.file)) || !["structure", "class"].includes(t.kind)) continue;
    for (const [field, type] of fieldTypes(t.decl)) {
      for (const [producer, applies] of appliers) {
        if (!applies(type)) continue;
        const entry = byProducer.get(producer) ?? { fields: [], records: new Set<string>(), files: new Set<string>() };
        entry.fields.push(`${withoutKernel(t.full)}.${field}`);
        entry.records.add(t.full);
        entry.files.add(t.file);
        byProducer.set(producer, entry);
      }
    }
  }
  return [...byProducer]
    .map(([producer, e]) => ({ producer, fields: e.fields.sort(compareText), records: e.records.size, files: e.files.size }))
    .sort((a, b) => compareText(a.producer, b.producer));
}
