/**
 * Hub census of the Lean kernel: the four inventories the kernel architecture's hub census asks for, and their delta
 * against a base commit.
 *
 * Usage: `node scripts/hub-census.ts [--base <git-ref>] [--types <comma list>] [--root <dir>]`.
 *
 * Default mode prints four tab-separated sections, each under a `# <name>` line:
 *
 * - `types`: per kernel type, the declarations outside its defining file that match, destructure or unfold it (strict
 *   (i) sites, by files, by source group, with the owner family excluded), the broad counts that include the owner
 *   family, and the declarations that only mention it (ii).
 * - `vacuity`: per fact that states a state component empty or absent at a commit or quiet point, the declarations that
 *   use it and the ones that close a case with it.
 * - `obligations`: per Laws or Proofs record with one field per hook, signal, mutator or step phase, the declarations
 *   that assign most of its fields.
 * - `fan-in`: per producer (a constructor of `Signal` or a State primitive such as `openItem`), the Laws and Proofs
 *   record fields whose type applies it, with the records and files holding them: a new fact keyed on the producer's
 *   arguments costs one premise per such field.
 *
 * With `--base <ref>` the same four tables are built for the `Kernel/` tree at `<ref>` (read from git into memory,
 * nothing is written) and for the working tree, and only their differences print, ending in one summary line. A design
 * spike runs the delta against its base. `--types` restricts the types table, in both modes, to the listed full or
 * `Kernel.`-less names; `--root` names the checkout holding `Kernel/` (default: this repository).
 *
 * Every count is a lower bound. A hand check of 20 reported sites found 2 errors, all false negatives (consumers the
 * census missed), so a zero means "none found". The census reads text, not elaborated terms, and cannot see:
 *
 * - a name that resolves through anything but `namespace` and `open` (`export`, `variable` binders, local notation,
 *   macros, `where` helpers are attributed to the enclosing declaration);
 * - a constructor or field whose name is shared with another type or is on the common-name list: only a name unique
 *   across the kernel counts when it is written bare (`.ctor`, `x.field`, `{ field := _ }`);
 * - a scrutinee whose type is inferred: destructuring counts only for variables bound with the type in the header;
 * - what a Prop-valued definition expands to, beyond the kernel names its body uses (a document-frequency cutoff
 *   drops names used by more than 120 declarations);
 * - vacuity discharges that are not named by a tactic keyword within a line of the fact's use, and facts whose
 *   name, binders and types carry none of the quiet/committed keywords;
 * - records whose fields do not match the hook, signal, mutator or phase vocabulary or a contract-style name.
 *
 * The tool reports and never fails a build: exit status is 0 unless its input is unreadable (no `Kernel/` tree, an
 * unknown ref), which is 1, or a usage error, which is 2.
 *
 * Booleans print as `True` and `False`, and the tables keep the column names of the validated analysis this is a port
 * of, so its published tables diff clean against this output. Rows tied on a count list their source groups by name.
 * The guarded types and each one's owner modules are read from guard 1's owners table (`scripts/kernel-dispatch.lean`,
 * at the same ref as the `Kernel/` tree), so a type's owner family is the modules that table lists, not its defining
 * group. The unowned and spec-table type lists below are constants of this file: update them when the kernel
 * architecture's tables change. The Lean text model is in [hub-census-lean.ts](hub-census-lean.ts).
 */
import { spawnSync } from "node:child_process";
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

import { ownersTableEntries } from "./kernel-guards-dispatch.ts";

import {
  rx,
  foldWords,
  foldedText,
  dyn,
  escapeRe,
  lastComponent,
  words,
  bump,
  declRe,
  parseDecls,
  groupOf,
  familyGroups,
  openers,
  closers,
  headerOf,
  resultTail,
  isProp,
  whereLineRe,
  indentOf,
  coreNames,
  tokenRe,
  firstTokenRe,
  resolveWith,
  buildModel,
  targetType,
  uniqueField,
  lineStartBefore,
  skippedKinds,
  countNewlines,
  topGroup,
  compareText,
  withoutKernel,
  runsOf,
  type Decl,
  type TypeInfo,
  type Known,
  type Model,
  type Target,
  type Runs,
} from "./hub-census-lean.ts";

const projectRoot = fileURLToPath(new URL("../", import.meta.url));

/** Types the validated analysis labels `unowned`. */
const unownedTypes = new Set(["Kernel.Value", "Kernel.MappingSource", "Kernel.VariableCopy"]);
/** The guarded types the kernel architecture's spec table lists. */
const specTableTypes = new Set([
  "Kernel.Element", "Kernel.Input", "Kernel.OpenKind", "Kernel.Trigger", "Kernel.Work", "Kernel.GatewayKind", "Kernel.ScopeKind", "Kernel.Throw",
  "Kernel.MultiInstanceMode", "Kernel.JuelNode", "Kernel.JuelBinary", "Kernel.JuelUnary", "Kernel.JuelCall", "Kernel.JuelMethod",
]);

type Entry = Readonly<{ start: number; full: string; rest: ReadonlyArray<string>; how: Target["how"] }>;
type Reason = "R1" | "R2" | "R3" | "R4" | "R5" | "R6";
type SiteRow = Readonly<{ file: string; line: number; consumer: boolean; strong: boolean; weak: boolean; reasons: ReadonlyArray<Reason> }>;

const simpBefore = rx(String.raw`\b(simp|dsimp|simpa|simp_all|rw|rwa|rewrite|erw|simp_rw|unfold|delta|aesop|simp_arith|norm_num|field_simp|grind|simpa\?|simp\?)\b[^\[\]\n]*$`);
const unfoldBefore = rx(String.raw`\b(unfold|delta|unfold_let)\s+(?:[\w.'«»]+\s+)*$`);
const equationLemma = rx(String.raw`^(eq_def|eq_\d+|eq_unfold)$`);
const destructWords = rx(String.raw`\b(rcases|cases'?|induction|match|nomatch|obtain|rintro)\b|⟨`);
const disjunctionUse = rx(String.raw`(?<![\w'])\.inl\b|(?<![\w'])\.inr\b|Or\.inl|Or\.inr|rcases\s+[\w']+\s+with\s+[^\n]*\|`);
const binderRe = rx(String.raw`[\(\{\[⦃]\s*([a-z_][\w']*(?:\s+[a-z_][\w']*)*)\s*:\s*([A-Za-z_][\w'.]*)`, "g");
const projectionRe = rx(String.raw`(?<=[\w')\]⟩])\.([A-Za-z_][\w']*)`, "g");
const binderFollowRe = rx(String.raw`^\s*(×|→|⟶|\||∨|∧)`);

/** For each position, where the innermost enclosing `[` opens, or -1. */
function bracketOpenPositions(text: string): Int32Array {
  const enclosing = new Int32Array(text.length + 1).fill(-1);
  const innermost: number[] = [];
  for (let i = 0; i < text.length; i += 1) {
    const c = text[i] as string;
    if (openers.has(c)) innermost.push(c === "[" ? i : (innermost[innermost.length - 1] ?? -1));
    else if (closers.has(c) && innermost.length > 0) innermost.pop();
    enclosing[i] = innermost[innermost.length - 1] ?? -1;
  }
  return enclosing;
}

const binderCache = new WeakMap<Decl, Map<string, string[]>>();

/** Variables the header binds at a kernel type, by that type. */
function headerBinders(m: Model, d: Decl): Map<string, string[]> {
  const cached = binderCache.get(d);
  if (cached !== undefined) return cached;
  const byType = new Map<string, string[]>();
  const header = headerOf(d);
  for (const b of header.matchAll(binderRe)) {
    if (binderFollowRe.test(header.slice((b.index ?? 0) + b[0].length))) continue;
    const resolved = m.resolve((b[2] as string).split("."), d.ns, d.opens);
    const target = resolved === undefined ? undefined : targetType(m, resolved.full);
    if (target === undefined) continue;
    byType.set(target.type, [...(byType.get(target.type) ?? []), ...words(b[1] as string)]);
  }
  binderCache.set(d, byType);
  return byType;
}

function destructUse(d: Decl, variable: string): boolean {
  const text = foldedText(d);
  const v = escapeRe(foldWords(variable));
  return [
    String.raw`\b(?:rcases|cases'?|induction|nomatch)\s+${v}\b`,
    String.raw`\bmatch\b[^\n]*\b${v}\b[^\n]*\bwith\b`,
    String.raw`\b(?:obtain|rcases|let|have)\b[^\n:=]*[⟨|][^\n:=]*:=\s*${v}(?![\w'.])`,
    String.raw`(?<![\w'.])${v}\.(?:1|2|3|elim|left|right|rec|casesOn|out|resolve_left|resolve_right)\b`,
  ].some((source) => dyn(source).test(text));
}

/** The reasons a declaration depends on a type's cases or fields, from the strongest evidence to the weakest. */
function classifyUse(m: Model, d: Decl, type: string, entries: ReadonlyArray<Entry>): Reason[] {
  const { text } = d;
  const info = m.types.get(type) as TypeInfo;
  const ctors = new Set(info.ctors);
  const fields = new Set(info.fields);
  const reasons: Reason[] = [];
  let enclosing: Int32Array | undefined;
  for (const e of entries) {
    const first = e.rest[0];
    if (e.how === "type" && e.rest.length === 0) {
      enclosing ??= bracketOpenPositions(text);
      const open = enclosing[e.start] as number;
      if (open >= 0 && simpBefore.test(text.slice(lineStartBefore(text, open) + 1, open))) reasons.push("R1");
      if (unfoldBefore.test(text.slice(lineStartBefore(text, e.start) + 1, e.start))) reasons.push("R1");
    } else if (e.how === "lemma" || e.how === "type") {
      if (first !== undefined && equationLemma.test(first)) reasons.push("R1");
      else if (first !== undefined && ctors.has(first)) reasons.push("R2");
      else if (first !== undefined && fields.has(first)) reasons.push("R3");
      else if (e.how === "lemma" && lastComponent(e.full) === "mk") reasons.push("R3");
    } else reasons.push(e.how === "ctor" ? "R2" : "R3");
  }
  for (const c of ctors) {
    if (coreNames.has(c) || !runsOf(d, "bare").has(c)) continue;
    const others = [...(m.ctorOwner.get(c) ?? [])].filter((owner) => owner !== type);
    if (others.every((owner) => !runsOf(d, "words").has(lastComponent(owner)))) { reasons.push("R2"); break; }
  }
  for (const f of fields) {
    if (uniqueField(m, f, type) && (runsOf(d, "projected").has(f) || runsOf(d, "assigned").has(f))) { reasons.push("R3"); break; }
  }
  for (const b of headerBinders(m, d).get(type) ?? []) {
    if (destructUse(d, b)) { reasons.push("R4"); break; }
    if ([...fields].some((f) => runsOf(d, "pairs").has(`${b}.${f}`))) reasons.push("R3");
  }
  return reasons;
}

/** What a Prop-valued definition's body is written in: kernel names a consumer of the definition may be unfolding. */
type Leak = Readonly<{ names: ReadonlySet<string>; shorts: ReadonlySet<string>; fields: ReadonlySet<string>; disjunction: boolean }>;

/** Names used by more than this many declarations are too common to witness an unfolding. */
const leakFrequencyCutoff = 120;

function leakSets(m: Model, resolvedBy: ReadonlyMap<number, ReadonlySet<string>>): Map<string, Leak> {
  const frequency = new Map<string, number>();
  for (const names of resolvedBy.values()) for (const name of names) bump(frequency, name);
  const leaks = new Map<string, Leak>();
  for (const [type, t] of m.types) {
    if (!(t.kind === "def" || t.kind === "abbrev") || !t.prop) continue;
    const d = t.decl;
    const body = d.text.slice(headerOf(d).length);
    const names = new Set<string>();
    for (const token of body.matchAll(tokenRe)) {
      const resolved = m.resolve(token[0].split("."), d.ns, d.opens);
      if (resolved === undefined || resolved.full === type) continue;
      const kind = (m.known.get(resolved.full) as Known).kind;
      if (kind === "type") continue;
      const definition = kind === "decl" && ["def", "abbrev", "instance"].includes(m.declKind.get(resolved.full) ?? "");
      if ((definition || kind === "ctor" || kind === "field") && (frequency.get(resolved.full) ?? 0) <= leakFrequencyCutoff) names.add(resolved.full);
    }
    const fields = new Set<string>();
    for (const f of body.matchAll(projectionRe)) {
      const name = f[1] as string;
      if (m.fieldOwner.get(name)?.size === 1 && !coreNames.has(name)) fields.add(name);
    }
    const shorts = new Set<string>();
    for (const name of names) {
      if (lastComponent(name).length >= 8 && (m.known.get(name) as Known).kind === "decl") shorts.add(lastComponent(name));
    }
    leaks.set(type, { names, shorts, fields, disjunction: body.includes("∨") });
  }
  return leaks;
}

/** Reasons a declaration depends on a Prop-valued definition by what its body expands to. */
function leakReasons(m: Model, d: Decl, leak: Leak, resolved: ReadonlySet<string>): Reason[] {
  const reasons: Reason[] = [];
  if ([...resolved].some((name) => leak.names.has(name))) reasons.push("R5");
  else if ([...resolved].some((name) => [...leak.shorts].some((short) => lastComponent(name).includes(short)))) reasons.push("R5");
  else if ([...leak.fields].some((f) => runsOf(d, "projectedAfterBracket").has(f))) reasons.push("R5");
  if (leak.disjunction && disjunctionUse.test(d.text)) reasons.push("R6");
  return reasons;
}

/** Per type, one row per source line of each declaration that names it, in declaration order. */
function siteRows(m: Model): Map<string, SiteRow[]> {
  const sites = new Map<string, Map<number, Entry[]>>();
  const resolvedBy = new Map<number, Set<string>>();
  for (const d of m.decls) {
    if (skippedKinds.has(d.kind)) continue;
    const head = declRe.exec(d.text.split("\n")[0] as string);
    const namePosition = head !== null && (head[2] ?? "") !== "" ? (head.indices?.[2]?.[0] ?? -1) : -1;
    const resolved = new Set<string>();
    resolvedBy.set(d.id, resolved);
    for (const token of d.text.matchAll(tokenRe)) {
      if (token.index === namePosition) continue;
      const hit = m.resolve(token[0].split("."), d.ns, d.opens);
      if (hit === undefined) continue;
      resolved.add(hit.full);
      const target = targetType(m, hit.full);
      if (target === undefined) continue;
      let cells = sites.get(target.type);
      if (cells === undefined) { cells = new Map(); sites.set(target.type, cells); }
      const cell = cells.get(d.id);
      const entry: Entry = { start: token.index, full: hit.full, rest: hit.rest, how: target.how };
      if (cell === undefined) cells.set(d.id, [entry]);
      else cell.push(entry);
    }
  }
  const leaks = leakSets(m, resolvedBy);
  const rows = new Map<string, SiteRow[]>();
  for (const [type, cells] of sites) {
    const out: SiteRow[] = [];
    for (const [id, entries] of cells) {
      const d = m.decls[id] as Decl;
      const reasons = classifyUse(m, d, type, entries);
      const leak = leaks.get(type);
      if (leak !== undefined) reasons.push(...leakReasons(m, d, leak, resolvedBy.get(id) as ReadonlySet<string>));
      const consumer = reasons.length > 0;
      const lines = [...new Set(entries.map((e) => d.start + 1 + countNewlines(d.text, e.start)))].sort((a, b) => a - b);
      for (const line of lines) {
        out.push({
          file: d.file, line, consumer, strong: reasons.some((r) => r !== "R5" && r !== "R6"),
          weak: !consumer && destructWords.test(d.text), reasons,
        });
      }
    }
    rows.set(type, out);
  }
  return rows;
}

export type Summary = Readonly<{
  buckets: ReadonlyMap<string, number>;
  consumerFiles: ReadonlySet<string>;
  sites: number;
  strong: number;
  mentionFiles: number;
  mentionSites: number;
  weak: number;
  groups: ReadonlyMap<string, number>;
  filesAll: number;
}>;

/** The strongest bucket a consumer site falls in: constructor use, unfolding, destructuring, field use, or leak. */
function bucketOf(reasons: ReadonlyArray<Reason>): string {
  for (const [reason, name] of [["R2", "ctor"], ["R1", "unfold"], ["R4", "destr"], ["R3", "field"]] as const) {
    if (reasons.includes(reason)) return name;
  }
  return "leak";
}

/** The Lean module a repository-relative `Kernel/...lean` path declares. */
const moduleOfFile = (file: string): string => file.replace(/\.lean$/u, "").split("/").join(".");

/**
 * Whether `file` belongs to a guarded type's owner modules. Mirrors `allowed` in `scripts/kernel-dispatch.lean`: a listed
 * module or any module below it, and the `Laws.Admission.<F>` module of a listed `Admission.<F>` owner.
 */
function inOwnerModules(file: string, owners: ReadonlyArray<string>): boolean {
  const module = moduleOfFile(file);
  return owners.some((owner) => {
    const lawsOfAdmission = owner.startsWith("Kernel.Admission.") ? `Kernel.Laws.Admission.${owner.slice("Kernel.Admission.".length)}` : undefined;
    return [owner, lawsOfAdmission].some((name) => name !== undefined && (module === name || module.startsWith(`${name}.`)));
  });
}

/** A strict summary leaves out the owner family: the defining group's family plus, for a guarded type, its table's owner modules. */
function summarize(rows: ReadonlyArray<SiteRow>, ownerGroup: string, strict: boolean, owners: ReadonlyArray<string>): Summary {
  const family = familyGroups(ownerGroup);
  const selected = rows.filter((r) => !strict || !(family.has(groupOf(r.file)) || inOwnerModules(r.file, owners)));
  const consumers = selected.filter((r) => r.consumer);
  const mentions = selected.filter((r) => !r.consumer);
  const buckets = new Map<string, number>();
  const groups = new Map<string, number>();
  for (const r of consumers) { bump(buckets, bucketOf(r.reasons)); bump(groups, groupOf(r.file)); }
  return {
    buckets, consumerFiles: new Set(consumers.map((r) => r.file)), sites: consumers.length, strong: consumers.filter((r) => r.strong).length,
    mentionFiles: new Set(mentions.map((r) => r.file)).size, mentionSites: mentions.length, weak: mentions.filter((r) => r.weak).length,
    groups, filesAll: new Set(selected.map((r) => r.file)).size,
  };
}

export type TypeRow = Readonly<{
  type: string;
  kind: string;
  prop: boolean;
  tier: string;
  owner: string;
  ownerGroup: string;
  guarded: string;
  specTable: boolean;
  nctors: number;
  nfields: number;
  strict: Summary;
  broad: Summary;
}>;

/** S for the state, IL and step layers' types, L for laws and proofs, E for the executable features and the rest. */
function tierOf(t: TypeInfo): string | undefined {
  const top = topGroup(t.file);
  if (top === "State" || top === "IL" || top === "Step") return ["inductive", "structure", "class", "abbrev"].includes(t.kind) ? "S" : undefined;
  return top === "Laws" || top === "Proofs" ? "L" : "E";
}

function typeRows(m: Model, guarded: ReadonlyMap<string, ReadonlyArray<string>>): TypeRow[] {
  const rows = siteRows(m);
  const out: TypeRow[] = [];
  for (const [type, t] of m.types) {
    const tier = tierOf(t);
    if (tier === undefined) continue;
    const ownerGroup = groupOf(t.file);
    const outside = (rows.get(type) ?? []).filter((r) => r.file !== t.file);
    const owners = guarded.get(type) ?? [];
    const broad = summarize(outside, ownerGroup, false, owners);
    if (tier === "L" && broad.filesAll < 3) continue;
    out.push({
      type, kind: t.kind, prop: t.prop, tier, owner: `${t.file}:${t.line}`, ownerGroup,
      guarded: guarded.has(type) ? "guarded" : unownedTypes.has(type) ? "unowned" : "-",
      specTable: specTableTypes.has(type), nctors: t.ctors.length, nfields: t.fields.length,
      strict: summarize(outside, ownerGroup, true, owners), broad,
    });
  }
  return out.sort((a, b) => b.strict.sites - a.strict.sites || compareText(a.type, b.type));
}

/** Variable names a state, or a state at a point of a step, is bound to in the lemmas. */
const stateVariables = new Set([
  "s", "u", "t", "state", "after", "before", "start", "moved", "settled", "initial", "committed", "queue", "b", "s'", "s₀", "s₁", "base",
  "opening", "closed", "result", "next", "current", "this", "a",
]);
const quietNames = rx(String.raw`quiet|committed|unqueued|settled|rested|idle|drained|empty|unsignal|quiesc|between|seeded|unreport|untabled|unissued|atrest|resting|nothing|fresh|reset|initial`, "i");
const quietTypes = rx(String.raw`^(Committed|Quiet|Quiescent|Rested|Seeded|Settled|AtRest|Between|Unreported|IdleTracked|IdleReported|Unqueued|Drained|Closed)$`);
const emptyValue = String.raw`(?:∅|\[\]|none|0|\{\}|\.none|\.empty)`;
const emptinessAtom = rx(
  String.raw`((?:\([^()]*\)|[^\s∧∨→↔(),:∀∃=<>≠¬∈∉⊢]+)(?:\s+[A-Za-z_][\w'.]*)?)\s*=\s*${emptyValue}(?![\w'])` +
  String.raw`|([A-Za-z_][\w'.]*(?:\.\d)?(?:\.[A-Za-z_][\w']*)*)\.isEmpty\b` +
  String.raw`|¬\s*([A-Za-z_][\w'.]*)\s*∈\s*([A-Za-z_][\w'.]*)` +
  String.raw`|([A-Za-z_][\w'.]*)\[[^\]\n]*\]\??\s*=\s*none`,
  "g",
);
const closesCase = rx(
  String.raw`\babsurd\b|\bnomatch\b|\bnofun\b|\.elim\b|\bcontradiction\b|False\.elim|\bsimp[^\n]*\bat\b|\bnot_mem_(?:nil|empty)|List\.not_mem_nil` +
  String.raw`|\bsimp_all\b|\bnot_lt_zero\b|\bNat\.not_succ_le_zero\b|\bgetElem\?_empty\b|\bcases\s+(?:member|queued|signal|token|found|inside|item|entry)\b|\bnot_mem_empty\b`,
);
const notComponents = new Set(["length", "size", "toList", "id", "val"]);

/** The state component a left-hand side such as `s.queuedTokens` or `queuedTokens s` reads, if it reads one. */
function componentOf(lhs: string): string | undefined {
  const tokens = words(lhs.trim().replace(/^\((.*)\)$/u, "$1"));
  const head = tokens[0];
  if (head === undefined) return undefined;
  const parts = head.split(".");
  if (parts.length >= 2 && stateVariables.has(parts[0] as string)) {
    const last = parts[parts.length - 1] as string;
    return /^\p{Nd}+$/u.test(last) ? parts[parts.length - 2] : last;
  }
  if (tokens.length === 2 && stateVariables.has(tokens[1] as string)) return parts[parts.length - 1];
  return undefined;
}

function emptyComponents(text: string): string[] {
  const out: string[] = [];
  for (const m of text.matchAll(emptinessAtom)) {
    const lhs = m[1] ? m[1] : m[2] ? m[2] : m[4] ? m[4] : (m[5] as string);
    const component = componentOf(lhs);
    if (component && !notComponents.has(component)) out.push(component);
  }
  return out;
}

const typedFieldRe = rx(String.raw`^\s*([A-Za-z_][\w']*)\s*:(?!:)\s*(.*)$`);
const binderListRe = rx(String.raw`[\(\{\[]\s*([A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)\s*:`, "g");
const typeNameRe = rx(String.raw`[A-Z]\w*(?:\.\w+)*`, "g");

/** A structure's fields with their types, a field's type continuing over the more indented lines under it. */
function fieldTypes(d: Decl): Array<[string, string]> {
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

type Fact = Readonly<{ full: string; kind: string; file: string; line: number; components: ReadonlyArray<string>; fieldOf: string | undefined; declId: number }>;

function findFacts(m: Model): Map<string, Fact> {
  const facts = new Map<string, Fact>();
  for (const d of m.decls) {
    if (d.name === "") continue;
    const short = lastComponent(d.name);
    if (["theorem", "lemma", "def", "abbrev"].includes(d.kind)) {
      const header = headerOf(d);
      const body = ["def", "abbrev"].includes(d.kind) && isProp(d) ? d.text.slice(header.length) : "";
      const components = emptyComponents(header + body);
      if (components.length === 0) continue;
      const binders = [...header.matchAll(binderListRe)].map((b) => b[1]).join(" ");
      const typeNames = [...header.matchAll(typeNameRe)].map((t) => lastComponent(t[0]));
      if (quietNames.test(short) || quietNames.test(binders) || typeNames.some((t) => quietTypes.test(t))) {
        facts.set(d.full, { full: d.full, kind: d.kind, file: d.file, line: d.start + 1, components: [...new Set(components)].sort(compareText), fieldOf: undefined, declId: d.id });
      }
    } else if (d.kind === "structure") {
      const quietStructure = quietNames.test(short);
      for (const [field, type] of fieldTypes(d)) {
        const components = emptyComponents(type);
        if (components.length > 0 && (quietStructure || quietNames.test(field))) {
          const full = `${d.full}.${field}`;
          facts.set(full, { full, kind: "field", file: d.file, line: d.start + 1, components: [...new Set(components)].sort(compareText), fieldOf: d.full, declId: d.id });
        }
      }
    }
  }
  return facts;
}

export type VacuityRow = Readonly<{
  component: string;
  declaration: string;
  kind: string;
  at: string;
  uses: number;
  useFiles: number;
  discharges: number;
  fieldNameUnique: boolean;
}>;

function vacuityRows(m: Model): VacuityRow[] {
  const facts = findFacts(m);
  const fieldNames = new Map<string, string>();
  for (const f of facts.values()) if (f.kind === "field") fieldNames.set(f.full, lastComponent(f.full));
  const uses = new Map<string, Map<number, number[]>>();
  for (const d of m.decls) {
    if (skippedKinds.has(d.kind)) continue;
    const seen = new Map<string, number[]>();
    const note = (full: string, at: number): void => { seen.set(full, [...(seen.get(full) ?? []), countNewlines(d.text, at)]); };
    for (const token of d.text.matchAll(tokenRe)) {
      const hit = m.resolve(token[0].split("."), d.ns, d.opens);
      if (hit !== undefined && facts.has(hit.full)) note(hit.full, token.index);
    }
    for (const [full, name] of fieldNames) {
      if (m.fieldOwner.get(name)?.size !== 1 || coreNames.has(name) || !runsOf(d, "projected").has(name)) continue;
      for (const hit of foldedText(d).matchAll(dyn(String.raw`(?<=[\w')\]⟩·])\.${escapeRe(foldWords(name))}(?![\w'])`, "g"))) note(full, hit.index);
    }
    for (const [full, lines] of seen) {
      if (d.id === (facts.get(full) as Fact).declId) continue;
      const byDecl = uses.get(full) ?? new Map<number, number[]>();
      byDecl.set(d.id, [...new Set(lines)].sort((a, b) => a - b));
      uses.set(full, byDecl);
    }
  }
  const rows: VacuityRow[] = [];
  for (const [full, fact] of facts) {
    const used = uses.get(full) ?? new Map<number, number[]>();
    let discharges = 0;
    for (const [id, lines] of used) {
      const textLines = (m.decls[id] as Decl).text.split("\n");
      if (lines.some((ln) => closesCase.test(textLines.slice(Math.max(0, ln - 1), ln + 2).join(" ")))) discharges += 1;
    }
    const name = fieldNames.get(full);
    rows.push({
      component: fact.components.join(","), declaration: withoutKernel(full), kind: fact.kind, at: `${fact.file}:${fact.line}`,
      uses: used.size, useFiles: new Set([...used.keys()].map((id) => (m.decls[id] as Decl).file)).size, discharges,
      fieldNameUnique: fact.fieldOf === undefined || (name !== undefined && m.fieldOwner.get(name)?.size === 1 && !coreNames.has(name)),
    });
  }
  return rows.sort((a, b) => compareText(a.component, b.component) || b.uses - a.uses || compareText(a.declaration, b.declaration));
}

export type RecordRow = Readonly<{
  record: string;
  axis: string;
  fields: ReadonlyArray<string>;
  instances: number;
  enumerators: ReadonlyArray<string>;
  files: number;
  groups: number;
  at: string;
}>;

/** A record is a contract when a vocabulary names its fields or its own name says so. */
const contractName = rx(String.raw`(Ops|Hooks|Contract|Phases|Alongside|Keeps|Facts|Sound|Placed)$`);

const stateWordRe = rx(String.raw`\bState\b`);

/** Field vocabularies: the hook fields, the signal cases, and the state mutators and step phases by name. */
function vocabularies(m: Model): Map<string, Set<string>> {
  const only = (short: string, file: string, pick: (t: TypeInfo) => ReadonlyArray<string>): Set<string> => {
    const type = m.typeList.find((t) => t.short === short && t.file === file);
    return new Set(type === undefined ? [] : pick(type));
  };
  const mutators = new Set<string>();
  const phases = new Set<string>();
  for (const d of m.decls) {
    if (!["def", "abbrev"].includes(d.kind) || d.name === "") continue;
    const group = groupOf(d.file);
    if (group === "State" && stateWordRe.test(resultTail(d) ?? "")) mutators.add(lastComponent(d.name));
    if (group === "Step") phases.add(lastComponent(d.name));
  }
  return new Map([
    ["hook", only("Hooks", "Kernel/Hooks.lean", (t) => t.fields)],
    ["signal", only("Signal", "Kernel/State.lean", (t) => t.ctors)],
    ["mutator", mutators],
    ["phase", phases],
  ]);
}

/** The first declared head of each declaration's result type, resolved over declarations and types only. */
function resultHeads(m: Model): Map<number, string | undefined> {
  const heads = new Map<number, string | undefined>();
  for (const d of m.decls) {
    if (!["theorem", "lemma", "def", "instance", "abbrev", "example"].includes(d.kind)) continue;
    const tail = resultTail(d);
    const head = tail === undefined ? undefined : firstTokenRe.exec(tail)?.[0];
    if (head !== undefined) heads.set(d.id, resolveWith((full) => m.declNames.has(full), head.split("."), d.ns, d.opens)?.full);
  }
  return heads;
}

/**
 * A `name :=` inside a structure literal or `with` update. A local binding (`have name :=`, `let name :=`, `set name :=`) and
 * a named call argument (`(name := e)`) write the same text and assign no field, so the lookbehinds refuse them.
 */
const literalAssignment = (field: string): string =>
  String.raw`(?<![\w'.])(?<!\(\s{0,3})(?<!\b(?:have|haveI|let|letI|set|replace)\b[^\n:=({]*)${escapeRe(field)}\s*:=`;

/** Patterns for a folded field name over folded text. */
const assignsField = (field: string): RegExp =>
  dyn(String.raw`^ {2,6}${escapeRe(field)}(?![\w'.])[^\n]*:=|${literalAssignment(field)}`, "m");
const assignsFieldOrArm = (field: string): RegExp =>
  dyn(String.raw`^ {2,6}${escapeRe(field)}(?![\w'.])[^\n]*?(?::=|=>)|${literalAssignment(field)}`, "m");

/** Whether a declaration assigns at least `need` of the record's fields by name, at a structure body or instance. */
function assigns(d: Decl, fields: ReadonlyArray<string>, need: number, pattern: (field: string) => RegExp): string[] | undefined {
  const text = foldedText(d);
  const got = fields.filter((f) => text.includes(foldWords(f)) && pattern(foldWords(f)).test(text));
  return got.length >= need ? got : undefined;
}

function recordRows(m: Model): RecordRow[] {
  const vocab = vocabularies(m);
  const heads = resultHeads(m);
  const lawsAndProofs = m.decls.filter((d) => ["Laws", "Proofs"].includes(topGroup(d.file)));
  const wanted = new Map<string, { axis: string; instances: number }>();
  for (const t of m.typeList) {
    if (!["Laws", "Proofs"].includes(topGroup(t.file)) || !["structure", "class"].includes(t.kind) || t.fields.length < 2) continue;
    const have = new Set(t.fields);
    const overlap = new Map([...vocab].map(([axis, names]) => [axis, [...have].filter((f) => names.has(f)).length] as const));
    let axis = "hook";
    for (const [name, count] of overlap) if (count > (overlap.get(axis) as number)) axis = name;
    const best = overlap.get(axis) as number;
    const byVocabulary = best >= 2 && best >= 0.4 * have.size;
    if (!byVocabulary && !contractName.test(t.short)) continue;
    const instances = new Set<number>();
    for (const [id, head] of heads) if (head === t.full && (m.decls[id] as Decl).full !== t.full) instances.add(id);
    const literals = instances.size > 0 || byVocabulary
      ? 1
      : m.decls.filter((d) => !instances.has(d.id) && d.full !== t.full && assigns(d, t.fields, Math.max(2, Math.trunc(0.3 * t.fields.length)), assignsField) !== undefined).length;
    if (instances.size + literals > 0 || byVocabulary) wanted.set(withoutKernel(t.full), { axis, instances: instances.size });
  }
  const rows: RecordRow[] = [];
  for (const t of m.typeList) {
    const record = withoutKernel(t.full);
    const want = wanted.get(record);
    if (want === undefined || !["structure", "class"].includes(t.kind)) continue;
    const need = Math.max(2, Math.trunc(0.6 * t.fields.length + 0.999));
    const enumerating = lawsAndProofs.filter((d) => d.full !== t.full && assigns(d, t.fields, need, assignsFieldOrArm) !== undefined);
    rows.push({
      record, axis: want.axis, fields: t.fields, instances: want.instances, enumerators: enumerating.map((d) => withoutKernel(d.full)),
      files: new Set(enumerating.map((d) => d.file)).size, groups: new Set(enumerating.map((d) => groupOf(d.file))).size, at: `${t.file}:${t.line}`,
    });
  }
  return rows.sort((a, b) => b.enumerators.length - a.enumerators.length || compareText(a.record, b.record));
}

export type FanInRow = Readonly<{ producer: string; fields: ReadonlyArray<string>; records: number; files: number }>;

/** The State primitives that produce a fact a law field can restate; every constructor of `Signal` is a producer too. */
const stateProducers = ["openItem", "openItemKey", "openSubscription", "rekindItem", "reserve", "beginOccurrence", "startReserved", "enterScope", "enterCalled", "park"];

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
 * A producer applied in a field's type: `Signal.name` or `State.name`, a bare `.name` that is not a projection and, for a
 * constructor shared with another type, written with at least the constructor's arguments, or a State primitive called
 * as `state.name`. A longer identifier never matches.
 */
function appliesProducer(producer: string, text: string, constructorArity: number | undefined): boolean {
  const name = escapeRe(producer);
  if (new RegExp(String.raw`(?<![\w'.])(?:Kernel\.)?(?:Signal|State)\.${name}(?![\w'])`, "u").test(text)) return true;
  const bare = new RegExp(String.raw`(?<![\w')\]⟩.])\.${name}(?![\w'])`, "gu");
  if (constructorArity === undefined) return new RegExp(String.raw`(?<=[\w')\]⟩])\.${name}(?![\w'])`, "u").test(text) || bare.test(text);
  for (const hit of text.matchAll(bare)) if (argumentsAfter(text, hit.index + hit[0].length) >= constructorArity) return true;
  return false;
}

/**
 * Per producer, the Laws and Proofs record fields whose type applies it: a new fact keyed on the producer's arguments
 * costs one premise per such field. The producers are `Signal`'s constructors and `stateProducers`.
 */
function fanInRows(m: Model): FanInRow[] {
  const arities = constructorArities(m.types.get("Kernel.Signal"));
  const producers = [...new Set([...arities.keys(), ...stateProducers])];
  const byProducer = new Map<string, { fields: string[]; records: Set<string>; files: Set<string> }>();
  for (const t of m.typeList) {
    if (!["Laws", "Proofs"].includes(topGroup(t.file)) || !["structure", "class"].includes(t.kind)) continue;
    for (const [field, type] of fieldTypes(t.decl)) {
      for (const producer of producers) {
        if (!appliesProducer(producer, type, arities.get(producer))) continue;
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

/**
 * The `.lean` files of a `Kernel/` tree by repository-relative path, in directory order (a directory's files first),
 * and the text of guard 1's owners table at the same revision.
 */
type KernelSource = Readonly<{ files: ReadonlyMap<string, string>; owners: string }>;

const ownersPath = "scripts/kernel-dispatch.lean";

class InputError extends Error {}

function walkOrder(a: string, b: string): number {
  const left = a.split("/");
  const right = b.split("/");
  for (let i = 0; i < Math.min(left.length, right.length); i += 1) {
    if (left[i] === right[i]) continue;
    const leftIsFile = i === left.length - 1;
    if (leftIsFile !== (i === right.length - 1)) return leftIsFile ? -1 : 1;
    return compareText(left[i] as string, right[i] as string);
  }
  return left.length - right.length;
}

const ordered = (entries: Array<[string, string]>, owners: string): KernelSource => ({
  files: new Map(entries.sort(([a], [b]) => walkOrder(a, b)).map(([name, text]) => [name, text.replace(/\r\n?/gu, "\n")])),
  owners,
});

export function readKernelFromDisk(root: string): KernelSource {
  let entries: Array<[string, string]>;
  try {
    entries = readdirSync(path.join(root, "Kernel"), { recursive: true, withFileTypes: true })
      .filter((entry) => entry.isFile() && entry.name.endsWith(".lean"))
      .map((entry) => {
        const file = path.join(entry.parentPath, entry.name);
        return [path.relative(root, file).split(path.sep).join("/"), readFileSync(file, "utf8")];
      });
  } catch (error: unknown) {
    throw new InputError(`cannot read ${path.join(root, "Kernel")}: ${error instanceof Error ? error.message : String(error)}`);
  }
  if (entries.length === 0) throw new InputError(`no Lean files under ${path.join(root, "Kernel")}`);
  let owners: string;
  try {
    owners = readFileSync(path.join(root, ownersPath), "utf8");
  } catch (error: unknown) {
    throw new InputError(`cannot read ${path.join(root, ownersPath)}: ${error instanceof Error ? error.message : String(error)}`);
  }
  return ordered(entries, owners);
}

function git(root: string, args: ReadonlyArray<string>, input = ""): Buffer {
  const result = spawnSync("git", args, { cwd: root, input, maxBuffer: 1 << 30 });
  if (result.status !== 0) throw new InputError(`git ${args.join(" ")} failed: ${String(result.stderr ?? result.error).trim()}`);
  return result.stdout;
}

/** The `Kernel/` tree at a ref, read through one `git cat-file --batch` so nothing is written to disk. */
export function readKernelFromGit(root: string, ref: string): KernelSource {
  if (ref.startsWith("-")) throw new InputError(`not a git ref: ${ref}`);
  const listing = git(root, ["ls-tree", "-r", "-z", "--name-only", `${ref}^{commit}`, "--", "Kernel"]).toString("utf8");
  const names = listing.split("\0").filter((name) => name.endsWith(".lean"));
  if (names.length === 0) throw new InputError(`no Kernel/ Lean files at ${ref}`);
  const blobs = git(root, ["cat-file", "--batch"], [...names, ownersPath].map((name) => `${ref}:${name}\n`).join(""));
  const entries: Array<[string, string]> = [];
  let position = 0;
  for (const name of [...names, ownersPath]) {
    const lineEnd = blobs.indexOf(0x0a, position);
    const [, type, size] = blobs.toString("utf8", position, lineEnd).split(" ");
    if (type !== "blob") throw new InputError(`${ref}:${name} is not a file`);
    const start = lineEnd + 1;
    entries.push([name, blobs.toString("utf8", start, start + Number(size))]);
    position = start + Number(size) + 1;
  }
  const owners = entries.pop()?.[1] ?? "";
  return ordered(entries, owners);
}

export type Census = Readonly<{
  types: ReadonlyArray<TypeRow>;
  vacuity: ReadonlyArray<VacuityRow>;
  records: ReadonlyArray<RecordRow>;
  fanIn: ReadonlyArray<FanInRow>;
}>;

export function takeCensus(source: KernelSource): Census {
  let id = 0;
  const decls = [...source.files].flatMap(([file, text]) => parseDecls(file, text, () => id++));
  const model = buildModel(decls);
  const table = ownersTableEntries(source.owners);
  if (table.entries.length === 0 || table.findings.length > 0) throw new InputError(`unreadable owners table in ${ownersPath}: ${table.findings.join("; ")}`);
  const guarded = new Map(table.entries.map((entry) => [entry.type, entry.leanOwners] as const));
  return { types: typeRows(model, guarded), vacuity: vacuityRows(model), records: recordRows(model), fanIn: fanInRows(model) };
}

const pythonBoolean = (value: boolean): string => (value ? "True" : "False");
const groupList = (groups: ReadonlyMap<string, number>): string =>
  [...groups].sort(([a, x], [b, y]) => y - x || compareText(a, b)).map(([group, count]) => `${group}:${count}`).join(",");

function typeLine(r: TypeRow): string {
  const hub = (s: Summary): boolean => s.groups.size >= 3 && s.sites >= 10 && r.guarded === "-";
  const strict = r.strict;
  const broad = r.broad;
  const count = (s: Summary, bucket: string): number => s.buckets.get(bucket) ?? 0;
  return [
    r.type, r.kind, r.prop ? "Prop" : "Type", r.tier, r.owner, r.ownerGroup, r.guarded, pythonBoolean(r.specTable), r.nctors, r.nfields,
    strict.consumerFiles.size, strict.sites, strict.strong, strict.mentionFiles, strict.mentionSites, strict.weak,
    count(strict, "ctor"), count(strict, "unfold"), count(strict, "destr"), count(strict, "field"), count(strict, "leak"), groupList(strict.groups), pythonBoolean(hub(strict)),
    broad.consumerFiles.size, broad.sites, broad.strong, broad.mentionFiles, broad.mentionSites, broad.weak, groupList(broad.groups), pythonBoolean(hub(broad)),
  ].join("\t");
}

const typesHeader = [
  "type", "kind", "prop", "tier", "owner", "owner_group", "guarded", "spec_table", "nctors", "nfields",
  "strict_i_files", "strict_i_sites", "strict_i_strong", "strict_ii_files", "strict_ii_sites", "strict_ii_weak", "strict_ctor", "strict_unfold",
  "strict_destr", "strict_field", "strict_leak", "strict_groups", "strict_hub",
  "broad_i_files", "broad_i_sites", "broad_i_strong", "broad_ii_files", "broad_ii_sites", "broad_ii_weak", "broad_groups", "broad_hub",
].join("\t");
const vacuityHeader = ["component", "declaration", "kind", "file:line", "uses", "use_files", "vacuity_discharge_uses", "field_name_unique"].join("\t");
const obligationsHeader = [
  "record", "per-field axis (best vocabulary match)", "fields", "result-type instances", "enumerating decls (assign >=60% of fields)", "files", "groups", "defined at",
].join("\t");

const fanInHeader = ["producer", "fields", "records", "files"].join("\t");

export function formatCensus(census: Census): string {
  const vacuity = census.vacuity.map((r) => [r.component, r.declaration, r.kind, r.at, r.uses, r.useFiles, r.discharges, pythonBoolean(r.fieldNameUnique)].join("\t"));
  const records = census.records.map((r) => [r.record, r.axis, r.fields.length, r.instances, r.enumerators.length, r.files, r.groups, r.at].join("\t"));
  return [
    "# types", typesHeader, ...census.types.map(typeLine), "",
    "# vacuity", vacuityHeader, ...vacuity, "",
    "# obligations", obligationsHeader, ...records, "",
    "# fan-in", fanInHeader, ...census.fanIn.map((r) => [r.producer, r.fields.length, r.records, r.files].join("\t")), "",
  ].join("\n");
}

const arrow = (before: number, after: number): string => `${before}->${after} (${after >= before ? "+" : ""}${after - before})`;

/** Names present in `after` and not in `before`, sorted. */
const added = (before: ReadonlySet<string>, after: ReadonlySet<string>): string[] => [...after].filter((x) => !before.has(x)).sort(compareText);

const capped = (items: ReadonlyArray<string>, limit = 12): string =>
  items.length <= limit ? items.join(",") : `${items.slice(0, limit).join(",")},...+${items.length - limit}`;

type Delta = Readonly<{ lines: ReadonlyArray<string>; changed: number; newConsumers: number }>;

function groupChanges(before: ReadonlyMap<string, number>, after: ReadonlyMap<string, number>): string {
  const changes: string[] = [];
  for (const group of [...new Set([...before.keys(), ...after.keys()])].sort(compareText)) {
    const was = before.get(group) ?? 0;
    const now = after.get(group) ?? 0;
    if (was !== now) changes.push(`${group}:${was}->${now}`);
  }
  return changes.join(",");
}

function typesDelta(base: ReadonlyArray<TypeRow>, now: ReadonlyArray<TypeRow>): Delta {
  const before = new Map(base.map((r) => [r.type, r.strict]));
  const after = new Map(now.map((r) => [r.type, r.strict]));
  const empty: Summary = summarize([], "", true, []);
  const lines: string[] = [];
  let newConsumers = 0;
  for (const type of [...new Set([...before.keys(), ...after.keys()])].sort(compareText)) {
    const was = before.get(type) ?? empty;
    const is = after.get(type) ?? empty;
    const groups = groupChanges(was.groups, is.groups);
    const gained = added(was.consumerFiles, is.consumerFiles);
    const lost = added(is.consumerFiles, was.consumerFiles);
    if (was.sites === is.sites && gained.length === 0 && lost.length === 0 && groups === "") continue;
    if (is.sites > was.sites || gained.length > 0) newConsumers += 1;
    lines.push([type, arrow(was.sites, is.sites), arrow(was.consumerFiles.size, is.consumerFiles.size), groups, capped(gained), capped(lost)].join("\t"));
  }
  return { lines: lines.length === 0 ? [] : ["# types delta", "type\tstrict_i_sites\tstrict_i_files\tgroups\tnew_files\tgone_files", ...lines], changed: lines.length, newConsumers };
}

function vacuityDelta(base: ReadonlyArray<VacuityRow>, now: ReadonlyArray<VacuityRow>): Delta {
  const before = new Map(base.map((r) => [r.declaration, r]));
  const after = new Map(now.map((r) => [r.declaration, r]));
  const lines: string[] = [];
  for (const name of [...new Set([...before.keys(), ...after.keys()])].sort(compareText)) {
    const was = before.get(name);
    const is = after.get(name);
    const shown = (is ?? was) as VacuityRow;
    const counts = (r: VacuityRow): string => `${r.uses}\t${r.useFiles}\t${r.discharges}`;
    if (was === undefined || is === undefined) lines.push([is === undefined ? "removed" : "new", shown.component, name, counts(shown)].join("\t"));
    else if (counts(was) !== counts(is)) {
      lines.push(["changed", shown.component, name, `${was.uses}->${is.uses}`, `${was.useFiles}->${is.useFiles}`, `${was.discharges}->${is.discharges}`].join("\t"));
    }
  }
  return { lines: lines.length === 0 ? [] : ["# vacuity delta", "change\tcomponent\tdeclaration\tuses\tuse_files\tvacuity_discharge_uses", ...lines], changed: lines.length, newConsumers: 0 };
}

function obligationsDelta(base: ReadonlyArray<RecordRow>, now: ReadonlyArray<RecordRow>): Delta & { newFields: number } {
  const before = new Map(base.map((r) => [r.record, r]));
  const after = new Map(now.map((r) => [r.record, r]));
  const lines: string[] = [];
  let newFields = 0;
  for (const name of [...new Set([...before.keys(), ...after.keys()])].sort(compareText)) {
    const was = before.get(name);
    const is = after.get(name);
    const wasFields = new Set(was?.fields ?? []);
    const isFields = new Set(is?.fields ?? []);
    const wasEnumerators = new Set(was?.enumerators ?? []);
    const isEnumerators = new Set(is?.enumerators ?? []);
    const gained = added(wasFields, isFields);
    const lostFields = added(isFields, wasFields);
    const newEnumerators = added(wasEnumerators, isEnumerators);
    const goneEnumerators = added(isEnumerators, wasEnumerators);
    if (gained.length === 0 && lostFields.length === 0 && newEnumerators.length === 0 && goneEnumerators.length === 0) continue;
    newFields += gained.length;
    const status = was === undefined ? "new" : is === undefined ? "removed" : "changed";
    lines.push([name, status, capped(gained), capped(lostFields), arrow(wasEnumerators.size, isEnumerators.size), capped(newEnumerators), capped(goneEnumerators)].join("\t"));
  }
  const header = "record\tchange\tnew_fields\tgone_fields\tenumerating_decls\tnew_enumerating\tgone_enumerating";
  return { lines: lines.length === 0 ? [] : ["# obligations delta", header, ...lines], changed: lines.length, newConsumers: 0, newFields };
}

function fanInDelta(base: ReadonlyArray<FanInRow>, now: ReadonlyArray<FanInRow>): Delta {
  const before = new Map(base.map((r) => [r.producer, r]));
  const after = new Map(now.map((r) => [r.producer, r]));
  const none = (producer: string): FanInRow => ({ producer, fields: [], records: 0, files: 0 });
  const lines: string[] = [];
  for (const producer of [...new Set([...before.keys(), ...after.keys()])].sort(compareText)) {
    const was = before.get(producer) ?? none(producer);
    const is = after.get(producer) ?? none(producer);
    const gained = added(new Set(was.fields), new Set(is.fields));
    const lost = added(new Set(is.fields), new Set(was.fields));
    if (gained.length === 0 && lost.length === 0) continue;
    lines.push([producer, arrow(was.fields.length, is.fields.length), arrow(was.records, is.records), arrow(was.files, is.files), capped(gained), capped(lost)].join("\t"));
  }
  const header = "producer\tfields\trecords\tfiles\tnew_fields\tgone_fields";
  return { lines: lines.length === 0 ? [] : ["# fan-in delta", header, ...lines], changed: lines.length, newConsumers: 0 };
}

/** The differences between two censuses and the summary line a design spike reads first. */
export function formatDelta(base: Census, now: Census): string {
  const types = typesDelta(base.types, now.types);
  const vacuity = vacuityDelta(base.vacuity, now.vacuity);
  const obligations = obligationsDelta(base.records, now.records);
  const fanIn = fanInDelta(base.fanIn, now.fanIn);
  const summary = `hub-census: ${types.newConsumers} types with new strict (i) consumers outside their owner family, ${obligations.newFields} new obligation fields, ${vacuity.changed} vacuity facts changed, ${fanIn.changed} producers with changed fan-in`;
  return [...[types, vacuity, obligations, fanIn].flatMap((delta) => (delta.lines.length === 0 ? [] : [...delta.lines, ""])), summary, ""].join("\n");
}

function onlyTypes(census: Census, selected: ReadonlySet<string> | undefined): Census {
  if (selected === undefined) return census;
  const wanted = (r: TypeRow): boolean => selected.has(r.type) || selected.has(withoutKernel(r.type)) || selected.has(lastComponent(r.type));
  return { ...census, types: census.types.filter(wanted) };
}

function parseOptions(argv: ReadonlyArray<string>): { base?: string; types?: string; root?: string } | string {
  try {
    return parseArgs({
      args: [...argv],
      options: { base: { type: "string" }, types: { type: "string" }, root: { type: "string" } },
      allowPositionals: false,
    }).values;
  } catch (error: unknown) {
    return error instanceof Error ? error.message : String(error);
  }
}

/** Runs the tool; returns the process exit status. */
export function main(argv: ReadonlyArray<string>, write: (text: string) => void, complain: (text: string) => void): number {
  const options = parseOptions(argv);
  if (typeof options === "string") {
    complain(`hub-census: ${options}\n`);
    return 2;
  }
  const root = path.resolve(options.root ?? projectRoot);
  const selected = options.types === undefined ? undefined : new Set(options.types.split(",").map((name) => name.trim()).filter((name) => name !== ""));
  try {
    const now = onlyTypes(takeCensus(readKernelFromDisk(root)), selected);
    const output = options.base === undefined ? formatCensus(now) : formatDelta(onlyTypes(takeCensus(readKernelFromGit(root, options.base)), selected), now);
    write(output);
    return 0;
  } catch (error: unknown) {
    if (!(error instanceof InputError)) throw error;
    complain(`hub-census: ${error.message}\n`);
    return 1;
  }
}

const invokedPath = process.argv[1];
if (invokedPath !== undefined && path.resolve(invokedPath) === fileURLToPath(import.meta.url)) {
  process.exitCode = main(process.argv.slice(2), (text) => process.stdout.write(text), (text) => process.stderr.write(text));
}
