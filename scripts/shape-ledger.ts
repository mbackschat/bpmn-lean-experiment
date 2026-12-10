/**
 * The shape completeness ledger's contract checks (`docs/shape-ledger/README.md`): each function returns findings,
 * one line each, and an empty list when the ledger keeps its contract. `scripts/shape-ledger.test.ts` runs them in the
 * fast suite, and seeds a violation of each to show it turns red.
 */
import { existsSync, readFileSync, readdirSync, statSync } from "node:fs";
import path from "node:path";

import { leanDeclarations, repositoryRoot, tokenizeLean } from "./kernel-guard-scan.ts";
import type { Item } from "./shape-ledger-extract.ts";

export const ledgerDirectory = "docs/shape-ledger";

/** Each denominator's file, in the order the README lists them. */
export const ledgerFiles = {
  d1: "d1-parse.tsv", d2: "d2-state.tsv", d3: "d3-jobs.tsv", d4: "d4-api.tsv", d4q: "d4q-queries.tsv",
  d4s: "d4s-statistics.tsv", d5: "d5-xsd.tsv",
} as const;
export type Denominator = keyof typeof ledgerFiles;
const isDenominator = (d: string): d is Denominator => Object.hasOwn(ledgerFiles, d);

export const columns = ["denominator", "key", "verdict", "stage", "target", "fixture", "reason", "evidence"] as const;
export const verdicts = ["mapped", "derived", "excluded", "gap"] as const;
export const exclusionClasses = [
  "history", "identity-admin", "batch-admin", "metrics", "deployment-admin", "cmmn", "definition-suspension", "engine-config",
  "implementation-detail", "reflection-unreachable", "outside-conformance", "product-exclusion", "register-classified",
  "optional-integration",
] as const;

export type Row = Readonly<{
  file: string; line: number; denominator: string; key: string; verdict: string; stage: string; target: string;
  fixture: string; reason: string; evidence: string;
}>;

/** A ledger file's rows, and the findings of its shape: header, cell count, denominator, key order and uniqueness. */
export function parseLedgerFile(file: string, denominator: Denominator, text: string): { rows: Row[]; findings: string[] } {
  const findings: string[] = [];
  const lines = text.split("\n");
  if (lines.at(-1) === "") lines.pop();
  if (lines[0] !== columns.join("\t")) findings.push(`${file}:1: header is not ${columns.join(" ")}`);
  const rows: Row[] = [];
  lines.slice(1).forEach((text, index) => {
    const line = index + 2;
    const cells = text.split("\t");
    const [d = "", key = "", verdict = "", stage = "", target = "", fixture = "", reason = "", evidence = ""] = cells;
    if (cells.length !== columns.length) findings.push(`${file}:${line}: ${cells.length} cells, the contract has ${columns.length}`);
    if (d !== denominator) findings.push(`${file}:${line}: denominator ${d} in the ${denominator} file`);
    if (cells.some((cell) => cell.trim() === "")) findings.push(`${file}:${line}: an empty cell (write - for none)`);
    const previous = rows.at(-1);
    if (previous !== undefined && !(previous.key < key)) findings.push(`${file}:${line}: key ${key} is not after ${previous.key}`);
    rows.push({ file, line, denominator: d, key, verdict, stage, target, fixture, reason, evidence });
  });
  return { rows, findings };
}

export function loadLedger(root: string = repositoryRoot): { rows: Row[]; findings: string[] } {
  const directory = path.join(root, ledgerDirectory);
  const expected = new Set<string>([...Object.values(ledgerFiles), "README.md", "pending-register-entries.tsv"]);
  const findings = readdirSync(directory).filter((f) => !expected.has(f)).map((f) => `${ledgerDirectory}/${f}: not a ledger file`);
  const rows: Row[] = [];
  for (const [denominator, file] of Object.entries(ledgerFiles)) {
    if (!isDenominator(denominator)) continue;
    const parsed = parseLedgerFile(`${ledgerDirectory}/${file}`, denominator, readFileSync(path.join(directory, file), "utf8"));
    rows.push(...parsed.rows);
    findings.push(...parsed.findings);
  }
  return { rows, findings };
}

/** The stage identifiers of PLAN's stage table (the first word of each row's first cell). */
export function planStages(plan: string): Set<string> {
  return stageColumn(plan, "Mechanism tracks, then rows");
}

/** The stage identifiers of PLAN's landed stages table: a landed stage owes nothing, so a gap or a deferred mark that
still names one is a promise no plan carries. */
export function landedStages(plan: string): Set<string> {
  return stageColumn(plan, "Landed stages");
}

function stageColumn(plan: string, heading: string): Set<string> {
  const section = plan.split(/^## /mu).find((s) => s.startsWith(heading)) ?? "";
  const stages = new Set<string>();
  for (const line of section.split("\n")) {
    const first = /^\| ([^|\s]+)[^|]*\|/u.exec(line)?.[1];
    if (first !== undefined && first !== "Stage" && !first.startsWith("-")) stages.add(first);
  }
  return stages;
}

/** Register entry identifiers, from the register's `### CIB-…` headings. */
export function registerIds(register: string): Set<string> {
  return new Set([...register.matchAll(/^### (CIB-[A-Z]+-\d{4})\b/gmu)].flatMap(([, id]) => (id === undefined ? [] : [id])));
}

/** The rule identifiers the README's decision table lists (`| D01 | …`). */
export function readmeRules(readme: string): Set<string> {
  return new Set([...readme.matchAll(/^\| (D\d{2}b?) \|/gmu)].flatMap(([, id]) => (id === undefined ? [] : [id])));
}

/** The tags of register entries owed by a later stage, from `pending-register-entries.tsv`'s first column. */
export function pendingTags(tsv: string): Set<string> {
  return new Set(tsv.split("\n").slice(1).filter((l) => l !== "").map((l) => l.split("\t")[0] ?? ""));
}

const subsetPrefix = /^subset=(?:exec|desc|nocib)(?:; |$)/u;
const withoutSubset = (reason: string): string => reason.replace(subsetPrefix, "");
/** The current classification: a reason's text before the history it keeps under "Prior classification". */
export const currentReason = (reason: string): string => withoutSubset(reason).split("Prior classification")[0] ?? "";

/** The exclusion class a reason starts with (`<class>:` or `<class> [Dnn]:`), or null. */
export function exclusionClassOf(reason: string): string | null {
  const head = /^([a-z-]+)(?: \[D\d{2}b?\])?:/u.exec(withoutSubset(reason))?.[1];
  return head !== undefined && (exclusionClasses as readonly string[]).includes(head) ? head : null;
}

export type RowContext = Readonly<{
  stages: ReadonlySet<string>; landedStages: ReadonlySet<string>; registerIds: ReadonlySet<string>; pendingTags: ReadonlySet<string>;
  rules: ReadonlySet<string>;
}>;

/** Check (a): verdicts, stages, exclusion classes, register and rule citations, the d2 fixture cell, the d5 subset, no open scope question. */
export function rowFindings(rows: readonly Row[], ctx: RowContext): string[] {
  const findings: string[] = [];
  const cited = new Set<string>();
  for (const row of rows) {
    const at = `${row.file}:${row.line} ${row.key}`;
    if (!(verdicts as readonly string[]).includes(row.verdict)) findings.push(`${at}: verdict ${row.verdict} is not one of ${verdicts.join(", ")}`);
    if (row.verdict === "gap" ? !ctx.stages.has(row.stage) : row.stage !== "-") {
      findings.push(`${at}: stage ${row.stage} ${row.verdict === "gap" ? "is not a stage of PLAN's stage table" : "on a row that is no gap"}`);
    }
    if (row.verdict === "gap" && ctx.landedStages.has(row.stage)) findings.push(`${at}: stage ${row.stage} has landed, so no gap may name it`);
    if ((row.verdict === "mapped" || row.verdict === "derived") && row.target === "-") findings.push(`${at}: ${row.verdict} without a target`);
    if (row.denominator === "d2" && (row.verdict === "mapped" || row.verdict === "derived") && row.fixture === "-") {
      findings.push(`${at}: runtime state ${row.verdict} without a fixture cell`);
    }
    if (row.denominator === "d5" && !subsetPrefix.test(row.reason)) findings.push(`${at}: a d5 reason starts with its subset (subset=exec, desc or nocib)`);
    // An owner-parked question reads `SCOPE O-S-n (owner-parked, …)`; a CIB name such as `TRANSITION_CREATE_SCOPE:` is no mark.
    if (/(?<![\w-])SCOPE:/u.test(currentReason(row.reason))) findings.push(`${at}: an open scope question (SCOPE:), which the root decides before it lands`);
    const klass = exclusionClassOf(row.reason);
    if (row.verdict === "excluded" && klass === null) findings.push(`${at}: excluded without a class of the closed list`);
    if (row.verdict === "excluded" && klass === "register-classified") {
      const pending = /register-entry-pending (\S+)/u.exec(row.reason)?.[1];
      if (pending !== undefined) {
        cited.add(pending);
        if (!ctx.pendingTags.has(pending)) findings.push(`${at}: pending register entry ${pending} is not listed in pending-register-entries.tsv`);
      } else if (![...currentReason(row.reason).matchAll(/CIB-[A-Z]+-\d{4}/gu)].some(([id]) => ctx.registerIds.has(id))) {
        findings.push(`${at}: register-classified without a register entry it cites`);
      }
    }
    for (const [id] of `${row.target} ${row.reason}`.matchAll(/CIB-[A-Z]+-\d{4}/gu)) {
      if (!ctx.registerIds.has(id)) findings.push(`${at}: cites ${id}, which the register does not hold`);
    }
    for (const [, id] of row.reason.matchAll(/\[(D\d{2}b?)\]/gu)) {
      if (id !== undefined && !ctx.rules.has(id)) findings.push(`${at}: cites rule ${id}, which the README's rule table does not list`);
    }
  }
  for (const tag of ctx.pendingTags) if (!cited.has(tag)) findings.push(`pending register entry ${tag}: no row cites it`);
  return findings;
}

/** What target resolution reads of the repository, so a test can replace a file's text with a refactored one. */
export type RepositoryView = Readonly<{
  read: (file: string) => string | null;
  /** Files of `Kernel/`, `packages/` and `platform/` named `name`. */
  filesNamed: (name: string) => readonly string[];
  /** Whether a refusal code occurs in the kernel or the packages' sources. */
  refusalCodeExists: (code: string) => boolean;
}>;

const sourceDirectories = ["Kernel", "packages", "platform"];
const skippedDirectories = new Set(["node_modules", ".lake", "dist", "build"]);

function sourceFiles(root: string, directory: string, out: string[] = []): string[] {
  for (const entry of readdirSync(path.join(root, directory), { withFileTypes: true })) {
    const relative = `${directory}/${entry.name}`;
    if (entry.isDirectory()) { if (!skippedDirectories.has(entry.name)) sourceFiles(root, relative, out); }
    else if (/\.(?:lean|ts)$/u.test(entry.name)) out.push(relative);
  }
  return out;
}

export function repositoryView(root: string = repositoryRoot): RepositoryView {
  const texts = new Map<string, string | null>();
  const read = (file: string): string | null => {
    if (!texts.has(file)) {
      const full = path.join(root, file);
      texts.set(file, existsSync(full) && statSync(full).isFile() ? readFileSync(full, "utf8") : null);
    }
    return texts.get(file) ?? null;
  };
  let index: Map<string, string[]> | null = null;
  let corpus: string | null = null;
  const sources = (): Map<string, string[]> => {
    if (index === null) {
      index = new Map();
      for (const file of sourceDirectories.flatMap((d) => sourceFiles(root, d))) {
        const name = path.basename(file);
        index.set(name, [...(index.get(name) ?? []), file]);
      }
    }
    return index;
  };
  return {
    read,
    filesNamed: (name) => sources().get(name) ?? [],
    refusalCodeExists: (code) => {
      corpus ??= [...sources().values()].flat().filter((f) => f.startsWith("Kernel/") || f.startsWith("packages/"))
        .map((f) => read(f) ?? "").join("\n");
      return corpus.includes(code);
    },
  };
}

const PATH_ROOTS = ["Kernel", "platform", "packages", "runners", "contracts", "scripts", "profiles", "scenarios"];
const pathClaim = new RegExp(String.raw`(?<![\w/])((?:${PATH_ROOTS.join("|")})/[\w./-]*?\.(?:lean|ts|tsx|json|mjs))(?::(\d+))?`, "gu");
const bareClaim = /(?<![\w/.-])([A-Za-z][\w-]*\.(?:lean|ts))(?::(\d+))?/gu;
const symbolAfter = /\s+\(?([A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*)/uy;
const notSymbols = new Set(["and", "or", "the", "of", "then", "per", "with", "from", "under", "a", "an", "plus", "via", "row", "as",
  "in", "on", "for", "to", "when", "is", "its", "if", "not", "every", "each", "one", "derived", "refused", "marks"]);

type Claim = Readonly<{ path: string | null; bare: string; symbol: string | null; line: number | null }>;

/** The (file, symbol, line) claims a target text makes: each repository path, and the dotted name right after it. */
function claimsOf(target: string, view: RepositoryView): Claim[] {
  const claims: Claim[] = [];
  const spans: [number, number][] = [];
  const symbolAt = (end: number): string | null => {
    symbolAfter.lastIndex = end;
    const symbol = symbolAfter.exec(target)?.[1];
    return symbol !== undefined && !notSymbols.has(symbol) ? symbol : null;
  };
  for (const m of target.matchAll(pathClaim)) {
    const start = m.index;
    const end = start + m[0].length;
    spans.push([start, end]);
    claims.push({ path: m[1] ?? null, bare: m[0], symbol: symbolAt(end), line: m[2] === undefined ? null : Number(m[2]) });
  }
  for (const m of target.matchAll(bareClaim)) {
    const start = m.index;
    if (spans.some(([a, b]) => a <= start && start < b)) continue;
    const named = view.filesNamed(m[1] ?? "");
    claims.push({ path: named.length === 1 ? (named[0] ?? null) : null, bare: m[1] ?? "", symbol: symbolAt(start + m[0].length),
      line: m[2] === undefined ? null : Number(m[2]) });
  }
  return claims;
}

const hasWord = (text: string, word: string): boolean => new RegExp(String.raw`(?<![\w])${word.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&")}(?![\w])`, "u").test(text);

/**
 * Check (b): every mapped or derived target names an existing repository file under a root the contract allows, and
 * the symbol after a path resolves there: in a Lean file its leading components are a declaration the declaration
 * scan finds (`A`, `A.B` or `A.B.C` of `A.B.C`, namespace prefixes ignored) and its last component occurs in the
 * file; in another file its first and last components occur. A `refused: <code>` target names a code the sources hold.
 */
export function targetFindings(rows: readonly Row[], view: RepositoryView): string[] {
  const declared = new Map<string, Set<string>>();
  const declarationsOf = (file: string, text: string): Set<string> => {
    let names = declared.get(file);
    if (names === undefined) {
      names = new Set();
      for (const d of leanDeclarations(tokenizeLean(text).tokens)) {
        const parts = d.qualified.split(".");
        for (let i = 0; i < parts.length; i++) names.add(parts.slice(i).join("."));
      }
      declared.set(file, names);
    }
    return names;
  };
  const findings: string[] = [];
  for (const row of rows) {
    if (row.verdict !== "mapped" && row.verdict !== "derived") continue;
    const at = `${row.file}:${row.line} ${row.key}`;
    const target = row.target.replace(/^derived: /u, "");
    const refused = /^refused: ([a-z]\w*(?:\.\w+)+)/u.exec(target)?.[1];
    if (refused !== undefined && !view.refusalCodeExists(refused)) findings.push(`${at}: refusal code ${refused} occurs in no source`);
    const later = /\bstage (S|J|H[1-3]|P[1-3]|K\d\w*)\b/u.exec(target)?.[1];
    if (later !== undefined) findings.push(`${at}: the target names a holder stage ${later} must build`);
    const claims = claimsOf(target, view);
    if (claims.length === 0 && refused === undefined) findings.push(`${at}: the target names no repository path`);
    for (const claim of claims) {
      if (claim.path === null) { findings.push(`${at}: ${claim.bare} names no single repository file`); continue; }
      const text = view.read(claim.path);
      if (text === null) { findings.push(`${at}: ${claim.path} does not exist`); continue; }
      if (claim.line !== null && claim.line > text.split("\n").length) findings.push(`${at}: ${claim.path}:${claim.line} is past its end`);
      if (claim.symbol === null) continue;
      const parts = claim.symbol.replace(/^Kernel\./u, "").split(".");
      const last = parts.at(-1) ?? "";
      if (claim.path.endsWith(".lean")) {
        const names = declarationsOf(claim.path, text);
        const prefixes = parts.map((_, i) => parts.slice(0, i + 1).join("."));
        if (!prefixes.some((p) => names.has(p))) findings.push(`${at}: ${claim.symbol} is no declaration of ${claim.path}`);
        else if (!hasWord(text, last)) findings.push(`${at}: ${claim.symbol}: ${last} does not occur in ${claim.path}`);
      } else {
        const missing = [...new Set([parts[0] ?? "", last])].filter((p) => !hasWord(text, p));
        if (missing.length) findings.push(`${at}: ${claim.symbol}: ${missing.join(", ")} does not occur in ${claim.path}`);
      }
    }
  }
  return findings;
}

const fixturePath = new RegExp(String.raw`(?<![\w/.-])((?:${PATH_ROOTS.join("|")})/[\w./@-]*[\w-])`, "gu");

/** Check (c): every repository path a fixture cell names exists (a file or a directory). */
export function fixtureFindings(rows: readonly Row[], exists: (file: string) => boolean): string[] {
  return rows.flatMap((row) => [...row.fixture.matchAll(fixturePath)].flatMap(([, file]) =>
    file === undefined || exists(file) ? [] : [`${row.file}:${row.line} ${row.key}: fixture ${file} does not exist`]));
}

/** Check (d): the extracted key set equals the ledger's for one denominator, and the extraction's keys are unique. */
export function keyFindings(denominator: Denominator, extracted: readonly Item[], rows: readonly Row[]): string[] {
  const findings: string[] = [];
  const seen = new Map<string, string>();
  for (const item of extracted) {
    const first = seen.get(item.key);
    if (first !== undefined) findings.push(`${denominator}: the extraction keys ${item.key} twice (${first}, ${item.source})`);
    seen.set(item.key, item.source);
  }
  const ledger = new Set(rows.filter((r) => r.denominator === denominator).map((r) => r.key));
  for (const [key, source] of seen) if (!ledger.has(key)) findings.push(`${denominator}: ${key} (${source}) has no ledger row`);
  for (const key of ledger) if (!seen.has(key)) findings.push(`${denominator}: ledger row ${key} names no extracted item`);
  return findings;
}
