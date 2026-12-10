/**
 * The conformance risk register's completeness against the shape ledger: every `gap` and `excluded` ledger row
 * resolves to one disposition the register declares (its Ledger dispositions section), and the register's Inventory is
 * this module's rendering of the ledger. `node scripts/shape-ledger-register.ts --write` rewrites the inventory;
 * `scripts/shape-ledger-register.test.ts` checks both in the fast suite.
 *
 * A row names its family by a stable key in its current reason (`[R-N3]`), never by the register row's wording: the
 * quoted names the rows first carried had already drifted from the register's Feature cells before this guard existed.
 */
import { readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { repositoryRoot } from "./kernel-guard-scan.ts";
import { currentReason, exclusionClasses, exclusionClassOf, ledgerFiles, loadLedger, verdicts, type Row } from "./shape-ledger.ts";

export const registerFile = "docs/kernel/CONFORMANCE-RISK-REGISTER.md";

const familyTables = ["Out", "Verdicts"] as const;
type FamilyTable = (typeof familyTables)[number];
const dispositionsHeading = "Ledger dispositions";
const keyText = "R-[0-9A-Z]{2}";
const keyShape = new RegExp(`^${keyText}$`, "u");
const keyLead = new RegExp(String.raw`^(${keyText})\b`, "u");
const keyCitation = new RegExp(String.raw`\[(${keyText})\]`, "gu");

export type Family = Readonly<{ key: string; table: FamilyTable; line: number }>;
/** How the rows a selector (`gap C`, `gap *`, `excluded cmmn`) picks resolve. */
export type Disposition = Readonly<{ kind: "per row" | "stage" | "outside"; line: number } | { kind: "family"; key: string; line: number }>;
export type Register = Readonly<{
  /** Every Out and Verdicts row by key, in the register's order. */
  families: ReadonlyMap<string, Family>;
  dispositions: ReadonlyMap<string, Disposition>;
  findings: readonly string[];
}>;

/** The register's keyed rows and its disposition table, and the findings of their shape. */
export function parseRegister(text: string): Register {
  const findings: string[] = [];
  const families = new Map<string, Family>();
  const dispositions = new Map<string, Disposition>();
  const lines = text.split("\n");
  let section = "";
  lines.forEach((line, index) => {
    const number = index + 1;
    const heading = /^## (.*)$/u.exec(line)?.[1];
    if (heading !== undefined) { section = heading; return; }
    // A table's header is its first line; every later line but the separator is a row.
    if (!line.startsWith("|") || /^\|[\s:|-]+\|$/u.test(line) || !(lines[index - 1] ?? "").startsWith("|")) return;
    const first = /^\|\s*([^|]*?)\s*\|/u.exec(line)?.[1] ?? "";
    const table = familyTables.find((t) => t === section);
    if (table !== undefined) {
      if (!keyShape.test(first)) { findings.push(`${registerFile}:${number}: a row of the ${table} table without a key (R-…) in its first cell`); return; }
      const held = families.get(first);
      if (held !== undefined) { findings.push(`${registerFile}:${number}: key ${first} is held twice (first at line ${held.line})`); return; }
      families.set(first, { key: first, table, line: number });
    } else if (section === dispositionsHeading) {
      const [verdict = "", scope = ""] = [...first.matchAll(/`([^`]+)`/gu)].map(([, token]) => token ?? "");
      const selector = `${verdict} ${scope}`;
      const cell = /^\|[^|]*\|\s*(.*?)\s*\|\s*$/u.exec(line)?.[1] ?? "";
      const key = keyLead.exec(cell)?.[1];
      const kind = (["per row", "stage", "outside"] as const).find((k) => cell.startsWith(k));
      const disposition: Disposition | null = key !== undefined ? { kind: "family", key, line: number } : kind !== undefined ? { kind, line: number } : null;
      const allowed = verdict === "gap" ? ["per row", "stage"] : ["per row", "outside", "family"];
      if (dispositions.has(selector)) findings.push(`${registerFile}:${number}: the disposition of ${selector} is declared twice`);
      else if (verdict !== "gap" && verdict !== "excluded") findings.push(`${registerFile}:${number}: ${verdict || "a row"} is no gap or excluded selector`);
      else if (disposition === null || !allowed.includes(disposition.kind)) {
        findings.push(`${registerFile}:${number}: a ${verdict} row's disposition is ${verdict === "gap" ? "per row or stage" : "per row, outside or a key"}, not ${cell.split(/[:;]/u)[0]}`);
      } else if (verdict === "excluded" && !(exclusionClasses as readonly string[]).includes(scope)) {
        findings.push(`${registerFile}:${number}: ${scope} is no exclusion class of the ledger's closed list`);
      } else dispositions.set(selector, disposition);
    }
  });
  for (const [selector, disposition] of dispositions) {
    if (disposition.kind === "family" && !families.has(disposition.key)) {
      findings.push(`${registerFile}:${disposition.line}: the disposition of ${selector} names ${disposition.key}, which the register does not hold`);
    }
  }
  for (const klass of exclusionClasses) if (!dispositions.has(`excluded ${klass}`)) findings.push(`${registerFile}: excluded ${klass} rows have no disposition`);
  if (!dispositions.has("gap *")) findings.push(`${registerFile}: gap rows of an unlisted stage (gap *) have no disposition`);
  return { families, dispositions, findings };
}

/** The family keys a row's current reason cites, in order, each once. */
export const citedKeys = (row: Row): string[] =>
  [...new Set([...currentReason(row.reason).matchAll(keyCitation)].map(([, key]) => key ?? ""))];

export type Resolution = Readonly<
  { kind: "Verdicts"; keys: readonly string[] } | { kind: "Out"; key: string } | { kind: "outside"; scope: string } | { kind: "stage"; scope: string }
>;

/**
 * Each `gap` and `excluded` row's disposition: the families it cites, else its selector's disposition (a gap's stage,
 * else `gap *`; an exclusion's class). One row has one disposition: several Verdicts rows (an item two features read),
 * one Out row, a class outside conformance or its stage, never two of these. Every row's cited keys must exist.
 */
export function resolveRows(rows: readonly Row[], register: Register): { resolutions: Map<Row, Resolution>; findings: string[] } {
  const findings: string[] = [];
  const resolutions = new Map<Row, Resolution>();
  for (const row of rows) {
    const at = `${row.file}:${row.line} ${row.key}`;
    const cited = citedKeys(row);
    const unknown = cited.filter((key) => !register.families.has(key));
    for (const key of unknown) findings.push(`${at}: cites ${key}, which the register does not hold`);
    if ((row.verdict !== "gap" && row.verdict !== "excluded") || unknown.length > 0) continue;
    const out = cited.filter((key) => register.families.get(key)?.table === "Out");
    if (out.length > 0 && row.verdict === "gap") { findings.push(`${at}: a gap is in the goal, so it cites no Out row (${out.join(", ")})`); continue; }
    if (out.length > 0 && cited.length > 1) {
      findings.push(`${at}: cites the Out row ${out[0]} beside ${cited.filter((k) => k !== out[0]).join(", ")}; an Out row is the row's only family`);
      continue;
    }
    // An exclusion without a class of the closed list is the row check's finding (shape-ledger.ts, check (a)).
    const scope = row.verdict === "gap" ? row.stage : exclusionClassOf(row.reason);
    if (scope === null) continue;
    const disposition = register.dispositions.get(`${row.verdict} ${scope}`) ?? (row.verdict === "gap" ? register.dispositions.get("gap *") : undefined);
    if (disposition === undefined) continue;
    const ofKeys = (keys: readonly string[]): Resolution =>
      register.families.get(keys[0] ?? "")?.table === "Out" ? { kind: "Out", key: keys[0] ?? "" } : { kind: "Verdicts", keys };
    switch (disposition.kind) {
      case "per row":
        if (cited.length > 0) resolutions.set(row, ofKeys(cited));
        else findings.push(`${at}: resolves to no register disposition: ${row.verdict === "gap" ? `a gap of stage ${scope} cites its Verdicts rows` : `an excluded row of class ${scope} cites its Verdicts or Out row`} by [R-…]`);
        break;
      case "stage":
        resolutions.set(row, cited.length > 0 ? ofKeys(cited) : { kind: "stage", scope });
        break;
      case "outside":
        if (cited.length > 0) findings.push(`${at}: class ${scope} is outside conformance, but the row cites ${cited.join(", ")}`);
        else resolutions.set(row, { kind: "outside", scope });
        break;
      case "family":
        if (cited.some((key) => key !== disposition.key)) findings.push(`${at}: class ${scope} resolves to ${disposition.key}, but the row cites ${cited.join(", ")}`);
        else resolutions.set(row, ofKeys([disposition.key]));
        break;
    }
  }
  return { resolutions, findings };
}

const familiesOf = (resolution: Resolution | undefined): readonly string[] =>
  resolution === undefined ? [] : resolution.kind === "Verdicts" ? resolution.keys : resolution.kind === "Out" ? [resolution.key] : [];

/** Verdicts rows that no ledger row resolves to or cites. */
export function uncitedFamilies(rows: readonly Row[], register: Register): string[] {
  const { resolutions } = resolveRows(rows, register);
  const reached = new Set(rows.flatMap((row) => [...familiesOf(resolutions.get(row)), ...citedKeys(row)]));
  return [...register.families.values()].filter((f) => f.table === "Verdicts" && !reached.has(f.key)).map((f) => f.key);
}

const count = (n: number): string => n.toLocaleString("en-US");

/** The register's inventory: the ledger's rows per denominator and verdict, and each disposition's rows. */
export function renderInventory(rows: readonly Row[], register: Register): string {
  const { resolutions } = resolveRows(rows, register);
  const out: string[] = [];
  const header = ["Denominator", "Rows", ...verdicts];
  out.push(`| ${header.join(" | ")} |`, `|---|${header.slice(1).map(() => "---:").join("|")}|`);
  const tally = (selected: readonly Row[], label: string): void => {
    out.push(`| ${label} | ${count(selected.length)} | ${verdicts.map((v) => count(selected.filter((r) => r.verdict === v).length)).join(" | ")} |`);
  };
  for (const denominator of Object.keys(ledgerFiles)) tally(rows.filter((r) => r.denominator === denominator), denominator);
  tally(rows, "all");
  const open = rows.filter((r) => r.verdict === "gap" || r.verdict === "excluded");
  const ofKind = (kind: Resolution["kind"]): number => open.filter((r) => resolutions.get(r)?.kind === kind).length;
  out.push("", `Of the ${count(open.filter((r) => r.verdict === "gap").length)} \`gap\` and ${count(open.filter((r) => r.verdict === "excluded").length)} \`excluded\` rows, ${count(ofKind("Verdicts"))} resolve to Verdicts rows, ${count(ofKind("Out"))} to Out rows, ${count(ofKind("outside"))} to classes outside conformance and ${count(ofKind("stage"))} to their stage; ${count(open.length - resolutions.size)} resolve to none. A row citing several Verdicts rows counts under each below; "other" counts the \`mapped\` and \`derived\` rows that cite the row.`, "");
  out.push("| Disposition | gap | excluded | other |", "|---|---:|---:|---:|");
  const line = (label: string, matches: (row: Row) => boolean, others: number | null): void => {
    const hit = open.filter(matches);
    out.push(`| ${label} | ${count(hit.filter((r) => r.verdict === "gap").length)} | ${count(hit.filter((r) => r.verdict === "excluded").length)} | ${others === null ? "-" : count(others)} |`);
  };
  for (const family of register.families.values()) {
    const others = rows.filter((r) => r.verdict !== "gap" && r.verdict !== "excluded" && citedKeys(r).includes(family.key)).length;
    line(`${family.table} ${family.key}`, (r) => familiesOf(resolutions.get(r)).includes(family.key), others);
  }
  for (const [selector, disposition] of register.dispositions) {
    if (disposition.kind !== "outside") continue;
    const scope = selector.split(" ")[1] ?? "";
    line(`outside: \`${scope}\``, (r) => { const res = resolutions.get(r); return res?.kind === "outside" && res.scope === scope; }, null);
  }
  const stages = [...new Set([...resolutions.values()].flatMap((res) => (res.kind === "stage" ? [res.scope] : [])))].sort();
  for (const stage of stages) line(`stage ${stage}`, (r) => { const res = resolutions.get(r); return res?.kind === "stage" && res.scope === stage; }, null);
  const uncited = uncitedFamilies(rows, register);
  out.push("", `Verdicts rows no ledger row cites: ${uncited.length === 0 ? "none" : uncited.join(", ")}.`);
  return out.join("\n");
}

const begin = "<!-- generated by scripts/shape-ledger-register.ts; run it with --write after a ledger or register change -->";
const end = "<!-- end of the generated inventory -->";

/** Where the generated text lies: from the line after the begin marker to the end marker's line, or null. */
function inventorySpan(text: string): { from: number; to: number } | null {
  const start = text.indexOf(`${begin}\n`);
  const stop = start < 0 ? -1 : text.indexOf(`${end}`, start);
  return start < 0 || stop < 0 ? null : { from: start + begin.length + 1, to: stop };
}

/** The generated text between the register's inventory markers, or null without them. */
export function inventoryBlock(text: string): string | null {
  const span = inventorySpan(text);
  return span === null ? null : text.slice(span.from, span.to).replace(/\n$/u, "");
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const file = path.join(repositoryRoot, registerFile);
  const text = readFileSync(file, "utf8");
  const register = parseRegister(text);
  const { rows } = loadLedger();
  const findings = [...register.findings, ...resolveRows(rows, register).findings];
  const rendered = renderInventory(rows, register);
  const span = inventorySpan(text);
  if (span === null) findings.push(`${registerFile}: no inventory markers (${begin} … ${end})`);
  else if (process.argv.includes("--write")) writeFileSync(file, `${text.slice(0, span.from)}${rendered}\n${text.slice(span.to)}`);
  else if (inventoryBlock(text) !== rendered) findings.push(`${registerFile}: the inventory is not the generator's output; run node scripts/shape-ledger-register.ts --write`);
  for (const finding of findings) console.error(finding);
  if (findings.length > 0) process.exitCode = 1;
}
