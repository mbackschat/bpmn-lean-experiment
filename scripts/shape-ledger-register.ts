/**
 * The conformance risk register's completeness against two denominators: every `gap`, `excluded` and refused `mapped`
 * ledger row, and every admission refusal code, resolves to one disposition the register declares (its Ledger
 * dispositions and Admission code dispositions sections), and the register's Inventory is this module's rendering of
 * both. Each Verdicts row's Placement cell leads with a tag naming the PLAN stages its work lies in (`[C+G]`), and PLAN's
 * stages C and G carry the keys tagged with them (before and after K5b), rendered here and compared both ways.
 * `node scripts/shape-ledger-register.ts --write` rewrites the inventory and PLAN's two key lists;
 * `scripts/shape-ledger-register.test.ts` checks all of them in the fast suite.
 *
 * A row names its family by a stable key in its current reason (`[R-N3]`), never by the register row's wording: the
 * quoted names the rows first carried had already drifted from the register's Feature cells before this guard existed.
 * The two denominators meet in the refused `mapped` rows: a refusal the kernel carries in a shape is an admission code,
 * which the code table resolves, while a refusal with no carried shape is the reader's (`reader.unknownProperty`), which
 * no admission code names, so its ledger row resolves it.
 */
import { readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { loadTree, repositoryRoot, type KernelTree } from "./kernel-guard-scan.ts";
import { admissionCodes, isAdmissionRegistry, readerCodes } from "./kernel-guards-refusal.ts";
import { currentReason, exclusionClasses, exclusionClassOf, ledgerFiles, loadLedger, verdicts, type Row } from "./shape-ledger.ts";

export const registerFile = "docs/kernel/CONFORMANCE-RISK-REGISTER.md";
export const planFile = "docs/PLAN.md";

const familyTables = ["Out", "Permanent classes", "Verdicts"] as const;
type FamilyTable = (typeof familyTables)[number];
const dispositionsHeading = "Ledger dispositions";
const codesHeading = "Admission code dispositions";
const keyText = "R-[0-9A-Z]{2}";
const keyShape = new RegExp(`^${keyText}$`, "u");
const keyLead = new RegExp(String.raw`^(${keyText})\b`, "u");
const keysLead = new RegExp(String.raw`^(${keyText}(?:,\s*${keyText})*)(?![\w-])`, "u");
const keyCitation = new RegExp(String.raw`\[(${keyText})\]`, "gu");
const codeSelector = /^[a-z][A-Za-z0-9]*(?:\.[A-Za-z0-9]+)*(?:\.\*)?$/u;
const codeToken = /[A-Za-z][\w-]*(?:\.[\w-]+)+/gu;
/** The relation-register entry a `register-classified:` reason classifies by: its first citation after the marker. */
const classifyingEntry = /register-classified:[^]*?(CIB-[A-Z]+-\d{4})/u;
/** The evidence a permanent class's code disposition names: CIB's own line or entry, or the kernel's refusing rule. */
const evidenceOf = { CIB: /\.java:\d|CIB-[A-Z]{3}-\d{4}/u, kernel: /\.lean:\d/u } as const;
const evidenceText = { CIB: "its CIB evidence (a .java line or a CIB-… entry)", kernel: "its kernel evidence (a .lean line)" } as const;
type Evidence = keyof typeof evidenceOf;
/**
 * The words a placement tag holds instead of stages, each alone: a permanent refusal, no conformance gap, or a settled
 * rule the row records. A stage is a PLAN stage name, which the projection checks.
 */
const placementWords: readonly string[] = ["permanent", "no gap", "resolved"];
const stageShape = /^[A-Z][0-9]*[a-z]?$/u;
const placementTag = /^\[([^\]]+)\]/u;
const tagText = `[C], [G], [C+G], another stage, ${placementWords.slice(0, -1).map((w) => `[${w}]`).join(", ")} or [${placementWords.at(-1)}]`;

/**
 * A keyed row; a permanent class also states the evidence its code dispositions name, and a Verdicts row its placement:
 * the stages or the one placement word its tag holds (empty for the other tables and for a malformed tag).
 */
export type Family = Readonly<{ key: string; table: FamilyTable; line: number; evidence: Evidence | null; placement: readonly string[] }>;
/** How the rows a selector (`gap C`, `gap *`, `excluded cmmn`, `mapped refused`) picks resolve. */
export type Disposition = Readonly<{ kind: "per row" | "stage" | "outside"; line: number } | { kind: "family"; key: string; line: number }>;
/** The families a code selector (`decision.*`, `work.send`) resolves its codes to. */
export type CodeDisposition = Readonly<{ selector: string; keys: readonly string[]; line: number }>;
export type Register = Readonly<{
  /** Every Out, Permanent classes and Verdicts row by key, in the register's order. */
  families: ReadonlyMap<string, Family>;
  dispositions: ReadonlyMap<string, Disposition>;
  codeDispositions: ReadonlyMap<string, CodeDisposition>;
  findings: readonly string[];
}>;

/** The selectors whose rows the guard resolves, each with the disposition kinds it admits. */
const allowedKinds = (verdict: string, qualified: boolean): readonly string[] =>
  verdict === "gap" ? ["per row", "stage"] : verdict === "mapped" || qualified ? ["per row"] : ["per row", "outside", "family"];
const allowedText = (verdict: string, qualified: boolean): string =>
  verdict === "gap" ? "per row or stage" : verdict === "mapped" || qualified ? "per row" : "per row, outside or a key";

/** A table row's cells after the first, trimmed. */
const cellsOf = (line: string): string[] => line.split("|").slice(2, -1).map((cell) => cell.trim());

/** A Verdicts row's placement from its Placement cell's leading tag, and the finding of a malformed tag. */
function placementOf(key: string, cell: string): { placement: readonly string[]; finding: string | null } {
  const tag = placementTag.exec(cell)?.[1];
  if (tag === undefined) return { placement: [], finding: `${key}'s placement starts with its tag (${tagText}), not ${cell.split(/[:;(]/u)[0]}` };
  const tokens = tag.split("+").map((token) => token.trim());
  const odd = tokens.find((token) => !stageShape.test(token) && !placementWords.includes(token));
  const twice = tokens.find((token, index) => tokens.indexOf(token) !== index);
  const word = tokens.find((token) => placementWords.includes(token));
  const finding = odd !== undefined ? `${key}'s placement tag holds ${odd}, which is no stage (a PLAN stage name) or placement word`
    : twice !== undefined ? `${key}'s placement tag names ${twice} twice`
    : word !== undefined && tokens.length > 1 ? `${key}'s placement tag joins ${word} to a stage; a placement word stands alone`
    : null;
  return { placement: finding === null ? tokens : [], finding };
}

/** The register's keyed rows and its two disposition tables, and the findings of their shape. */
export function parseRegister(text: string): Register {
  const findings: string[] = [];
  const families = new Map<string, Family>();
  const dispositions = new Map<string, Disposition>();
  const codeDispositions = new Map<string, CodeDisposition>();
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
      let evidence: Evidence | null = null;
      if (table === "Permanent classes") {
        const stated = cellsOf(line).at(-1) ?? "";
        evidence = (Object.keys(evidenceOf) as Evidence[]).find((kind) => stated.startsWith(`${kind}:`)) ?? null;
        if (evidence === null) findings.push(`${registerFile}:${number}: ${first}'s evidence is "CIB: …" or "kernel: …", not ${stated}`);
      }
      let placement: readonly string[] = [];
      if (table === "Verdicts") {
        const read = placementOf(first, cellsOf(line).at(-1) ?? "");
        if (read.finding !== null) findings.push(`${registerFile}:${number}: ${read.finding}`);
        placement = read.placement;
      }
      families.set(first, { key: first, table, line: number, evidence, placement });
    } else if (section === dispositionsHeading) {
      const [verdict = "", scope = "", qualifier = ""] = [...first.matchAll(/`([^`]+)`/gu)].map(([, token]) => token ?? "");
      const qualified = qualifier !== "";
      const selector = [verdict, scope, qualifier].filter((token) => token !== "").join(" ");
      const cell = cellsOf(line)[0] ?? "";
      const key = keyLead.exec(cell)?.[1];
      const kind = (["per row", "stage", "outside"] as const).find((k) => cell.startsWith(k));
      const disposition: Disposition | null = key !== undefined ? { kind: "family", key, line: number } : kind !== undefined ? { kind, line: number } : null;
      if (dispositions.has(selector)) findings.push(`${registerFile}:${number}: the disposition of ${selector} is declared twice`);
      else if (verdict !== "gap" && verdict !== "excluded" && verdict !== "mapped") findings.push(`${registerFile}:${number}: ${verdict || "a row"} is no gap, excluded or mapped selector`);
      else if (verdict === "mapped" && scope !== "refused") findings.push(`${registerFile}:${number}: a mapped selector is mapped refused, not mapped ${scope}`);
      else if (qualified && !(verdict === "excluded" && scope === "register-classified" && qualifier === "CIB-LIM")) {
        findings.push(`${registerFile}:${number}: ${selector} is no selector; only excluded register-classified takes a qualifier, CIB-LIM`);
      } else if (disposition === null || !allowedKinds(verdict, qualified).includes(disposition.kind)) {
        findings.push(`${registerFile}:${number}: a ${verdict} row's disposition is ${allowedText(verdict, qualified)}, not ${cell.split(/[:;]/u)[0]}`);
      } else if (verdict === "excluded" && !(exclusionClasses as readonly string[]).includes(scope)) {
        findings.push(`${registerFile}:${number}: ${scope} is no exclusion class of the ledger's closed list`);
      } else dispositions.set(selector, disposition);
    } else if (section === codesHeading) {
      const selectors = [...first.matchAll(/`([^`]+)`/gu)].map(([, token]) => token ?? "");
      const cell = cellsOf(line)[0] ?? "";
      const keys = keysLead.exec(cell)?.[1]?.split(/,\s*/u);
      if (keys === undefined) { findings.push(`${registerFile}:${number}: a code disposition starts with its family keys (R-…), not ${cell.split(/[:;]/u)[0]}`); return; }
      for (const selector of selectors) {
        if (!codeSelector.test(selector)) findings.push(`${registerFile}:${number}: ${selector} is no code or code family (a.b, a.b.*)`);
        else if (codeDispositions.has(selector)) findings.push(`${registerFile}:${number}: the disposition of ${selector} is declared twice`);
        else codeDispositions.set(selector, { selector, keys, line: number });
      }
    }
  });
  for (const [selector, disposition] of dispositions) {
    if (disposition.kind === "family" && !families.has(disposition.key)) {
      findings.push(`${registerFile}:${disposition.line}: the disposition of ${selector} names ${disposition.key}, which the register does not hold`);
    }
  }
  const checked = new Set<number>();
  for (const { selector, keys, line } of codeDispositions.values()) {
    if (checked.has(line)) continue;
    checked.add(line);
    const unknown = keys.find((key) => !families.has(key));
    const sole = keys.map((key) => families.get(key)).find((family) => family !== undefined && family.table !== "Verdicts");
    const evidence = sole?.evidence ?? null;
    const cell = cellsOf(lines[line - 1] ?? "")[0] ?? "";
    if (unknown !== undefined) findings.push(`${registerFile}:${line}: the disposition of ${selector} names ${unknown}, which the register does not hold`);
    else if (sole !== undefined && keys.length > 1) findings.push(`${registerFile}:${line}: ${sole.key} is ${sole.table === "Out" ? "an Out row" : "a permanent class"}, so it is the codes' only family`);
    else if (sole !== undefined && evidence !== null && !evidenceOf[evidence].test(cell)) {
      findings.push(`${registerFile}:${line}: ${sole.key} is a permanent class whose disposition names ${evidenceText[evidence]}`);
    }
  }
  for (const klass of exclusionClasses) if (!dispositions.has(`excluded ${klass}`)) findings.push(`${registerFile}: excluded ${klass} rows have no disposition`);
  if (!dispositions.has("gap *")) findings.push(`${registerFile}: gap rows of an unlisted stage (gap *) have no disposition`);
  if (!dispositions.has("mapped refused")) findings.push(`${registerFile}: refused mapped rows (mapped refused) have no disposition`);
  if (!dispositions.has("excluded register-classified CIB-LIM")) {
    findings.push(`${registerFile}: register-classified rows citing a CIB-LIM (excluded register-classified CIB-LIM) have no disposition`);
  }
  return { families, dispositions, codeDispositions, findings };
}

/** The refusal codes the guard reads: admission's (its modules' and `Kernel.AdmissionRegistry`'s) and the reader's own. */
export type RefusalCodes = Readonly<{ admission: ReadonlySet<string>; reader: ReadonlySet<string> }>;

/** The kernel's admission codes, and the reader codes that are no admission code (parse, preservation, unknown source). */
export function refusalCodes(tree: KernelTree): RefusalCodes {
  const admission = new Set([...admissionCodes(tree), ...admissionCodes(tree, isAdmissionRegistry)].map(({ code }) => code));
  return { admission, reader: new Set(readerCodes(tree).map(({ code }) => code).filter((code) => !admission.has(code))) };
}

/**
 * Each admission code's disposition: the row naming the code itself, else the longest family (`a.b.*`) containing it.
 * A selector no code matches is a finding, so the table holds no row for a code the kernel no longer returns.
 */
export function resolveCodes(codes: ReadonlySet<string>, register: Register): { resolutions: Map<string, CodeDisposition>; findings: string[] } {
  const findings: string[] = [];
  const resolutions = new Map<string, CodeDisposition>();
  const used = new Set<string>();
  for (const code of [...codes].sort()) {
    const families = [...register.codeDispositions.values()].filter(({ selector }) => selector.endsWith(".*") && code.startsWith(selector.slice(0, -1)));
    const chosen = register.codeDispositions.get(code) ?? families.sort((a, b) => b.selector.length - a.selector.length)[0];
    if (chosen === undefined) { findings.push(`admission code ${code} resolves to no register disposition (${registerFile}#admission-code-dispositions)`); continue; }
    resolutions.set(code, chosen);
    used.add(chosen.selector);
  }
  for (const { selector, line } of register.codeDispositions.values()) {
    if (!used.has(selector) && ![...codes].some((code) => selector.endsWith(".*") ? code.startsWith(selector.slice(0, -1)) : code === selector)) {
      findings.push(`${registerFile}:${line}: ${selector} selects no admission code`);
    }
  }
  return { resolutions, findings };
}

/** The family keys a row's current reason cites, in order, each once. */
export const citedKeys = (row: Row): string[] =>
  [...new Set([...currentReason(row.reason).matchAll(keyCitation)].map(([, key]) => key ?? ""))];

/** The stable refusal codes a target names: tokens of a code's shape that the scanned code sets hold. */
const namedCodes = (target: string, codes: ReadonlySet<string>): string[] =>
  [...new Set([...target.matchAll(codeToken)].map(([token]) => token).filter((token) => codes.has(token)))];

/**
 * Whether a `mapped` row's item is refused with no shape that holds it: its target names a reader refusal (`refused:
 * reader.unknownProperty`, after an optional `as t<Type>:`), or its holder is the refusal itself (a target starting
 * `refused`, a current reason starting `mapped (refused)`). A refusal the kernel carries in a shape is an admission code
 * and resolves through the code table, so these rows are the refusals no admission code reaches.
 */
export function isRefusedMapped(row: Row, codes: RefusalCodes): boolean {
  return row.verdict === "mapped" && (namedCodes(row.target, codes.reader).length > 0 || /^(?:as t\w+: )?refused\b/u.test(row.target) ||
    currentReason(row.reason).trimStart().startsWith("mapped (refused)"));
}

export type Resolution = Readonly<
  | { kind: "Verdicts"; keys: readonly string[] }
  | { kind: "Out"; key: string }
  | { kind: "Permanent"; key: string }
  | { kind: "outside"; scope: string }
  | { kind: "stage"; scope: string }
>;

/** The disposition selector a row falls under, or null when the guard does not resolve it. */
function selectorOf(row: Row, codes: RefusalCodes): { verdict: string; scope: string; key: string } | null {
  if (row.verdict === "gap") return { verdict: "gap", scope: row.stage, key: `gap ${row.stage}` };
  if (row.verdict === "excluded") {
    const scope = exclusionClassOf(row.reason);
    if (scope === null) return null;
    const lim = scope === "register-classified" && /^CIB-LIM-/u.test(classifyingEntry.exec(currentReason(row.reason))?.[1] ?? "");
    return { verdict: "excluded", scope, key: lim ? "excluded register-classified CIB-LIM" : `excluded ${scope}` };
  }
  return isRefusedMapped(row, codes) ? { verdict: "mapped", scope: "refused", key: "mapped refused" } : null;
}

/**
 * Each `gap`, `excluded` and refused `mapped` row's disposition: the families it cites, else its selector's
 * disposition (a gap's stage, else `gap *`; an exclusion's class; for a refused mapped row, the code dispositions of the
 * admission codes its target names). One row has one disposition: several Verdicts rows (an item two features read),
 * one Out row, one permanent class, a class outside conformance or its stage, never two of these. Every row's cited
 * keys must exist.
 */
export function resolveRows(rows: readonly Row[], register: Register, codes: RefusalCodes): { resolutions: Map<Row, Resolution>; findings: string[] } {
  const findings: string[] = [];
  const resolutions = new Map<Row, Resolution>();
  const codeResolutions = resolveCodes(codes.admission, register).resolutions;
  for (const row of rows) {
    const at = `${row.file}:${row.line} ${row.key}`;
    const cited = citedKeys(row);
    const unknown = cited.filter((key) => !register.families.has(key));
    for (const key of unknown) findings.push(`${at}: cites ${key}, which the register does not hold`);
    const selector = selectorOf(row, codes);
    if (selector === null || unknown.length > 0) continue;
    const sole = cited.filter((key) => register.families.get(key)?.table !== "Verdicts");
    if (sole.length > 0 && row.verdict === "gap") { findings.push(`${at}: a gap is in the goal, so it cites no Out or Permanent row (${sole.join(", ")})`); continue; }
    if (sole.length > 0 && cited.length > 1) {
      findings.push(`${at}: cites the ${register.families.get(sole[0] ?? "")?.table === "Out" ? "Out" : "Permanent"} row ${sole[0]} beside ${cited.filter((k) => k !== sole[0]).join(", ")}; an Out or Permanent row is the row's only family`);
      continue;
    }
    const { verdict, scope } = selector;
    const disposition = register.dispositions.get(selector.key) ?? (verdict === "gap" ? register.dispositions.get("gap *") : undefined);
    if (disposition === undefined) continue;
    const ofKeys = (keys: readonly string[]): Resolution => {
      const table = register.families.get(keys[0] ?? "")?.table;
      return table === "Out" ? { kind: "Out", key: keys[0] ?? "" } : table === "Permanent classes" ? { kind: "Permanent", key: keys[0] ?? "" } : { kind: "Verdicts", keys };
    };
    switch (disposition.kind) {
      case "per row": {
        const viaCodes = verdict === "mapped" && cited.length === 0
          ? [...new Set(namedCodes(row.target, codes.admission).flatMap((code) => codeResolutions.get(code)?.keys ?? []))] : [];
        if (cited.length > 0) resolutions.set(row, ofKeys(cited));
        else if (viaCodes.length > 0) resolutions.set(row, ofKeys(viaCodes));
        else {
          const why = verdict === "gap" ? `a gap of stage ${scope} cites its Verdicts rows`
            : verdict === "mapped" ? "a refused mapped row cites its Verdicts, Out or Permanent row by [R-…] or names an admission code in its target"
            : selector.key.endsWith("CIB-LIM") ? "a register-classified row citing a CIB-LIM cites the Verdicts, Out or Permanent row that carries it"
            : `an excluded row of class ${scope} cites its Verdicts or Out row`;
          findings.push(`${at}: resolves to no register disposition: ${why}${verdict === "mapped" ? "" : " by [R-…]"}`);
        }
        break;
      }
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
  resolution === undefined ? [] : resolution.kind === "Verdicts" ? resolution.keys : resolution.kind === "Out" || resolution.kind === "Permanent" ? [resolution.key] : [];

/** Verdicts rows that no ledger row resolves to or cites and no admission code resolves to. */
export function uncitedFamilies(rows: readonly Row[], register: Register, codes: RefusalCodes): string[] {
  const { resolutions } = resolveRows(rows, register, codes);
  const reached = new Set([
    ...rows.flatMap((row) => [...familiesOf(resolutions.get(row)), ...citedKeys(row)]),
    ...[...resolveCodes(codes.admission, register).resolutions.values()].flatMap(({ keys }) => keys),
  ]);
  return [...register.families.values()].filter((f) => f.table === "Verdicts" && !reached.has(f.key)).map((f) => f.key);
}

const count = (n: number): string => n.toLocaleString("en-US");

/** The register's inventory: the ledger's rows per denominator and verdict, each disposition's rows and codes. */
export function renderInventory(rows: readonly Row[], register: Register, codes: RefusalCodes): string {
  const { resolutions } = resolveRows(rows, register, codes);
  const codeResolutions = resolveCodes(codes.admission, register).resolutions;
  const out: string[] = [];
  const header = ["Denominator", "Rows", ...verdicts];
  out.push(`| ${header.join(" | ")} |`, `|---|${header.slice(1).map(() => "---:").join("|")}|`);
  const tally = (selected: readonly Row[], label: string): void => {
    out.push(`| ${label} | ${count(selected.length)} | ${verdicts.map((v) => count(selected.filter((r) => r.verdict === v).length)).join(" | ")} |`);
  };
  for (const denominator of Object.keys(ledgerFiles)) tally(rows.filter((r) => r.denominator === denominator), denominator);
  tally(rows, "all");
  const open = rows.filter((r) => selectorOf(r, codes) !== null);
  const of = (verdict: string): readonly Row[] => open.filter((r) => r.verdict === verdict);
  const ofKind = (kind: Resolution["kind"]): number => open.filter((r) => resolutions.get(r)?.kind === kind).length;
  const codeKind = (table: FamilyTable): number => [...codeResolutions.values()].filter(({ keys }) => register.families.get(keys[0] ?? "")?.table === table).length;
  out.push("", `Of the ${count(of("gap").length)} \`gap\`, ${count(of("excluded").length)} \`excluded\` and ${count(of("mapped").length)} refused \`mapped\` rows, ${count(ofKind("Verdicts"))} resolve to Verdicts rows, ${count(ofKind("Out"))} to Out rows, ${count(ofKind("Permanent"))} to permanent classes, ${count(ofKind("outside"))} to classes outside conformance and ${count(ofKind("stage"))} to their stage; ${count(open.length - resolutions.size)} resolve to none. Of the ${count(codes.admission.size)} admission codes, ${count(codeKind("Verdicts"))} resolve to Verdicts rows, ${count(codeKind("Out"))} to Out rows and ${count(codeKind("Permanent classes"))} to permanent classes; ${count(codes.admission.size - codeResolutions.size)} resolve to none. A row or code reaching several Verdicts rows counts under each below; "other" counts the \`mapped\` and \`derived\` rows outside the denominator that cite the row.`, "");
  out.push("| Disposition | gap | excluded | refused | codes | other |", "|---|---:|---:|---:|---:|---:|");
  const line = (label: string, matches: (row: Row) => boolean, codesHere: number | null, others: number | null): void => {
    const hit = open.filter(matches);
    const n = (verdict: string): string => count(hit.filter((r) => r.verdict === verdict).length);
    out.push(`| ${label} | ${n("gap")} | ${n("excluded")} | ${n("mapped")} | ${codesHere === null ? "-" : count(codesHere)} | ${others === null ? "-" : count(others)} |`);
  };
  for (const family of register.families.values()) {
    const others = rows.filter((r) => selectorOf(r, codes) === null && citedKeys(r).includes(family.key)).length;
    const codesHere = [...codeResolutions.values()].filter(({ keys }) => keys.includes(family.key)).length;
    line(`${family.table === "Permanent classes" ? "Permanent" : family.table} ${family.key}`, (r) => familiesOf(resolutions.get(r)).includes(family.key), codesHere, others);
  }
  for (const [selector, disposition] of register.dispositions) {
    if (disposition.kind !== "outside") continue;
    const scope = selector.split(" ")[1] ?? "";
    line(`outside: \`${scope}\``, (r) => { const res = resolutions.get(r); return res?.kind === "outside" && res.scope === scope; }, null, null);
  }
  const stages = [...new Set([...resolutions.values()].flatMap((res) => (res.kind === "stage" ? [res.scope] : [])))].sort();
  for (const stage of stages) line(`stage ${stage}`, (r) => { const res = resolutions.get(r); return res?.kind === "stage" && res.scope === stage; }, null, null);
  const uncited = uncitedFamilies(rows, register, codes);
  out.push("", `Verdicts rows no ledger row or admission code reaches: ${uncited.length === 0 ? "none" : uncited.join(", ")}.`);
  return out.join("\n");
}

/** The PLAN stages that project the register's placements, each with the side of K5b its rows' work lies on. */
const projections = { C: "before K5b", G: "after K5b" } as const;
const unitsHeading = "Progress units";
const bareKey = new RegExp(String.raw`(?<![\w-])${keyText}(?![\w-])`, "gu");

/**
 * PLAN with its C and G rows' Progress units cells rendered from the register's placements, and the findings of the
 * text it read: a key a row lacks or names against the register, and a stage a tag names that PLAN's stage table does
 * not hold. Only C and G are compared; a row tagged with another stage only (`[A3]`) is in neither.
 */
export function planProjection(text: string, register: Register): { findings: string[]; text: string } {
  const findings: string[] = [];
  const lines = text.split("\n");
  const allCells = (line: string): string[] => line.split("|").slice(1, -1).map((cell) => cell.trim());
  const headerAt = lines.findIndex((line) => line.startsWith("| Stage |") && allCells(line).includes(unitsHeading));
  if (headerAt < 0) return { findings: [`${planFile}: no stage table (a Stage table with a ${unitsHeading} column)`], text };
  const width = (lines[headerAt] ?? "").split("|").length;
  const column = allCells(lines[headerAt] ?? "").indexOf(unitsHeading) + 1;
  const rows = new Map<string, number>();
  for (let index = headerAt + 2; index < lines.length && (lines[index] ?? "").startsWith("|"); index++) {
    const stage = /^\|\s*(\S+)/u.exec(lines[index] ?? "")?.[1];
    if (stage !== undefined) rows.set(stage, index);
  }
  for (const family of register.families.values()) {
    for (const stage of family.placement) {
      if (stageShape.test(stage) && !rows.has(stage)) findings.push(`${registerFile}:${family.line}: ${family.key} is placed in stage ${stage}, which PLAN's stage table does not hold`);
    }
  }
  for (const [stage, side] of Object.entries(projections)) {
    const index = rows.get(stage);
    if (index === undefined) { findings.push(`${planFile}: the stage table holds no row of stage ${stage}`); continue; }
    const cells = (lines[index] ?? "").split("|");
    if (cells.length !== width) { findings.push(`${planFile}:${index + 1}: stage ${stage}'s row has ${cells.length - 2} cells, its table ${width - 2}`); continue; }
    const named = [...new Set([...(cells[column] ?? "").matchAll(bareKey)].map(([key]) => key))];
    const expected = [...register.families.values()].filter((family) => family.placement.includes(stage));
    for (const family of expected) {
      if (!named.includes(family.key)) findings.push(`${planFile}:${index + 1}: stage ${stage} lacks ${family.key}, which the register places ${side} (${registerFile}:${family.line})`);
    }
    for (const key of named) {
      const placement = register.families.get(key)?.placement;
      if (placement === undefined) findings.push(`${planFile}:${index + 1}: stage ${stage} names ${key}, which the register does not hold`);
      else if (!placement.includes(stage)) findings.push(`${planFile}:${index + 1}: stage ${stage} names ${key}, which the register does not place ${side}`);
    }
    cells[column] = ` the register rows placed ${side} (${expected.length}): ${expected.map((family) => family.key).join(", ")} `;
    lines[index] = cells.join("|");
  }
  return { findings, text: lines.join("\n") };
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
  const codes = refusalCodes(loadTree());
  const planPath = path.join(repositoryRoot, planFile);
  const planText = readFileSync(planPath, "utf8");
  const read = planProjection(planText, register);
  // A write renders the key lists, so it reports only what rendering cannot settle (a stage PLAN does not hold).
  const projection = process.argv.includes("--write") ? planProjection(read.text, register) : read;
  const findings = [
    ...register.findings, ...resolveRows(rows, register, codes).findings, ...resolveCodes(codes.admission, register).findings, ...projection.findings,
  ];
  const rendered = renderInventory(rows, register, codes);
  const span = inventorySpan(text);
  if (span === null) findings.push(`${registerFile}: no inventory markers (${begin} … ${end})`);
  else if (process.argv.includes("--write")) writeFileSync(file, `${text.slice(0, span.from)}${rendered}\n${text.slice(span.to)}`);
  else if (inventoryBlock(text) !== rendered) findings.push(`${registerFile}: the inventory is not the generator's output; run node scripts/shape-ledger-register.ts --write`);
  if (process.argv.includes("--write")) writeFileSync(planPath, projection.text);
  else if (projection.text !== planText) findings.push(`${planFile}: stage C's or G's register rows are not the generator's output; run node scripts/shape-ledger-register.ts --write`);
  for (const finding of findings) console.error(finding);
  if (findings.length > 0) process.exitCode = 1;
}
