/**
 * Holds `docs/OPERATIONS-REFERENCE-GUIDE.md` and `docs/OPERATIONS-LEFT-OUT-REGISTER.md` to what the product can show a
 * person who runs it: every limit of the register, code of an answer, code of the engine, setting, log event, diagnosed
 * failure and time constant stands in exactly one of the two, no row outlives its entry, and a time says the value the
 * code has. Each set is read from the register or from the shipped sources here, so neither this file nor a document
 * keeps a second list of them.
 */
import { readFileSync } from "node:fs";
import path from "node:path";

import { closeOf, loadTree, repositoryRoot, TokenKind, typeScriptEnums } from "./kernel-guard-scan.ts";
import type { Source, Token } from "./kernel-guard-scan.ts";

export const referencePath = "docs/OPERATIONS-REFERENCE-GUIDE.md";
export const leftOutPath = "docs/OPERATIONS-LEFT-OUT-REGISTER.md";
const registerPath = "docs/CIB-BPMN-RELATION-REGISTER.md";

export type OperationsInputs = Readonly<{
  /** The production TypeScript of `packages/` and `platform/`. */
  sources: readonly Source[];
  register: string;
  reference: string;
  leftOut: string;
}>;

export function repositoryInputs(root: string = repositoryRoot): OperationsInputs {
  const read = (file: string): string => readFileSync(path.join(root, file), "utf8");
  return { sources: loadTree(root).boundary, register: read(registerPath), reference: read(referencePath), leftOut: read(leftOutPath) };
}

/** What a set holds: each entry with the place that shows it, for the message about a missing row. */
type Entries = Map<string, string>;
const place = (source: Source, token: Token): string => `${source.file}:${String(token.line)}`;
const add = (entries: Entries, key: string, at: string): void => { if (!entries.has(key)) entries.set(key, at); };

/** The web application takes no setting and writes no log; what it names of either is text for a page. */
const isProgram = (source: Source): boolean => !source.file.startsWith("platform/apps/web/") && !source.file.startsWith("platform/ui-kit/");

function limits(register: string): Entries {
  const entries: Entries = new Map();
  for (const [index, line] of register.split("\n").entries()) {
    const id = /^### (CIB-LIM-\d{4})\b/u.exec(line)?.[1];
    if (id !== undefined) add(entries, id, `${registerPath}:${String(index + 1)}`);
  }
  return entries;
}

/** The string values of the `const name = { Member: "value", … }` object of that name. */
function objectValues(sources: readonly Source[], name: string): Entries {
  const entries: Entries = new Map();
  for (const source of sources) {
    const { tokens } = source;
    for (let i = 0; i < tokens.length; i += 1) {
      if (tokens[i]?.text !== "const" || tokens[i + 1]?.text !== name || tokens[i + 2]?.text !== "=" || tokens[i + 3]?.text !== "{") continue;
      for (let k = i + 4; k < closeOf(tokens, i + 3); k += 1) {
        const value = tokens[k];
        if (value?.kind === TokenKind.String && tokens[k - 1]?.text === ":") add(entries, value.text, place(source, value));
      }
    }
  }
  return entries;
}

/** The engine's codes: those written out, and those `capacityCode` forms of each `CapacityBound`. */
function engineCodes(sources: readonly Source[]): Readonly<{ codes: Entries; formed: number }> {
  const codes: Entries = new Map();
  const engine = sources.filter((source) => source.file.startsWith("packages/"));
  let prefix: string | undefined;
  for (const source of engine) {
    for (const [i, token] of source.tokens.entries()) {
      if (token.kind !== TokenKind.String || !/^host\.[A-Za-z0-9_.]*$/u.test(token.text)) continue;
      add(codes, token.text, place(source, token));
      if (source.tokens[i - 1]?.text === "=" && source.tokens[i - 2]?.text === "capacityCodePrefix") prefix = token.text;
    }
  }
  const bounds = typeScriptEnums(engine).get("CapacityBound");
  if (prefix === undefined || bounds === undefined) return { codes, formed: 0 };
  for (const bound of bounds.members.values()) add(codes, `${prefix}${bound}`, `${bounds.file}:${String(bounds.line)}, CapacityBound`);
  return { codes, formed: bounds.members.size };
}

const wholeSetting = /^(?:PLATFORM|BPMN)_[A-Z0-9_]*[A-Z0-9]$/u;

/**
 * Every name a program reads from its environment: written out, read as a member of it, or formed for a secured connection,
 * which for each prefix is `TLS` and each of `secured`, as `temporalTlsSettings` of `temporal-server.ts` forms them. They are
 * read from its source: the module imports its neighbours by their built names, so no test can load it unbuilt.
 */
function settings(sources: readonly Source[], secured: readonly string[]): Entries {
  const entries: Entries = new Map();
  for (const source of sources.filter(isProgram)) {
    const { tokens } = source;
    for (const [i, token] of tokens.entries()) {
      if (token.kind === TokenKind.String && wholeSetting.test(token.text)) add(entries, token.text, place(source, token));
      if (token.kind === TokenKind.String && token.text.endsWith("_TEMPORAL_")) {
        for (const name of ["TLS", ...secured]) add(entries, `${token.text}${name}`, place(source, token));
      }
      if (token.text !== "env" && token.text !== "environment") continue;
      const member = tokens[i + 1]?.text === "[" && tokens[i + 2]?.kind === TokenKind.String ? tokens[i + 2]
        : tokens[i + 1]?.text === "." ? tokens[i + 2] : undefined;
      if (member !== undefined && /^[A-Z][A-Z0-9]*_[A-Z0-9_]*$/u.test(member.text)) add(entries, member.text, place(source, member));
    }
  }
  return entries;
}

/** The index behind a type argument list that opens at `open`, or `open` where none does. */
function behindTypeArguments(tokens: readonly Token[], open: number): number {
  if (tokens[open]?.text !== "<") return open;
  let depth = 0;
  for (let i = open; i < tokens.length; i += 1) {
    if (tokens[i]?.text === "<") depth += 1;
    else if (tokens[i]?.text === ">" && (depth -= 1) === 0) return i + 1;
  }
  return open;
}

/**
 * The `event` names of the log's JSON lines: written as a member or a `const event`, or passed to a function whose first
 * parameter is `event: string`. A line writer given anything else is reported, since its name would go unseen.
 */
function logEvents(sources: readonly Source[]): Readonly<{ events: Entries; unread: readonly string[] }> {
  const events: Entries = new Map();
  const unread: string[] = [];
  const programs = sources.filter(isProgram);
  const writers: Array<Readonly<{ name: string; only: Source | null }>> = [];
  for (const source of programs) {
    const { tokens } = source;
    for (const [i, token] of tokens.entries()) {
      if (token.text !== "function" && token.text !== "const") continue;
      const name = tokens[i + 1];
      if (name?.kind !== TokenKind.Word) continue;
      let open = behindTypeArguments(tokens, token.text === "const" ? i + 3 : i + 2);
      if (tokens[open]?.text !== "(") open = -1;
      if (open >= 0 && tokens[open + 1]?.text === "event" && tokens[open + 2]?.text === ":" && tokens[open + 3]?.text === "string") {
        writers.push({ name: name.text, only: tokens[i - 1]?.text === "export" ? null : source });
      }
    }
  }
  for (const source of programs) {
    const { tokens } = source;
    for (const [i, token] of tokens.entries()) {
      const before = tokens[i - 1]?.text;
      if (token.text === "event" && tokens[i + 1]?.text === ":" && tokens[i + 2]?.kind === TokenKind.String && (before === "{" || before === ",")) {
        add(events, tokens[i + 2]!.text, place(source, token));
      }
      if (token.text === "const" && tokens[i + 1]?.text === "event" && tokens[i + 2]?.text === "=" && tokens[i + 3]?.kind === TokenKind.String) {
        add(events, tokens[i + 3]!.text, place(source, token));
      }
      if (writers.some((writer) => writer.name === token.text && (writer.only === null || writer.only === source))) {
        const open = behindTypeArguments(tokens, i + 1);
        const first = tokens[open + 1];
        if (tokens[open]?.text === "(" && first?.kind === TokenKind.String) add(events, first.text, place(source, first));
      }
      if (!["writeFailureLine", "writeFactLine", "writeRenderedFailure"].includes(token.text) || tokens[i + 1]?.text !== "(" || tokens[i + 2]?.text !== "{") continue;
      for (let k = i + 3; k < closeOf(tokens, i + 2); k += 1) {
        if (tokens[k]?.text === "event" && tokens[k + 1]?.text === ":" && tokens[k + 2]?.kind !== TokenKind.String && (tokens[k - 1]?.text === "{" || tokens[k - 1]?.text === ",")) {
          unread.push(`The event name at ${place(source, tokens[k]!)} is not written out, so the guard cannot read it: write it as a string`);
        }
      }
    }
  }
  return { events, unread };
}

/** A constant's value as far as its text says it; `undefined` where it follows from something that is known when it runs. */
type Value = number | string | readonly Value[] | Readonly<{ [key: string]: Value }> | undefined;
type Constant = Readonly<{ name: string; source: Source; name_: number; start: number }>;

/**
 * The constants of a file's top level, told by where they stand: the tokenizer reads a page's text between its tags as
 * code, so a count of brackets loses the top level behind a smiley or a list's `1)`.
 */
function constantsOf(sources: readonly Source[]): Map<string, Constant[]> {
  const constants = new Map<string, Constant[]>();
  for (const source of sources) {
    const { tokens } = source;
    for (const [i, token] of tokens.entries()) {
      const before = tokens[i - 1];
      const first = before?.text === "export" && before.line === token.line ? before : token;
      const name = tokens[i + 1];
      if (token.text !== "const" || first.column !== 0 || name?.kind !== TokenKind.Word) continue;
      let start = i + 2;
      for (let nested = 0; start < tokens.length && (tokens[start]?.text !== "=" || nested > 0); start += 1) {
        if ("{([".includes(tokens[start]!.text)) nested += 1;
        if ("})]".includes(tokens[start]!.text)) nested -= 1;
      }
      constants.set(name.text, [...constants.get(name.text) ?? [], { name: name.text, source, name_: i + 1, start: start + 1 }]);
    }
  }
  return constants;
}

const arithmetic: Readonly<Record<string, (a: number, b: number) => number>> = {
  "+": (a, b) => a + b, "-": (a, b) => a - b, "*": (a, b) => a * b, "/": (a, b) => a / b,
};

/** Reads the few forms the sources write times in: arithmetic, names of other constants, lists, records and `() =>`. */
function evaluator(constants: ReadonlyMap<string, readonly Constant[]>): (constant: Constant) => Value {
  const open = new Set<Constant>();
  const valueOf = (constant: Constant): Value => {
    if (open.has(constant)) return undefined;
    open.add(constant);
    const { tokens } = constant.source;
    const [value, end] = sum(constant.source, constant.start);
    open.delete(constant);
    return [";", "as", "satisfies"].includes(tokens[end]?.text ?? ";") ? value : undefined;
  };
  const resolve = (source: Source, name: string): Value => {
    const all = constants.get(name) ?? [];
    const own = all.filter((constant) => constant.source === source);
    const values = (own.length > 0 ? own : all).map(valueOf);
    return values.length > 0 && values.every((value) => JSON.stringify(value) === JSON.stringify(values[0])) ? values[0] : undefined;
  };
  const chain = (source: Source, i: number, operators: string, next: (source: Source, i: number) => [Value, number]): [Value, number] => {
    let [value, at] = next(source, i);
    for (let operator = source.tokens[at]?.text ?? ""; operator.length === 1 && operators.includes(operator); operator = source.tokens[at]?.text ?? "") {
      const [other, behind] = next(source, at + 1);
      value = typeof value === "number" && typeof other === "number" ? arithmetic[operator]!(value, other) : undefined;
      at = behind;
    }
    return [value, at];
  };
  const sum = (source: Source, i: number): [Value, number] => chain(source, i, "+-", product);
  const product = (source: Source, i: number): [Value, number] => chain(source, i, "*/", factor);
  const items = (source: Source, from: number, close: number, record: boolean): Value => {
    const { tokens } = source;
    const list: Value[] = [];
    const members: Record<string, Value> = {};
    for (let i = from; i < close; i += 1) {
      if (record) {
        const key = tokens[i]!.text;
        if (tokens[i + 1]?.text !== ":") return undefined;
        const [value, behind] = sum(source, i + 2);
        members[key] = value;
        i = behind;
      } else if (tokens[i]?.text === "...") {
        const size = tokens.findIndex((token, k) => k > i && token.text === "(");
        const [times, behind] = sum(source, size + 1);
        if (tokens[i + 1]?.text !== "Array" || tokens[behind + 2]?.text !== "fill" || typeof times !== "number") return undefined;
        const [filled, end] = sum(source, behind + 4);
        list.push(...Array<Value>(times).fill(filled));
        i = end + 1;
      } else {
        const [value, behind] = sum(source, i);
        list.push(value);
        i = behind;
      }
      if (tokens[i]?.text !== "," && i !== close) return undefined;
    }
    return record ? members : list;
  };
  const factor = (source: Source, i: number): [Value, number] => {
    const { tokens } = source;
    const token = tokens[i];
    if (token === undefined) return [undefined, i];
    if (token.kind === TokenKind.Number) return [Number(token.text.replaceAll("_", "")), i + 1];
    if (token.kind === TokenKind.String) return [token.text, i + 1];
    if (token.text === "-") {
      const [value, behind] = factor(source, i + 1);
      return [typeof value === "number" ? -value : undefined, behind];
    }
    if (token.text === "[" || token.text === "{") {
      const close = closeOf(tokens, i) - 1;
      return [items(source, i + 1, close, token.text === "{"), close + 1];
    }
    if (token.text === "(") {
      const close = closeOf(tokens, i) - 1;
      let arrow = close + 1;
      if (tokens[arrow]?.text === ":") arrow = tokens.findIndex((candidate, k) => k > close && candidate.text === "=>");
      if (tokens[arrow]?.text !== "=>") {
        const [value] = sum(source, i + 1);
        return [value, close + 1];
      }
      const [value, behind] = sum(source, arrow + 1);
      return [close === i + 1 ? value : undefined, behind];
    }
    if (token.kind !== TokenKind.Word) return [undefined, i + 1];
    // A frozen record holds what stands written in it.
    if (token.text === "Object" && tokens[i + 1]?.text === "." && tokens[i + 2]?.text === "freeze" && tokens[i + 3]?.text === "(") {
      return [sum(source, i + 4)[0], closeOf(tokens, i + 3)];
    }
    let at = i + 1;
    const path_: string[] = [];
    while (tokens[at]?.text === "." && tokens[at + 1]?.kind === TokenKind.Word) {
      path_.push(tokens[at + 1]!.text);
      at += 2;
    }
    if (tokens[at]?.text === "(") return [undefined, closeOf(tokens, at)];
    let value = resolve(source, token.text);
    for (const key of path_) value = typeof value === "object" && !Array.isArray(value) ? (value as Record<string, Value>)[key] : undefined;
    return [value, at];
  };
  return valueOf;
}

/** One number of a time: what stands written, and what it means in milliseconds. */
type Figure = Readonly<{ raw: number; ms: number }>;

const units: Readonly<Record<string, number>> = { ms: 1, s: 1_000, min: 60_000, h: 3_600_000, day: 86_400_000, days: 86_400_000 };

/** The figures of a value, or `null` where it is no plain time. A name says its unit; a Temporal duration says its own. */
function figures(value: Value, name: string): readonly Figure[] | null {
  if (typeof value === "number") return [{ raw: value, ms: value * (name.endsWith("Seconds") ? units["s"]! : name.endsWith("Days") ? units["day"]! : 1) }];
  if (typeof value === "string") {
    const [, count, unit] = /^(\d+)(ms|s|m|h)$/u.exec(value) ?? [];
    return count === undefined ? null : [{ raw: Number(count), ms: Number(count) * units[unit === "m" ? "min" : unit!]! }];
  }
  if (value === undefined) return null;
  const parts = Object.values(value).map((part) => figures(part as Value, name));
  return parts.every((part) => part !== null) ? parts.flat() : null;
}

function written(ms: number): string {
  for (const unit of ["days", "h", "min", "s"]) {
    if (ms >= units[unit]! && ms % units[unit]! === 0) {
      const count = ms / units[unit]!;
      return `${count.toLocaleString("en")} ${unit === "days" && count === 1 ? "day" : unit}`;
    }
  }
  return `${ms.toLocaleString("en")} ms`;
}

/** The way a time cell writes a value: durations after each other, a long run of one value as `14 × 2 s`, or `computed`. */
export function writtenValue(value: readonly Figure[] | null): string {
  if (value === null) return "computed";
  const runs: Array<{ figure: Figure; times: number }> = [];
  for (const figure of value) {
    const last = runs.at(-1);
    if (last !== undefined && last.figure.ms === figure.ms) last.times += 1;
    else runs.push({ figure, times: 1 });
  }
  return runs.map(({ figure, times }) => times > 3 ? `${String(times)} × ${written(figure.ms)}` : Array<string>(times).fill(written(figure.ms)).join(", ")).join(", ");
}

/** Whether a cell says this value. A bare number stands for the written one, as a factor or a count beside durations does. */
function says(cell: string, value: readonly Figure[] | null): boolean {
  if (value === null) return cell === "computed";
  const claimed: Array<Readonly<{ number: number; unit: number | null }>> = [];
  for (const item of cell.split(/,\s+/u)) {
    const [, times, number, unit] = /^(?:(\d+) × )?(\d[\d,]*(?:\.\d+)?)(?: (ms|s|min|h|days?))?$/u.exec(item) ?? [];
    if (number === undefined) return false;
    const one = { number: Number(number.replaceAll(",", "")), unit: unit === undefined ? null : units[unit]! };
    claimed.push(...Array<typeof one>(Number(times ?? 1)).fill(one));
  }
  return claimed.length === value.length && claimed.every(({ number, unit }, i) => unit === null ? number === value[i]!.raw : number * unit === value[i]!.ms);
}

const timeName = /(?:Ms|Millis|Seconds|Minutes|Hours|Days|Timeout|Interval|Delay|Period|Pause|Deadline|Duration|Retention|Age|Pauses)(?:AtMost|Max|Min)?$/u;

type Row = Readonly<{ document: string; line: number; section: string; column: string; cell: string; cells: ReadonlyMap<string, string> }>;

/** The sections whose tables are read, and the column of a table that names its entries. */
const keyColumns: ReadonlyMap<string, readonly string[]> = new Map([
  ["Limits", ["Entry", "Entries"]],
  ["Codes in an answer", ["Code", "Codes"]],
  ["Codes from the engine", ["Code", "Codes"]],
  ["Settings", ["Setting", "Settings"]],
  ["Lines in the log", ["Event", "Events", "Message begins with", "Line holds"]],
  ["Times", ["Constant", "Constants", "Group constant"]],
]);

const cellsOf = (line: string): string[] => line.split(/(?<!\\)\|/u).slice(1, -1).map((cell) => cell.trim().replaceAll("\\|", "|"));

/** Every row of every table of those sections; a table there without its column is a finding, not an unread table. */
function rowsOf(markdown: string, document: string, findings: string[]): Row[] {
  const rows: Row[] = [];
  const lines = markdown.split("\n");
  let section = "";
  for (let i = 0; i < lines.length; i += 1) {
    section = /^## (.+)$/u.exec(lines[i]!)?.[1]?.trim() ?? section;
    const columns = keyColumns.get(section);
    if (columns === undefined || !lines[i]!.startsWith("|") || !/^\|[\s:|-]+\|$/u.test(lines[i + 1] ?? "")) continue;
    const headers = cellsOf(lines[i]!);
    const column = headers.find((header) => columns.includes(header));
    if (column === undefined) findings.push(`${document}:${String(i + 1)}: a table in "${section}" has none of the columns ${columns.join(", ")}`);
    for (i += 2; i < lines.length && lines[i]!.startsWith("|"); i += 1) {
      if (column === undefined) continue;
      const cells = new Map(cellsOf(lines[i]!).map((cell, k) => [headers[k] ?? "", cell]));
      rows.push({ document, line: i + 1, section, column, cell: cells.get(column) ?? "", cells });
    }
    i -= 1;
  }
  return rows;
}

const backticked = (cell: string): string[] => [...cell.matchAll(/`([^`]+)`/gu)].map((match) => match[1]!);
const beginning = (cell: string): string => cell.replace(/…$/u, "").trim();

/** One mention of an entry by a row. */
type Mention = Readonly<{ key: string; row: Row }>;

/** The missing, stale and repeated rows of one set. */
function compare(set: string, section: string, entries: Entries, mentions: readonly Mention[], shown: (key: string) => string): string[] {
  const findings: string[] = [];
  const found = new Map<string, Mention[]>();
  for (const mention of mentions) found.set(mention.key, [...found.get(mention.key) ?? [], mention]);
  for (const [key, at] of entries) {
    if (!found.has(key)) findings.push(`${shown(key)} (${at}) has no row: add it to a table in "${section}" of ${referencePath}, or with its reason to the same section of ${leftOutPath}`);
  }
  for (const [key, [first, ...rest]] of found) {
    if (!entries.has(key)) findings.push(`${first!.row.document}:${String(first!.row.line)}: ${shown(key)} is no entry of the ${set} any more: remove it`);
    else if (rest.length > 0) {
      const where = [first!, ...rest].map(({ row }) => `${row.document}:${String(row.line)}`).join(" and ");
      findings.push(rest.some(({ row }) => row.document !== first!.row.document)
        ? `${shown(key)} stands in both documents (${where}): keep one`
        : `${shown(key)} stands twice (${where}): keep one row`);
    }
  }
  return findings;
}

function timeFindings(sources: readonly Source[], rows: readonly Row[]): string[] {
  const findings: string[] = [];
  const constants = constantsOf(sources);
  const valueOf = evaluator(constants);
  /** Each name with each value it has, and the places that give it that value. */
  const times = new Map<string, Map<string, { value: readonly Figure[] | null; places: string[] }>>();
  for (const [name, all] of constants) {
    if (!timeName.test(name)) continue;
    const values = new Map<string, { value: readonly Figure[] | null; places: string[] }>();
    for (const constant of all) {
      const value = figures(valueOf(constant), name);
      const key = writtenValue(value);
      const known = values.get(key) ?? { value, places: [] };
      known.places.push(place(constant.source, constant.source.tokens[constant.name_]!));
      values.set(key, known);
    }
    times.set(name, values);
  }
  if (times.size === 0) findings.push("No times were found in the sources; the reader is broken or they have moved");
  const entries: Entries = new Map();
  for (const [name, values] of times) {
    for (const [value, { places }] of values) entries.set(`\`${name}\` with ${value}`, places.join(", "));
  }
  const mentions: Mention[] = [];
  for (const row of rows.filter((candidate) => candidate.column === "Constant" || candidate.column === "Constants")) {
    const named = [...row.cell.matchAll(/`([^`]+)`(?: \(×(\d+)\))?(?: \(([^)]+)\))?/gu)];
    for (const [, name, count, stated] of named) {
      const values = times.get(name!);
      const claimed = row.column === "Constant" ? row.cells.get("How long") ?? "" : stated;
      const where = `${row.document}:${String(row.line)}`;
      const match = values?.size === 1 ? [...values][0] : [...values ?? []].find(([, { value }]) => claimed !== undefined && says(claimed, value));
      if (values === undefined) {
        mentions.push({ key: `\`${name!}\``, row });
        continue;
      }
      if (match === undefined) {
        findings.push(`${where}: \`${name!}\` has ${[...values.keys()].join(" in one place and ")} in the code, and the row says ${claimed ?? "none of them: state which in parentheses"}`);
        continue;
      }
      const [value, { value: figured, places }] = match;
      mentions.push({ key: `\`${name!}\` with ${value}`, row });
      if (claimed !== undefined && !says(claimed, figured)) findings.push(`${where}: \`${name!}\`: the row says ${claimed}, the code says ${value}`);
      if (places.length !== Number(count ?? 1)) {
        findings.push(`${where}: \`${name!}\` with ${value} stands in ${String(places.length)} places (${places.join(", ")}) and the row says ${count ?? "1"}: write (×${String(places.length)}) behind the name where it is more than one, and see that the row holds for each`);
      }
    }
  }
  return [...findings, ...compare("times", "Times", entries, mentions, (key) => key)];
}

/** Rows that quote what the code writes, or name a part of a group of times: checked for being true, not for being all. */
function quotedFindings(sources: readonly Source[], rows: readonly Row[]): string[] {
  const findings: string[] = [];
  const constants = constantsOf(sources);
  const valueOf = evaluator(constants);
  const texts = sources.flatMap((source) => source.tokens.filter((token) => token.kind === TokenKind.String).map((token) => token.text));
  for (const row of rows) {
    const where = `${row.document}:${String(row.line)}`;
    if (row.column === "Line holds" && !texts.some((text) => text.includes(beginning(row.cell)))) {
      findings.push(`${where}: no source writes "${beginning(row.cell)}": remove the row or quote the line as the code has it now`);
    }
    if (row.column !== "Group constant") continue;
    for (const key of backticked(row.cell)) {
      const [group, ...members] = key.split(".");
      const held = (constants.get(group!) ?? []).map((constant) => {
        let value = valueOf(constant);
        for (const member of members) value = typeof value === "object" && !Array.isArray(value) ? (value as Record<string, Value>)[member] : undefined;
        return figures(value, members.at(-1) ?? "");
      }).find((value) => value !== null);
      const claimed = row.cells.get("How long") ?? "";
      if (held === undefined) findings.push(`${where}: no constant holds \`${key}\`: remove the row or name it as the code has it now`);
      else if (!says(claimed, held)) findings.push(`${where}: \`${key}\`: the row says ${claimed}, the code says ${writtenValue(held)}`);
    }
  }
  return findings;
}

const shortly = (text: string): string => text.length > 70 ? `"${text.slice(0, 70)}…"` : `"${text}"`;

export function operationsFindings({ sources, register, reference, leftOut }: OperationsInputs): string[] {
  const findings: string[] = [];
  const rows = [...rowsOf(reference, referencePath, findings), ...rowsOf(leftOut, leftOutPath, findings)];
  for (const row of rows) {
    if (row.document === leftOutPath && (row.cells.get("Reason") ?? "") === "") findings.push(`${leftOutPath}:${String(row.line)}: the row gives no reason`);
  }
  const mentionsIn = (section: string, columns: readonly string[], keys: (cell: string) => readonly string[]): Mention[] =>
    rows.filter((row) => row.section === section && columns.includes(row.column)).flatMap((row) => keys(row.cell).map((key) => ({ key, row })));
  const engine = engineCodes(sources);
  const { events, unread } = logEvents(sources);
  const diagnoses = objectValues(sources, "FailureDiagnosis");
  const secured = [...objectValues(sources, "settingNames").keys()];
  /** A diagnosed failure is named by how its message begins, which a person searches the log for. */
  const diagnosisMentions = mentionsIn("Lines in the log", ["Message begins with"], (cell) => [beginning(cell)]).map(({ key, row }) => {
    const meant = [...diagnoses.keys()].filter((message) => message.startsWith(key));
    if (meant.length > 1) findings.push(`${row.document}:${String(row.line)}: ${String(meant.length)} messages begin with "${key}": quote more of it`);
    return { key: meant[0] ?? key, row };
  });
  const sets = [
    { set: "limits", section: "Limits", entries: limits(register), mentions: mentionsIn("Limits", ["Entry", "Entries"], (cell) => [...cell.matchAll(/CIB-LIM-\d{4}/gu)].map((match) => match[0])), shown: (key: string) => key },
    { set: "answers", section: "Codes in an answer", entries: objectValues(sources, "PublicApiErrorCode"), mentions: mentionsIn("Codes in an answer", ["Code", "Codes"], backticked), shown: (key: string) => `\`${key}\`` },
    { set: "engine codes", section: "Codes from the engine", entries: engine.codes, mentions: mentionsIn("Codes from the engine", ["Code", "Codes"], backticked), shown: (key: string) => `\`${key}\`` },
    { set: "settings", section: "Settings", entries: settings(sources, secured), mentions: mentionsIn("Settings", ["Setting", "Settings"], backticked), shown: (key: string) => `\`${key}\`` },
    { set: "log events", section: "Lines in the log", entries: events, mentions: mentionsIn("Lines in the log", ["Event", "Events"], backticked), shown: (key: string) => `\`${key}\`` },
    { set: "diagnoses", section: "Lines in the log", entries: diagnoses, mentions: diagnosisMentions, shown: shortly },
  ];
  for (const { set, section, entries, mentions, shown } of sets) {
    if (entries.size === 0) findings.push(`No ${set} were found in the sources; the reader is broken or they have moved`);
    findings.push(...compare(set, section, entries, mentions, shown));
  }
  if (engine.formed === 0) findings.push("No capacity codes were found: `capacityCodePrefix` or `CapacityBound` has moved");
  if (secured.length === 0) findings.push("No names of a secured connection were found: `settingNames` has moved");
  return [...findings, ...unread, ...timeFindings(sources, rows), ...quotedFindings(sources, rows)];
}
