import type { DecisionElsewhere, StoredDecisionFile } from "./contracts.js";

const sha256Pattern = /^[0-9a-f]{64}$/u;
const controlCharacter = /\p{Cc}/u;

/** A detached copy of `file`; what the engine never answers for one it read throws, so no row keeps it. */
export function requireDecisionFile(file: StoredDecisionFile): StoredDecisionFile {
  const { name, sha256, byteLength, decisions } = file;
  requireText(name, "name");
  if (controlCharacter.test(name)) throw new TypeError("a stored DMN file has an invalid name");
  if (typeof sha256 !== "string" || !sha256Pattern.test(sha256)) throw new TypeError("a stored DMN file has an invalid digest");
  if (!Number.isSafeInteger(byteLength) || byteLength <= 0) throw new TypeError("a stored DMN file has an invalid length");
  if (!Array.isArray(decisions)) throw new TypeError("a stored DMN file has no list of decisions");
  for (const decision of decisions) requireText(decision, "decision");
  return { name, sha256, byteLength, decisions: [...decisions] };
}

/** The columns both stores keep of a file, in the order in which `decisionFileSqlValues` gives their values. */
export const decisionFileSqlColumns = "name, sha256, byte_length, decisions_json";

export function decisionFileSqlValues(file: StoredDecisionFile): readonly [string, string, number, string] {
  const { name, sha256, byteLength, decisions } = requireDecisionFile(file);
  return [name, sha256, byteLength, JSON.stringify(decisions)];
}

/** The rows of one version as its files, in the order of their names, which no store's own order is. */
export function decodeDecisionFiles(rows: ReadonlyArray<Readonly<Record<string, unknown>>>): ReadonlyArray<StoredDecisionFile> {
  return rows.map((row) => requireDecisionFile({
    name: row.name as string, sha256: row.sha256 as string, byteLength: row.byte_length as number,
    decisions: JSON.parse(String(row.decisions_json)) as string[],
  })).sort((left, right) => byText(left.name, right.name));
}

export function byDecisionThenProcess(left: DecisionElsewhere, right: DecisionElsewhere): number {
  return byText(left.decision, right.decision) || byText(left.processId, right.processId);
}

function byText(left: string, right: string): number {
  return left < right ? -1 : left > right ? 1 : 0;
}

function requireText(value: unknown, what: string): void {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new TypeError(`a stored DMN file has an invalid ${what}`);
  }
}
