/** Holds the two operations documents to the sets they claim to list completely, and shows that each comparison can fail. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { tokenizeTypeScript } from "./kernel-guard-scan.ts";
import type { Source } from "./kernel-guard-scan.ts";
import { operationsFindings, repositoryInputs } from "./operations-reference.ts";
import type { OperationsInputs } from "./operations-reference.ts";

test("every limit, code, setting, log line and time stands once in the operations reference or in what it leaves out", () => {
  assert.deepEqual(operationsFindings(repositoryInputs()), []);
});

const source = (file: string, text: string): Source => ({ file, text, nonblank: 0, ...tokenizeTypeScript(text) });

/** One entry of every set, so that each seeded change below breaks one comparison alone. */
const code = {
  "platform/contracts/src/definitions.ts": `export const PublicApiErrorCode = { Conflict: "conflict" } as const;`,
  "platform/contracts/src/diagnosed-failure.ts": `export const FailureDiagnosis = { SignInTwice: "A header came twice; the gateway must remove it" } as const;`,
  "packages/temporal-host/src/capacity.ts": `export const capacityCodePrefix = "host.capacity.";
export enum CapacityBound { Program = "program" }
const otherTimes = { runMs: 10_000 } as const;`,
  "packages/temporal-host/src/run.ts": `export const refusal = "host.chain.movedOn";
const waitMs = 2 * 30_000;`,
  "platform/apps/server/src/config.ts": `read(environment, "PLATFORM_PORT"); writeFactLine({ event: "serverFailure" });
process.stderr.write("The server says this in plain words");`,
  "packages/temporal-host/src/temporal-server.ts": `const settingNames = { caFile: "TLS_CA_FILE" } as const;
export type TemporalSettingsPrefix = "PLATFORM_TEMPORAL_";`,
};

const reference = `## Limits
| What you see | Entry |
|---|---|
| a | [CIB-LIM-0001](x) |

## Codes in an answer
| Code | What it means |
|---|---|
| \`conflict\` | a |

## Codes from the engine
| Code | What it means |
|---|---|
| \`host.chain.movedOn\` | a |
| \`host.capacity.program\` | a |

## Settings
| Setting | What it sets |
|---|---|
| \`PLATFORM_PORT\` | a |
| \`PLATFORM_TEMPORAL_TLS\` or \`PLATFORM_TEMPORAL_TLS_CA_FILE\` | a |

## Lines in the log
| Event | What to do |
|---|---|
| \`serverFailure\` | a |

| Message begins with | What to do |
|---|---|
| A header came twice… | a |

| Line holds | What to do |
|---|---|
| The server says this… | a |

## Times
| What waits | How long | Constant |
|---|---|---|
| a | 1 min | \`waitMs\` |

| What waits | How long | Group constant |
|---|---|---|
| a | 10 s | \`otherTimes.runMs\` |
`;

/** Each section of what is left out, with an empty table for each key column to which a seeded row can be added. */
const leftOutColumns = [
  ["Limits", ["Entries"]], ["Codes in an answer", ["Codes"]], ["Codes from the engine", ["Codes"]], ["Settings", ["Settings"]],
  ["Lines in the log", ["Events", "Message begins with"]], ["Times", ["Constants"]],
] as const;
const emptyTable = (column: string): string => `| Reason | ${column} |\n|---|---|\n`;
const leftOut = leftOutColumns.map(([section, columns]) => `## ${section}\n${columns.map(emptyTable).join("\n")}${
  section === "Codes from the engine" ? "| a prefix | `host.capacity.` |\n" : ""}`).join("\n");

function inputs(change: Partial<Record<"reference" | "leftOut" | "register", string>> & { code?: Record<string, string> } = {}): OperationsInputs {
  return {
    sources: Object.entries({ ...code, ...change.code }).map(([file, text]) => source(file, text)),
    register: change.register ?? "### CIB-LIM-0001: a\n",
    reference: change.reference ?? reference,
    leftOut: change.leftOut ?? leftOut,
  };
}

const replaced = (text: string, from: string, to: string): string => {
  assert.ok(text.includes(from), `the fixture has no ${from}`);
  return text.replace(from, () => to);
};
const without = (row: string): string => replaced(reference, `${row}\n`, "");
const only = (findings: string[], ...parts: string[]): void => {
  assert.equal(findings.length, 1, findings.join("\n"));
  for (const part of parts) assert.ok(findings[0]!.includes(part), `${findings[0]} does not say ${part}`);
};

test("the fixture is clean", () => {
  assert.deepEqual(operationsFindings(inputs()), []);
});

const sets = [
  { set: "limits", column: "Entries", row: "| a | [CIB-LIM-0001](x) |", key: "CIB-LIM-0001", entry: "CIB-LIM-0001", stale: "| a | [CIB-LIM-0002](x) |", staleKey: "CIB-LIM-0002", section: "Limits" },
  { set: "answers", column: "Codes", row: "| `conflict` | a |", key: "conflict", entry: "`conflict`", stale: "| `forbidden` | a |", staleKey: "forbidden", section: "Codes in an answer" },
  { set: "engine codes", column: "Codes", row: "| `host.chain.movedOn` | a |", key: "host.chain.movedOn", entry: "`host.chain.movedOn`", stale: "| `host.gone` | a |", staleKey: "host.gone", section: "Codes from the engine" },
  { set: "capacity codes", column: "Codes", row: "| `host.capacity.program` | a |", key: "host.capacity.program", entry: "`host.capacity.program`", stale: "| `host.capacity.gone` | a |", staleKey: "host.capacity.gone", section: "Codes from the engine" },
  { set: "settings", column: "Settings", row: "| `PLATFORM_PORT` | a |", key: "PLATFORM_PORT", entry: "`PLATFORM_PORT`", stale: "| `PLATFORM_GONE` | a |", staleKey: "PLATFORM_GONE", section: "Settings" },
  { set: "events", column: "Events", row: "| `serverFailure` | a |", key: "serverFailure", entry: "`serverFailure`", stale: "| `goneFailure` | a |", staleKey: "goneFailure", section: "Lines in the log" },
  { set: "diagnoses", column: "Message begins with", row: "| A header came twice… | a |", key: "A header came twice", entry: "A header came twice…", stale: "| A header went missing… | a |", staleKey: "A header went missing", section: "Lines in the log" },
  { set: "times", column: "Constants", row: "| a | 1 min | `waitMs` |", key: "waitMs", entry: "`waitMs`", stale: "| a | 1 min | `goneMs` |", staleKey: "goneMs", section: "Times" },
] as const;

for (const { set, row, key, entry, column, stale, staleKey, section } of sets) {
  test(`${set}: a missing row, a stale one and a row twice or in both documents are each reported`, () => {
    only(operationsFindings(inputs({ reference: without(row) })), key, `"${section}"`, "OPERATIONS-REFERENCE-GUIDE.md");
    only(operationsFindings(inputs({ reference: replaced(reference, row, `${row}\n${stale}`) })), staleKey, "remove");
    only(operationsFindings(inputs({ reference: replaced(reference, row, `${row}\n${row}`) })), key, "twice");
    const [before, after] = leftOut.split(`## ${section}\n`) as [string, string];
    const added = replaced(after, emptyTable(column), `${emptyTable(column)}| a | ${entry} |\n`);
    only(operationsFindings(inputs({ leftOut: `${before}## ${section}\n${added}` })), key, "both");
  });
}

test("a plain line that no source writes, and a grouped time that no source holds, are reported", () => {
  only(operationsFindings(inputs({ reference: replaced(reference, "The server says this…", "The server said that…") })), "The server said that", "remove");
  only(operationsFindings(inputs({ reference: replaced(reference, "`otherTimes.runMs`", "`otherTimes.goneMs`") })), "otherTimes.goneMs", "remove");
});

test("the settings of a secured connection are read from the names the code forms them of", () => {
  const row = "| `PLATFORM_TEMPORAL_TLS` or `PLATFORM_TEMPORAL_TLS_CA_FILE` | a |";
  only(operationsFindings(inputs({ reference: replaced(reference, row, "| `PLATFORM_TEMPORAL_TLS` | a |") })), "PLATFORM_TEMPORAL_TLS_CA_FILE", '"Settings"');
  const moved = operationsFindings(inputs({ code: { "packages/temporal-host/src/temporal-server.ts": `export type TemporalSettingsPrefix = "PLATFORM_TEMPORAL_";` } }));
  assert.ok(moved.some((finding) => finding.includes("`settingNames`")), moved.join("\n"));
});

test("a group of times that is frozen is read like one that is not", () => {
  const frozen = { "packages/temporal-host/src/frozen.ts": "export const restTimes = Object.freeze({ afterMs: 30_000 });" };
  const row = "| a | 10 s | `otherTimes.runMs` |";
  const grouped = replaced(reference, row, `${row}\n| a | 31 s | \`restTimes.afterMs\` |`);
  only(operationsFindings(inputs({ code: frozen, reference: grouped })), "restTimes.afterMs", "31 s", "30 s");
});

test("a time whose value changed is reported with the value of the code", () => {
  only(operationsFindings(inputs({ reference: replaced(reference, "| a | 1 min |", "| a | 2 min |") })), "waitMs", "2 min", "1 min");
  only(operationsFindings(inputs({ reference: replaced(reference, "| a | 10 s |", "| a | 11 s |") })), "otherTimes.runMs", "11 s", "10 s");
});

test("a second constant of a name that is already listed is reported, with its value or with its number of places", () => {
  const second = (value: string) => ({ "packages/temporal-host/src/again.ts": `const waitMs = ${value};` });
  only(operationsFindings(inputs({ code: second("5_000") })), "waitMs", "5 s");
  only(operationsFindings(inputs({ code: second("60_000") })), "waitMs", "2 places");
  assert.deepEqual(operationsFindings(inputs({ code: second("60_000"), reference: replaced(reference, "`waitMs`", "`waitMs` (×2)") })), []);
});

test("a time of a page is seen behind text of the page that leaves a bracket open", () => {
  only(operationsFindings(inputs({ code: { "platform/apps/web/src/panel.tsx": `const view = () => <p>:)</p>;
export const lateMs = 5_000;` } })), "lateMs", "5 s");
});

test("a row of what is left out needs its reason", () => {
  only(operationsFindings(inputs({ leftOut: replaced(leftOut, "| a prefix |", "| |") })), "reason");
});

const empty = [
  ["limits", { register: "no heading\n" }],
  ["answers", { code: { "platform/contracts/src/definitions.ts": "export const Other = {};" } }],
  ["engine codes", { code: { "packages/temporal-host/src/run.ts": "const waitMs = 2 * 30_000;", "packages/temporal-host/src/capacity.ts": "const otherTimes = { runMs: 10_000 } as const;" } }],
  ["settings", { code: { "platform/apps/server/src/config.ts": `writeFactLine({ event: "serverFailure" }); write("The server says this in plain words");`,
    "packages/temporal-host/src/temporal-server.ts": "export const other = 1;" } }],
  ["log events", { code: { "platform/apps/server/src/config.ts": `read("PLATFORM_PORT"); write("The server says this in plain words");` } }],
  ["diagnoses", { code: { "platform/contracts/src/diagnosed-failure.ts": "export const Other = {};" } }],
  ["times", { code: { "packages/temporal-host/src/run.ts": `export const refusal = "host.chain.movedOn";` } }],
] as const;

for (const [set, change] of empty) {
  test(`${set}: a source that yields nothing fails instead of passing`, () => {
    const findings = operationsFindings(inputs(change));
    assert.ok(findings.some((finding) => finding.startsWith(`No ${set} were found`)), findings.join("\n"));
  });
}
