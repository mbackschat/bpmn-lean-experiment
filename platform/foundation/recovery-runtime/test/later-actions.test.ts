/**
 * Both views of what people did with an instance (`later-actions.ts`) name the tables they read. The lists would tell an instance as read
 * just now after an action from a table that the views lack, so every command that the platform sends to an instance is held against them.
 */
import assert from "node:assert/strict";
import { existsSync, readFileSync, readdirSync } from "node:fs";
import { test } from "node:test";

import { anyKeySql, owedReadingsSql } from "@bpmn-lean/platform-recovery-runtime";

const platform = new URL("../../../", import.meta.url);

/** The action kinds under which a command to one instance is stored, by the engine's function that sends it. */
const kindsOfCommand: Readonly<Record<string, readonly string[]>> = {
  completeWork: ["completeTask"],
  submitEngineIncidentOperation: ["retryIncident", "cancelIncidentProcess"],
  cancelEngineProcess: ["cancelInstance"],
  releaseEngineHold: ["releaseHeldStep"],
  // Which instance takes a message only the engine tells: the mark of its step has it read.
  publishEngineMessage: [],
  // Only asks what became of such a message.
  observeEnginePopulationResult: [],
};

/** The functions of the engine that the gateway calls with a command's identity. */
function sentCommands(): readonly string[] {
  const directory = new URL("foundation/engine-gateway/src/", platform);
  const sent = new Set<string>();
  for (const name of readdirSync(directory).filter((each) => each.endsWith(".ts"))) {
    const source = readFileSync(new URL(name, directory), "utf8");
    const imported = [...source.matchAll(/import \{([^}]*)\} from "@bpmn-lean\/engine-api"/gu)].flatMap(([, names]) => names!.match(/\b[a-z]\w*/gu) ?? []);
    for (const [, called, given] of source.matchAll(/\b(\w+)\(\{([\s\S]*?)\);/gu)) {
      if (imported.includes(called!) && /\bcommandId\b/u.test(given!)) sent.add(called!);
    }
  }
  return [...sent].toSorted();
}

/** All migrations of the shared database in their order. */
function migrations(): string {
  const files = ["foundation", "modules"].flatMap((group) => readdirSync(new URL(`${group}/`, platform)).flatMap((name) => {
    const directory = new URL(`${group}/${name}/migrations/`, platform);
    if (!existsSync(directory)) return [];
    return readdirSync(directory).filter((file) => file.endsWith(".sql")).map((file) => ({ file, text: readFileSync(new URL(file, directory), "utf8") }));
  }));
  return files.toSorted((left, right) => left.file < right.file ? -1 : 1).reduce((all, { text }) => `${all}\n${text}`, "");
}

const sql = migrations();
const viewOf = (name: string): string => [...sql.matchAll(new RegExp(`CREATE (?:OR REPLACE )?VIEW bpmn_platform\\.${name} [\\s\\S]*?;`, "gu"))].at(-1)![0];

test("every kind of command that the platform sends to an instance is one of an action that the views have", () => {
  assert.deepEqual(sentCommands(), Object.keys(kindsOfCommand).toSorted(), "a new command names its kinds here, and its table in both views");
  const [stored] = [...sql.matchAll(/ALTER TABLE bpmn_platform\.operate_incident_actions\b[^;]*?action_kind IN \(([^)]*)\)/gu)].toReversed();
  const known = [...viewOf("committed_instance_actions").matchAll(/'(\w+)'::text, event\.event_json/gu), ...stored![1]!.matchAll(/'(\w+)'/gu)].map(([, kind]) => kind);
  assert.deepEqual(known.toSorted(), Object.values(kindsOfCommand).flat().toSorted());
});

test("both views read every table of audit events that say what became of an action", () => {
  const tables = [...sql.matchAll(/CREATE TABLE bpmn_platform\.(\w+_outbox) \(([\s\S]*?)\n\);/gu)].filter(([, , columns]) => /\baction_outcome\b/u.test(columns!)).map(([, name]) => name!);
  assert.equal(tables.length, 2);
  for (const view of ["committed_instance_actions", "possible_instance_changes"]) {
    const read = [...viewOf(view).matchAll(/FROM bpmn_platform\.(\w+)/gu)].map(([, name]) => name!);
    assert.deepEqual(read.toSorted(), tables.toSorted(), view);
  }
});

test("an instance is read again after just those events that may have changed it, each found by an index of their own", () => {
  const spaced = (text: string) => text.replaceAll(/\s+/gu, " ").trim();
  const changing = [...viewOf("possible_instance_changes").matchAll(/FROM (bpmn_platform\.\w+)\s+WHERE ([^;]*?)(?=\s*UNION|;)/gu)].map(([, table, are]) => [table, `reading_owed AND ${spaced(are!)}`]);
  assert.equal(changing.length, 2);
  const indexed = [...sql.matchAll(/CREATE INDEX \w+_owed_idx ON (bpmn_platform\.\w+) \(hosting_process_instance_id\)\s+WHERE ([^;]*);/gu)].map(([, table, are]) => [table, spaced(are!)]);
  assert.deepEqual(indexed.toSorted(), changing.toSorted());
  assert.deepEqual(owedReadingsSql.toSorted(), changing.map(([table, are]) => `SELECT hosting_process_instance_id AS candidate_key FROM ${table!} WHERE ${are!} AND ${anyKeySql("hosting_process_instance_id")}`).toSorted());
});
