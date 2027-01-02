/** How the decision to delete ended instances, and then their clearing, join what the three modules answer. What they answer is asked over the real database elsewhere. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PostgresqlQuery, PostgresqlRow } from "@bpmn-lean/platform-postgresql-runtime";

import { clearDeletions } from "../dist/deletion-clearing.js";
import { decideDeletions } from "../dist/deletion-decision.js";

const key = (name: string): string => Buffer.from(name).toString("hex");
const names = (value: unknown): readonly string[] => (value as readonly Uint8Array[]).map((bytes) => Buffer.from(bytes).toString());

/** A session that answers each statement with the rows of the first pattern it has. */
function answering(...answers: readonly (readonly [RegExp, readonly PostgresqlRow[]])[]) {
  const sent: PostgresqlQuery[] = [];
  const session = { query: async (query: PostgresqlQuery) => {
    sent.push(query);
    const rows = answers.find(([pattern]) => pattern.test(query.text))?.[1] ?? [];
    return { rows, rowCount: rows.length };
  } };
  const one = (pattern: RegExp) => {
    const found = sent.filter(({ text }) => pattern.test(text));
    assert.equal(found.length, 1, String(pattern));
    return found[0]!.values ?? [];
  };
  return { session: session as Parameters<typeof decideDeletions>[0], sent, one };
}

const isOn = [/AS last WHERE last\.is_on/u, [{ default_days: 30 }]] as const;
const picks = /FOR UPDATE SKIP LOCKED\s*\) AS due/u;

test("nothing is looked for while the deletion is off, and nothing is written while none is due", async () => {
  const off = answering();
  assert.deepEqual(await decideDeletions(off.session), { deleted: 0, heldBack: 0, disagreeing: [] });
  assert.equal(off.sent.length, 1);
  const idle = answering(isOn);
  assert.deepEqual(await decideDeletions(idle.session), { deleted: 0, heldBack: 0, disagreeing: [] });
  assert.equal(idle.sent.length, 3);
});

test("the instances are told before anything is written, and one that is tried alone is picked by its name", async () => {
  const { session, sent } = answering(isOn, [/FOR UPDATE OF process SKIP LOCKED/u, [{ key: key("alone"), days: 1 }]]);
  const told: [keys: readonly string[], sent: number][] = [];
  assert.deepEqual(await decideDeletions(session, { only: key("alone"), onPicked: (keys) => { told.push([keys, sent.length]); } }), { deleted: 0, heldBack: 1, disagreeing: [] });
  assert.deepEqual(told, [[[key("alone")], 3]]);
  assert.deepEqual(sent[2]!.values, [30, Buffer.from("alone")]);
});

test("nothing is picked and nobody is held back while an entry waits that does not name its instance", async () => {
  const { session, sent } = answering(isOn, [/hosting_process_instance_id IS NULL/u, [{ waits: true }]], [picks, [{ key: key("any"), days: 1 }]]);
  assert.deepEqual(await decideDeletions(session), { deleted: 0, heldBack: 0, disagreeing: [] });
  assert.equal(sent.length, 2);
});

test("an instance whose entries disagree is to be named when that is found, and again only once a day lies between two looks", async () => {
  const keys = ["found", "waiting", "lasting", "read"].map(key);
  const { session } = answering(isOn,
    [picks, keys.map((one) => ({ key: one, days: 1 }))],
    [/AS is_released/u, keys.map((one) => ({ key: one, is_released: false, obstacle: one === key("read") ? "historyBeingRead" : null }))],
    [/FROM bpmn_platform\.work_processes WHERE/u, keys.map((one) => ({ key: one }))],
    [/work_completions AS completion/u, keys.map((one) => ({ key: one, obstacle: null }))],
    [/copy\.hosting_process_instance_id <> given/u, keys.slice(0, 3).map((one) => ({ key: one }))],
    [/INSERT INTO bpmn_platform\.operate_history_deletion_held_back/u, keys.map((one, index) => ({ key: one, tries: [3, 8, 9, 9][index], is_new: index === 0 || index === 3 }))]);
  assert.deepEqual(await decideDeletions(session), { deleted: 0, heldBack: 4, disagreeing: [key("found"), key("lasting")] });
});

test("no row that a start locks is written for instances that are all held back", async () => {
  const { session, sent } = answering(isOn, [picks, [{ key: key("read"), days: 1 }]], [/AS is_released/u, [{ key: key("read"), is_released: false, obstacle: "historyBeingRead" }]]);
  assert.deepEqual(await decideDeletions(session), { deleted: 0, heldBack: 1, disagreeing: [] });
  assert.ok(sent.every(({ text }) => !text.includes("snapshot_control") && !text.includes("confirmed_process_instances")));
});

test("an instance is marked in all three records or in none, one that cannot go is held back with its reason, and the rows that every start locks come last", async () => {
  const due = ["goes", "read", "claimed", "vanished", "unconfirmed", "released", "mixed"];
  const { session, sent, one } = answering(isOn,
    [picks, due.map((name) => ({ key: key(name), days: name === "goes" ? 90 : 0 }))],
    [/AS is_released/u, due.filter((name) => name !== "vanished").map((name) => ({ key: key(name), is_released: name === "released", obstacle: name === "read" ? "historyBeingRead" : null }))],
    [/FROM bpmn_platform\.work_processes WHERE/u, ["goes", "claimed", "unconfirmed", "released", "mixed"].map((name) => ({ key: key(name) }))],
    [/work_completions AS completion/u, ["goes", "claimed", "unconfirmed", "released", "mixed"].map((name) => ({ key: key(name), obstacle: name === "claimed" ? "actionUndecided" : null }))],
    [/copy\.hosting_process_instance_id <> given/u, [{ key: key("mixed") }]],
    [/RETURNING encode\(start/u, ["goes", "released"].map((name) => ({ key: key(name) }))]);
  assert.deepEqual(await decideDeletions(session), { deleted: 2, heldBack: 5, disagreeing: [] });
  assert.equal(one(picks)[0], 30);
  assert.deepEqual(one(/work_completions AS completion/u).map(names), [["goes", "claimed", "unconfirmed", "released", "mixed"], ["released"]]);
  assert.deepEqual(names(one(/copy\.hosting_process_instance_id <> given/u)[0]), ["goes", "unconfirmed", "released", "mixed"]);
  const [noted, days] = one(/RETURNING encode\(start/u);
  assert.deepEqual([names(noted), days], [["goes", "unconfirmed", "released"], [90, 0, 0]]);
  for (const table of ["operate_process_instances", "work_processes"]) assert.deepEqual(one(new RegExp(`UPDATE bpmn_platform\\.${table} SET observation = 'deleted'`, "u")).map(names), [["goes", "released"]]);
  const [held, reasons] = one(/INSERT INTO bpmn_platform\.operate_history_deletion_held_back/u);
  assert.deepEqual(Object.fromEntries(names(held).map((name, index) => [name, (reasons as readonly string[])[index]])), {
    read: "historyBeingRead", vanished: "stateUncertain", claimed: "actionUndecided", unconfirmed: "stateUncertain", mixed: "entriesDisagree",
  });
  assert.deepEqual(sent.slice(-2).map(({ text, values }) => [/UPDATE bpmn_platform\.(\w+) SET settled_losses/u.exec(text)?.[1], values]), [["operate_incident_snapshot_control", [2]], ["work_snapshot_control", [2]]]);
  assert.ok(sent.slice(-2).every(({ text }) => text.includes("GREATEST(settled_losses + $1, 0)")), "a number that is too low stops nobody");
  assert.ok(sent.every(({ text }, index) => index >= sent.length - 2 || !text.includes("snapshot_control")));
  assert.equal(sent.length, 15, "whatever the number of instances");
});

test("of the instances that are partly cleared, always the same one of those decided on together has a fifth of each transaction for itself, however many others there are and in whatever order PostgreSQL tells them", async () => {
  for (const [others, each] of [[2, 1_000 / 2], [11, Math.floor(5_000 / 11)]] as const) {
    const [first, ...rest] = Array.from({ length: others + 1 }, (_, index) => `begun-${String(index)}`);
    const { session, sent } = answering(isOn, [/AS is_begun/u, [...rest, first!].map((name) => ({ key: key(name), is_begun: true, is_due: true, behind_ms: "0" }))]);
    await clearDeletions(session, { only: null, onPicked: () => undefined, retentionMs: null });
    rest.sort();
    const shares = sent.filter(({ text }) => text.includes("DELETE FROM bpmn_platform.operate_flow_node_occurrences WHERE")).map(({ values }) => [names(values?.[0]), values?.[1]]);
    assert.deepEqual(shares, [[[first], 1_000], [rest, each]]);
  }
});
