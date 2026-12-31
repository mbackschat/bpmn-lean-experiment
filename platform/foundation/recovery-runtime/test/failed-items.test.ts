import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";
import { test } from "node:test";

import { isUnsettledItemSql, recoveryBounds, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";

const now = 1_000;

test("nothing waits for an item whose attempts settled nothing, or whose key names no lease", async () => {
  const database = new DatabaseSync(":memory:");
  database.function("clock_timestamp", () => now);
  database.function("get_byte", (value: SQLInputValue, index: SQLInputValue) => (value as Uint8Array)[Number(index)] ?? null);
  database.exec(`
    ATTACH ':memory:' AS bpmn_platform;
    CREATE TABLE bpmn_platform.recovery_leases (family TEXT, item_key BLOB, state TEXT, lease_expires_at INTEGER, attempt_count INTEGER);
    CREATE TABLE items (id BLOB);
  `);
  const lease = database.prepare("INSERT INTO bpmn_platform.recovery_leases VALUES (?, ?, ?, ?, ?)");
  const item = database.prepare("INSERT INTO items VALUES (?)");
  const longest = "l".repeat(recoveryBounds.itemKeyBytes);
  for (const [id, state, expiresAt, attempts, family = "test.items"] of [
    ["given up", "failed", null, 1], ["put back", "ready", null, 1], ["left twice", "leased", now, 2],
    ["not begun", "ready", null, 0], ["left once", "leased", now, 1], ["at work", "leased", now + 1, 2], ["of another family", "failed", null, 1, "test.other"],
  ] as const) {
    item.run(Buffer.from(id));
    lease.run(family, Buffer.from(id), state, expiresAt, attempts);
  }
  const strange = [Buffer.of(0xff), Buffer.concat([Buffer.of(0xff), Buffer.from("given up")]), Buffer.from(`${longest}l`)];
  for (const id of [Buffer.from("free"), Buffer.from(longest), ...strange]) item.run(id);

  const rows = database.prepare(`SELECT id FROM items WHERE ${isUnsettledItemSql("test.items", "items.id")}`).all();
  const named = (keys: readonly Uint8Array[]) => keys.map((key) => `${Buffer.from(key.subarray(0, 20)).toString("latin1")} (${String(key.byteLength)})`).toSorted();
  const ids = (found: readonly Record<string, unknown>[]) => found.map(({ id }) => id as Uint8Array);
  assert.deepEqual(named(ids(rows)), named([...["given up", "put back", "left twice"].map((id) => Buffer.from(id)), ...strange]));

  // They are exactly the keys that the pager replaces by one of its own, under which no lease of the item is found.
  const all = database.prepare("SELECT id, false AS wrapped FROM items").all();
  const page = await new RecoveryCandidatePager().page({ query: async () => ({ rows: all }) } as never,
    { family: "test.items", text: "", key: { columns: "id", place: "$2", of: ({ id }) => [id] } }, 100);
  const own = new Set(named(page));
  assert.deepEqual(named(ids(all)).filter((key) => !own.has(key)), named(strange));
});
