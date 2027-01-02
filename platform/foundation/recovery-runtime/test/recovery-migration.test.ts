import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

test("binds the name of each migration to its exact bytes", async () => {
  const directory = fileURLToPath(new URL("../migrations", import.meta.url));
  const names = (await readdir(directory)).toSorted();
  const labels = ["0006_recovery-leases", "0022_snapshot-failures-read-again", "0026_snapshot-failures-told-as-unread", "0031_snapshot-closed-count", "0043_lists-of-open-items", "0047_later-actions-and-settled-losses", "0052_instance-readings", "0056_due-readings", "0065_deleted-instances", "0066_tried-leases", "0067_pages-of-open-tasks", "0068_near-look-at-ends"];
  assert.deepEqual(names, await Promise.all(labels.map(async (label) => {
    const name = names.find((candidate) => candidate.startsWith(`${label}__`)) ?? assert.fail(label);
    const digest = createHash("sha256").update(await readFile(`${directory}/${name}`)).digest("hex");
    return `${label}__${digest}.sql`;
  })));
});
