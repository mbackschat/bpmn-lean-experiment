import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";

import { recordedEventCountText } from "../src/recorded-event-count.ts";

test("a history counts its rows as events, never as actions", async () => {
  // Two repairs, each reserved, uncertain and then committed.
  const events = ["repair-1", "repair-2"].flatMap((actionId) =>
    ["reserved", "indeterminate", "committed"].map((outcome) => ({ actionId, outcome })));
  assert.equal(recordedEventCountText(events.length), "6 recorded events shown.");
  assert.equal(recordedEventCountText(1), "1 recorded event shown.");
  assert.equal(recordedEventCountText(0), "0 recorded events shown.");
  for (const view of ["action-history-stream.tsx", "incident-audit-panel.tsx"]) {
    const source = await readFile(new URL(`../src/${view}`, import.meta.url), "utf8");
    assert.match(source, /recordedEventCountText\(history\.events\.length\)/u, view);
    assert.doesNotMatch(source, /actions shown/u, view);
  }
});
