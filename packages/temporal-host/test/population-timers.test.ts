/**
 * The population ingress's Timer start occurrence ledger as watermarks: what it answers consumed equals the set of
 * consumed occurrences the kernel's population runner keeps (`TimerOccurrence` list), whatever order the occurrences of
 * a start are consumed in, while an in-order schedule keeps one entry per start however long it runs.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

const ledger = await import(new URL("../dist/population-timers.js", import.meta.url).href) as typeof import("../src/population-timers.ts");

/** The occurrences of an hourly cycle deployed at 0: the first strictly after `after`, every hour on. */
const hourly = (after: number | null): number | null => after === null ? 3_600_000 : (Math.floor(after / 3_600_000) + 1) * 3_600_000;
/** A bounded cycle of `count` hourly repetitions. */
const bounded = (count: number) => (after: number | null): number | null => {
  const next = hourly(after);
  return next !== null && next <= count * 3_600_000 ? next : null;
};

/** A deterministic shuffle (mulberry32), so a failing trial is reproduced by its seed. */
function shuffled<T>(items: readonly T[], seed: number): T[] {
  let state = seed >>> 0;
  const random = (): number => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4_294_967_296;
  };
  const out = [...items];
  for (let index = out.length - 1; index > 0; index -= 1) {
    const other = Math.floor(random() * (index + 1));
    [out[index], out[other]] = [out[other]!, out[index]!];
  }
  return out;
}

test("the watermark ledger answers consumed exactly for the occurrences consumed, in any order, over 300 seeded trials", () => {
  for (let seed = 1; seed <= 300; seed += 1) {
    const starts = ["A", "B"];
    const instants = Array.from({ length: 40 }, (_, index) => (index + 1) * 3_600_000);
    // A trial consumes a random subset of two starts' occurrences of two deployments, in a random order.
    const fired = shuffled(starts.flatMap((startEvent) => [1, 2].flatMap((deploymentId) =>
      shuffled(instants, seed * 7 + deploymentId).slice(0, 10 + (seed % 25)).map((dueMs) => ({ deploymentId, startEvent, dueMs })))), seed);
    let held = ledger.emptyTimerLedger;
    const kernelSet: typeof fired = [];
    for (const occurrence of fired) {
      assert.equal(ledger.timerConsumed(held, occurrence.deploymentId, occurrence.startEvent, occurrence.dueMs), false, `seed ${String(seed)}`);
      held = ledger.consumeTimer(held, occurrence.deploymentId, occurrence.startEvent, occurrence.dueMs, hourly);
      kernelSet.push(occurrence);
      for (const deploymentId of [1, 2]) {
        for (const startEvent of starts) {
          for (const dueMs of instants) {
            const kernel = kernelSet.some((spent) => spent.deploymentId === deploymentId && spent.startEvent === startEvent && spent.dueMs === dueMs);
            assert.equal(ledger.timerConsumed(held, deploymentId, startEvent, dueMs), kernel,
              `seed ${String(seed)}: ${String(deploymentId)} ${startEvent} ${String(dueMs)}`);
          }
        }
      }
    }
  }
});

test("an hourly start fired in order 5,000 times keeps one ledger entry and answers each firing consumed again", () => {
  let held = ledger.emptyTimerLedger;
  for (let index = 1; index <= 5_000; index += 1) held = ledger.consumeTimer(held, 1, "T", index * 3_600_000, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 1);
  for (const index of [1, 2_500, 5_000]) assert.equal(ledger.timerConsumed(held, 1, "T", index * 3_600_000), true);
  assert.equal(ledger.timerConsumed(held, 1, "T", 5_001 * 3_600_000), false);
});

test("a late occurrence closes the gap it left, and the prefix absorbs every occurrence consumed past it", () => {
  let held = ledger.emptyTimerLedger;
  for (const index of [1, 3, 4, 6]) held = ledger.consumeTimer(held, 1, "T", index * 3_600_000, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 4, "the prefix and three occurrences past it");
  held = ledger.consumeTimer(held, 1, "T", 2 * 3_600_000, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 2, "the prefix absorbed 2, 3 and 4; 6 waits for 5");
  held = ledger.consumeTimer(held, 1, "T", 5 * 3_600_000, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 1);
});

test("a bounded cycle's last occurrence ends its prefix, and nothing past it is ever consumed", () => {
  let held = ledger.emptyTimerLedger;
  for (const index of [1, 2, 3]) held = ledger.consumeTimer(held, 1, "T", index * 3_600_000, bounded(3));
  assert.equal(ledger.timerLedgerEntries(held), 1);
  assert.equal(ledger.timerConsumed(held, 1, "T", 3 * 3_600_000), true);
});

test("the entries a consumption would add count before it commits, and a superseded deployment's starts leave the ledger", () => {
  let held = ledger.emptyTimerLedger;
  held = ledger.consumeTimer(held, 1, "T", 2 * 3_600_000, hourly);
  held = ledger.consumeTimer(held, 2, "T", 3_600_000, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 3, "deployment 1: an empty prefix and 2; deployment 2: its prefix");
  assert.equal(ledger.timerLedgerEntries(ledger.consumeTimer(held, 1, "T", 3_600_000, hourly)), 2);
  assert.equal(ledger.timerLedgerEntries(ledger.withoutDeployments(held, new Set([1]))), 1);
});
