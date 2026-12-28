/**
 * The population ingress's Timer start occurrence ledger as ranges. While a start has at most 64 gaps, what it
 * answers consumed equals the set of consumed occurrences the kernel's population runner keeps (`TimerOccurrence` list),
 * whatever order the occurrences are consumed in; with more gaps it refuses more than the kernel, and in no order does
 * it let an occurrence start twice.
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

const hourMs = 3_600_000;
const { OccurrenceStanding, timerGapsPerStart } = ledger;
/** Enough that every second of them opens more gaps than stay open. */
const instants = Array.from({ length: 160 }, (_, index) => (index + 1) * hourMs);

/** The gaps the consumed occurrences `spent` of one start leave: the consumed runs that do not begin at its first instant. */
const gapsOf = (spent: ReadonlySet<number>): number => instants.filter((dueMs, index) => index > 0 && spent.has(dueMs) && !spent.has(instants[index - 1]!)).length;

/**
 * Consumes occurrences of two starts of two deployments in a random order, each only if the ledger lets it start and
 * `takes` accepts what its start has then consumed, and calls `check` for that start after each and for every start at
 * the end. An odd seed takes every second occurrence and a few between, the most gaps; an even one a random subset.
 */
function trial(seed: number, takes: (spent: ReadonlySet<number>) => boolean,
  check: (standing: (dueMs: number) => string, spent: ReadonlySet<number>, entries: number) => void): void {
  const starts = [[1, 0], [1, 1], [2, 0], [2, 1]] as const;
  const spent = starts.map(() => new Set<number>());
  const fired = shuffled(starts.flatMap((_, index) =>
    (seed % 2 === 0 ? shuffled(instants, seed * 7 + index).slice(0, 10 + (seed % 120))
      : [...instants.filter((_, at) => at % 2 === 1), ...shuffled(instants.filter((_, at) => at % 2 === 0), seed * 7 + index).slice(0, seed % 25)])
      .map((dueMs) => ({ index, dueMs }))), seed);
  let held = ledger.emptyTimerLedger;
  const checked = (index: number): void => {
    const [deploymentId, start] = starts[index]!;
    check((at) => ledger.occurrenceStanding(held, deploymentId, start, at), spent[index]!, ledger.timerLedgerEntries(held));
  };
  for (const { index, dueMs } of fired) {
    const [deploymentId, start] = starts[index]!;
    const after = new Set([...spent[index]!, dueMs]);
    if (!takes(after) || ledger.occurrenceStanding(held, deploymentId, start, dueMs) !== OccurrenceStanding.Unconsumed) continue;
    held = ledger.consumeTimer(held, deploymentId, start, dueMs, hourly);
    spent[index] = after;
    checked(index);
  }
  starts.forEach((_, index) => { checked(index); });
}

test("with at most 64 gaps the ledger answers consumed exactly for the occurrences consumed, in any order, over 300 seeded trials", () => {
  for (let seed = 1; seed <= 300; seed += 1) {
    trial(seed, (spent) => gapsOf(spent) <= timerGapsPerStart, (standing, spent) => {
      const wrong = instants.find((dueMs) => standing(dueMs) !== (spent.has(dueMs) ? OccurrenceStanding.Consumed : OccurrenceStanding.Unconsumed));
      assert.equal(wrong, undefined, `seed ${String(seed)}`);
    });
  }
});

test("no occurrence that started is ever free to start again, in any order and with any gaps, over 300 seeded trials", () => {
  let closed = 0;
  for (let seed = 1; seed <= 300; seed += 1) {
    trial(seed, () => true, (standing, spent, entries) => {
      const answers = instants.map(standing);
      closed += answers.filter((answer) => answer === OccurrenceStanding.Closed).length;
      const wrong = instants.find((dueMs, index) => answers[index] === (spent.has(dueMs) ? OccurrenceStanding.Unconsumed : OccurrenceStanding.Consumed));
      assert.equal(wrong, undefined, `seed ${String(seed)}: free though it started, or consumed though it did not`);
      // Only dates before all that may still start are closed.
      assert.ok(answers.lastIndexOf(OccurrenceStanding.Closed) < instants.length - timerGapsPerStart);
      assert.ok(answers.slice(0, answers.lastIndexOf(OccurrenceStanding.Closed) + 1).every((answer) => answer === OccurrenceStanding.Closed));
      assert.ok(entries <= 4 * (1 + timerGapsPerStart), `seed ${String(seed)}: ${String(entries)} entries`);
    });
  }
  assert.ok(closed > 0, "no trial closed a gap");
});

test("a gap more than stay open closes the oldest one alone", () => {
  let held = ledger.emptyTimerLedger;
  const every = (index: number) => ledger.occurrenceStanding(held, 1, 0, index * hourMs);
  // The first date and then every second one, each behind a gap.
  const last = 1 + 2 * timerGapsPerStart;
  for (let index = 1; index <= last; index += 2) held = ledger.consumeTimer(held, 1, 0, index * hourMs, hourly);
  assert.deepEqual([1, 2, 3].map(every), [OccurrenceStanding.Consumed, OccurrenceStanding.Unconsumed, OccurrenceStanding.Consumed]);
  held = ledger.consumeTimer(held, 1, 0, (last + 2) * hourMs, hourly);
  assert.deepEqual([1, 2, 3, 4, 5].map(every), [OccurrenceStanding.Closed, OccurrenceStanding.Closed, OccurrenceStanding.Closed,
    OccurrenceStanding.Unconsumed, OccurrenceStanding.Consumed]);
  assert.equal(ledger.timerLedgerEntries(held), 1 + timerGapsPerStart);
  // A date before the oldest open gap that starts late joins the range before it, which stays closed.
  held = ledger.consumeTimer(held, 1, 0, 4 * hourMs, hourly);
  assert.deepEqual([4, 5, 6].map(every), [OccurrenceStanding.Closed, OccurrenceStanding.Closed, OccurrenceStanding.Unconsumed]);
});

// A walk from the first date, or over a gap, would make a start's cost grow with its age.
test("consuming a date asks for at most two next dates, a million dates after the start and behind a gap of a million", () => {
  let asked = 0;
  const counted = (after: number | null): number | null => { asked += 1; return hourly(after); };
  let held: import("../src/population-timers.ts").TimerLedger = [[1, 0, 1_000_000 * hourMs, 0, []]];
  for (const index of [1_000_001, 2_000_002, 2_000_000, 2_000_001]) {
    asked = 0;
    held = ledger.consumeTimer(held, 1, 0, index * hourMs, counted);
    assert.ok(asked <= 2, `date ${String(index)}: ${String(asked)} next dates`);
  }
  assert.deepEqual(held, [[1, 0, 1_000_001 * hourMs, 0, [[2_000_000 * hourMs, 2_000_002 * hourMs]]]]);
});

test("an hourly start fired in order 5,000 times keeps one ledger entry and answers each firing consumed again", () => {
  let held = ledger.emptyTimerLedger;
  for (let index = 1; index <= 5_000; index += 1) held = ledger.consumeTimer(held, 1, 0, index * hourMs, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 1);
  for (const index of [1, 2_500, 5_000]) assert.equal(ledger.occurrenceStanding(held, 1, 0, index * hourMs), OccurrenceStanding.Consumed);
  assert.equal(ledger.occurrenceStanding(held, 1, 0, 5_001 * hourMs), OccurrenceStanding.Unconsumed);
});

test("a late occurrence fills the gap it left, and the ranges beside it become one", () => {
  let held = ledger.emptyTimerLedger;
  for (const index of [1, 3, 4, 6]) held = ledger.consumeTimer(held, 1, 0, index * hourMs, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 3, "the start, 3 to 4 and 6");
  held = ledger.consumeTimer(held, 1, 0, 2 * hourMs, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 2, "the start, up to 4 now, and 6 behind 5");
  held = ledger.consumeTimer(held, 1, 0, 5 * hourMs, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 1);
});

test("a bounded cycle's last occurrence ends its range, and nothing past it is ever consumed", () => {
  let held = ledger.emptyTimerLedger;
  for (const index of [1, 2, 3]) held = ledger.consumeTimer(held, 1, 0, index * hourMs, bounded(3));
  assert.equal(ledger.timerLedgerEntries(held), 1);
  assert.equal(ledger.occurrenceStanding(held, 1, 0, 3 * hourMs), OccurrenceStanding.Consumed);
});

test("the entries a consumption would add count before it commits, and a superseded deployment's starts leave the ledger", () => {
  let held = ledger.emptyTimerLedger;
  held = ledger.consumeTimer(held, 1, 0, 2 * hourMs, hourly);
  held = ledger.consumeTimer(held, 2, 0, hourMs, hourly);
  assert.equal(ledger.timerLedgerEntries(held), 3, "deployment 1: its start and 2 behind 1; deployment 2: its start");
  assert.equal(ledger.timerLedgerEntries(ledger.consumeTimer(held, 1, 0, hourMs, hourly)), 2);
  assert.equal(ledger.timerLedgerEntries(ledger.withoutDeployments(held, new Set([1]))), 1);
});
