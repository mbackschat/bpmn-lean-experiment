/**
 * The schedule oracle's observation keys (`schedule-oracle.ts`) beside K3's `scheduleDisagreement`
 * (`schedule-agreement.ts`), on one table of two orders' committed states. Both compare a state observation and a host
 * view; the order of a list is data, so a list a model's variables hold differs in either comparator when it is
 * reordered, and only two paths are excused by design: the facts in run order (the journal and an input's writes, opened
 * items and decisions), multisets of whole entries, and the population's broadcast intents (issue #216). The comparators differ in exactly one row: a pure permutation of the intents is the
 * oracle's `listOrder`, which fails no lane, and a disagreement of the sweep, which excuses only those facts.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { JsonValue } from "@bpmn-lean/kernel";

import { Action, policy } from "./schedule-oracle-gate.ts";
import { keysOfView, RaceTier, tierBetween } from "./schedule-oracle.ts";
import { scheduleDisagreement } from "./schedule-agreement.ts";

type Json = Record<string, unknown>;

/** A committed state's host view and state observation, in the shapes `hostViewJson` and `observationJson` publish. */
type Observed = Readonly<{ view: Json; state: Json }>;

type Parts = Readonly<{
  variables?: readonly Json[];
  scopes?: readonly Json[];
  journal?: readonly Json[];
  openWaits?: readonly Json[];
  intents?: readonly Json[];
  writes?: readonly Json[];
  opened?: readonly Json[];
  decisions?: readonly Json[];
}>;

const text = (value: string): Json => ({ kind: "string", value });
const stringList = (...items: string[]): Json => ({ kind: "stringList", value: items });
const binding = (name: string, value: Json): Json => ({ name, value });

/** The state observation publishes open waits in a canonical order, whatever order the host view lists them in. */
const canonical = (waits: readonly Json[]): Json[] => {
  const elementOf = (wait: Json): string => String((wait.id as Json).elementId);
  return [...waits].sort((left, right) => (elementOf(left) < elementOf(right) ? -1 : elementOf(left) > elementOf(right) ? 1 : 0));
};

const observed = ({ variables = [], scopes = [], journal = [], openWaits = [], intents = [], ...facts }: Parts): Observed => {
  const broadcasts = intents.length === 0 ? {} : { broadcasts: intents };
  return {
    view: { status: "running", openWaits, journal, ...facts, ...broadcasts },
    state: { kind: "state", instanceId: "I", status: "running", logicalTimeMs: 0, variables, scopes, openWaits: canonical(openWaits), ...broadcasts },
  };
};

const key = (flow: string): Json => ({ processInstanceId: "I", elementId: flow, activation: 1, role: "element" });
/** A journal entry with two started facts, so that its own lists have an order. */
const entry = (flow: string, started: readonly string[] = [flow]): Json =>
  ({ cause: { kind: "arrive", flow }, element: flow, started: started.map((id) => ({ occurrence: key(id), parent: null, sourceType: "task" })), ended: [] });
const intent = (name: string): Json =>
  ({ name, variables: [], origin: { processInstanceId: "I", elementId: "T", activation: 1 } });
const wait = (id: string): Json => ({ id: { processInstanceId: "I", elementId: id, activation: 1 }, definition: null, input: null, detail: { kind: "userTask" } });

const keys = ({ view, state }: Observed, durable = "durable") => keysOfView(view, { ok: true, value: state as JsonValue }, durable);
const oracleTier = (first: Observed, second: Observed): RaceTier => tierBetween([keys(first)], [keys(second)]);
const runOf = ({ view, state }: Observed) => ({ result: state, hostViews: [view as { journal: unknown[] }] });
const sweep = (first: Observed, second: Observed): string | null => scheduleDisagreement(runOf(first), runOf(second));

const entries = [entry("a"), entry("b"), entry("c", ["c", "d"])] as const;

/** The pairs: what the oracle's tier makes of them for an admitted model, and where the sweep's comparison departs. */
const pairs: ReadonlyArray<readonly [name: string, first: Observed, second: Observed, tier: RaceTier, action: Action, sweep: string | null]> = [
  ["a reversed list variable", observed({ variables: [binding("a", stringList("x", "y"))] }), observed({ variables: [binding("a", stringList("y", "x"))] }),
    RaceTier.Data, Action.Fail, "result"],
  ["a changed list element", observed({ variables: [binding("a", stringList("x", "y"))] }), observed({ variables: [binding("a", stringList("x", "z"))] }),
    RaceTier.Data, Action.Fail, "result"],
  ["a reversed list of lists", observed({ variables: [binding("a", { kind: "list", value: [stringList("x"), stringList("y", "z")] })] }),
    observed({ variables: [binding("a", { kind: "list", value: [stringList("y", "z"), stringList("x")] })] }), RaceTier.Data, Action.Fail, "result"],
  ["a reversed list in a scope's variables", observed({ scopes: [{ variables: [binding("a", stringList("x", "y"))] }] }),
    observed({ scopes: [{ variables: [binding("a", stringList("y", "x"))] }] }), RaceTier.Data, Action.Fail, "result"],
  ["open waits the host view lists in another order", observed({ openWaits: [wait("U1"), wait("U2")] }), observed({ openWaits: [wait("U2"), wait("U1")] }),
    RaceTier.Data, Action.Fail, "host view 0"],
  ["a reordered journal", observed({ journal: [...entries] }), observed({ journal: [...entries].reverse() }), RaceTier.None, Action.Agree, null],
  ...(["writes", "opened", "decisions"] as const).flatMap((name) => [
    [`reordered ${name}`, observed({ [name]: [key("a"), key("b")] }), observed({ [name]: [key("b"), key("a")] }), RaceTier.None, Action.Agree, null],
    [`changed ${name}`, observed({ [name]: [key("a"), key("b")] }), observed({ [name]: [key("a"), key("a")] }),
      RaceTier.Journal, Action.Fail, `host view 0 ${name}`],
  ] as const),
  ["a duplicated journal entry", observed({ journal: [entries[0], entries[1]] }), observed({ journal: [entries[0], entries[1], entries[1]] }),
    RaceTier.Journal, Action.Fail, "host view 0 journal"],
  ["a journal entry whose own list is reordered", observed({ journal: [entry("c", ["c", "d"])] }), observed({ journal: [entry("c", ["d", "c"])] }),
    RaceTier.Journal, Action.Fail, "host view 0 journal"],
  ["a pure permutation of broadcast intents", observed({ intents: [intent("s1"), intent("s2")] }), observed({ intents: [intent("s2"), intent("s1")] }),
    RaceTier.ListOrder, Action.ListOrder, "result"],
  ["a changed broadcast intent", observed({ intents: [intent("s1"), intent("s2")] }), observed({ intents: [intent("s1"), intent("s3")] }),
    RaceTier.Journal, Action.Fail, "result"],
  ["a duplicated broadcast intent", observed({ intents: [intent("s1"), intent("s2")] }), observed({ intents: [intent("s1"), intent("s2"), intent("s2")] }),
    RaceTier.Journal, Action.Fail, "result"],
];

for (const [name, first, second, tier, action, disagreement] of pairs) {
  test(`schedule comparators: ${name}: the oracle reads tier ${tier}, the sweep reads ${disagreement ?? "agreement"}`, () => {
    assert.equal(oracleTier(first, second), tier);
    assert.equal(oracleTier(second, first), tier, "the tier is symmetric");
    assert.equal(policy.admitted[tier], action);
    assert.equal(sweep(first, second), disagreement);
  });
}

test("schedule comparators: the oracle and the sweep agree on every pair but a permutation of broadcast intents", () => {
  for (const [name, first, second, tier] of pairs) {
    if (tier !== RaceTier.ListOrder) assert.equal(oracleTier(first, second) === RaceTier.None, sweep(first, second) === null, name);
  }
  const excused = pairs.filter(([, , , tier]) => tier === RaceTier.ListOrder).map(([name]) => name);
  assert.deepEqual(excused, ["a pure permutation of broadcast intents"]);
});

test("schedule comparators: two orders that publish alike and commit different durable states race, which the sweep cannot see", () => {
  const published = observed({ journal: [...entries] });
  assert.equal(tierBetween([keys(published, "parked at J")], [keys(published, "parked at K")]), RaceTier.Journal);
  assert.equal(tierBetween([keys(published)], [keys(published)]), RaceTier.None);
  assert.equal(sweep(published, published), null);
});
