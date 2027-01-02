import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { replaceStepContribution, stepContribution } from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage, FlowNodeOccurrenceProjectionImage, StepContribution } from "@bpmn-lean/platform-operate";

import { registration } from "./execution-publication-fixture.ts";

type Pair = readonly [ExecutionPublicationProjectionImage | null, FlowNodeOccurrenceProjectionImage | null];
type Step = readonly [elementId: string, terminal: string | null];

/** The statements of both stores over tables of the PostgreSQL shape: the arithmetic, not the locks. */
function store() {
  const database = new DatabaseSync(":memory:");
  database.exec(`
    CREATE TABLE contributions (process_instance_id BLOB PRIMARY KEY, contribution_json TEXT);
    CREATE TABLE population (process_id BLOB, definition_version INTEGER, source_sha256 TEXT, instances INTEGER, stopped_by_engine INTEGER,
      ended_outside_engine INTEGER, stopped_unknown INTEGER, without_steps INTEGER, with_gap INTEGER, released INTEGER, PRIMARY KEY (process_id, definition_version, source_sha256));
    CREATE TABLE steps (process_id BLOB, definition_version INTEGER, source_sha256 TEXT, element_id BLOB, open_count INTEGER,
      completed_count INTEGER, cancelled_count INTEGER, PRIMARY KEY (process_id, definition_version, source_sha256, element_id));
  `);
  const tables = { contributions: "contributions", population: "population", steps: "steps", id: (text: string) => Buffer.from(text) };
  return {
    settle: (id: string, next: StepContribution | null) => {
      const prior = database.prepare("SELECT contribution_json FROM contributions WHERE process_instance_id = ?").get(Buffer.from(id));
      const statements = replaceStepContribution(tables, { ...registration.instance, processInstanceId: id },
        prior === undefined ? null : String(prior.contribution_json), next);
      for (const { text, values } of statements) {
        database.prepare(text).run(Object.fromEntries(values.map((value, index) =>
          [`$${String(index + 1)}`, value as string])));
      }
      return statements.map(({ text }) => /(?:INTO|FROM) (\w+)/u.exec(text)?.[1]);
    },
    withGap: () => database.prepare("SELECT with_gap FROM population").get()?.with_gap ?? 0,
    /** How many instances, for each reason and without steps, and the steps that count for anything. */
    totals: () => {
      const { instances = 0, stopped_by_engine: byEngine = 0, ended_outside_engine: outside = 0, without_steps: bare = 0 } =
        database.prepare("SELECT * FROM population").get() ?? {};
      return [[instances, byEngine, outside, bare], Object.fromEntries(database.prepare("SELECT * FROM steps").all()
        .map((row) => [new TextDecoder().decode(row.element_id as Uint8Array), [row.open_count, row.completed_count, row.cancelled_count]] as const)
        .filter(([, counts]) => counts.some((amount) => amount !== 0)).toSorted(([left], [right]) => left < right ? -1 : 1))];
    },
  };
}

/** Both projections of an instance, whole at `head` where nothing else is said. */
function pair(head: number, status: string, steps: readonly Step[], changed: Readonly<{ stopped?: string; execution?: object; occurrences?: object }> = {}): Pair {
  const { stopped, execution, occurrences } = changed;
  const whole = { status: "healthy", headRevision: head, producerHeadRevision: head, batches: [] };
  return [
    { ...whole, current: { revision: head, state: { status }, ...(stopped === undefined ? {} : { stopped }) }, ...execution },
    { ...whole, occurrences: steps.map(([elementId, terminal], index) => ({
      occurrence: { processInstanceId: "one", elementId, activation: index + 1, role: "element" }, terminal })), ...occurrences },
  ] as never;
}
const contributed = (projections: Pair) => stepContribution("one", ...projections);
const ended: readonly Step[] = [["Start", "completed"], ["Task", "completed"]];
const open: readonly Step[] = [["Start", "completed"], ["Task", null]];

test("an instance contributes while both projections are whole together, and finally once nothing can follow", () => {
  const steps = [["Start", 0, 1, 0], ["Task", 1, 0, 0]];
  const done = [["Start", 0, 1, 0], ["Task", 0, 1, 0]];
  const contributions = (projections: Pair) => {
    const made = contributed(projections);
    return made === null ? null : [made.final, made.stopped, made.steps];
  };
  assert.deepEqual(contributions(pair(2, "running", open)), [false, null, steps]);
  assert.deepEqual(contributions(pair(3, "completed", ended)), [true, null, done]);
  assert.deepEqual(contributions(pair(3, "completed", ended, { occurrences: { status: "unavailable" } })), [true, null, done], "the engine did not answer since");
  assert.deepEqual(contributions(pair(3, "failed", open)), [false, null, steps], "a step of an ended instance cannot stay open");
  assert.deepEqual(contributions(pair(2, "running", open, { stopped: "stoppedByEngine" })), [true, "stoppedByEngine", steps]);
  assert.deepEqual(contributions(pair(3, "running", open, { stopped: "stoppedByEngine", occurrences: { status: "endedOutside", headRevision: 2 } })), [true, "stoppedByEngine", null]);
  const outside = { status: "endedOutside" };
  assert.deepEqual(contributions(pair(2, "running", open, { execution: outside })), [true, "endedOutsideEngine", steps]);
  assert.deepEqual(contributions(pair(3, "running", open, { execution: outside, occurrences: { headRevision: 2 } })), [true, "endedOutsideEngine", null]);
  assert.deepEqual(contributions([pair(2, "running", open, { execution: outside })[0], null]), [true, "endedOutsideEngine", null]);
  for (const [why, projections] of Object.entries<Pair>({
    "nothing is stored": [null, null],
    "no steps are stored": [pair(2, "running", open)[0], null],
    "the execution is ahead, and the engine has more steps": pair(4, "completed", ended, { occurrences: { headRevision: 2, producerHeadRevision: 3 } }),
    "the execution is ahead and contradicts the engine": pair(3, "running", open, { execution: { status: "gap" }, occurrences: { headRevision: 2, producerHeadRevision: 2 } }),
    "the engine has more": pair(3, "completed", ended, { execution: { producerHeadRevision: 4 } }),
    "no state was read": pair(3, "completed", ended, { execution: { current: null } }),
    "the execution contradicts the engine": pair(3, "completed", ended, { execution: { status: "gap" } }),
    "the steps contradict the engine": pair(3, "completed", ended, { occurrences: { status: "gap" } }),
    "the steps can be read no more, though the instance ended itself": pair(3, "completed", ended, { occurrences: { status: "endedOutside" } }),
  })) assert.equal(contributed(projections), null, why);
});

test("while its steps are behind the execution, an instance counts as it was at their revision, where it still ran", () => {
  const behind = { headRevision: 2, producerHeadRevision: 2 };
  const asItWas = { headRevision: 2, final: false, stopped: null, steps: [["Start", 0, 1, 0], ["Task", 1, 0, 0]] };
  for (const [why, projections] of Object.entries<Pair>({
    "it goes on": pair(3, "running", open, { occurrences: behind }),
    "it goes on, and its state was not read": pair(3, "running", open, { execution: { current: null }, occurrences: behind }),
    "it completed": pair(3, "completed", open, { occurrences: behind }),
    "the engine stopped it": pair(3, "running", open, { stopped: "stoppedByEngine", occurrences: behind }),
  })) assert.deepEqual(contributed(projections), asItWas, why);
});

test("a contribution counts the steps of the instance's own diagram alone", () => {
  const steps = [["B", "completed"], ["A", "cancelled"], ["B", null]] as const;
  const [execution, occurrences] = pair(1, "running", steps);
  const more = [
    { occurrence: { processInstanceId: "called", elementId: "Inner", activation: 1, role: "element" }, terminal: "completed" },
    { occurrence: { processInstanceId: "one", elementId: "B", activation: 1, role: "multiInstanceBody" }, terminal: null },
  ];
  assert.deepEqual(contributed([execution, { ...occurrences!, occurrences: [...occurrences!.occurrences, ...more as never[]] }])?.steps, [["A", 0, 0, 1], ["B", 1, 1, 0]]);
});

test("an instance with a gap adds no steps, whatever is retained of them, and is counted apart from the stopped ones", () => {
  const lost = { status: "lost" };
  const gap = (final: boolean, stopped: string | null, headRevision = 2) => ({ headRevision, final, stopped, steps: null, gap: true });
  assert.deepEqual(contributed(pair(3, "running", open, { occurrences: { ...lost, headRevision: 2 } })), gap(false, null));
  assert.deepEqual(contributed(pair(3, "completed", ended, { occurrences: lost })), gap(true, null, 3), "also where they would be whole");
  assert.deepEqual(contributed(pair(3, "running", open, { stopped: "stoppedByEngine", occurrences: { ...lost, headRevision: 2 } })), gap(true, "stoppedByEngine"));
  assert.deepEqual(contributed(pair(3, "running", open, { execution: { status: "endedOutside" }, occurrences: { ...lost, headRevision: 2 } })), gap(true, "endedOutsideEngine"));
  const { settle, totals, withGap } = store();
  settle("one", contributed(pair(3, "running", open, { occurrences: lost })));
  assert.deepEqual([totals(), withGap()], [[[0, 0, 0, 0], {}], 0], "it still runs");
  settle("one", contributed(pair(3, "completed", ended, { occurrences: lost })));
  settle("two", contributed(pair(3, "running", open, { stopped: "stoppedByEngine", occurrences: lost })));
  assert.deepEqual([totals(), withGap()], [[[2, 1, 0, 0], {}], 2]);
  settle("one", contributed(pair(3, "completed", ended)));
  assert.equal(withGap(), 1);
});

test("the totals hold a finished instance once, however often and in whichever way it is read", () => {
  const { settle, totals } = store();
  const none = [[0, 0, 0, 0], {}];
  settle("one", contributed(pair(2, "running", open)));
  assert.deepEqual(totals(), none);
  settle("one", contributed(pair(3, "completed", ended, { occurrences: { headRevision: 2, producerHeadRevision: 2 } })));
  assert.deepEqual(totals(), none);
  const once = [[1, 0, 0, 0], { Start: [0, 1, 0], Task: [0, 1, 0] }];
  assert.deepEqual(settle("one", contributed(pair(3, "completed", ended))), ["contributions", "population", "steps"]);
  assert.deepEqual(totals(), once);
  assert.deepEqual(settle("one", contributed(pair(3, "completed", ended))), [], "a page read again writes nothing");
  // Replaced by a rebuilt history, marked as a gap, and whole again.
  settle("one", contributed(pair(3, "completed", [["Start", "completed"], ["Other", "cancelled"]])));
  assert.deepEqual(totals(), [[1, 0, 0, 0], { Other: [0, 0, 1], Start: [0, 1, 0] }]);
  settle("one", contributed(pair(3, "completed", ended, { occurrences: { status: "gap" } })));
  assert.deepEqual(totals(), none);
  settle("one", contributed(pair(3, "completed", ended)));
  assert.deepEqual(totals(), once);
});

test("a stopped instance enters with its reason, which may arrive after the last step and change once more", () => {
  const { settle, totals } = store();
  settle("one", contributed(pair(2, "running", open)));
  settle("one", contributed(pair(2, "running", open, { stopped: "stoppedByEngine" })));
  assert.deepEqual(totals(), [[1, 1, 0, 0], { Start: [0, 1, 0], Task: [1, 0, 0] }]);
  settle("two", contributed(pair(3, "running", open, { execution: { status: "endedOutside" }, occurrences: { headRevision: 1 } })));
  assert.deepEqual(totals(), [[2, 1, 1, 1], { Start: [0, 1, 0], Task: [1, 0, 0] }]);
  settle("two", contributed(pair(4, "completed", ended)));
  assert.deepEqual(totals(), [[2, 1, 0, 0], { Start: [0, 2, 0], Task: [1, 1, 0] }]);
});

test("the totals equal a fresh count after any order of readings", () => {
  const { settle, totals } = store();
  const last = new Map<string, StepContribution | null>();
  let seed = 7;
  const next = (below: number) => { seed = (seed * 48271) % 2147483647; return seed % below; };
  const states = [
    pair(2, "running", open), pair(2, "running", open, { stopped: "stoppedByEngine" }), pair(2, "running", open, { execution: { status: "endedOutside" } }),
    pair(3, "completed", ended), pair(3, "terminated", [["Start", "completed"], ["Task", "cancelled"]]),
    pair(4, "completed", ended, { occurrences: { headRevision: 3, producerHeadRevision: 3 } }),
  ].map(contributed);
  for (let step = 0; step < 400; step += 1) {
    const id = `instance-${String(next(5))}`;
    const state = states[next(states.length)]!;
    last.set(id, state);
    settle(id, state);
  }
  const fresh = store();
  for (const [id, state] of last) fresh.settle(id, state);
  assert.deepEqual(totals(), fresh.totals());
});

test("ids of any characters and more steps than one statement takes are counted exactly", () => {
  const { settle, totals } = store();
  const odd = ["\u0000", "\u0000\u0001", "\"terminal\":null", "\u2028", "\u{1F600}", "__proto__"];
  const steps = [...odd, ...Array.from({ length: 2_500 }, (_, index) => `Step_${String(index).padStart(4, "0")}`)];
  assert.deepEqual(settle("one\u0000", contributed(pair(3, "completed", steps.map((elementId) => [elementId, "completed"] as const)))),
    ["contributions", "population", "steps", "steps", "steps"], "whoever has the row of the version waits for nobody at its steps");
  settle("two\u0000", contributed(pair(3, "completed", odd.map((elementId) => [elementId, "cancelled"] as const))));
  const [instances, counted] = totals() as [number[], Record<string, number[]>];
  assert.equal(instances[0], 2);
  assert.equal(Object.keys(counted).length, steps.length);
  for (const elementId of odd) assert.deepEqual(counted[elementId], [0, 1, 1], JSON.stringify(elementId));
  settle("one\u0000", null);
  settle("two\u0000", null);
  assert.deepEqual(totals(), [[0, 0, 0, 0], {}]);
});
