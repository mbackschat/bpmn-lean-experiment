import assert from "node:assert/strict";
import { test } from "node:test";

import {
  ComparisonKind,
  DifferentialTarget,
  DisagreementKind,
  compareTargetResults,
  disagreementLocation,
  foldSynchronousEffects,
} from "@bpmn-lean/differential";
import type {
  CanonicalResult,
  Comparison,
  ScenarioDisagreement,
} from "@bpmn-lean/differential";

function requireDisagreement(comparison: Comparison): ScenarioDisagreement {
  assert.ok(
    comparison.kind === ComparisonKind.Disagreement,
    "the comparison must classify a disagreement",
  );
  return comparison.disagreement;
}

const wait = (elementId: string, kind: string) => ({
  id: { processInstanceId: "Instance_1", elementId, activation: 1 },
  definition: null,
  input: kind === "timer" ? "timerFire" : "command",
  detail: { kind },
});

const recut = (openWaits: ReadonlyArray<unknown>, code: string | null) => ({
  outcome: { kind: "semantic", outcome: "rejected" },
  trace: [
    { kind: "deployment", outcome: "committed" },
    { kind: "command", commandId: "start", outcome: "committed" },
    { kind: "state", instanceId: "Instance_1", status: "running", logicalTimeMs: 0, variables: [], openWaits },
    { kind: "command", commandId: "late", outcome: "rejected", ...(code === null ? {} : { code }) },
  ],
});

const evidence = (result: CanonicalResult = recut([wait("Task_A", "userTask")], null)) =>
  ({ target: DifferentialTarget.RetainedCibEvidence, result });
const kernel = (result: CanonicalResult = recut([wait("Task_A", "userTask")], null)) =>
  ({ target: DifferentialTarget.Kernel, result });

test("a Double's bits and a Date's milliseconds are compared with retained CIB evidence, at the root and inside a List", () => {
  const held = (value: unknown): CanonicalResult => {
    const result = recut([wait("Task_A", "userTask")], null);
    const trace = result.trace.map((entry) => entry.kind === "state" ? { ...entry, variables: [{ name: "amount", value }] } : entry);
    return { ...result, trace };
  };
  const pairs = [
    ["4607182418800017408", "4607182418800017409"].map((bits) => ({ kind: "double", bits })),
    ["1798070400123", "1798070400124"].map((epochMs) => ({ kind: "date", epochMs })),
  ];
  for (const [one, next] of pairs) {
    for (const nested of [(value: unknown) => value, (value: unknown) => ({ kind: "list", value: [value] })]) {
      assert.equal(compareTargetResults(evidence(held(nested(one))), [kernel(held(nested(one)))]).kind, ComparisonKind.Agreement);
      requireDisagreement(compareTargetResults(evidence(held(nested(one))), [kernel(held(nested(next)))]));
    }
  }
});

test("accepts exact canonical agreement across all declared targets", () => {
  const comparison = compareTargetResults(evidence(), [
    kernel(),
    { target: DifferentialTarget.KernelTs, result: recut([wait("Task_A", "userTask")], null) },
    { target: DifferentialTarget.Temporal, result: recut([wait("Task_A", "userTask")], null) },
  ]);
  assert.deepEqual(comparison, {
    kind: ComparisonKind.Agreement,
    targets: [
      DifferentialTarget.RetainedCibEvidence,
      DifferentialTarget.Kernel,
      DifferentialTarget.KernelTs,
      DifferentialTarget.Temporal,
    ],
  });
});

test("classifies an injected observation-value disagreement at its first path", () => {
  const mutated = recut([wait("Task_A", "userTask")], null);
  const trace = mutated.trace.map((entry) => entry.kind === "state" ? { ...entry, status: "completed" } : entry);
  assert.deepEqual(compareTargetResults(evidence(), [{ target: DifferentialTarget.KernelTs, result: { ...mutated, trace } }]), {
    kind: ComparisonKind.Disagreement,
    referenceTarget: DifferentialTarget.RetainedCibEvidence,
    candidateTarget: DifferentialTarget.KernelTs,
    disagreement: {
      kind: DisagreementKind.ObservationValue,
      path: "trace[2].status",
      expected: "running",
      actual: "completed",
    },
  });
});

test("distinguishes outcome, trace-length, and observation-kind disagreements", () => {
  const base = recut([wait("Task_A", "userTask")], null);
  assert.equal(requireDisagreement(compareTargetResults(evidence(), [
    kernel({ ...base, outcome: { kind: "semantic", outcome: "committed" } }),
  ])).kind, DisagreementKind.Outcome);
  assert.equal(requireDisagreement(compareTargetResults(evidence(), [
    kernel({ ...base, trace: base.trace.slice(0, -1) }),
  ])).kind, DisagreementKind.TraceLength);
  assert.equal(requireDisagreement(compareTargetResults(evidence(), [
    kernel({ ...base, trace: base.trace.map((entry, index) =>
      index === 2 ? { kind: "command", commandId: "start", outcome: "committed" } : entry) }),
  ])).kind, DisagreementKind.ObservationKind);
});

test("reports the earliest diverging trace step before a differing trace length or outcome, and locates it", () => {
  const base = recut([wait("Task_A", "userTask")], null);
  const located = (result: CanonicalResult) =>
    disagreementLocation(requireDisagreement(compareTargetResults(evidence(), [kernel(result)])));
  const completed = (entry: Readonly<{ kind: string }>) => entry.kind === "state" ? { ...entry, status: "completed" } : entry;
  const committedOutcome = { kind: "semantic", outcome: "committed" };
  assert.equal(located({ outcome: committedOutcome, trace: base.trace.map(completed) }), "trace[2].status");
  assert.equal(located({ outcome: committedOutcome, trace: [...base.trace.slice(0, 2), { kind: "deployment", outcome: "committed" }] }),
    "trace[2].kind");
  assert.equal(located({ outcome: committedOutcome, trace: base.trace.slice(0, -1) }), "trace[3]");
  assert.equal(located({ ...base, trace: [...base.trace, { kind: "deployment", outcome: "committed" }] }), "trace[4]");
  assert.equal(located({ ...base, outcome: committedOutcome }), "outcome.outcome");
});

test("compares open waits in the schema's canonical order, never in the order a target lists them", () => {
  const listed = recut([wait("Task_B", "userTask"), wait("Task_A", "timer"), wait("Task_A", "incident")], null);
  const reordered = recut([wait("Task_A", "incident"), wait("Task_B", "userTask"), wait("Task_A", "timer")], null);
  assert.equal(compareTargetResults({ target: DifferentialTarget.RetainedCibEvidence, result: listed },
    [{ target: DifferentialTarget.Kernel, result: reordered }]).kind, ComparisonKind.Agreement);
  const changed = recut([wait("Task_A", "incident"), wait("Task_B", "userTask"), wait("Task_C", "timer")], null);
  assert.equal(requireDisagreement(compareTargetResults({ target: DifferentialTarget.RetainedCibEvidence, result: listed },
    [{ target: DifferentialTarget.Kernel, result: changed }])).kind, DisagreementKind.ObservationValue);
});

test("compares a Human Task's candidates as multisets, never in the order a target lists them", () => {
  const task = (candidateUsers: ReadonlyArray<string>, candidateGroups: ReadonlyArray<string>) =>
    recut([{ ...wait("Task_A", "userTask"), detail: { kind: "userTask", candidateUsers, candidateGroups } }], null);
  const compare = (left: CanonicalResult, right: CanonicalResult) =>
    compareTargetResults({ target: DifferentialTarget.RetainedCibEvidence, result: left },
      [{ target: DifferentialTarget.Kernel, result: right }]);
  const declared = task(["bob", "carol"], ["triagers", "leads"]) as CanonicalResult;
  assert.equal(compare(declared, task(["carol", "bob"], ["leads", "triagers"]) as CanonicalResult).kind,
    ComparisonKind.Agreement);
  assert.equal(requireDisagreement(compare(declared, task(["bob", "bob"], ["triagers", "leads"]) as CanonicalResult)).kind,
    DisagreementKind.ObservationValue);
});

test("compares a command's code between the two kernels only, never against retained CIB evidence", () => {
  const lean = { target: DifferentialTarget.Kernel, result: recut([], "unknown-task") };
  assert.equal(compareTargetResults({ target: DifferentialTarget.RetainedCibEvidence, result: recut([], null) }, [lean]).kind,
    ComparisonKind.Agreement);
  assert.deepEqual(
    requireDisagreement(compareTargetResults(lean, [{ target: DifferentialTarget.KernelTs, result: recut([], "stale-task") }])),
    { kind: DisagreementKind.ObservationValue, path: "trace[3].code", expected: "unknown-task", actual: "stale-task" },
  );
});

test("compares a state's variable scopes between the two kernels only, never against retained CIB evidence", () => {
  const scoped = (value: number) => {
    const result = recut([], null);
    const scope = { scope: { processInstanceId: "Instance_1", role: "element", elementId: "Sub", activation: 1 },
      variables: [{ name: "item", value: { kind: "integer", value } }] };
    return { ...result, trace: result.trace.map((entry) => entry.kind === "state" ? { ...entry, scopes: [scope] } : entry) };
  };
  const lean = { target: DifferentialTarget.Kernel, result: scoped(1) };
  assert.equal(compareTargetResults({ target: DifferentialTarget.RetainedCibEvidence, result: recut([], null) }, [lean]).kind,
    ComparisonKind.Agreement);
  assert.deepEqual(
    requireDisagreement(compareTargetResults(lean, [{ target: DifferentialTarget.KernelTs, result: scoped(2) }])),
    { kind: DisagreementKind.ObservationValue, path: "trace[2].scopes[0].variables[0].value.value", expected: 1, actual: 2 },
  );
});

test("compares a state's Signal broadcasts between the two kernels only, never against retained CIB evidence", () => {
  const thrown = (name: string) => {
    const result = recut([], null);
    const broadcast = { name, variables: [],
      origin: { processInstanceId: "Instance_1", elementId: "Throw", activation: 1 } };
    return { ...result, trace: result.trace.map((entry) => entry.kind === "state" ? { ...entry, broadcasts: [broadcast] } : entry) };
  };
  const lean = { target: DifferentialTarget.Kernel, result: thrown("S") };
  assert.equal(compareTargetResults({ target: DifferentialTarget.RetainedCibEvidence, result: recut([], null) }, [lean]).kind,
    ComparisonKind.Agreement);
  assert.deepEqual(
    requireDisagreement(compareTargetResults(lean, [{ target: DifferentialTarget.KernelTs, result: thrown("T") }])),
    { kind: DisagreementKind.ObservationValue, path: "trace[2].broadcasts[0].name", expected: "S", actual: "T" },
  );
});

test("compares an effect wait's arguments only when neither side is retained CIB evidence (CIB-OP-0013)", () => {
  const effect = (value: string) => recut([{ ...wait("Task_A", "effect"), input: "effectResult",
    detail: { kind: "effect", protocol: "p", operation: "o", arguments: value === "" ? [] : [{ name: "order", value: { kind: "string", value } }], failures: 0, send: null } }], null);
  assert.equal(compareTargetResults(evidence(effect("")), [kernel(effect("O-1"))]).kind, ComparisonKind.Agreement);
  assert.equal(compareTargetResults(kernel(effect("O-1")), [evidence(effect(""))]).kind, ComparisonKind.Agreement);
  assert.deepEqual(
    requireDisagreement(compareTargetResults(kernel(effect("O-1")), [{ target: DifferentialTarget.Temporal, result: effect("O-2") }])),
    { kind: DisagreementKind.ObservationValue, path: "trace[2].openWaits[0].detail.arguments[0].value.value", expected: "O-1", actual: "O-2" },
  );
  const failures = effect("");
  const twice = { ...failures, trace: failures.trace.map((entry) => entry.kind === "state"
    ? { ...entry, openWaits: [{ ...wait("Task_A", "effect"), input: "effectResult", detail: { kind: "effect", protocol: "p", operation: "o", arguments: [], failures: 1, send: null } }] }
    : entry) };
  assert.equal(requireDisagreement(compareTargetResults(evidence(failures), [kernel(twice)])).kind, DisagreementKind.ObservationValue);
  // The effect an incident wait carries is the failed job's, whose input mappings rolled back with it.
  const incident = (value: string, failures: number) => recut([{ ...wait("Task_A", "incident"), input: "command",
    detail: { kind: "incident", effect: { protocol: "p", operation: "o", arguments: value === "" ? [] : [{ name: "order", value: { kind: "string", value } }], failures, send: null }, generation: 1, cancellable: true } }], null);
  assert.equal(compareTargetResults(evidence(incident("", 1)), [kernel(incident("O-1", 1))]).kind, ComparisonKind.Agreement);
  assert.equal(requireDisagreement(compareTargetResults(evidence(incident("", 1)), [kernel(incident("O-1", 2))])).kind,
    DisagreementKind.ObservationValue);
});

test("compares a continuation job's role, side, flow, due time and incident subject against retained CIB evidence (CIB-OP-0008)", () => {
  type Side = Readonly<{ phase: "before" | "after"; flow: string | null }>;
  const after: Side = { phase: "after", flow: "Flow_1" };
  const job = (role: string | null, dueMs: number, incident: boolean, side: Side = after) => recut([{
    id: { processInstanceId: "Instance_1", elementId: "Prepare", activation: 1, ...(role === null ? {} : { role }) },
    definition: null,
    input: incident ? "command" : "timerFire",
    detail: incident ? { kind: "incident", job: { ...side, dueMs }, generation: 1, cancellable: true } : { kind: "job", ...side, dueMs },
  }], null);
  for (const incident of [false, true]) {
    assert.equal(compareTargetResults(evidence(job("job", 5, incident)), [kernel(job("job", 5, incident))]).kind, ComparisonKind.Agreement);
    const detail = `trace[2].openWaits[0].detail.${incident ? "job." : ""}`;
    // Seeded mutants: the job read as its element's own occurrence or as a Multi-Instance body's, opened at another time,
    // on the other side of its element, or for another outgoing flow.
    for (const [mutant, path] of [
      [job(null, 5, incident), "trace[2].openWaits[0].id.role"],
      [job("multiInstanceBody", 5, incident), "trace[2].openWaits[0].id.role"],
      [job("job", 6, incident), `${detail}dueMs`],
      [job("job", 5, incident, { phase: "before", flow: null }), `${detail}flow`],
      [job("job", 5, incident, { phase: "after", flow: "Flow_2" }), `${detail}flow`],
    ] as const) {
      assert.equal(disagreementLocation(requireDisagreement(compareTargetResults(evidence(job("job", 5, incident)), [kernel(mutant)]))), path);
    }
  }
});

test("compares a root list of Strings as the runner's stringList only against retained CIB evidence (CIB-OP-0015)", () => {
  const strings = (...values: string[]) => ({ kind: "list", value: values.map((value) => ({ kind: "string", value })) });
  const withRoot = (value: unknown, inputs: ReadonlyArray<unknown> = []) => ({
    outcome: { kind: "semantic", outcome: "completed" },
    trace: [
      { kind: "deployment", outcome: "committed" },
      { kind: "state", instanceId: "Instance_1", status: "running", logicalTimeMs: 0, variables: [{ name: "fees", value }],
        openWaits: [{ ...wait("Task_A", "userTask"), detail: { kind: "userTask", candidateUsers: [], candidateGroups: [], inputs } }] },
    ],
  });
  const legacy = (...values: string[]) => ({ kind: "stringList", value: values });
  assert.equal(compareTargetResults(evidence(withRoot(legacy("a", "b"))), [kernel(withRoot(strings("a", "b")))]).kind, ComparisonKind.Agreement);
  assert.equal(compareTargetResults(evidence(withRoot(legacy())), [kernel(withRoot(strings()))]).kind, ComparisonKind.Agreement);
  assert.equal(compareTargetResults(evidence(withRoot(legacy(), [{ name: "tags", value: legacy("x") }])),
    [kernel(withRoot(strings(), [{ name: "tags", value: strings("x") }]))]).kind, ComparisonKind.Agreement);
  // The order and the members still count, a nested List of Strings is not the legacy kind, and two kernels compare kinds exactly.
  assert.equal(compareTargetResults(evidence(withRoot(legacy("b", "a"))), [kernel(withRoot(strings("a", "b")))]).kind, ComparisonKind.Disagreement);
  const nested = { kind: "list", value: [strings("a")] };
  assert.equal(compareTargetResults(evidence(withRoot({ kind: "list", value: [legacy("a")] })), [kernel(withRoot(nested))]).kind, ComparisonKind.Disagreement);
  assert.equal(compareTargetResults(kernel(withRoot(legacy("a"))), [{ target: DifferentialTarget.KernelTs, result: withRoot(strings("a")) }]).kind,
    ComparisonKind.Disagreement);
});

test("compares an Integer's class between kernels and Temporal only, never against retained CIB evidence", () => {
  const classed = (carrier: string | null) => {
    const integer = { kind: "integer", value: 3, ...(carrier === null ? {} : { carrier }) };
    const map = { kind: "map", value: [{ name: "n", value: { kind: "list", value: [integer] } }] };
    return {
      outcome: { kind: "semantic", outcome: "completed" },
      trace: [
        { kind: "deployment", outcome: "committed" },
        { kind: "state", instanceId: "Instance_1", status: "running", logicalTimeMs: 0,
          variables: [{ name: "n", value: integer }, { name: "order", value: map }],
          openWaits: [{ ...wait("Task_A", "userTask"),
            detail: { kind: "userTask", candidateUsers: [], candidateGroups: [], inputs: [{ name: "v", value: map }] } }] },
      ],
    };
  };
  // The runner hands a classless Integer over as `Long` and observes every stored Integer without its class (CIB-CFG-0009).
  for (const carrier of ["integer", "long", "short"]) {
    assert.equal(compareTargetResults(evidence(classed(null)), [kernel(classed(carrier))]).kind, ComparisonKind.Agreement, carrier);
    assert.equal(compareTargetResults(kernel(classed(carrier)), [evidence(classed(null))]).kind, ComparisonKind.Agreement, carrier);
  }
  assert.equal(compareTargetResults(evidence(classed(null)), [kernel(classed("long"))]).kind, ComparisonKind.Agreement);
  for (const [left, right, target] of [["integer", "long", DifferentialTarget.KernelTs], ["long", null, DifferentialTarget.Temporal]] as const) {
    const difference = requireDisagreement(compareTargetResults(kernel(classed(left)), [{ target, result: classed(right) }]));
    assert.match(disagreementLocation(difference), /\.carrier$/u);
    assert.deepEqual([difference.kind, "expected" in difference ? difference.expected : null, "actual" in difference ? difference.actual : null],
      [DisagreementKind.ObservationValue, left, right ?? undefined]);
  }
});

const deployed = { kind: "deployment", outcome: "committed" };
const state = (status: string, variables: ReadonlyArray<unknown>, openWaits: ReadonlyArray<unknown>) =>
  ({ kind: "state", instanceId: "Instance_1", status, logicalTimeMs: 0, variables, openWaits });
const committed = (commandId: string) => ({ kind: "command", commandId, outcome: "committed" });
const done = state("completed", [{ name: "resultValue", value: { kind: "string", value: "example-result" } }], []);
const synchronousEvidence: CanonicalResult = {
  outcome: { kind: "semantic", outcome: "completed" },
  trace: [deployed, committed("start"), done],
};
const effectInputKernel: CanonicalResult = {
  outcome: { kind: "semantic", outcome: "completed" },
  trace: [
    deployed,
    committed("start"),
    state("running", [], [wait("Task_Effect", "effect")]),
    committed("complete-effect"),
    done,
  ],
};

test("folds an effect input CIB ran inside the command before it, dropping the open-effect state it never exposed", () => {
  const folded = foldSynchronousEffects(effectInputKernel, synchronousEvidence, {
    delegateRuns: new Map([["start", 1]]),
    effectInputs: new Set(["complete-effect"]),
  });
  assert.deepEqual(folded.trace, synchronousEvidence.trace);
  assert.equal(compareTargetResults(evidence(synchronousEvidence), [kernel(folded)]).kind, ComparisonKind.Agreement);
});

test("keeps an effect input the reference observed, one after a command without a delegate run, and any other input", () => {
  const keeps = (ran: ReadonlyArray<string>, effectInputs: ReadonlyArray<string>, reference = synchronousEvidence) =>
    assert.deepEqual(
      foldSynchronousEffects(effectInputKernel, reference, {
        delegateRuns: new Map(ran.map((command) => [command, 1])),
        effectInputs: new Set(effectInputs),
      }).trace,
      effectInputKernel.trace,
    );
  keeps(["start"], ["complete-effect"], effectInputKernel);
  keeps([], ["complete-effect"]);
  keeps(["start"], []);
});

test("keeps an effect input the kernel did not commit, or one that no open effect awaited", () => {
  const fold = (candidate: CanonicalResult) =>
    foldSynchronousEffects(candidate, synchronousEvidence, { delegateRuns: new Map([["start", 1]]), effectInputs: new Set(["complete-effect"]) }).trace;
  const between = (openWaits: ReadonlyArray<unknown>, outcome: string): CanonicalResult => ({
    ...effectInputKernel,
    trace: [deployed, committed("start"), state("running", [], openWaits), { kind: "command", commandId: "complete-effect", outcome }, done],
  });
  for (const outcome of ["rejected", "rolledBack", "semanticFailure", "unsupported"]) {
    const answered = between([wait("Task_Effect", "effect")], outcome);
    assert.deepEqual(fold(answered), answered.trace, outcome);
  }
  const unawaited = between([wait("Task_A", "userTask")], "committed");
  assert.deepEqual(fold(unawaited), unawaited.trace);
});

test("folds no more effect inputs after one command than CIB recorded delegate runs", () => {
  const open = state("running", [], [wait("Task_Effect", "effect")]);
  const trace = [deployed, committed("start"), open, committed("effect-1"), open, committed("effect-2"), done];
  const fold = (runs: number) => foldSynchronousEffects({ ...effectInputKernel, trace }, synchronousEvidence, {
    delegateRuns: new Map([["start", runs]]),
    effectInputs: new Set(["effect-1", "effect-2"]),
  }).trace;
  assert.deepEqual(fold(2), synchronousEvidence.trace);
  assert.deepEqual(fold(1), [deployed, committed("start"), open, committed("effect-2"), done]);
});

test("a result whose outcome is not semantic is refused, never compared, even against an identical one", () => {
  for (const kind of ["harnessFailure", "infrastructureFailure"]) {
    const failed: CanonicalResult = { ...recut([], null), outcome: { kind } };
    assert.deepEqual(compareTargetResults(evidence(failed), [kernel(failed)]),
      { kind: ComparisonKind.Refused, target: DifferentialTarget.RetainedCibEvidence, outcome: { kind } });
    assert.deepEqual(compareTargetResults(evidence(), [kernel(), { target: DifferentialTarget.KernelTs, result: failed }]),
      { kind: ComparisonKind.Refused, target: DifferentialTarget.KernelTs, outcome: { kind } });
  }
  assert.equal(compareTargetResults(evidence(), [kernel()]).kind, ComparisonKind.Agreement, "a semantic pair still compares");
});
