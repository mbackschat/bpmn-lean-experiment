import assert from "node:assert/strict";
import test from "node:test";

import {
  decodeFlowNodeMetricsResult,
  FlowNodeMetricsResultKind,
} from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

const definition = {
  processId: "MetricsProcess",
  version: 2,
  source: {
    kind: "bpmnSource",
    id: "metrics.bpmn",
    sha256: "a".repeat(64),
    byteLength: 42,
    declaredEncoding: "UTF-8",
    decodedAs: "UTF-8",
  },
  semanticProfile: "profile",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
} as const satisfies DeployedDefinitionVersion;

function availableMetrics() {
  return {
    kind: "available",
    snapshot: {
      definition,
      population: { processInstances: 3, label: "allRetainedEvidence", stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 }, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 },
      flowNodes: [{
        elementId: "Activity_A",
        frequency: 3,
        running: 1,
        completed: 2,
        cancelled: 0,
        stopped: 0,
        completedDuration: {
          sampleCount: 2,
          minimumMs: 10,
          maximumMs: 20,
          averageMs: 15,
        },
      }, {
        elementId: "Activity_B",
        frequency: 1,
        running: 0,
        completed: 0,
        cancelled: 1,
        stopped: 0,
        completedDuration: null,
      }],
    },
  } as const;
}

test("decodes exact available, empty-population, and unavailable metric results", () => {
  const available = availableMetrics();
  assert.deepEqual(decodeFlowNodeMetricsResult(available, definition), available);
  const empty = {
    kind: FlowNodeMetricsResultKind.Available,
    snapshot: {
      definition,
      population: { processInstances: 0, label: "allRetainedEvidence", stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 }, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 },
      flowNodes: [],
    },
  };
  assert.deepEqual(decodeFlowNodeMetricsResult(empty, definition), empty);
  assert.deepEqual(decodeFlowNodeMetricsResult({
    kind: FlowNodeMetricsResultKind.Unavailable,
    reason: "flowNodeMetricsUnavailable",
  }, definition), {
    kind: "unavailable",
    reason: "flowNodeMetricsUnavailable",
  });
});

test("tells of lost records only where there are some", () => {
  const decode = (lostRecords: unknown) => {
    const available = availableMetrics();
    return decodeFlowNodeMetricsResult({ ...available, snapshot: { ...available.snapshot, population: { ...available.snapshot.population, lostRecords } } }, definition);
  };
  const decoded = decode(2);
  assert.equal(decoded.kind === "available" ? decoded.snapshot.population.lostRecords : null, 2);
  for (const lostRecords of [0, -1, undefined, null, "1"]) assert.throws(() => decode(lostRecords), TypeError);
});

test("tells how many instances count as they were too long ago only where there are some, and no more than there are", () => {
  const available = availableMetrics();
  const aged = { processInstances: 1, ofProcessInstances: 3, oldestEpochMs: 5, nothingReadSinceEpochMs: null };
  const decode = (told: unknown) => decodeFlowNodeMetricsResult({ ...available, snapshot: { ...available.snapshot, aged: told } }, definition);
  for (const told of [aged, { ...aged, nothingReadSinceEpochMs: 7 }]) {
    const decoded = decode(told);
    assert.deepEqual(decoded.kind === "available" ? decoded.snapshot.aged : null, told);
  }
  for (const told of [undefined, null, {}, { ...aged, processInstances: 0 }, { ...aged, processInstances: 4 }, { ...aged, nothingReadSinceEpochMs: 4 }]) {
    assert.throws(() => decode(told), TypeError, JSON.stringify(told));
  }
  assert.throws(() => decode({ ...aged, ofProcessInstances: 4 }), /aged counts more than the process instances/u);
});

test("counts the open steps of stopped instances apart, and never without such an instance", () => {
  const available = availableMetrics();
  const counting = (stopped: object, steps: number, withoutSteps = 0) => {
    const { snapshot } = available;
    const step = { ...snapshot.flowNodes[1]!, frequency: 1 + steps, stopped: steps };
    return { ...available, snapshot: { ...snapshot, population: { ...snapshot.population, stopped, withoutSteps }, flowNodes: [snapshot.flowNodes[0]!, step] } };
  };
  const reasons = { stoppedByEngine: 1, endedOutsideEngine: 0, stoppedUnknown: 1 };
  assert.deepEqual(decodeFlowNodeMetricsResult(counting(reasons, 2), definition), counting(reasons, 2));
  assert.throws(() => decodeFlowNodeMetricsResult(counting({ ...reasons, stoppedByEngine: 0, stoppedUnknown: 0 }, 1), definition), /without a stopped instance that adds steps/u);
  assert.throws(() => decodeFlowNodeMetricsResult(counting({ ...reasons, stoppedByEngine: 3 }, 1), definition), /counts more than the process instances/u);
  assert.throws(() => decodeFlowNodeMetricsResult(counting({ stoppedByEngine: 1 }, 1), definition), TypeError);
  assert.deepEqual(decodeFlowNodeMetricsResult(counting(reasons, 2, 1), definition), counting(reasons, 2, 1));
  assert.throws(() => decodeFlowNodeMetricsResult(counting(reasons, 0, 3), definition), /counts more than the stopped instances/u);
  assert.throws(() => decodeFlowNodeMetricsResult(counting(reasons, 1, 2), definition), /stopped instance that adds steps/u);
  const uncounted = structuredClone(counting(reasons, 1)) as { snapshot: { flowNodes: { frequency: number }[] } };
  uncounted.snapshot.flowNodes[1]!.frequency = 1;
  assert.throws(() => decodeFlowNodeMetricsResult(uncounted, definition), /status-count sum/u);
});

test("tells the instances whose steps were not read yet, and never counts steps without an instance that adds some", () => {
  const { snapshot } = availableMetrics();
  const decode = (population: object, flowNodes: object = snapshot.flowNodes) => {
    const value = { kind: "available", snapshot: { ...snapshot, population: { ...snapshot.population, ...population }, flowNodes } };
    assert.deepEqual(decodeFlowNodeMetricsResult(value, definition), value);
  };
  decode({ notYetCounted: 2 });
  decode({ notYetCounted: 3 }, []);
  const stopped = { stoppedByEngine: 0, endedOutsideEngine: 2, stoppedUnknown: 0 };
  decode({ stopped, withoutSteps: 2, notYetCounted: 1 }, []);
  assert.throws(() => { decode({ notYetCounted: 4 }, []); }, /counts more than the instances beside the stopped ones/u);
  assert.throws(() => { decode({ stopped, notYetCounted: 2 }); }, /counts more than the instances beside the stopped ones/u);
  assert.throws(() => { decode({ notYetCounted: 3 }); }, /without an instance that adds steps/u);
  assert.throws(() => { decode({ stopped, withoutSteps: 2, notYetCounted: 1 }); }, /without an instance that adds steps/u);
  for (const notYetCounted of [undefined, -1, 0.5, "1"]) assert.throws(() => { decode({ notYetCounted }); }, TypeError);
  const { notYetCounted: _missing, ...without } = snapshot.population;
  assert.throws(() => decodeFlowNodeMetricsResult({ kind: "available", snapshot: { ...snapshot, population: without } }, definition), TypeError);
});

test("tells the instances with a gap apart from the stopped and the new ones, and never counts steps of them alone", () => {
  const available = availableMetrics();
  const { population } = available.snapshot;
  const withPopulation = (changed: object, flowNodes: readonly unknown[] = available.snapshot.flowNodes) =>
    ({ ...available, snapshot: { ...available.snapshot, population: { ...population, ...changed }, flowNodes } });
  for (const value of [withPopulation({ withGap: 2 }), withPopulation({ withGap: 3 }, []), withPopulation({ withGap: 1, notYetCounted: 1 }), withPopulation({ withGap: 2, released: 2 })]) {
    assert.deepEqual(decodeFlowNodeMetricsResult(value, definition), value);
  }
  for (const [value, refusal] of [
    [withPopulation({ withGap: 1, released: 2 }), /released counts more/u],
    [withPopulation({ withGap: 3, released: 2, stopped: { ...population.stopped, stoppedUnknown: 2 } }, []), /released counts more/u],
    [withPopulation({ withGap: 4 }, []), /withGap counts more/u],
    [withPopulation({ withGap: 2, notYetCounted: 2 }, []), /withGap counts more/u],
    [withPopulation({ withGap: 3 }), /without an instance that adds steps/u],
    [withPopulation({ withGap: 2, notYetCounted: 1 }), /without an instance that adds steps/u],
  ] as const) {
    assert.throws(() => decodeFlowNodeMetricsResult(value, definition), refusal);
  }
});

test("rejects exact-definition drift, partial unavailable details, and private fields", () => {
  const available = availableMetrics();
  assert.throws(() => decodeFlowNodeMetricsResult({
    ...available,
    snapshot: {
      ...available.snapshot,
      definition: {
        ...definition,
        source: { ...definition.source, workflowId: "private" },
      },
    },
  }, definition), /definition\.source.*public fields/u);
  assert.throws(() => decodeFlowNodeMetricsResult({
    ...available,
    snapshot: {
      ...available.snapshot,
      definition: { ...definition, version: 3 },
    },
  }, definition), /expected definition/u);
  assert.throws(() => decodeFlowNodeMetricsResult({
    kind: "unavailable",
    reason: "flowNodeMetricsUnavailable",
    failedProcessInstanceId: "private",
  }, definition), /public fields/u);
});

test("rejects inconsistent frequency and independent duration inconsistencies", () => {
  const available = availableMetrics();
  const first = available.snapshot.flowNodes[0]!;
  const invalidMetrics = [
    { ...first, frequency: 4 },
    { ...first, completedDuration: { ...first.completedDuration!, sampleCount: 1 } },
    {
      ...first,
      completedDuration: {
        sampleCount: 2,
        minimumMs: 21,
        maximumMs: 20,
        averageMs: 15,
      },
    },
    { ...first, frequency: 0, running: 0, completed: 0, completedDuration: null },
    { ...first, frequency: Number.MAX_SAFE_INTEGER + 1 },
  ];
  for (const metric of invalidMetrics) {
    assert.throws(() => decodeFlowNodeMetricsResult({
      ...available,
      snapshot: { ...available.snapshot, flowNodes: [metric] },
    }, definition));
  }
});

// The engine's publications carry no completion times, so counted completions may have no duration.
test("accepts completed occurrences without a completion duration", () => {
  const available = availableMetrics();
  const untimed = { ...available.snapshot.flowNodes[0]!, completedDuration: null };
  const result = { ...available, snapshot: { ...available.snapshot, flowNodes: [untimed] } };
  assert.deepEqual(decodeFlowNodeMetricsResult(result, definition), result);
});

test("requires canonical element order and exact completed-duration bounds", () => {
  const available = availableMetrics();
  assert.throws(() => decodeFlowNodeMetricsResult({
    ...available,
    snapshot: {
      ...available.snapshot,
      flowNodes: available.snapshot.flowNodes.toReversed(),
    },
  }, definition), /canonical elementId order/u);
  const first = available.snapshot.flowNodes[0]!;
  assert.throws(() => decodeFlowNodeMetricsResult({
    ...available,
    snapshot: {
      ...available.snapshot,
      flowNodes: [{
        ...first,
        completedDuration: {
          ...first.completedDuration!,
          averageMs: 21,
        },
      }],
    },
  }, definition), /minimum.*average.*maximum/u);
});

test("takes any number of process instances, since finished ones cost a reader nothing", () => {
  const available = availableMetrics();
  const { snapshot } = available;
  const many = { ...available, snapshot: { ...snapshot, population: { ...snapshot.population, processInstances: 100_001 } } };
  assert.deepEqual(decodeFlowNodeMetricsResult(many, definition), many);
});
