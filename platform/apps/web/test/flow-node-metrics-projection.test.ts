import assert from "node:assert/strict";
import test from "node:test";

import type { FlowNodeMetricsSnapshot } from "@bpmn-lean/platform-contracts";

import {
  FlowNodeMetricMode,
  projectFlowNodeMetrics,
  missingStepsText,
  stoppedInstanceTexts,
} from "../src/flow-node-metrics-projection.ts";

const snapshot = {
  definition: {
    processId: "Metrics_Process",
    version: 1,
    source: {
      kind: "bpmnSource",
      id: "metrics.bpmn",
      sha256: "a".repeat(64),
      byteLength: 100,
      declaredEncoding: "UTF-8",
      decodedAs: "UTF-8",
    },
    semanticProfile: "metrics-profile",
    sourceOverlay: null,
    startCapabilities: { messageStarts: [], timerStarts: [] },
  },
  population: { processInstances: 3, label: "allRetainedEvidence", stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 }, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 },
  flowNodes: [{
    elementId: "Task_A",
    frequency: 3,
    running: 1,
    completed: 2,
    cancelled: 0,
    stopped: 0,
    completedDuration: {
      sampleCount: 2,
      minimumMs: 10,
      maximumMs: 21,
      averageMs: 15,
    },
  }, {
    elementId: "Task_B",
    frequency: 1,
    running: 0,
    completed: 0,
    cancelled: 1,
    stopped: 0,
    completedDuration: null,
  }],
} as const satisfies FlowNodeMetricsSnapshot;

test("mode switches replace every badge and omit zero-completion duration without a server filter", () => {
  const frequency = projectFlowNodeMetrics(snapshot, FlowNodeMetricMode.Frequency);
  const duration = projectFlowNodeMetrics(snapshot, FlowNodeMetricMode.Duration);

  assert.deepEqual(frequency.badges, [
    { elementId: "Task_A", text: "3" },
    { elementId: "Task_B", text: "1" },
  ]);
  assert.deepEqual(duration.badges, [
    { elementId: "Task_A", text: "15ms" },
  ]);
  assert.equal(duration.rows[1]!.completedDuration, null);
});

test("one shared projection makes badge and table disagreement impossible", () => {
  for (const mode of [FlowNodeMetricMode.Frequency, FlowNodeMetricMode.Duration]) {
    const projection = projectFlowNodeMetrics(snapshot, mode);
    for (const badge of projection.badges) {
      const row = projection.rows.find(({ elementId }) => elementId === badge.elementId);
      assert.ok(row !== undefined);
      switch (mode) {
        case FlowNodeMetricMode.Frequency:
          assert.equal(badge.text, String(row.frequency));
          break;
        case FlowNodeMetricMode.Duration:
          assert.ok(row.completedDuration !== null);
          assert.equal(badge.text, `${row.completedDuration.averageMs}ms`);
          break;
      }
    }
  }
});

test("names the stopped instances by reason and leaves out a reason that stopped none", () => {
  const stopped = { stoppedByEngine: 2, endedOutsideEngine: 0, stoppedUnknown: 1 };
  assert.deepEqual(stoppedInstanceTexts({ ...snapshot, population: { ...snapshot.population, stopped } }),
    ["Stopped by the engine: 2", "Stopped, reason unknown: 1"]);
  assert.deepEqual(stoppedInstanceTexts(snapshot), []);
});

test("says that every step number is incomplete while instances add no steps", () => {
  const missing = (withoutSteps: number, notYetCounted = 0, withGap = 0, released = 0) =>
    missingStepsText({ ...snapshot, population: { ...snapshot.population, withoutSteps, notYetCounted, withGap, released } });
  assert.equal(missing(0), null);
  assert.equal(missing(1), "Every number below is incomplete: it leaves out 1 stopped Process instance, whose steps could not be read in full before the end.");
  assert.match(missing(2)!, /leaves out 2 stopped Process instances,/u);
  assert.equal(missing(0, 1), "Every number below is incomplete: it leaves out 1 Process instance, whose steps the platform cannot count at the moment. This usually passes by itself while the engine answers. If one stays left out, the Incidents page or the platform's log names it.");
  assert.equal(missing(1, 2), "There are no numbers: the platform leaves out 1 stopped Process instance, whose steps could not be read in full before the end, and 2 Process instances, whose steps the platform cannot count at the moment. The last usually passes by itself while the engine answers. If one of those stays left out, the Incidents page or the platform's log names it.");
  assert.equal(missing(0, 0, 1), "Every number below is incomplete: it leaves out 1 Process instance, whose steps the platform could not count in full.");
  assert.match(missing(1, 1, 2)!, /before the end, 2 Process instances, whose steps the platform could not count in full, and 1 Process instance, whose steps the platform cannot count at the moment\./u);
  assert.equal(missing(0, 0, 2, 1), "Every number below is incomplete: it leaves out 2 Process instances, whose steps the platform could not count in full (1 of them was unknown to Temporal and released by an operator).");
  assert.match(missing(0, 1, 2)!, /^There are no numbers: the platform leaves out 2 Process instances, whose steps the platform could not count in full, and 1 Process instance, whose/u);
  assert.equal(missing(0, 3), "No steps have been read yet: all 3 Process instances are new.");
  assert.equal(missingStepsText({ ...snapshot, population: { ...snapshot.population, processInstances: 1, notYetCounted: 1, withGap: 0, released: 0 } }),
    "No steps have been read yet: the only Process instance is new.");
  assert.equal(missing(0, 0, 3), "There are no numbers: the platform could not count the steps of any of the 3 Process instances in full.");
  assert.equal(missingStepsText({ ...snapshot, population: { ...snapshot.population, processInstances: 1, withGap: 1 } }),
    "There are no numbers: the platform could not count the steps of the only Process instance in full.");
});

test("says that the step numbers may be wrong by the instances whose records are lost", () => {
  const text = (lostRecords: number, withoutSteps = 0) => missingStepsText({ ...snapshot, population: { ...snapshot.population, withoutSteps, lostRecords } });
  assert.equal(text(2), "The platform lost its records of 2 Process instances of any version. The numbers may leave them out, or count them twice where they are recorded again.");
  assert.match(text(1)!, /records of 1 Process instance of any version\./u);
  assert.match(text(2, 1)!, /^Every number below is incomplete: .* before the end\. The platform lost its records of 2/u);
});
