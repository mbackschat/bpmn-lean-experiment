import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  ExecutionPublicationReconciliationKind,
  FlowNodeMetricsAggregationService,
  FlowNodeOccurrenceReconciliationKind,
  FlowNodeOccurrenceProjectionStatus,
  SqliteProcessInstanceRepository,
  SqliteStepStatisticsRepository,
} from "@bpmn-lean/platform-operate";
import type {
  ExecutionPublicationReconciliationResult,
  FlowNodeOccurrenceProjectionImage,
  FlowNodeOccurrenceReconciliationResult,
  OperateProcessRegistration,
  ProjectedFlowNodeOccurrence,
} from "@bpmn-lean/platform-operate";
import {
  FlowNodeOccurrenceRole,
  publicationIdentityForPublicProcessInstance,
} from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

const definition: DeployedDefinitionVersion = {
  processId: "Process_Metrics",
  version: 7,
  source: {
    kind: "bpmnSource",
    id: "metrics.bpmn",
    sha256: "b".repeat(64),
    byteLength: 128,
    declaredEncoding: null,
    decodedAs: "UTF-8",
  },
  semanticProfile: "metrics-profile",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
};

test("returns an exact available empty aggregate for zero retained members", async () => {
  await withPopulation(async (population) => {
    let executionCalls = 0;
    let occurrenceCalls = 0;
    const service = aggregateService(population, {
      executions: async () => {
        executionCalls += 1;
        return availableExecution();
      },
      occurrenceReconciliation: async (registration) => {
        occurrenceCalls += 1;
        return availableOccurrences(registration);
      },
    });

    const result = await service.get({ processId: definition.processId, version: 7 });
    assert.equal(result?.kind, "available");
    assert.deepEqual(result?.kind === "available" ? result.snapshot : null, {
      definition,
      population: {
        processInstances: 0,
        label: "allRetainedEvidence",
        stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 },
        withoutSteps: 0,
        notYetCounted: 0,
        withGap: 0,
        released: 0,
      },
      flowNodes: [],
    });
    assert.equal(executionCalls, 0);
    assert.equal(occurrenceCalls, 0);
  });
});

test("asks the engine for as many as 100 members that did not finish", async () => {
  await withPopulation(async (population) => {
    for (let index = 1; index <= 100; index += 1) {
      await record(population, `instance-${index}`);
    }
    let executionCalls = 0;
    let occurrenceCalls = 0;
    const service = aggregateService(population, {
      executions: async () => {
        executionCalls += 1;
        return availableExecution();
      },
      occurrenceReconciliation: async (registration) => {
        occurrenceCalls += 1;
        return availableOccurrences(registration);
      },
    });

    const result = await service.get({ processId: definition.processId, version: 7 });
    assert.equal(result?.kind, "available");
    assert.equal(
      result?.kind === "available" ? result.snapshot.population.processInstances : null,
      100,
    );
    assert.deepEqual(result?.kind === "available" ? result.snapshot.flowNodes : null, []);
    assert.equal(executionCalls, 100);
    assert.equal(occurrenceCalls, 100);
  });
});

for (const failure of [
  FlowNodeOccurrenceReconciliationKind.Unavailable,
  FlowNodeOccurrenceReconciliationKind.Gap,
] as const) {
  test(`suppresses a partial aggregate after a late ${failure} member`, async () => {
    await withPopulation(async (population) => {
      await record(population, "instance-1");
      await record(population, "instance-2");
      await record(population, "instance-3");
      let occurrenceCalls = 0;
      const service = aggregateService(population, {
        occurrenceReconciliation: async (registration) => {
          occurrenceCalls += 1;
          return occurrenceCalls === 3
            ? { kind: failure }
            : availableOccurrences(registration, [
                running(registration.instance.processInstanceId, `Running_${occurrenceCalls}`, 1),
              ]);
        },
      });

      assert.deepEqual(
        await service.get({ processId: definition.processId, version: 7 }),
        { kind: "unavailable", reason: "flowNodeMetricsUnavailable" },
      );
      assert.equal(occurrenceCalls, 3);
    });
  });
}

test("freezes membership before gateway work and sees a concurrent insert next time", async () => {
  await withPopulation(async (population) => {
    await record(population, "instance-1");
    await record(population, "instance-2");
    let executionCalls = 0;
    let inserted = false;
    const service = aggregateService(population, {
      executions: async () => {
        executionCalls += 1;
        if (!inserted) {
          inserted = true;
          await record(population, "instance-3");
        }
        return availableExecution();
      },
    });

    const first = await service.get({ processId: definition.processId, version: 7 });
    assert.equal(first?.kind, "available");
    assert.equal(first?.kind === "available"
      ? first.snapshot.population.processInstances
      : null, 2);
    const second = await service.get({ processId: definition.processId, version: 7 });
    assert.equal(second?.kind === "available"
      ? second.snapshot.population.processInstances
      : null, 3);
    assert.equal(executionCalls, 5);
  });
});

test("makes 101 members unavailable before any gateway call", async () => {
  await withPopulation(async (population) => {
    for (let index = 1; index <= 101; index += 1) {
      await record(population, `instance-${index}`);
    }
    let gatewayCalls = 0;
    const service = aggregateService(population, {
      executions: async () => {
        gatewayCalls += 1;
        return availableExecution();
      },
    });
    assert.deepEqual(
      await service.get({ processId: definition.processId, version: 7 }),
      { kind: "unavailable", reason: "flowNodeMetricsUnavailable", why: "This version has more than 100 Process instances that are open or not yet counted, and the metrics take no more." },
    );
    assert.equal(gatewayCalls, 0);
  });
});

test("fails closed when indexed definition columns match but another field drifts", async () => {
  await withPopulation(async (population) => {
    await record(population, "drifted", {
      ...definition,
      source: { ...definition.source, id: "different-source-id.bpmn" },
    });
    let gatewayCalls = 0;
    const service = aggregateService(population, {
      executions: async () => {
        gatewayCalls += 1;
        return availableExecution();
      },
    });
    assert.equal((await service.get({ processId: definition.processId, version: 7 }))?.kind,
      "unavailable");
    assert.equal(gatewayCalls, 0);
  });
});

test("keeps the unexpected failure behind an unavailable aggregate, and names none for an ordinary state", async () => {
  await withPopulation(async (population) => {
    await record(population, "instance-1");
    const failure = new Error("retained row is damaged");
    const refused = new Error("the engine's history was refused");
    const throwing = async () => { throw failure; };
    const causeOf = async (service: ReturnType<typeof aggregateService>) => {
      const result = await service.get({ processId: definition.processId, version: 7 });
      assert.equal(result?.kind, "unavailable");
      return result !== null && "cause" in result ? result.cause : "none";
    };
    assert.equal(await causeOf(aggregateService(Object.assign(Object.create(population) as typeof population, { cut: throwing }), {})), failure);
    assert.equal(await causeOf(aggregateService(population, { executions: throwing })), failure);
    assert.equal(await causeOf(aggregateService(population, { occurrenceReconciliation: throwing })), failure);
    assert.equal(await causeOf(aggregateService(population, {
      executions: async () => ({ kind: ExecutionPublicationReconciliationKind.Gap, cause: refused }),
    })), refused);
    assert.equal(await causeOf(aggregateService(population, {
      occurrenceReconciliation: async () => ({ kind: FlowNodeOccurrenceReconciliationKind.Gap, cause: refused }),
    })), refused);
    const contradictory = { ...running("instance-1", "Task", 1), occurrence: { ...running("instance-1", "Task", 1).occurrence, elementId: "" } };
    assert.ok(await causeOf(aggregateService(population, { occurrences: [contradictory] })) instanceof TypeError);

    assert.equal(await causeOf(aggregateService(population, {
      executions: async () => ({ kind: ExecutionPublicationReconciliationKind.Unavailable }),
    })), "none", "the engine does not answer");
    assert.equal(await causeOf(aggregateService(population, {
      occurrenceReconciliation: async () => ({ kind: FlowNodeOccurrenceReconciliationKind.Unavailable }),
    })), "none", "no history yet");
  });
});

test("an instance that can be read no more counts as stopped, with its steps only where they reach its last state", async () => {
  await withPopulation(async (population) => {
    await record(population, "instance-1");
    await record(population, "instance-2");
    const steps = (registration: OperateProcessRegistration) => {
      const id = registration.instance.processInstanceId;
      return availableOccurrences(registration, [completed(id, "A", 1), running(id, "B", 1)]) as
        Extract<FlowNodeOccurrenceReconciliationResult, { projection: unknown }>;
    };
    const whole = { status: "healthy", headRevision: 1, producerHeadRevision: 1, current: { revision: 1, state: { status: "running" } } };
    const stoppedState = { ...whole, current: { ...whole.current, stopped: "stoppedByEngine" } };
    /** Reads `instance-1` as `execution` and its steps as given, beside `instance-2`, which runs. */
    const counted = async (execution: object, kind: "available" | "endedOutside", given: Partial<Record<"retained" | "reconciled", object | null>>) => {
      const result = await aggregateService(population, {
        executions: async (id) => (id === "instance-1" ? { kind, projection: execution } : { kind: "available", projection: whole }) as never,
        occurrenceReconciliation: async (registration) => {
          if (registration.instance.processInstanceId === "instance-2") return steps(registration);
          assert.notEqual(kind, "endedOutside", "nothing is asked for it");
          return { kind: FlowNodeOccurrenceReconciliationKind.EndedOutside, projection: { ...steps(registration).projection, ...given.reconciled } };
        },
        retained: async (registration) => given.retained === null ? null : { ...steps(registration).projection, ...given.retained },
      }).get({ processId: definition.processId, version: 7 });
      if (result?.kind !== "available") return result?.kind;
      const { population: { stopped, withoutSteps }, flowNodes } = result.snapshot;
      return [stopped.endedOutsideEngine, stopped.stoppedByEngine, withoutSteps, ...flowNodes.map((node) => [node.elementId, node.completed, node.running, node.stopped])];
    };
    const withTheirs = [["A", 2, 0, 0], ["B", 0, 1, 1]];
    const alone = [["A", 1, 0, 0], ["B", 0, 1, 0]];
    assert.deepEqual(await counted(whole, "endedOutside", { retained: { status: "unavailable" } }), [1, 0, 0, ...withTheirs]);
    for (const [why, execution, retained] of [
      ["no state is retained", { ...whole, headRevision: 0, producerHeadRevision: null, current: null }, null],
      ["the engine had published more than was read", { ...whole, producerHeadRevision: 2, current: null }, {}],
      ["no steps are retained", whole, null],
      ["the steps end before the state", { ...whole, headRevision: 2, producerHeadRevision: 2 }, {}],
      ["the steps contradicted the engine", whole, { status: "gap" }],
    ] as const) assert.deepEqual(await counted(execution, "endedOutside", { retained }), [1, 0, 1, ...alone], why);
    assert.deepEqual(await counted(stoppedState, "available", {}), [0, 1, 0, ...withTheirs]);
    assert.deepEqual(await counted(stoppedState, "available", { reconciled: { headRevision: 0, producerHeadRevision: null } }), [0, 1, 1, ...alone]);
    assert.equal(await counted(whole, "available", {}), "unavailable", "its next reading tells that it ended");
  });
});

test("counts only the hosting instance's element occurrences and publishes no completed duration", async () => {
  await withPopulation(async (population) => {
    await record(population, "instance-1");
    const occurrences = [
      completed("instance-1", "A", 1),
      completed("instance-1", "A", 2),
      completed("instance-1", "A", 3),
      completed("instance-1", "A", 1, FlowNodeOccurrenceRole.MultiInstanceBody),
      running("instance-1", "B", 1),
      cancelled("instance-1", "C", 1),
      completed("called-instance", "CalledTask", 1),
    ];
    const service = aggregateService(population, { occurrences });
    const result = await service.get({ processId: definition.processId, version: 7 });
    assert.equal(result?.kind, "available");
    assert.deepEqual(result?.kind === "available" ? result.snapshot.flowNodes : null, [
      {
        elementId: "A",
        frequency: 3,
        running: 0,
        completed: 3,
        cancelled: 0,
        stopped: 0,
        completedDuration: null,
      },
      {
        elementId: "B",
        frequency: 1,
        running: 1,
        completed: 0,
        cancelled: 0,
        stopped: 0,
        completedDuration: null,
      },
      {
        elementId: "C",
        frequency: 1,
        running: 0,
        completed: 0,
        cancelled: 1,
        stopped: 0,
        completedDuration: null,
      },
    ]);
  });
});

function aggregateService(
  population: Population,
  options: Readonly<{
    executions?: (processInstanceId: string) => Promise<ExecutionPublicationReconciliationResult>;
    occurrences?: readonly ProjectedFlowNodeOccurrence[];
    occurrenceReconciliation?: (
      registration: OperateProcessRegistration,
    ) => Promise<FlowNodeOccurrenceReconciliationResult>;
    retained?: (registration: OperateProcessRegistration) => Promise<FlowNodeOccurrenceProjectionImage | null>;
  }>,
) {
  return new FlowNodeMetricsAggregationService({
    definitions: { get: async () => structuredClone(definition) },
    statistics: population,
    executions: {
      reconcile: options.executions ?? (async () => availableExecution()),
    },
    occurrences: {
      reconcile: options.occurrenceReconciliation ?? (async (registration) =>
        availableOccurrences(registration, options.occurrences)),
      retained: async (processInstanceId) => {
        const registration = await population.getRegistration(processInstanceId);
        return registration === null || options.retained === undefined ? null : await options.retained(registration);
      },
    },
  });
}

function availableOccurrences(
  registration: OperateProcessRegistration,
  occurrences: readonly ProjectedFlowNodeOccurrence[] = [],
): FlowNodeOccurrenceReconciliationResult {
  return {
    kind: FlowNodeOccurrenceReconciliationKind.Available,
    projection: {
      identity: publicationIdentityForPublicProcessInstance(registration.instance),
      status: FlowNodeOccurrenceProjectionStatus.Healthy,
      headRevision: 1,
      producerHeadRevision: 1,
      batches: [],
      occurrences: structuredClone(occurrences),
    },
  };
}

function availableExecution() {
  return {
    kind: ExecutionPublicationReconciliationKind.Available,
    projection: {} as never,
  } as const;
}

function completed(
  processInstanceId: string,
  elementId: string,
  activation: number,
  role: FlowNodeOccurrenceRole = FlowNodeOccurrenceRole.Element,
): ProjectedFlowNodeOccurrence {
  return occurrence(processInstanceId, elementId, activation, role, "completed");
}

function cancelled(
  processInstanceId: string,
  elementId: string,
  activation: number,
): ProjectedFlowNodeOccurrence {
  return occurrence(processInstanceId, elementId, activation, FlowNodeOccurrenceRole.Element, "cancelled");
}

function running(
  processInstanceId: string,
  elementId: string,
  activation: number,
): ProjectedFlowNodeOccurrence {
  return occurrence(processInstanceId, elementId, activation, FlowNodeOccurrenceRole.Element, null);
}

function occurrence(
  processInstanceId: string,
  elementId: string,
  activation: number,
  role: FlowNodeOccurrenceRole,
  terminal: "completed" | "cancelled" | null,
): ProjectedFlowNodeOccurrence {
  return {
    occurrence: { processInstanceId, elementId, activation, role },
    startRevision: 1,
    startIndex: 0,
    sourceType: "task",
    terminal,
  };
}

async function record(
  population: SqliteProcessInstanceRepository,
  processInstanceId: string,
  selected: DeployedDefinitionVersion = definition,
): Promise<void> {
  const instance: PublicProcessInstanceIdentity = {
    processInstanceId,
    definition: structuredClone(selected),
  };
  await population.recordConfirmed({ instance, locator: `private:${processInstanceId}` });
}

type Population = SqliteProcessInstanceRepository & Pick<SqliteStepStatisticsRepository, "cut">;

async function withPopulation(
  run: (population: Population) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-metrics-population-"));
  const instances = new SqliteProcessInstanceRepository(join(root, "operate.sqlite"));
  const statistics = new SqliteStepStatisticsRepository(join(root, "operate.sqlite"));
  try {
    await run(Object.assign(instances, { cut: statistics.cut.bind(statistics) }));
  } finally {
    statistics.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
}
