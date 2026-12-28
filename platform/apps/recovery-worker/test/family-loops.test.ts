import assert from "node:assert/strict";
import test from "node:test";

import {
  LeaseMutationResult,
  RecoveryHandlerOutcomeKind,
} from "@bpmn-lean/platform-recovery-runtime";
import {
  PostgresqlDefinitionsRecoveryIntermediateResult,
  PostgresqlDefinitionsRecoveryStepKind,
} from "@bpmn-lean/platform-definitions";
import type { PostgresqlDefinitionsRecoveryStepResult } from "@bpmn-lean/platform-definitions";
import { createFailureReporter } from "@bpmn-lean/platform-failure-log";
import { FlowNodeOccurrenceStoredValueError } from "@bpmn-lean/platform-operate";

import {
  createRecoveryLoops,
  handleDefinitionsRecoveryStep,
  handleIncidentActionRecovery,
  handleReplacedSnapshots,
  handleStepStatistics,
  mapOperateRecoveryStep,
  mapWorkSnapshotRecoveryStep,
  RecoveryWorkerFamily,
  recoveryWorkerFamilies,
} from "../dist/family-loops.js";

type IncidentStep = Awaited<ReturnType<Parameters<typeof handleIncidentActionRecovery>[0]["reconcileAction"]>>;

const encoder = new TextEncoder();

test("declares exactly the closed recovery families", () => {
  assert.deepEqual(recoveryWorkerFamilies, [
    RecoveryWorkerFamily.DefinitionsEngineRegistration,
    RecoveryWorkerFamily.DefinitionsConfirmedRegistration,
    RecoveryWorkerFamily.DefinitionsDirectStart,
    RecoveryWorkerFamily.DefinitionsSchedule,
    RecoveryWorkerFamily.DefinitionsMessageStart,
    RecoveryWorkerFamily.OperateIncidentAction,
    RecoveryWorkerFamily.OperateIncidentAudit,
    RecoveryWorkerFamily.OperateCommittedExecution,
    RecoveryWorkerFamily.OperateFlowNodeOccurrence,
    RecoveryWorkerFamily.OperateIncidentSnapshot,
    RecoveryWorkerFamily.OperateReplacedSnapshots,
    RecoveryWorkerFamily.OperateStepStatistics,
    RecoveryWorkerFamily.WorkAudit,
    RecoveryWorkerFamily.WorkCompletion,
    RecoveryWorkerFamily.WorkSnapshot,
    RecoveryWorkerFamily.WorkReplacedSnapshots,
  ]);
});

test("refuses missing, duplicate, and additional bindings", () => {
  const bindings = recoveryWorkerFamilies.map((family) => binding(family));
  const options = loopOptions();
  assert.equal(createRecoveryLoops({ ...options, bindings }).length, 16);
  assert.throws(
    () => createRecoveryLoops({ ...options, bindings: bindings.slice(1) }),
    /exactly 16 family bindings/u,
  );
  assert.throws(
    () => createRecoveryLoops({ ...options, bindings: [...bindings, binding("extra")] }),
    /exactly 16 family bindings/u,
  );
  assert.throws(
    () => createRecoveryLoops({ ...options, bindings: [bindings[0]!, ...bindings.slice(0, -1)] }),
    /duplicate|closed recovery family/u,
  );
});

test("Definitions intermediate continuation requires both generic and module ownership", async () => {
  let continued = 0;
  const intermediate = () => ({
    kind: PostgresqlDefinitionsRecoveryStepKind.Intermediate,
    applyWhileOwned: async () => PostgresqlDefinitionsRecoveryIntermediateResult.Applied,
    continue: async () => {
      continued += 1;
      return {
        kind: PostgresqlDefinitionsRecoveryStepKind.Complete,
        apply: async () => undefined,
        cause: null,
      };
    },
  } as const);
  const leaseLost = await handleDefinitionsRecoveryStep(
    async () => intermediate(),
    encoder.encode("candidate"),
    handlerContext(async () => LeaseMutationResult.LeaseLost),
  );
  assert.equal(leaseLost.kind, RecoveryHandlerOutcomeKind.Complete);
  assert.equal(continued, 0);

  const moduleLost = await handleDefinitionsRecoveryStep(
    async () => ({
      ...intermediate(),
      applyWhileOwned: async () => PostgresqlDefinitionsRecoveryIntermediateResult.LeaseLost,
    }),
    encoder.encode("candidate"),
    handlerContext(async (apply) => {
      await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
      return LeaseMutationResult.Applied;
    }),
  );
  assert.equal(moduleLost.kind, RecoveryHandlerOutcomeKind.Complete);
  assert.equal(continued, 0);

  const applied = await handleDefinitionsRecoveryStep(
    async () => intermediate(),
    encoder.encode("candidate"),
    handlerContext(async (apply) => {
      await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
      return LeaseMutationResult.Applied;
    }),
  );
  assert.equal(applied.kind, RecoveryHandlerOutcomeKind.Complete);
  assert.equal(continued, 1);
});

test("incident action uses bounded reconcileAction and maps reserved Audit to Retry", async () => {
  let actionCalls = 0;
  let allCalls = 0;
  const result = await handleIncidentActionRecovery({
    reconcileAction: async (actionId: string) => {
      actionCalls += 1;
      assert.equal(actionId, "action\u0000id");
      return { kind: "retry", reason: "reservedAuditPending", cause: null };
    },
    reconcileAll: async () => { allCalls += 1; },
  }, encoder.encode("action\u0000id"), handlerContext(async () => assert.fail("nothing was sent")));
  assert.equal(result.kind, RecoveryHandlerOutcomeKind.Retry);
  assert.equal(actionCalls, 1);
  assert.equal(allCalls, 0);
});

test("an incident action goes to the engine only under its lease, and an undecided one keeps it", async () => {
  const applied: string[] = [];
  const service = {
    reconcileAction: async () => ({
      kind: "submission" as const,
      apply: async () => { applied.push("submission"); },
      continue: async () => {
        applied.push("engine");
        return { kind: "undecided" as const, apply: async () => { applied.push("outcome"); }, cause: null };
      },
    }),
  };
  const session = { query: async () => ({ rows: [], rowCount: 0 }) };
  const undecided = await handleIncidentActionRecovery(service, encoder.encode("action"), handlerContext(async (apply) => {
    await apply(session);
    return LeaseMutationResult.Applied;
  }));
  if (undecided.kind !== RecoveryHandlerOutcomeKind.Undecided) assert.fail(undecided.kind);
  assert.deepEqual(applied, ["submission", "engine"]);
  await undecided.apply?.(session);
  assert.deepEqual(applied.splice(0), ["submission", "engine", "outcome"]);

  const lost = await handleIncidentActionRecovery(
    service, encoder.encode("action"), handlerContext(async () => LeaseMutationResult.LeaseLost),
  );
  assert.equal(lost.kind, RecoveryHandlerOutcomeKind.Complete);
  assert.deepEqual(applied, []);
});

test("replaced snapshots are deleted within the attempt, where a failure is only retried, and never without the lease", async () => {
  const tables = { control: "control", generations: "generations", items: "items", contents: "contents" };
  const deletedFrom: string[] = [];
  const deleting = await handleReplacedSnapshots(tables, handlerContext(async (apply) => {
    await apply({
      query: async ({ text }) => {
        const table = /DELETE FROM (\w+)/u.exec(text)?.[1];
        if (table !== undefined) deletedFrom.push(table);
        return { rows: [{ completed_generation: "3" }], rowCount: table === "contents" ? 0 : 1 } as never;
      },
    });
    return LeaseMutationResult.Applied;
  }));
  assert.deepEqual([deleting.kind, deletedFrom], [RecoveryHandlerOutcomeKind.Complete, ["contents", "items"]]);

  const lost = await handleReplacedSnapshots(tables, handlerContext(async () => LeaseMutationResult.LeaseLost));
  assert.equal(lost.kind, RecoveryHandlerOutcomeKind.Complete);
  const timeout = new Error("canceling statement due to statement timeout");
  await assert.rejects(handleReplacedSnapshots(tables, handlerContext(async () => { throw timeout; })), (error) => error === timeout);
});

test("one instance is counted within the attempt, and only damage in what is stored of it fails it for good", async () => {
  const damage = new FlowNodeOccurrenceStoredValueError(new TypeError("unreadable"));
  const failed = await handleStepStatistics(encoder.encode("one"), handlerContext(async () => { throw damage; }));
  assert.ok(failed.kind === RecoveryHandlerOutcomeKind.PermanentFailure);
  assert.deepEqual([failed.failureCode, failed.cause], ["storedCorruption", { error: damage }]);
  const lost = await handleStepStatistics(encoder.encode("one"), handlerContext(async () => LeaseMutationResult.LeaseLost));
  assert.equal(lost.kind, RecoveryHandlerOutcomeKind.Complete);
  const timeout = new Error("canceling statement due to lock timeout");
  await assert.rejects(handleStepStatistics(encoder.encode("one"), handlerContext(async () => { throw timeout; })), (error) => error === timeout);
});

test("every outcome of a family's step reaches the loop as the same outcome with its apply and its cause", async () => {
  const applied: string[] = [];
  const session = { query: async () => ({ rows: [], rowCount: 0 }) };
  const context = handlerContext(async () => assert.fail("no step here has an intermediate"));
  const cause = { error: new Error("caught") };
  const complete = { kind: "complete", apply: async () => { applied.push("complete"); }, cause } as const;
  const undecided = { kind: "undecided", apply: async () => { applied.push("undecided"); }, cause } as const;
  const definitions = (step: PostgresqlDefinitionsRecoveryStepResult) =>
    handleDefinitionsRecoveryStep(async () => step, encoder.encode("candidate"), context);
  const incident = (step: IncidentStep) =>
    handleIncidentActionRecovery({ reconcileAction: async () => step }, encoder.encode("action"), context);
  for (const [family, outcome, expected] of [
    ["Definitions", await definitions(complete), "complete"],
    ["Definitions", await definitions(undecided), "undecided"],
    ["Definitions", await definitions({ kind: "retry", reason: "hostUnavailable", cause }), "retry"],
    ["Definitions", await definitions({ kind: "fail", code: "storedCorruption", evidence: "storedRow", cause }), "fail"],
    ["incident", await incident(complete), "complete"],
    ["incident", await incident(undecided), "undecided"],
    ["incident", await incident({ kind: "retry", reason: "reservedAuditPending", cause }), "retry"],
    ["Operate", mapOperateRecoveryStep(complete), "complete"],
    ["Operate", mapOperateRecoveryStep(undecided), "undecided"],
    ["Operate", mapOperateRecoveryStep({ kind: "retry", reason: "gatewayUnavailable", cause }), "retry"],
    ["Operate", mapOperateRecoveryStep({ kind: "fail", code: "storedCorruption", evidence: "registrationAndProjection", cause }), "fail"],
    ["Work snapshot", mapWorkSnapshotRecoveryStep(complete), "complete"],
    ["Work snapshot", mapWorkSnapshotRecoveryStep(undecided), "undecided"],
    ["Work snapshot", mapWorkSnapshotRecoveryStep({ kind: "fail", code: "storedCorruption", evidence: "generationItem", cause }), "fail"],
  ] as const) {
    assert.equal(outcome.kind, expected, family);
    assert.equal(outcome.cause, cause, `${family} ${expected}`);
    if ("apply" in outcome) await outcome.apply?.(session);
    assert.deepEqual(applied.splice(0), "apply" in outcome ? [expected] : [], `${family} ${expected}`);
  }
});

test("a step whose engine call throws is retried, and one line in five minutes names its class and place without its message", async () => {
  const text = "customer 4711 owes 12.50";
  const lines: string[] = [];
  let nowMs = 0;
  let retries = 0;
  const askEngine = async () => { throw new TypeError(text); };
  const failing = RecoveryWorkerFamily.WorkSnapshot;
  const options = loopOptions();
  const loops = createRecoveryLoops({
    ...options,
    store: {
      ...options.store,
      claimCandidates: async ({ family }) => family === failing ? [{
        family, itemKey: encoder.encode(text), leaseToken: "00000000-0000-4000-8000-000000000001", workerId: encoder.encode("worker"),
        leaseExpiresAtEpochMs: 1, attempt: 1,
      }] : [],
      retry: async () => { retries += 1; return LeaseMutationResult.Applied; },
    },
    pollingDelayMs: 1,
    reportFailure: createFailureReporter("recoveryFailure", { writeLine: (line) => lines.push(line), now: () => nowMs }),
    bindings: recoveryWorkerFamilies.map((family) => family === failing ? { ...binding(family), handle: askEngine } : binding(family)),
  });
  const run = async (times: number) => {
    const controller = new AbortController();
    let runs = 0;
    await loops.find(({ family }) => family === failing)!.runUntilAborted(controller.signal, async ({ retried, errors }) => {
      assert.deepEqual([retried, errors], [1, 0]);
      if ((runs += 1) === times) controller.abort();
    });
  };

  await run(3);
  assert.equal(retries, 3);
  assert.equal(lines.length, 1);
  assert.equal(lines[0]!.includes(text), false);
  const { event, family, error } = JSON.parse(lines[0]!);
  assert.deepEqual([event, family, error.name], ["recoveryFailure", failing, "TypeError"]);
  assert.match(error.stack[0], /family-loops\.test\.ts:\d+:\d+$/u);

  nowMs = 5 * 60_000;
  await run(1);
  assert.deepEqual(lines.slice(1).map((line) => JSON.parse(line).repeated), [2]);
});

test("closed domain failure evidence is deterministic bounded data and handler infrastructure escapes", async () => {
  const failure = mapOperateRecoveryStep({
    kind: "fail",
    code: "storedCorruption",
    evidence: "registrationAndProjection",
    cause: null,
  });
  assert.equal(failure.kind, RecoveryHandlerOutcomeKind.Fail);
  if (failure.kind !== RecoveryHandlerOutcomeKind.Fail) return;
  assert.equal(failure.failureCode, "storedCorruption");
  assert.equal(
    new TextDecoder().decode(failure.failureEvidence),
    '["storedCorruption","registrationAndProjection"]',
  );
  assert.ok(failure.failureEvidence.byteLength < 4_096);

  const infrastructure = new Error("postgresql driver failure with credential text");
  await assert.rejects(
    handleDefinitionsRecoveryStep(
      async () => { throw infrastructure; },
      encoder.encode("candidate"),
      handlerContext(async () => LeaseMutationResult.Applied),
    ),
    (error: unknown) => error === infrastructure,
  );
});

function binding(family: string) {
  return {
    family,
    listCandidateKeys: async () => [],
    handle: async () => ({
      kind: RecoveryHandlerOutcomeKind.Complete,
      apply: async () => undefined,
      cause: null,
    }),
  };
}

function loopOptions() {
  return {
    sendingBefore: <T>(_epochMs: number, work: () => Promise<T>) => work(),
    store: {
      claimCandidates: async () => [],
      applyWhileOwned: async () => LeaseMutationResult.LeaseLost,
      complete: async () => LeaseMutationResult.LeaseLost,
      retry: async () => LeaseMutationResult.LeaseLost,
      fail: async () => LeaseMutationResult.LeaseLost,
    },
    workerId: encoder.encode("worker"),
    batchSize: 1,
    leaseDurationMs: 30_000,
    itemDeadlineMs: 10_000,
    retryDelayMs: 1_000,
    concurrency: 1,
    pollingDelayMs: 250,
    createLeaseToken: () => "00000000-0000-4000-8000-000000000001",
    reportFailure: () => undefined,
  };
}

function handlerContext(
  applyWhileOwned: Parameters<typeof handleDefinitionsRecoveryStep>[2]["applyWhileOwned"],
) {
  return {
    deadlineEpochMs: Date.now() + 10_000,
    signal: new AbortController().signal,
    applyWhileOwned,
  };
}
