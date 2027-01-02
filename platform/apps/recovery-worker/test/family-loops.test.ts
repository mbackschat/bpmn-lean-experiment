import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { setTimeout as wait } from "node:timers/promises";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  LeaseMutationResult,
  RecoveryHandlerOutcomeKind,
  RecoveryItemGivenUpError,
} from "@bpmn-lean/platform-recovery-runtime";
import type { EnqueueCandidatesInput, RecoveryLeaseStore } from "@bpmn-lean/platform-recovery-runtime";
import {
  PostgresqlDefinitionsRecoveryIntermediateResult,
  PostgresqlDefinitionsRecoveryStepKind,
} from "@bpmn-lean/platform-definitions";
import type { PostgresqlDefinitionsRecoveryStepResult } from "@bpmn-lean/platform-definitions";
import { FlowNodeOccurrenceStoredValueError, OperatePostgresqlRecoveryFamily } from "@bpmn-lean/platform-operate";
import { WorkPostgresqlRecoveryFamily } from "@bpmn-lean/platform-work";

import {
  createRecoveryLoops,
  handleDefinitionsRecoveryStep,
  handleEnginePopulation,
  handleInstanceLook,
  handleStepOfMany,
  handleIncidentActionRecovery,
  handleStepStatistics,
  RecoveryWorkerFamily,
  recoveryWorkerFamilies,
} from "../dist/family-loops.js";
import { createRecoveryFailureReporter } from "../dist/recovery-failure-reporter.js";

type IncidentStep = Awaited<ReturnType<Parameters<typeof handleIncidentActionRecovery>[0]["reconcileAction"]>>;

const encoder = new TextEncoder();

test("declares exactly the closed recovery families", () => {
  assert.deepEqual(recoveryWorkerFamilies, [
    RecoveryWorkerFamily.DefinitionsEngineRegistration,
    RecoveryWorkerFamily.DefinitionsConfirmedRegistration,
    RecoveryWorkerFamily.DefinitionsDirectStart,
    RecoveryWorkerFamily.DefinitionsSchedule,
    RecoveryWorkerFamily.DefinitionsMessageStart,
    RecoveryWorkerFamily.DefinitionsTimerStart,
    RecoveryWorkerFamily.DefinitionsHistoryDays,
    RecoveryWorkerFamily.OperateIncidentAction,
    RecoveryWorkerFamily.OperateIncidentAudit,
    RecoveryWorkerFamily.OperateStepStatistics,
    RecoveryWorkerFamily.OperateEnginePopulation,
    RecoveryWorkerFamily.OperateInstanceSearch,
    RecoveryWorkerFamily.OperateSentMessages,
    RecoveryWorkerFamily.OperateHistoryDeletion,
    RecoveryWorkerFamily.OperateInstanceDeletion,
    RecoveryWorkerFamily.WorkAudit,
    RecoveryWorkerFamily.WorkCompletion,
    RecoveryWorkerFamily.InstancesLook,
    RecoveryWorkerFamily.InstancesReading,
    RecoveryWorkerFamily.ActionsHistoryCheck,
  ]);
});

test("the lists of actions and completions look for the leases of the families that send them", () => {
  assert.deepEqual([OperatePostgresqlRecoveryFamily.IncidentAction, WorkPostgresqlRecoveryFamily.WorkCompletion],
    [RecoveryWorkerFamily.OperateIncidentAction, RecoveryWorkerFamily.WorkCompletion]);
});

test("refuses missing, duplicate, and additional bindings", () => {
  const bindings = recoveryWorkerFamilies.map((family) => binding(family));
  const options = loopOptions();
  assert.equal(createRecoveryLoops({ ...options, bindings }).length, 20);
  assert.throws(
    () => createRecoveryLoops({ ...options, bindings: bindings.slice(1) }),
    /exactly 20 family bindings/u,
  );
  assert.throws(
    () => createRecoveryLoops({ ...options, bindings: [...bindings, binding("extra")] }),
    /exactly 20 family bindings/u,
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

test("a look at the engine that got no answer waits longer each time and tells its cause, and any other one rests until it is due", async () => {
  const error = new Error("unavailable");
  assert.deepEqual(await handleEnginePopulation({ look: async () => ({ look: "unanswered", bound: true, known: null, failure: { error } }) }),
    { kind: RecoveryHandlerOutcomeKind.Undecided, cause: { error } });
  for (const look of ["same", "other", "absent", "ended"] as const) {
    assert.equal((await handleEnginePopulation({ look: async () => ({ look, bound: true, known: null, failure: null }) })).kind, RecoveryHandlerOutcomeKind.Complete);
  }
});

test("a step of the search that failed tells its cause, and waits longer each time unless more of the search is due", async () => {
  const error = new Error("unavailable");
  const step = async (failure: { error: unknown } | null, again: boolean) => await handleStepOfMany({ step: async (deadlineEpochMs) => {
    assert.equal(deadlineEpochMs, context.deadlineEpochMs);
    return { again, failure };
  } }, context);
  const context = handlerContext(async () => LeaseMutationResult.Applied);
  assert.deepEqual(await step({ error }, false), { kind: RecoveryHandlerOutcomeKind.Undecided, cause: { error } });
  for (const failure of [{ error }, null]) {
    const { kind, cause } = await step(failure, true);
    assert.deepEqual([kind, cause], [RecoveryHandlerOutcomeKind.Complete, failure]);
  }
  assert.equal((await step(null, false)).kind, RecoveryHandlerOutcomeKind.Complete);
});

test("a look at the engine's list goes on at the next poll, and one whose page failed waits as an item that is undecided", async () => {
  const error = new Error("System Persistence Max QPS Reached.");
  const context = handlerContext(async () => LeaseMutationResult.Applied);
  const step = async (cause: { error: unknown } | null) => await handleInstanceLook({ step: async (deadlineEpochMs) => {
    assert.equal(deadlineEpochMs, context.deadlineEpochMs);
    return cause;
  } }, context);
  assert.deepEqual(await step({ error }), { kind: RecoveryHandlerOutcomeKind.Undecided, cause: { error } });
  assert.equal((await step(null)).kind, RecoveryHandlerOutcomeKind.Complete);
});

test("an incident action asks the engine for that one action and for no other", async () => {
  let actionCalls = 0;
  let allCalls = 0;
  const result = await handleIncidentActionRecovery({
    reconcileAction: async (actionId: string) => {
      actionCalls += 1;
      assert.equal(actionId, "action\u0000id");
      return { kind: "undecided", apply: async () => undefined, cause: null };
    },
    // Spread, since the step's type rightly has no such member: the count shows that nothing calls it anyway.
    ...{ reconcileAll: async () => { allCalls += 1; } },
  }, encoder.encode("action\u0000id"), handlerContext(async () => assert.fail("nothing was sent")));
  assert.equal(result.kind, RecoveryHandlerOutcomeKind.Undecided);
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

test("one instance is counted within the attempt, and only damage in what is stored of it fails it for good", async () => {
  const damage = new FlowNodeOccurrenceStoredValueError(new TypeError("unreadable"));
  const failed = await handleStepStatistics(encoder.encode("one"), handlerContext(async (apply) => {
    await apply({ query: async () => { throw damage; } });
    return assert.fail("the damage ends the transaction");
  }));
  assert.ok(failed.kind === RecoveryHandlerOutcomeKind.Fail);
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
    ["Definitions", await definitions({ kind: "fail", code: "storedCorruption", evidence: "storedRow", cause }), "fail"],
    ["incident", await incident(complete), "complete"],
    ["incident", await incident(undecided), "undecided"],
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
  const failing = RecoveryWorkerFamily.InstancesReading;
  const options = loopOptions();
  const loops = createRecoveryLoops({
    ...options,
    store: {
      ...options.store,
      ...claimable(({ family }) => family === failing ? [encoder.encode(text)] : []),
      retry: async () => { retries += 1; return LeaseMutationResult.Applied; },
    },
    pollingDelayMs: 1,
    reportFailure: createRecoveryFailureReporter({ writeLine: (line) => lines.push(line), now: () => nowMs }),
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

test("every family tells each item it gives up for good in one line, with the reason and with nothing a user chose but the instance's id", async () => {
  const lines: string[] = [];
  const instances = ["instance\u0000 1", "instance 2"];
  const ofDefinitions = (...value: unknown[]) => encoder.encode(JSON.stringify(value));
  const plain = (id: string) => encoder.encode(id);
  const instanceKeys: Partial<Record<RecoveryWorkerFamily, (id: string) => Uint8Array>> = {
    [RecoveryWorkerFamily.DefinitionsConfirmedRegistration]: ofDefinitions,
    [RecoveryWorkerFamily.DefinitionsDirectStart]: ofDefinitions,
    [RecoveryWorkerFamily.OperateStepStatistics]: plain,
    [RecoveryWorkerFamily.InstancesReading]: plain,
  };
  const options = loopOptions();
  for (const family of recoveryWorkerFamilies) {
    const keyOf = instanceKeys[family];
    const items = instances.map((id) => keyOf === undefined ? ofDefinitions("customer 4711", id) : keyOf(id));
    const damaged = Buffer.concat([Buffer.of(0xff), encoder.encode('{"sha256":[]}')]);
    const waiting = [...items, damaged];
    const controller = new AbortController();
    const loop = createRecoveryLoops({
      ...options, pollingDelayMs: 1, batchSize: 3,
      store: {
        ...options.store,
        ...claimable((input) => input.family !== family ? [] : waiting.splice(0, 3)),
        fail: async () => LeaseMutationResult.Applied,
      },
      reportFailure: createRecoveryFailureReporter({ writeLine: (line) => lines.push(line), now: () => 0 }),
      bindings: recoveryWorkerFamilies.map((each) => ({ ...binding(each), handle: async () => ({
        kind: RecoveryHandlerOutcomeKind.Fail, failureCode: "storedCorruption", failureEvidence: encoder.encode("[]"), cause: null }) })),
    }).find((each) => each.family === family)!;
    let rounds = 0;
    await loop.runUntilAborted(controller.signal, async () => { if ((rounds += 1) === 2) controller.abort(); });
    const told = lines.splice(0).map((line) => JSON.parse(line));
    const digest = (key: Uint8Array) => ({ itemKeySha256: createHash("sha256").update(key).digest("hex") });
    // Where a family works on several items at once, the shortest work is told first.
    const inOrder = (facts: readonly object[]) => facts.map((each) => JSON.stringify(each)).sort();
    assert.deepEqual(inOrder(told.map(({ error: _error, ...facts }) => facts)), inOrder([
      ...items.map((key, index) => ({ event: "recoveryFailure", family, reason: "storedCorruption", ...(keyOf === undefined ? digest(key) : { processInstanceId: instances[index] }) })),
      { event: "recoveryFailure", family, reason: "unrecoverableKey", ...digest(damaged) },
    ]));
    assert.ok(told.every(({ error }) => error.name === "RecoveryItemGivenUpError" && error.message === undefined));
  }
});

test("an item that fails again and again waits five minutes at most, less where others wait for it, and a day where nobody does", async () => {
  const options = loopOptions();
  const pauses = new Map<string, number>();
  for (const family of recoveryWorkerFamilies) {
    const [loop] = createRecoveryLoops({
      ...options,
      store: {
        ...options.store,
        enqueueCandidates: async ({ candidateKeys }) => candidateKeys.map((itemKey) => ({ itemKey, dueInMs: 0, attempts: 39 })),
        claimFirst: async ({ itemKeys: [itemKey], ...input }) => ({ ...input, itemKey: itemKey!, leaseExpiresAtEpochMs: 1, attempt: 40 }),
        retry: async (_lease, { retryDelayMs }) => { pauses.set(family, retryDelayMs); return LeaseMutationResult.Applied; },
      },
      bindings: recoveryWorkerFamilies.map((each) => ({
        ...binding(each), listCandidateKeys: async () => [encoder.encode("one")] as never, handle: async () => { throw new Error("no answer"); },
      })),
    }).filter((each) => each.family === family);
    const controller = new AbortController();
    await loop!.runUntilAborted(controller.signal, async () => { controller.abort(); });
  }
  const others = [...pauses].filter(([, pauseMs]) => pauseMs !== 300_000);
  assert.equal(pauses.size, recoveryWorkerFamilies.length);
  assert.deepEqual(new Map(others), new Map<string, number>([
    [RecoveryWorkerFamily.OperateIncidentAction, 60_000],
    [RecoveryWorkerFamily.OperateIncidentAudit, 5_000], [RecoveryWorkerFamily.WorkAudit, 5_000],
    [RecoveryWorkerFamily.OperateEnginePopulation, 5_000], [RecoveryWorkerFamily.OperateInstanceSearch, 5_000], [RecoveryWorkerFamily.OperateSentMessages, 5_000],
    [RecoveryWorkerFamily.InstancesLook, 5_000], [RecoveryWorkerFamily.DefinitionsHistoryDays, 86_400_000],
  ]));
});

test("the instances are read at as many places as the setting has, from all their lists and without a batch, actions and completions have places of their own, and every other family keeps the settings for all", async () => {
  const keys = Array.from({ length: 40 }, (_, index) => encoder.encode(`instance ${String(index)}`));
  const options = loopOptions();
  const paces = new Map<string, readonly number[]>();
  for (const family of recoveryWorkerFamilies) {
    const isReading = family === RecoveryWorkerFamily.InstancesReading;
    const isSending = family === RecoveryWorkerFamily.OperateIncidentAction || family === RecoveryWorkerFamily.WorkCompletion;
    const [silent, broken] = [keys[0]!, keys[1]!];
    const waiting = [...keys];
    let [underWay, most, answered, answeredBesideTheSilent] = [0, 0, 0, 0];
    const list = (first: number, last: number) => async () => keys.slice(first, last).filter((key) => waiting.includes(key)) as never;
    const loop = createRecoveryLoops({
      ...options, batchSize: 10, pollingDelayMs: 20,
      store: {
        ...options.store,
        enqueueCandidates: async ({ family: asking, candidateKeys }) => (asking === family ? candidateKeys : []).map((itemKey) => ({ itemKey, dueInMs: 0, attempts: 0 })),
        claimFirst: async ({ family: claiming, itemKeys, leaseToken, workerId }) => {
          const place = waiting.findIndex((key) => itemKeys.some((each) => Buffer.compare(each, key) === 0));
          return place < 0 ? null : { family: claiming, itemKey: waiting.splice(place, 1)[0]!, leaseToken, workerId, leaseExpiresAtEpochMs: 1, attempt: 1 };
        },
        complete: async () => LeaseMutationResult.Applied,
        retry: async () => LeaseMutationResult.Applied,
      },
      bindings: recoveryWorkerFamilies.map((each) => {
        const { listCandidateKeys: _, ...other } = binding(each);
        const handle = async ({ itemKey }: { itemKey: Uint8Array }) => {
          most = Math.max(most, underWay += 1);
          const is = (key: Uint8Array) => Buffer.compare(itemKey, key) === 0;
          await wait(is(silent) && isReading ? 300 : 5);
          underWay -= 1;
          if (is(silent)) answeredBesideTheSilent = answered;
          if (is(broken)) throw new Error("no answer");
          answered += 1;
          return { kind: RecoveryHandlerOutcomeKind.Complete as const, apply: async () => undefined, cause: null };
        };
        return each === RecoveryWorkerFamily.InstancesReading
          ? { ...other, handle, shares: {
              listNews: list(0, 10), listUnsettled: list(10, 12), listOthers: [{ list: list(12, 20), places: 2 }, { list: list(20, 30), places: 1 }], listWished: list(30, 35), listAtRest: list(35, 40),
              pageSize: 1_000, attemptsAtMost: 80,
            } }
          : { ...other, handle, listCandidateKeys: async () => keys as never };
      }),
    }).find((each) => each.family === family)!;
    const controller = new AbortController();
    const sums = { claimed: 0, completed: 0, retried: 0 };
    await loop.runUntilAborted(controller.signal, async (run) => {
      for (const field of ["claimed", "completed", "retried"] as const) sums[field] += run[field];
      if (!isReading || sums.claimed === 40) controller.abort();
      paces.set(family, [sums.claimed, sums.completed, sums.retried, answeredBesideTheSilent]);
    });
    // The one from the list of those without an answer is asked beside the places.
    assert.equal(most, isReading ? 5 : isSending ? 2 : 1, family);
  }
  assert.deepEqual([...paces], recoveryWorkerFamilies.map((family) => [family, family === RecoveryWorkerFamily.InstancesReading ? [40, 39, 1, 38] : [10, 9, 1, 0]]));
});

test("a given-up item's line keeps the class of the error behind it, and neither its message nor a reason nobody listed", () => {
  const lines: string[] = [];
  const text = "customer 4711 owes 12.50";
  createRecoveryFailureReporter({ writeLine: (line) => lines.push(line) })(
    RecoveryWorkerFamily.InstancesReading, new RecoveryItemGivenUpError(encoder.encode("instance"), text, { error: new TypeError(text) }));
  assert.equal(lines.length, 1);
  assert.equal(lines[0]!.includes("4711"), false);
  const { reason, processInstanceId, error } = JSON.parse(lines[0]!);
  assert.deepEqual([reason, processInstanceId, error.cause.name], ["unlisted", "instance", "TypeError"]);
});

test("an instance that cannot be read has a line of its own, with its id and without a pause between two", () => {
  const lines: string[] = [];
  const report = createRecoveryFailureReporter({ writeLine: (line) => lines.push(line) });
  const told = [FailureDiagnosis.InstanceEndsAttempts, FailureDiagnosis.InstanceReadingFails].flatMap((diagnosis) => ["one", "two"].map((processInstanceId) => ({ diagnosis, processInstanceId })));
  for (const { diagnosis, processInstanceId } of told) {
    report(RecoveryWorkerFamily.InstancesReading, new DiagnosedFailure(diagnosis, { processInstanceId, cause: new TypeError("customer 4711") }));
  }
  assert.deepEqual(lines.map((line) => JSON.parse(line)).map(({ family, error }) => [family, error.processInstanceId, error.message, error.cause.name]),
    told.map(({ diagnosis, processInstanceId }) => ["instances.reading", processInstanceId, diagnosis, "TypeError"]));
  assert.ok(!lines.join().includes("4711"));
});

test("every family but that of the readings, which counts them itself, has an item wait that ended two attempts, and the log names it by its digest", async () => {
  const lines: string[] = [];
  const itemKey = encoder.encode("order of customer 4711");
  const tried: string[] = [];
  const paused: string[] = [];
  const loops = createRecoveryLoops({
    ...loopOptions(),
    store: {
      ...loopOptions().store, enqueueCandidates: async () => [{ itemKey, dueInMs: 0, attempts: 2 }],
      claimFirst: async ({ family, leaseToken, workerId }) => ({ family, itemKey, leaseToken, workerId, leaseExpiresAtEpochMs: 1, attempt: 3, leftBehind: true }),
      retry: async ({ family }) => { paused.push(family); return LeaseMutationResult.Applied; },
    },
    reportFailure: createRecoveryFailureReporter({ writeLine: (line) => lines.push(line) }),
    bindings: recoveryWorkerFamilies.map((family) => ({
      ...binding(family), listCandidateKeys: async () => [itemKey] as never,
      handle: async () => { tried.push(family); return { kind: RecoveryHandlerOutcomeKind.Complete as const, apply: async () => undefined, cause: null }; },
    })),
  });
  for (const loop of loops) {
    const stop = new AbortController();
    await loop.runUntilAborted(stop.signal, () => { stop.abort(); });
  }
  const others = recoveryWorkerFamilies.filter((family) => family !== RecoveryWorkerFamily.InstancesReading);
  assert.deepEqual([new Set(tried), new Set(paused)], [new Set([RecoveryWorkerFamily.InstancesReading]), new Set(others)]);
  const told = lines.map((line) => JSON.parse(line));
  assert.deepEqual(told.map(({ family }) => family), others, "one line each, none held back");
  const { event, claims, itemKeySha256, error } = told.find(({ family }) => family === RecoveryWorkerFamily.DefinitionsMessageStart);
  assert.deepEqual([event, claims, itemKeySha256, error.message],
    ["recoveryFailure", 2, createHash("sha256").update(itemKey).digest("hex"), FailureDiagnosis.ItemEndsAttempts]);
  assert.ok(!lines.find((line) => line.includes(RecoveryWorkerFamily.DefinitionsMessageStart))!.includes("4711"), "a user may have chosen the key");
});

test("closed domain failure evidence is deterministic bounded data and handler infrastructure escapes", async () => {
  const failure = await handleDefinitionsRecoveryStep(
    async () => ({ kind: "fail", code: "storedCorruption", evidence: "storedRow", cause: null }),
    encoder.encode("candidate"), handlerContext(async () => LeaseMutationResult.Applied));
  assert.equal(failure.kind, RecoveryHandlerOutcomeKind.Fail);
  if (failure.kind !== RecoveryHandlerOutcomeKind.Fail) return;
  assert.equal(failure.failureCode, "storedCorruption");
  assert.equal(
    new TextDecoder().decode(failure.failureEvidence),
    '["storedCorruption","storedRow"]',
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
    listCandidateKeys: async () => [] as never,
    neededBy: null,
    handle: async () => ({
      kind: RecoveryHandlerOutcomeKind.Complete as const,
      apply: async () => undefined,
      cause: null,
    }),
  };
}

/** A store that has the items `waitingFor` tells and leases each of them. */
function claimable(waitingFor: (input: EnqueueCandidatesInput) => readonly Uint8Array[]): Pick<RecoveryLeaseStore, "enqueueCandidates" | "claimFirst"> {
  return {
    enqueueCandidates: async (input) => waitingFor(input).map((itemKey) => ({ itemKey, dueInMs: 0, attempts: 0 })),
    claimFirst: async ({ family, itemKeys: [itemKey], leaseToken, workerId }) => ({ family, itemKey: itemKey!, leaseToken, workerId, leaseExpiresAtEpochMs: 1, attempt: 1 }),
  };
}

function loopOptions() {
  return {
    sendingBefore: <T>(_epochMs: number, work: () => Promise<T>) => work(),
    store: {
      ...claimable(() => []),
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
    readingsAtOnce: 4,
    sendingsAtOnce: 2,
    pollingDelayMs: 250,
    createLeaseToken: () => "00000000-0000-4000-8000-000000000001",
    confirmStore: async () => undefined,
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
