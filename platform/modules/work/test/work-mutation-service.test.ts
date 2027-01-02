import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { CompletionRefusalReason, withoutPerson } from "@bpmn-lean/platform-contracts";
import type {
  PublicWorkTask,
  WorkAuditEvent,
  WorkCompletionRequest,
} from "@bpmn-lean/platform-contracts";
import {
  FakeActorResolver,
  OperationsAuthorizationPolicy,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";

import {
  ClaimsForbiddenError,
  SqliteWorkRepository,
  WorkAuditOutboxService,
  WorkMutationService,
  WorkService,
  WorkTaskDetailService,
} from "@bpmn-lean/platform-work";
import type { EngineInputVariable } from "@bpmn-lean/platform-work";

const definition = {
  processId: "Review_Process",
  version: 1,
  source: {
    kind: "bpmnSource" as const,
    id: "review.bpmn",
    sha256: "a".repeat(64),
    byteLength: 42,
    declaredEncoding: null,
    decodedAs: "UTF-8" as const,
  },
  semanticProfile: "profile-1",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
};

const task = {
  id: { processInstanceId: "called-1", elementId: "Review", activation: 1 },
  name: "Review",
  state: "active" as const,
  metadata: {
    assignment: { candidates: [{ kind: "group" as const, id: "reviewers" }] as const },
    form: { fields: [{ key: "approved", type: "boolean" as const }] as const },
  },
};

test("claim race has one winner while hidden mutations remain audit-silent", async () => {
  const harness = await createHarness();
  try {
    const first = await harness.service.claimTask(task.id, {
      actionId: "claim-1",
      expectedGeneration: 0,
    });
    const raced = await harness.service.claimTask(task.id, {
      actionId: "claim-2",
      expectedGeneration: 0,
    });
    assert.equal(first.kind, "claimed");
    assert.deepEqual(raced, { kind: "conflict" });

    const beforeForeign = harness.audit.length;
    const foreign = harness.serviceFor("foreign-user", ["reviewers"]);
    assert.deepEqual(
      await foreign.claimTask(task.id, {
        actionId: "claim-foreign",
        expectedGeneration: 1,
      }),
      { kind: "notFound" },
    );
    assert.equal(harness.audit.length, beforeForeign);
    assert.deepEqual(
      harness.audit.map((event) => event.action.outcome),
      ["claimed", "conflict"],
    );
  } finally {
    await harness.close();
  }
});

const freeRequest = { taskId: task.id, heldBy: "demo-user", generation: 1 };

test("an operator of another group frees the task for its group, and its holder then neither completes nor gives it back", async () => {
  const harness = await createHarness();
  try {
    const operator = harness.serviceFor("olga", ["operators"]);
    assert.deepEqual(await operator.freeTask("free-0", freeRequest), { kind: "notFound" }, "nobody holds it");
    await claim(harness);
    const result = { taskId: task.id, claimGeneration: 2, released: true, heldBy: "demo-user" };
    assert.deepEqual(await operator.freeTask("free-1", freeRequest), { kind: "released", result });
    assert.deepEqual(await harness.service.completeTask("complete-1", completionRequest()), { kind: "notFound" });
    assert.deepEqual(await harness.service.releaseTask(task.id, { actionId: "release-1", generation: 1 }), { kind: "notFound" });
    assert.equal(harness.completionCalls, 0);

    const colleague = harness.serviceFor("colleague", ["reviewers"]);
    assert.equal((await colleague.claimTask(task.id, { actionId: "claim-2", expectedGeneration: 2 })).kind, "claimed");
    assert.deepEqual(await operator.freeTask("free-1", freeRequest), { kind: "idempotent", result });
    assert.deepEqual(await operator.freeTask("free-2", freeRequest), { kind: "conflict" }, "the claim that the operator was shown is over");
    assert.deepEqual((await harness.repository.getClaim(reference())).claim, { actorId: "colleague", generation: 3 });
    assert.deepEqual(harness.audit.flatMap(({ actorId, action }) => action.kind === "release" ? [[actorId, action.outcome, action.heldBy]] : []),
      [["olga", "released", "demo-user"], ["olga", "idempotent", "demo-user"], ["olga", "conflict", "demo-user"]]);
  } finally {
    await harness.close();
  }
});

test("the person that the model names completes the task without claiming it, until they give it back or an operator frees it, and a colleague never before", async () => {
  for (const how of ["completes", "gives back", "is relieved"] as const) {
    const harness = await createHarness({ namedPerson: "anna" });
    try {
      const [anna, ben, olga] = [harness.serviceFor("anna", []), harness.serviceFor("ben", ["reviewers"]), harness.serviceFor("olga", ["operators"])];
      const claimed = async (actionId: string, expectedGeneration: number) => (await ben.claimTask(task.id, { actionId, expectedGeneration })).kind;
      for (const generation of [0, 1]) assert.equal(await claimed(`early-${String(generation)}`, generation), "notFound");
      assert.deepEqual(await ben.completeTask("ben-early", completionRequest()), { kind: "notFound" });
      assert.deepEqual([harness.completionCalls, harness.audit], [0, []], "whoever may not know of the task leaves no trace");
      if (how === "completes") {
        const answer = await anna.completeTask("complete-1", completionRequest());
        assert.equal(answer.kind === "result" && answer.result.state, "committed");
        assert.deepEqual(harness.audit.map(({ actorId, action }) => [actorId, action.outcome]), [["anna", "reserved"], ["anna", "committed"]]);
        continue;
      }
      const given = how === "gives back" ? await anna.releaseTask(task.id, { actionId: "release-1", generation: 1 })
        : await olga.freeTask("free-1", { ...freeRequest, heldBy: "anna" });
      assert.equal(given.kind, "released");
      assert.deepEqual(await anna.completeTask("complete-1", completionRequest()), { kind: "notFound" });
      assert.equal(await claimed("claim-ben", 2), "claimed");
      assert.equal(harness.completionCalls, 0);
    } finally {
      await harness.close();
    }
  }
});

test("nobody but an operator frees a task, not even a colleague of its group: no task is read for the attempt, and no trace is left of it", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    const [before, reads] = [await auditStores(harness), harness.engineReads];
    for (const groups of [["reviewers"], [], ["Operators"]]) {
      await assert.rejects(harness.serviceFor("colleague", groups).freeTask("free-1", freeRequest), ClaimsForbiddenError);
    }
    assert.equal(harness.engineReads, reads);
    assert.deepEqual(await auditStores(harness), before);
    assert.deepEqual((await harness.repository.getClaim(reference())).claim, { actorId: "demo-user", generation: 1 });
  } finally {
    await harness.close();
  }
});

test("the action of one operator is not told to another", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    assert.equal((await harness.serviceFor("olga", ["operators"]).freeTask("free-1", freeRequest)).kind, "released");
    assert.deepEqual(await harness.serviceFor("otto", ["operators"]).freeTask("free-1", freeRequest), { kind: "notFound" });
  } finally {
    await harness.close();
  }
});

test("hidden release and completion actions leave both audit stores unchanged", async () => {
  const cases = [
    {
      name: "foreign nonclaimant release",
      prepare: async (harness: Awaited<ReturnType<typeof createHarness>>) => {
        await claim(harness);
      },
      act: (harness: Awaited<ReturnType<typeof createHarness>>) =>
        harness.serviceFor("foreign-user", ["reviewers"]).releaseTask(task.id, {
          actionId: "foreign-release",
          generation: 1,
        }),
      expected: { kind: "notFound" },
    },
    {
      name: "stale completion claim generation",
      prepare: async (harness: Awaited<ReturnType<typeof createHarness>>) => {
        await claim(harness);
        assert.equal((await harness.service.releaseTask(task.id, {
          actionId: "release-1",
          generation: 1,
        })).kind, "released");
        assert.equal((await harness.service.claimTask(task.id, {
          actionId: "claim-2",
          expectedGeneration: 2,
        })).kind, "claimed");
      },
      act: (harness: Awaited<ReturnType<typeof createHarness>>) =>
        harness.service.completeTask("stale-completion", completionRequest()),
      expected: { kind: "conflict" },
    },
    {
      name: "cross-host completion identity",
      prepare: async (harness: Awaited<ReturnType<typeof createHarness>>) => {
        await claim(harness);
        await harness.moveTaskToHost("host-2");
      },
      act: (harness: Awaited<ReturnType<typeof createHarness>>) =>
        harness.service.completeTask("cross-host-completion", completionRequest()),
      expected: { kind: "notFound" },
    },
  ] as const;

  for (const example of cases) {
    const harness = await createHarness();
    try {
      await example.prepare(harness);
      const before = await auditStores(harness);
      const completionCalls = harness.completionCalls;
      assert.deepEqual(await example.act(harness), example.expected, example.name);
      assert.deepEqual(await auditStores(harness), before, example.name);
      assert.equal(harness.completionCalls, completionCalls, example.name);
    } finally {
      await harness.close();
    }
  }
});

test("a task is claimed, released and completed beside an event that cannot be read, and the delivery passes nothing over", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    const database = new DatabaseSync(harness.databaseFile);
    database.exec("UPDATE work_audit_outbox SET delivered = 0, event_json = '['");
    database.close();
    const before = harness.audit.length;
    assert.equal((await harness.service.releaseTask(task.id, { actionId: "release-1", generation: 1 })).kind, "released");
    assert.equal((await harness.service.claimTask(task.id, { actionId: "claim-2", expectedGeneration: 2 })).kind, "claimed");
    const completed = await harness.service.completeTask("complete-1", { taskId: task.id, expectedClaimGeneration: 3, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }] });
    assert.equal(completed.kind === "result" && completed.result.state, "committed");
    assert.equal(harness.audit.length, before);
  } finally {
    await harness.close();
  }
});

test("a task is claimed and completed once while the history's store fails, which is told, and the events arrive later", async () => {
  const harness = await createHarness();
  try {
    harness.failHistory(true);
    await claim(harness);
    assert.equal(harness.told.length, 1);
    const completed = await harness.service.completeTask("complete-1", completionRequest());
    assert.equal(completed.kind === "result" && completed.result.state, "committed");
    assert.equal(harness.completionCalls, 1);
    assert.deepEqual(harness.told.map((error) => (error as Error).message), Array(2).fill("the history's store fails"), "one delivery for each action");
    assert.equal(harness.audit.length, 0);
    harness.failHistory(false);
    await harness.service.completeTask("complete-1", completionRequest());
    assert.equal(harness.completionCalls, 1);
    assert.deepEqual(harness.audit.map(({ action }) => action.outcome), ["claimed", "reserved", "committed"]);
  } finally {
    await harness.close();
  }
});

test("release retry survives task disappearance without another generation change", async () => {
  const harness = await createHarness();
  try {
    assert.equal((await harness.service.claimTask(task.id, {
      actionId: "claim-1",
      expectedGeneration: 0,
    })).kind, "claimed");
    const released = await harness.service.releaseTask(task.id, {
      actionId: "release-1",
      generation: 1,
    });
    assert.equal(released.kind, "released");
    harness.openTasks.length = 0;
    assert.deepEqual(
      await harness.service.releaseTask(task.id, {
        actionId: "release-1",
        generation: 1,
      }),
      { kind: "idempotent", result: released.kind === "released" ? released.result : null },
    );
    assert.deepEqual(await harness.repository.getClaim(reference()), {
      claimGeneration: 2,
      claim: null,
    });
  } finally {
    await harness.close();
  }
});

test("committed completion is dispatched once and retained after task and claim disappear", async () => {
  const harness = await createHarness({
    complete: async () => {
      harness.openTasks.length = 0;
      return { kind: "semantic", commandId: "complete-1", outcome: "committed" };
    },
  });
  try {
    await claim(harness);
    const request = completionRequest();
    const first = await harness.service.completeTask("complete-1", request);
    const retry = await harness.service.completeTask("complete-1", request);
    assert.deepEqual(first, {
      kind: "result",
      result: { state: "committed", actionId: "complete-1", taskId: task.id },
    });
    assert.deepEqual(retry, first);
    assert.equal(harness.completionCalls, 1);
    assert.deepEqual(await harness.repository.getClaim(reference()), {
      claimGeneration: 2,
      claim: null,
    });

    assert.deepEqual(
      await harness.service.completeTask("complete-1", {
        ...request,
        submittedValues: [{ key: "approved", value: { kind: "boolean", value: false } }],
      }),
      { kind: "conflict" },
    );
    assert.equal(harness.completionCalls, 1);

    const auditBeforeForeign = harness.audit.length;
    assert.deepEqual(
      await harness.serviceFor("foreign-user", ["reviewers"]).completeTask(
        "complete-1",
        request,
      ),
      { kind: "notFound" },
    );
    assert.equal(harness.completionCalls, 1);
    assert.equal(harness.audit.length, auditBeforeForeign);
  } finally {
    await harness.close();
  }
});

test("two completion actions racing one claim reserve once and call the host once", async () => {
  let releaseHost: (() => void) | undefined;
  const hostBlocked = new Promise<void>((resolve) => { releaseHost = resolve; });
  const harness = await createHarness({
    complete: async () => {
      await hostBlocked;
      return { kind: "semantic", commandId: "complete-1", outcome: "committed" };
    },
  });
  try {
    await claim(harness);
    const winner = harness.service.completeTask("complete-1", completionRequest());
    await new Promise<void>((resolve) => setImmediate(resolve));
    const loser = await harness.service.completeTask("complete-2", completionRequest());
    assert.deepEqual(loser, { kind: "completionUnderway" });
    assert.equal(harness.completionCalls, 1);
    releaseHost?.();
    const winnerResult = await winner;
    assert.equal(
      winnerResult.kind === "result" ? winnerResult.result.state : "unexpected",
      "committed",
    );
  } finally {
    releaseHost?.();
    await harness.close();
  }
});

test("concurrent exact retries do not duplicate an in-flight host call", async () => {
  let releaseHost: (() => void) | undefined;
  const hostBlocked = new Promise<void>((resolve) => { releaseHost = resolve; });
  const harness = await createHarness({
    complete: async () => {
      await hostBlocked;
      return { kind: "semantic", commandId: "complete-1", outcome: "committed" };
    },
  });
  try {
    await claim(harness);
    const first = harness.service.completeTask("complete-1", completionRequest());
    await new Promise<void>((resolve) => setImmediate(resolve));
    const concurrent = await harness.service.completeTask("complete-1", completionRequest());
    assert.equal(
      concurrent.kind === "result" ? concurrent.result.state : concurrent.kind,
      "indeterminate",
    );
    assert.equal(harness.completionCalls, 1);
    releaseHost?.();
    const terminal = await first;
    assert.equal(terminal.kind === "result" ? terminal.result.state : terminal.kind, "committed");
  } finally {
    releaseHost?.();
    await harness.close();
  }
});

test("indeterminate exact retry resubmits the same command and can converge", async () => {
  const lost = new Error("response lost");
  let call = 0;
  const harness = await createHarness({
    complete: async () => {
      call += 1;
      if (call === 1) throw lost;
      return { kind: "semantic", commandId: "complete-1", outcome: "committed" };
    },
  });
  try {
    await claim(harness);
    const first = await harness.service.completeTask("complete-1", completionRequest());
    const second = await harness.service.completeTask("complete-1", completionRequest());
    assert.equal(first.kind === "result" ? first.result.state : first.kind, "indeterminate");
    assert.equal(second.kind === "result" ? second.result.state : second.kind, "committed");
    assert.equal(harness.completionCalls, 2);
    assert.equal(harness.told.length, 1);
    assert.equal(harness.told[0], lost);
    // The engine takes a repeat for the first input by its content alone.
    assert.equal(new Set(harness.completions).size, 1);
    assert.deepEqual(
      harness.audit.map((event) => event.action.outcome),
      ["claimed", "reserved", "indeterminate", "committed"],
    );
  } finally {
    await harness.close();
  }
});

test("a retained submitting action reconciles through the same host command", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    const binding = {
      actionId: "complete-1",
      actorId: "demo-user",
      task: reference(),
      claimGeneration: 1,
      submittedField: {
        key: "approved",
        declaredType: "boolean" as const,
        value: { kind: "boolean" as const, value: true },
      },
    };
    assert.equal((await harness.repository.reserveCompletion({
      binding,
      audit: completionAudit("reserved"),
    })).kind, "reserved");
    assert.equal(
      (await harness.repository.beginCompletionSubmission("complete-1", binding)).kind,
      "acquired",
    );

    const result = await harness.service.completeTask("complete-1", completionRequest());
    assert.equal(result.kind === "result" ? result.result.state : result.kind, "committed");
    assert.equal(harness.completionCalls, 1);
  } finally {
    await harness.close();
  }
});

test("a stored value that the generated field cannot show is kept, removed or replaced, and one it can show is only replaced", async () => {
  const request = (value: unknown) => ({ ...completionRequest(), submittedValues: [{ key: "approved", value }] }) as ReturnType<typeof completionRequest>;
  for (const value of [{ kind: "kept" }, { kind: "null" }, { kind: "boolean", value: true }]) {
    const harness = await createHarness({ detailVariables: [{ name: "approved", value: { kind: "string", value: "false" } }] });
    try {
      await claim(harness);
      const before = harness.audit.length;
      assert.deepEqual(await harness.service.completeTask("other", request({ kind: "string", value: "yes" })), { kind: "formValueIncompatible" });
      assert.deepEqual([harness.completionCalls, harness.audit.length], [0, before]);
      const first = await harness.service.completeTask("complete-1", request(value));
      assert.ok(first.kind === "result" && first.result.state === "committed", JSON.stringify(first));
      const binding = (await harness.repository.getCompletionAction("complete-1"))?.binding;
      assert.deepEqual(binding !== undefined && "submittedField" in binding && binding.submittedField, { key: "approved", declaredType: "boolean", value });
      assert.deepEqual(await harness.service.completeTask("complete-1", request(value)), first);
      assert.deepEqual(await harness.service.completeTask("complete-1", request({ kind: "boolean", value: false })), { kind: "conflict" });
      assert.equal(harness.completionCalls, 1);
    } finally {
      await harness.close();
    }
  }
  const harness = await createHarness();
  try {
    await claim(harness);
    for (const kind of ["kept", "null"]) {
      assert.deepEqual(await harness.service.completeTask("complete-1", request({ kind })), { kind: "formValueIncompatible" });
    }
  } finally {
    await harness.close();
  }
});

test("a text of a generated form that the engine cannot store is refused at its field, and one that fits completes", async () => {
  const harness = await createHarness({ stringField: true });
  try {
    await claim(harness);
    const before = harness.audit.length;
    const submit = (actionId: string, value: string) => {
      const { taskId, expectedClaimGeneration } = completionRequest();
      return harness.service.completeTask(actionId, { taskId, expectedClaimGeneration, submittedValues: [{ key: "approved", value: { kind: "string", value } }] });
    };
    for (const [actionId, value] of [["letters", "a".repeat(8_193)], ["umlauts", "ä".repeat(4_097)]] as const) {
      assert.deepEqual(await submit(actionId, value), {
        kind: "formValidationFailed", issues: [{ code: "valueTooLarge", target: { kind: "field", key: "approved" } }],
      });
    }
    assert.deepEqual([harness.completionCalls, harness.audit.length], [0, before]);
    const fitting = await submit("complete-1", "a".repeat(8_192));
    assert.equal(fitting.kind === "result" ? fitting.result.state : fitting.kind, "committed");
  } finally {
    await harness.close();
  }
});

test("semantic rejection and exact process-closed receipt remain distinct results", async () => {
  const cases: readonly (readonly [CompletionResult, unknown])[] = [
    ...(["rolledBack", "rejected", "semanticFailure", "unsupported"] as const).map(
      (outcome) => [
        { kind: "semantic", commandId: "complete-1", outcome },
        { kind: "semantic", outcome },
      ] as const),
    [{ kind: "semantic", commandId: "complete-1", outcome: "rejected", reason: null }, { kind: "semantic", outcome: "rejected" }],
    [
      { kind: "semantic", commandId: "complete-1", outcome: "rolledBack", reason: CompletionRefusalReason.EntriesExpected, names: ["Out", "Other"] },
      { kind: "semantic", outcome: "rolledBack", reason: CompletionRefusalReason.EntriesExpected, names: ["Out", "Other"] },
    ],
    ...Object.values(CompletionRefusalReason).map((reason) => [
      { kind: "semantic", commandId: "complete-1", outcome: "unsupported", reason },
      { kind: "semantic", outcome: "unsupported", reason },
    ] as const),
    [{
      kind: "processClosed",
      commandId: "complete-1",
      receipt: { processInstanceId: "host-1" },
    }, { kind: "processClosed" }],
  ];
  for (const [engineResult, expected] of cases) {
    const harness = await createHarness({ complete: async () => engineResult });
    try {
      await claim(harness);
      const result = await harness.service.completeTask("complete-1", completionRequest());
      assert.deepEqual(result, {
        kind: "result",
        result: {
          state: "rejected",
          actionId: "complete-1",
          taskId: task.id,
          engineResult: expected,
        },
      });
      const repeated = await harness.service.completeTask("complete-1", completionRequest());
      assert.deepEqual([repeated, harness.completionCalls], [result, 1], "a repeat is told the same reason from the store");
    } finally {
      await harness.close();
    }
  }
});

test("unknown, mismatched command, and mismatched closed receipt stay indeterminate", async () => {
  const results: readonly CompletionResult[] = [
    { kind: "processUnknown", commandId: "complete-1", processInstanceId: "host-1" },
    { kind: "semantic", commandId: "different", outcome: "committed" },
    {
      kind: "processClosed",
      commandId: "complete-1",
      receipt: { processInstanceId: "different" },
    },
  ];
  for (const engineResult of results) {
    const harness = await createHarness({ complete: async () => engineResult });
    try {
      await claim(harness);
      const result = await harness.service.completeTask("complete-1", completionRequest());
      assert.equal(result.kind === "result" ? result.result.state : result.kind, "indeterminate");
    } finally {
      await harness.close();
    }
  }
});

test("a completion the instance did not take gives the claim's place free at once", async () => {
  let taken = false;
  const harness = await createHarness({
    complete: async (commandId) => taken
      ? { kind: "semantic", commandId, outcome: "committed" }
      : { kind: "notTaken", commandId },
  });
  try {
    await claim(harness);
    const refused = {
      kind: "result",
      result: { state: "rejected", actionId: "complete-1", taskId: task.id, engineResult: { kind: "notTaken" } },
    };
    assert.deepEqual(await harness.service.completeTask("complete-1", completionRequest()), refused);
    taken = true;
    assert.deepEqual(await harness.service.completeTask("complete-1", completionRequest()), refused);
    assert.deepEqual(await harness.service.completeTask("complete-2", completionRequest()), {
      kind: "result",
      result: { state: "committed", actionId: "complete-2", taskId: task.id },
    });
    assert.deepEqual(
      harness.audit.map(({ action }) => [action.actionId, action.outcome]),
      [["claim-1", "claimed"], ["complete-1", "reserved"], ["complete-1", "rejected"],
        ["complete-2", "reserved"], ["complete-2", "committed"]],
    );
  } finally {
    await harness.close();
  }
});

test("a completion of an instance that waits for a service is told so, and again when it is repeated", async () => {
  const harness = await createHarness({ complete: async (commandId) => ({ kind: "notTaken", commandId, waitsForService: true }) });
  try {
    await claim(harness);
    for (let round = 0; round < 2; round += 1) {
      assert.deepEqual(await harness.service.completeTask("complete-1", completionRequest()), {
        kind: "result",
        result: { state: "rejected", actionId: "complete-1", taskId: task.id, engineResult: { kind: "notTaken", waitsForService: true } },
      });
    }
  } finally {
    await harness.close();
  }
});

test("a repeat the instance did not take leaves a lost answer uncertain", async () => {
  let calls = 0;
  const harness = await createHarness({
    complete: async (commandId) => {
      calls += 1;
      if (calls === 1) throw new Error("response lost");
      return { kind: "notTaken", commandId };
    },
  });
  try {
    await claim(harness);
    for (let round = 0; round < 3; round += 1) {
      const result = await harness.service.completeTask("complete-1", completionRequest());
      assert.equal(result.kind === "result" ? result.result.state : result.kind, "indeterminate");
    }
    assert.equal(calls, 3);
    assert.deepEqual(await harness.service.completeTask("complete-2", completionRequest()), { kind: "completionUnderway" });
    assert.equal(calls, 3, "nothing of the second one was sent");
  } finally {
    await harness.close();
  }
});

test("a repeat after a restart in the middle of a submission stays uncertain", async () => {
  const harness = await createHarness({ complete: async (commandId) => ({ kind: "notTaken", commandId }) });
  try {
    await claim(harness);
    const binding = {
      actionId: "complete-1",
      actorId: "demo-user",
      task: reference(),
      claimGeneration: 1,
      submittedField: {
        key: "approved",
        declaredType: "boolean" as const,
        value: { kind: "boolean" as const, value: true },
      },
    };
    await harness.repository.reserveCompletion({ binding, audit: completionAudit("reserved") });
    await harness.repository.beginCompletionSubmission("complete-1", binding);

    const result = await harness.service.completeTask("complete-1", completionRequest());
    assert.equal(result.kind === "result" ? result.result.state : result.kind, "indeterminate");
  } finally {
    await harness.close();
  }
});

test("a completion that was never sent is not sent again by its user after the claim was given back", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    const binding = {
      actionId: "complete-1",
      actorId: "demo-user",
      task: reference(),
      claimGeneration: 1,
      submittedField: {
        key: "approved",
        declaredType: "boolean" as const,
        value: { kind: "boolean" as const, value: true },
      },
    };
    await harness.repository.reserveCompletion({ binding, audit: completionAudit("reserved") });
    assert.equal((await harness.service.releaseTask(task.id, { actionId: "release-1", generation: 1 })).kind, "released");
    const other = harness.serviceFor("other-user", ["reviewers"]);
    assert.equal((await other.claimTask(task.id, { actionId: "claim-2", expectedGeneration: 2 })).kind, "claimed");

    assert.deepEqual(await harness.service.completeTask("complete-1", completionRequest()), { kind: "conflict" });
    assert.equal(harness.completionCalls, 0);
    assert.equal((await harness.repository.getCompletionAction("complete-1"))?.state, "reserved");
    assert.deepEqual((await harness.repository.getClaim(reference())).claim, { actorId: "other-user", generation: 3 });
  } finally {
    await harness.close();
  }
});

test("two servers that send one completion agree on its first final outcome", async () => {
  const answers: ((result: CompletionResult | Error) => void)[] = [];
  let reached = (): void => undefined;
  const harness = await createHarness({
    complete: () => new Promise((resolve, reject) => {
      reached();
      answers.push((result) => result instanceof Error ? reject(result) : resolve(result));
    }),
  });
  const committed: CompletionResult = { kind: "semantic", commandId: "complete-1", outcome: "committed" };
  try {
    await claim(harness);
    const states: string[] = [];
    const sent: Promise<void>[] = [];
    for (const server of [harness.service, harness.serviceFor("demo-user", ["reviewers"]), harness.serviceFor("demo-user", ["reviewers"])]) {
      const asked = new Promise<void>((resolve) => { reached = resolve; });
      sent.push(server.completeTask("complete-1", completionRequest()).then((result) => {
        states.push(result.kind === "result" ? result.result.state : result.kind);
      }));
      await asked;
    }
    answers[0]!(new Error("response lost"));
    await sent[0];
    answers[1]!(committed);
    await sent[1];
    answers[2]!(new Error("response lost"));
    await sent[2];
    assert.deepEqual(states, ["indeterminate", "committed", "committed"]);
    assert.deepEqual(await harness.repository.getClaim(reference()), { claimGeneration: 2, claim: null });
    assert.deepEqual(
      harness.audit.map(({ action }) => action.outcome),
      ["claimed", "reserved", "indeterminate", "committed"],
    );
  } finally {
    await harness.close();
  }
});

type CompletionResult =
  | Readonly<{ kind: "semantic"; commandId: string; outcome: "committed" | "rolledBack" | "rejected" | "semanticFailure" | "unsupported"; reason?: CompletionRefusalReason | null; names?: readonly string[] }>
  | Readonly<{ kind: "processClosed"; commandId: string; receipt: Readonly<{ processInstanceId: string }> }>
  | Readonly<{ kind: "processUnknown"; commandId: string; processInstanceId: string }>
  | Readonly<{ kind: "notTaken"; commandId: string; waitsForService?: true }>;

type HarnessOptions = Readonly<{
  detailVariables?: readonly EngineInputVariable[];
  /** Whether the task's one form field is a text instead of a Boolean. */
  stringField?: true;
  /** Whom the model names for the task. */
  namedPerson?: string;
  complete?: (commandId: string) => Promise<CompletionResult>;
}>;

async function createHarness(options: HarnessOptions = {}) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-work-mutation-"));
  const databaseFile = join(root, "work.sqlite");
  const repository = new SqliteWorkRepository(databaseFile);
  await repository.recordConfirmedProcessInstance({
    instance: { processInstanceId: "host-1", definition },
    locator: "private:host-1",
  });
  const shown = { ...(options.stringField === undefined ? task : withStringField(task)), ...(options.namedPerson === undefined ? {} : { namedPerson: options.namedPerson }) };
  const openTasks: PublicWorkTask["task"][] = [structuredClone(shown)];
  const openTasksByHost = new Map<string, PublicWorkTask["task"][]>([
    ["host-1", openTasks],
  ]);
  const audit: WorkAuditEvent[] = [];
  let completionCalls = 0;
  const completions: string[] = [];
  const told: unknown[] = [];
  let eventOrdinal = 0;
  let historyFails = false;
  let engineReads = 0;
  const outbox = new WorkAuditOutboxService(repository, {
    record: async ({ event }) => {
      if (historyFails) throw new Error("the history's store fails");
      audit.push(structuredClone(event));
      return audit.length;
    },
  });
  const gateway = {
    observeOpenWork: async (request: { hostingProcessInstanceId: string }) => {
      engineReads += 1;
      return {
        status: "open" as const,
        openUserTasks: structuredClone(openTasksByHost.get(request.hostingProcessInstanceId) ?? []),
        unsupportedTasks: [],
      };
    },
    readWorkDetail: async () => ({
      status: "found" as const,
      detail: {
        task: structuredClone(shown),
        inputVariables: structuredClone(options.detailVariables ?? []),
      },
    }),
    completeWork: async (request: { stimulus: { commandId: string } }) => {
      completionCalls += 1;
      completions.push(JSON.stringify(request));
      return options.complete?.(request.stimulus.commandId) ?? {
        kind: "semantic" as const,
        commandId: "complete-1",
        outcome: "committed" as const,
      };
    },
  };
  const auditFactory = {
    create: (input: Omit<WorkAuditEvent, "eventId" | "recordedAt">): WorkAuditEvent => ({
      eventId: `event-${++eventOrdinal}`,
      recordedAt: "2026-08-12T10:00:00.000Z",
      ...structuredClone(input),
    }),
  };
  function serviceFor(actorId: string, groups: readonly string[]) {
    const actors = new FakeActorResolver({ id: actorId, groups: [...groups] });
    const work = new WorkService({
      ends: { hasKnownEnd: async () => false },
      hasUnrecordedInstances: async () => false,
      repository,
      gateway,
      actors,
      authorization: new TaskAuthorizationPolicy("operators"),
      operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
      catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
      limits: { maxProcesses: 10, maxTasks: 10 },
      reportUnread: (failure) => assert.fail(failure),
    });
    const details = new WorkTaskDetailService({ work, gateway });
    return new WorkMutationService({
      inPersonsTime: withoutPerson,
      work,
      details,
      actors,
      operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
      repository,
      gateway,
      outbox,
      auditEvents: auditFactory,
      reportFailure: (error) => {
        told.push(error);
        throw new Error("no completion may depend on its report");
      },
    });
  }
  return {
    databaseFile,
    repository,
    openTasks,
    audit,
    completions,
    told,
    failHistory: (fails: boolean) => { historyFails = fails; },
    serviceFor,
    service: serviceFor("demo-user", ["reviewers"]),
    moveTaskToHost: async (hostingProcessInstanceId: string) => {
      openTasks.length = 0;
      openTasksByHost.set(hostingProcessInstanceId, [structuredClone(task)]);
      await repository.recordConfirmedProcessInstance({
        instance: { processInstanceId: hostingProcessInstanceId, definition },
        locator: `private:${hostingProcessInstanceId}`,
      });
    },
    get completionCalls() { return completionCalls; },
    get engineReads() { return engineReads; },
    close: async () => {
      await repository.close();
      await rm(root, { recursive: true, force: true });
    },
  };
}

function withStringField(shown: PublicWorkTask["task"]): PublicWorkTask["task"] {
  const { metadata } = shown;
  assert.ok(metadata !== undefined && "form" in metadata);
  return { ...shown, metadata: { ...metadata, form: { fields: [{ ...metadata.form.fields[0], type: "string" }] } } };
}

async function auditStores(harness: Awaited<ReturnType<typeof createHarness>>) {
  return {
    outbox: await harness.repository.listUndeliveredAuditEvents(),
    sink: structuredClone(harness.audit),
  };
}

async function claim(harness: Awaited<ReturnType<typeof createHarness>>): Promise<void> {
  const result = await harness.service.claimTask(task.id, {
    actionId: "claim-1",
    expectedGeneration: 0,
  });
  assert.equal(result.kind, "claimed");
}

function completionRequest(): WorkCompletionRequest {
  return {
    taskId: structuredClone(task.id),
    expectedClaimGeneration: 1,
    submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }],
  };
}

function reference() {
  return { hostingProcessInstanceId: "host-1", taskId: task.id };
}

function completionAudit(outcome: "reserved"): WorkAuditEvent {
  return {
    eventId: `preloaded-${outcome}`,
    actorId: "demo-user",
    recordedAt: "2026-08-12T10:00:00.000Z",
    hostingProcessInstanceId: "host-1",
    taskId: task.id,
    action: { kind: "completion", actionId: "complete-1", outcome },
  };
}
