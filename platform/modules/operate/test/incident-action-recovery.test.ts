import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  IncidentActionAuditOutboxService,
  IncidentActionReconciliationService,
  IncidentAggregationService,
  IncidentMutationService,
  PostgresqlIncidentActionRepository,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type {
  HeldStepRelease,
  InstanceCancellation,
  IncidentActionBinding,
  IncidentActionRecoveryRepository,
  IncidentActionResult,
  IncidentAuditOutboxItem,
  StoredIncidentAction,
} from "@bpmn-lean/platform-operate";
import { isUnreadableAuditEvent, withoutPerson } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import {
  cancellationBinding,
  heldStepBinding,
  incidentAudit,
  incidentBinding,
} from "./support/incident-action-repository-contract.ts";
import {
  processPublication,
} from "./support/process-instance-repository-contract.ts";

test("lease loss before apply leaves an acknowledged reserved action unchanged", async () => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = incidentBinding("lease-lost-action");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
    const fixture = recoveryFixture(processes, incidents);
    const prepared = await fixture.reconciliation.reconcileAction(binding.actionId, attempt);

    assert.equal(prepared.kind, "submission");
    assert.equal((await incidents.get(binding.actionId))?.state, "reserved");
    assert.equal(fixture.gatewayCalls.length, 0);
    assert.deepEqual(await incidents.listUndeliveredAuditEvents(), []);
  });
});

test("advances reserved and outcome states only through separate apply callbacks, before its request is in the action history", async () => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = incidentBinding("reserved-action");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    const fixture = recoveryFixture(processes, incidents);

    const submission = await fixture.reconciliation.reconcileAction(binding.actionId, attempt);
    if (submission.kind !== "submission") assert.fail("submission was not prepared");
    assert.equal((await incidents.get(binding.actionId))?.state, "reserved");
    await submission.apply(unusedSession);
    assert.equal((await incidents.get(binding.actionId))?.state, "submitting");
    assert.equal(fixture.gatewayCalls.length, 0);

    const outcome = await submission.continue();
    assert.equal(outcome.kind, "complete");
    if (outcome.kind !== "complete") assert.fail("outcome was not prepared");
    assert.equal(fixture.gatewayCalls.length, 1);
    assert.equal((await incidents.get(binding.actionId))?.state, "submitting");
    await outcome.apply(unusedSession);
    assert.deepEqual(await incidents.get(binding.actionId), {
      binding,
      state: "committed",
      result: committed(binding),
    });
    assert.equal(fixture.delivered.length, 0);
    await fixture.outbox.reconcileAll();
    assert.deepEqual(fixture.delivered.map(({ event }) => event.outcome), ["reserved", "committed"]);
  });
});

for (const state of ["reserved", "submitting", "indeterminate"] as const) test(`an action that is ${state} is sent although none of its own events can be read, and the history gets them all once they can`, async () => {
  await withStore(async ({ databaseFile, processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = incidentBinding("action");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    if (state !== "reserved") await incidents.beginSubmission(binding.actionId, binding);
    if (state === "indeterminate") await incidents.recordOutcome(binding, indeterminate(binding), incidentAudit(binding, "indeterminate"));
    const swap = (from: string, to: string) => {
      const database = new DatabaseSync(databaseFile);
      database.prepare("UPDATE incident_action_audit_outbox SET event_json = replace(event_json, ?, ?) WHERE ordinal <= 2").run(from, to);
      database.close();
    };
    swap("{", "[");
    const fixture = recoveryFixture(processes, incidents);
    let step = await fixture.reconciliation.reconcileAction(binding.actionId, attempt);
    if (step.kind === "submission") {
      await step.apply(unusedSession);
      step = await step.continue();
    }
    if (step.kind !== "complete") assert.fail(step.kind);
    await step.apply(unusedSession);
    assert.deepEqual([(await incidents.get(binding.actionId))?.state, fixture.gatewayCalls.length], ["committed", 1]);
    await assert.rejects(fixture.outbox.reconcileAll(), isUnreadableAuditEvent);
    assert.equal(fixture.delivered.length, 0, "nothing is passed over");
    swap("[", "{");
    await fixture.outbox.reconcileAll();
    assert.deepEqual(fixture.delivered.map(({ event }) => event.outcome), ["reserved", ...state === "indeterminate" ? ["indeterminate"] : [], "committed"]);
  });
});

test("a local start sends the open actions although no event can be delivered behind one that cannot be read", async () => {
  await withStore(async ({ databaseFile, processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const actions = ["first", "second"];
    for (const actionId of actions) {
      const binding = incidentBinding(actionId);
      await incidents.reserve(binding, incidentAudit(binding, "reserved"));
      await incidents.beginSubmission(actionId, binding);
    }
    const database = new DatabaseSync(databaseFile);
    database.exec("UPDATE incident_action_audit_outbox SET event_json = '{' WHERE ordinal = 1");
    database.close();
    const fixture = recoveryFixture(processes, incidents);
    await fixture.reconciliation.reconcileAll({ reportFailure: (error) => assert.fail(error as Error) });
    for (const actionId of actions) assert.equal((await incidents.get(actionId))?.state, "committed", actionId);
    assert.equal(fixture.delivered.length, 0, "nothing is passed over");
  });
});

test("fences indeterminate-to-submitting before a later Product 1 call", async () => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = incidentBinding("acknowledged-indeterminate-action");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
    await incidents.beginSubmission(binding.actionId, binding);
    await incidents.recordOutcome(
      binding,
      indeterminate(binding),
      incidentAudit(binding, "indeterminate"),
    );
    const fixture = recoveryFixture(processes, incidents);

    const submission = await fixture.reconciliation.reconcileAction(binding.actionId, attempt);
    assert.equal(fixture.gatewayCalls.length, 0);
    if (submission.kind !== "submission") assert.fail("submission was not prepared");
    await submission.apply(unusedSession);
    assert.equal((await incidents.get(binding.actionId))?.state, "submitting");
    assert.equal(fixture.gatewayCalls.length, 0);

    const outcome = await submission.continue();
    assert.equal(outcome.kind, "complete");
    assert.equal(fixture.gatewayCalls.length, 1);
  });
});

test("only the lease that moved an action from reserved may take a refusal for its fate", async () => {
  const refuse = async (commandId: string) => ({ kind: "semantic", commandId, outcome: "rejected", code: "incident-generation-stale" });
  const cases = [
    ["first", "reserved", "rejected"],
    ["after an uncertain answer", "indeterminate", "outcomeUnknown"],
    ["handed over while it was sent", "submitting", "outcomeUnknown"],
  ] as const;
  for (const [what, found, outcome] of cases) {
    await withStore(async ({ processes, incidents }) => {
      await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      const binding = incidentBinding("leased-action");
      await incidents.reserve(binding, incidentAudit(binding, "reserved"));
      await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
      if (found !== "reserved") await incidents.beginSubmission(binding.actionId, binding);
      if (found === "indeterminate") await incidents.recordOutcome(binding, indeterminate(binding), incidentAudit(binding, "indeterminate"));
      const { reconciliation } = recoveryFixture(processes, incidents, refuse);
      let step = await reconciliation.reconcileAction(binding.actionId, attempt);
      assert.equal(step.kind, found === "submitting" ? "complete" : "submission", what);
      if (step.kind === "submission") {
        await step.apply(unusedSession);
        step = await step.continue();
      }
      if (step.kind !== "complete") assert.fail(`${what}: ${step.kind}`);
      await step.apply(unusedSession);
      assert.equal((await incidents.get(binding.actionId))?.state, outcome, what);
    });
  }
});

test("recovery tells a refused Cancel of an incident as refused where the instance runs on, and waits for that answer no longer than its attempt and then asks again in a later one", async (context) => {
  for (const [what, look, stored] of [
    ["the instance runs without the incident", undefined, "rejected"],
    ["the instance does not say", () => { setImmediate(() => context.mock.timers.tick(750)); return new Promise(() => undefined); }, "indeterminate"],
  ] as const) await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const retry = incidentBinding("cancel-beside-a-retry");
    if (retry.interaction.kind !== "retryIncident") assert.fail(retry.interaction.kind);
    const binding = { ...retry, interaction: { kind: "cancelIncidentProcess", processInstanceId: "incident-instance", incidentId: retry.interaction.incidentId } } as const;
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
    await incidents.beginSubmission(binding.actionId, binding);
    await incidents.recordOutcome(binding, indeterminate(binding), incidentAudit(binding, "indeterminate"));
    context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
    const { reconciliation } = recoveryFixture(processes, incidents, async (commandId) =>
      ({ kind: "semantic", commandId, outcome: "rejected", code: "incident-generation-stale" }), undefined, look);
    const submission = await reconciliation.reconcileAction(binding.actionId, { deadlineEpochMs: 1_000 });
    if (submission.kind !== "submission") assert.fail(submission.kind);
    await submission.apply(unusedSession);
    const outcome = await submission.continue();
    context.mock.timers.reset();
    if (outcome.kind === "submission") assert.fail(what);
    assert.deepEqual([outcome.kind, outcome.cause === null], stored === "indeterminate" ? ["undecided", false] : ["complete", true], what);
    await outcome.apply(unusedSession);
    assert.equal((await incidents.get(binding.actionId))?.state, stored, what);
  });
});

test("a lease that finds another has moved the action on takes no refusal for its fate", async () => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = incidentBinding("overtaken-action");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
    const { reconciliation } = recoveryFixture(processes, incidents, async (commandId) =>
      ({ kind: "semantic", commandId, outcome: "rejected", code: "incident-generation-stale" }));
    const step = await reconciliation.reconcileAction(binding.actionId, attempt);
    if (step.kind !== "submission") assert.fail(step.kind);
    await incidents.beginSubmission(binding.actionId, binding);
    await step.apply(unusedSession);
    const outcome = await step.continue();
    if (outcome.kind !== "complete") assert.fail(outcome.kind);
    await outcome.apply(unusedSession);
    assert.equal((await incidents.get(binding.actionId))?.state, "outcomeUnknown");
  });
});

test("an action the engine cannot decide, or answers too late, stays undecided under its lease", async (context) => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = incidentBinding("undecided-action");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
    context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
    for (const answer of [
      async () => ({ kind: "notTaken", commandId: binding.actionId }),
      () => {
        setImmediate(() => context.mock.timers.tick(750));
        return new Promise(() => undefined);
      },
    ]) {
      const fixture = recoveryFixture(processes, incidents, answer);
      const submission = await fixture.reconciliation.reconcileAction(binding.actionId, { deadlineEpochMs: Date.now() + 1_000 });
      if (submission.kind !== "submission") assert.fail("submission was not prepared");
      await submission.apply(unusedSession);
      const outcome = await submission.continue();
      if (outcome.kind !== "undecided") assert.fail(outcome.kind);
      assert.equal((await incidents.get(binding.actionId))?.state, "submitting");
      await outcome.apply(unusedSession);
      assert.equal((await incidents.get(binding.actionId))?.state, "indeterminate");
    }
    assert.equal(Date.now(), 750);
  });
});

test("the engine is told to send nothing once the attempt stops waiting", async (context) => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = incidentBinding("bounded-action");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
    context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
    const told: (number | undefined)[] = [];
    const fixture = recoveryFixture(processes, incidents, async (_commandId, sendBeforeEpochMs) => { told.push(sendBeforeEpochMs); });
    const submission = await fixture.reconciliation.reconcileAction(binding.actionId, { deadlineEpochMs: 1_000 });
    if (submission.kind !== "submission") assert.fail("submission was not prepared");
    await submission.apply(unusedSession);
    await submission.continue();
    assert.deepEqual(told, [750]);
  });
});

test("a start asks for every open incident action at once and waits for no silent engine", async (context) => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const actions = ["silent-action", "decided-action", "failing-action"];
    for (const actionId of actions) {
      const binding = incidentBinding(actionId);
      await incidents.reserve(binding, incidentAudit(binding, "reserved"));
      await incidents.beginSubmission(actionId, binding);
    }
    const asked: string[] = [];
    let allAsked = (): void => undefined;
    const all = new Promise<void>((resolve) => { allAsked = resolve; });
    const fixture = recoveryFixture(processes, incidents, async (commandId) => {
      asked.push(commandId);
      if (asked.length === actions.length) allAsked();
      await all;
      if (commandId === "silent-action") return new Promise(() => undefined);
      return { kind: "semantic", commandId, outcome: "committed", code: null };
    });
    const record = incidents.recordOutcome.bind(incidents);
    incidents.recordOutcome = async (binding, ...outcome) => {
      if (binding.actionId === "failing-action") throw new Error("the store refused the outcome");
      return record(binding, ...outcome);
    };
    const reported: unknown[] = [];
    context.mock.timers.enable({ apis: ["setTimeout"] });
    const started = fixture.reconciliation.reconcileAll({ reportFailure: (error) => reported.push(error) });
    const settled = async () => reported.length > 0 && (await incidents.get("decided-action"))?.state === "committed";
    for (let turn = 0; turn < 500 && !await settled(); turn += 1) await new Promise((resolve) => setImmediate(resolve));
    context.mock.timers.tick(10_000);
    await started;
    assert.deepEqual(asked.toSorted(), actions.toSorted());
    assert.equal((await incidents.get("decided-action"))?.state, "committed");
    assert.equal((await incidents.get("silent-action"))?.state, "submitting");
    assert.deepEqual(reported.map((error) => (error as Error).message), ["the store refused the outcome"]);
  });
});

for (const [name, bindingOf, answer, expected] of [
  ["Retry", incidentBinding, undefined, { state: "committed" }],
  ["cancellation whose instance has ended meanwhile", cancellationBinding,
    async (commandId: string) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "incident-instance", status: "completed" } }),
    { state: "rejected", engineResult: { kind: "processClosed", status: "completed" } }],
] as const) test(`a ${name} that was stored when the server ended before sending it is sent once by the next start`, async () => {
  await withStore(async ({ databaseFile, processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = bindingOf("stored-action");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    incidents.close();
    const reportFailure = (error: unknown): void => assert.fail(error as Error);
    const sent: number[] = [];
    for (let start = 0; start < 2; start += 1) {
      const reopened = new SqliteIncidentActionRepository(databaseFile);
      try {
        const fixture = recoveryFixture(processes, reopened, answer);
        await fixture.reconciliation.reconcileAll({ reportFailure });
        sent.push(fixture.gatewayCalls.length);
        assert.deepEqual((await reopened.get(binding.actionId))?.result, { actionId: binding.actionId, interaction: binding.interaction, ...expected });
      } finally {
        reopened.close();
      }
    }
    assert.deepEqual(sent, [1, 0]);
  });
});

test("a start reports each open incident action that cannot be read once and decides the others", async () => {
  await withStore(async ({ databaseFile, processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    for (const actionId of ["a-damaged", "b-nameless", "c-sound"]) {
      const binding = incidentBinding(actionId);
      await incidents.reserve(binding, incidentAudit(binding, "reserved"));
      await incidents.beginSubmission(actionId, binding);
    }
    const database = new DatabaseSync(databaseFile);
    try {
      database.exec("UPDATE incident_actions SET binding_json = '{}' WHERE action_id = 'a-damaged'");
      database.exec("UPDATE incident_actions SET action_id = '' WHERE action_id = 'b-nameless'");
      const damaged = () => database.prepare("SELECT * FROM incident_actions WHERE action_id IN ('', 'a-damaged') ORDER BY action_id").all();
      const before = damaged();
      const fixture = recoveryFixture(processes, incidents);
      const reported: unknown[] = [];
      await fixture.reconciliation.reconcileAll({ reportFailure: (error) => reported.push(error) });

      assert.deepEqual(reported.map((error) => (error as Error).name), ["UndecodableValueError", "OperateIncidentStoredValueError"]);
      assert.equal(fixture.gatewayCalls.length, 1);
      assert.equal((await incidents.get("c-sound"))?.state, "committed");
      assert.deepEqual(damaged(), before);
    } finally {
      database.close();
    }
  });
});

test("a start reports each open incident action whose own columns say otherwise than its binding and decides the others", async () => {
  await withStore(async ({ databaseFile, processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const damages = {
      action_id: "'action_id-moved'", actor_id: "'somebody-else'", hosting_process_instance_id: "'elsewhere'", incident_process_instance_id: "'elsewhere'",
      incident_element_id: "CAST(X'63FF' AS TEXT)", incident_activation: "incident_activation + 1", incident_generation: "incident_generation + 1",
      action_kind: "CASE action_kind WHEN 'retryIncident' THEN 'cancelIncidentProcess' ELSE 'retryIncident' END",
    };
    for (const actionId of [...Object.keys(damages), "sound"]) {
      const binding = incidentBinding(actionId);
      await incidents.reserve(binding, incidentAudit(binding, "reserved"));
      await incidents.beginSubmission(actionId, binding);
    }
    const database = new DatabaseSync(databaseFile);
    try {
      for (const [column, value] of Object.entries(damages)) database.exec(`UPDATE incident_actions SET ${column} = ${value} WHERE action_id = '${column}'`);
    } finally {
      database.close();
    }
    const fixture = recoveryFixture(processes, incidents);
    const reported: unknown[] = [];
    await fixture.reconciliation.reconcileAll({ reportFailure: (error) => reported.push(error) });
    assert.deepEqual(reported.map((error) => (error as Error).name), Object.keys(damages).map(() => "OperateIncidentStoredValueError"));
    assert.equal(fixture.gatewayCalls.length, 1);
    assert.equal((await incidents.get("sound"))?.state, "committed");
  });
});

// SQLite's text answers a replacement character for a byte that is no UTF-8, which here is another action's name.
test("a start reports an open incident action whose identity is no UTF-8 and asks once for the one it reads like", async () => {
  await withStore(async ({ databaseFile, processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    for (const actionId of ["a", "a\uFFFD"]) {
      const binding = incidentBinding(actionId);
      await incidents.reserve(binding, incidentAudit(binding, "reserved"));
      await incidents.beginSubmission(actionId, binding);
    }
    const database = new DatabaseSync(databaseFile);
    try {
      database.exec("UPDATE incident_actions SET action_id = CAST(X'61FF' AS TEXT) WHERE action_id = 'a'");
    } finally {
      database.close();
    }
    const fixture = recoveryFixture(processes, incidents);
    const reported: unknown[] = [];
    await fixture.reconciliation.reconcileAll({ reportFailure: (error) => reported.push(error) });
    assert.deepEqual(reported.map((error) => (error as Error).name), ["TypeError"]);
    assert.equal(fixture.gatewayCalls.length, 1);
    assert.equal((await incidents.get("a\uFFFD"))?.state, "committed");
  });
});

test("the shared store lists the open incident actions beside one whose identity cannot be read", async () => {
  const rows = [Uint8Array.of(0xff), Buffer.from("sound")].map((action_id) => ({ action_id }));
  const incidents = new PostgresqlIncidentActionRepository({ query: async () => ({ rowCount: rows.length, rows }) } as never);
  const reported: unknown[] = [];
  assert.deepEqual(await incidents.listReconciliableActionIds((error) => reported.push(error)), ["sound"]);
  assert.equal(reported.length, 1);
});

for (const [first, answer] of [
  ["had no room for", async (commandId: string) => ({ kind: "notTaken", commandId, code: "host.capacity.updatesInFlight" })],
  // As the engine answers a refusal that came while an earlier transmission was still on its way.
  ["could not decide", async () => { throw new Error("a repeat of the request was refused"); }],
] as const) test(`a repair the engine ${first} is recorded as committed once a copy of it was taken after all`, async () => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = incidentBinding("late-action");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.beginSubmission(binding.actionId, binding);
    let room = false;
    const fixture = recoveryFixture(processes, incidents, async (commandId) => room
      ? { kind: "semantic", commandId, outcome: "committed", code: null }
      : answer(commandId));
    const reportFailure = (error: unknown): void => assert.fail(error as Error);
    await fixture.reconciliation.reconcileAll({ reportFailure });
    assert.equal((await incidents.get(binding.actionId))?.state, "indeterminate", "nothing is decided");
    // The copy that was on its way passed the fence, unheard; the engine tells the next submission what it did.
    room = true;
    await fixture.reconciliation.reconcileAll({ reportFailure });
    assert.equal((await incidents.get(binding.actionId))?.state, "committed");
  });
});

test("recovery sends an open release again, of the same hold and until the attempt stops waiting, and tells no refusal of it", async (context) => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = heldStepBinding("open-release", 4);
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
    await incidents.beginSubmission(binding.actionId, binding);
    const fixture = recoveryFixture(processes, incidents);
    context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
    const answered = await fixture.reconciliation.reconcileAction(binding.actionId, { deadlineEpochMs: 1_000 });
    if (answered.kind !== "complete") assert.fail("the release did not end");
    await answered.apply(unusedSession);
    const { locator, interaction: { heldStepId } } = binding;
    assert.deepEqual(fixture.gatewayCalls, [{
      locator, hostingProcessInstanceId: "incident-instance", commandId: "open-release", heldStepId, sendBeforeEpochMs: 750,
    }]);
    assert.equal((await incidents.get(binding.actionId))?.state, "outcomeUnknown");
  });
});

test("recovery sends an open cancellation again as the same, and proves its commit but nothing of another's end", async (context) => {
  for (const [answer, stored] of [
    [async (commandId: string) => ({ kind: "semantic", commandId, outcome: "committed", code: null }), "committed"],
    [async (commandId: string) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "incident-instance", status: "cancelled" } }), "outcomeUnknown"],
    [async (commandId: string) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "incident-instance", status: "running" } }), "outcomeUnknown"],
    [async (commandId: string) => ({ kind: "tooManyOpenSteps", commandId }), "outcomeUnknown"],
  ] as const) await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = cancellationBinding("open-cancellation");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
    await incidents.beginSubmission(binding.actionId, binding);
    const fixture = recoveryFixture(processes, incidents, answer);
    context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
    const answered = await fixture.reconciliation.reconcileAction(binding.actionId, { deadlineEpochMs: 1_000 });
    if (answered.kind !== "complete") assert.fail("the cancellation did not end");
    await answered.apply(unusedSession);
    context.mock.timers.reset();
    assert.deepEqual(fixture.gatewayCalls, [{
      locator: binding.locator, hostingProcessInstanceId: "incident-instance", commandId: "open-cancellation", sendBeforeEpochMs: 750,
    }]);
    assert.equal((await incidents.get(binding.actionId))?.state, stored);
  });
});

test("an action that waits while an operator releases its instance ends without a question to the engine, its outcome unknown", async () => {
  await withStore(async ({ processes, incidents }) => {
    for (const [id, began] of [["never sent", false], ["sent before", true]] as const) {
      await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      const binding = incidentBinding(id);
      await incidents.reserve(binding, incidentAudit(binding, "reserved"));
      await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
      if (began) await incidents.beginSubmission(binding.actionId, binding);
      const asked: string[] = [];
      const fixture = recoveryFixture(processes, incidents, undefined, async (processInstanceId) => { asked.push(processInstanceId); return true; });
      let step = await fixture.reconciliation.reconcileAction(binding.actionId, attempt);
      while (step.kind === "submission") {
        await step.apply(unusedSession);
        step = await step.continue();
      }
      assert.equal(step.kind, "complete");
      if (step.kind === "complete") await step.apply(unusedSession);
      assert.deepEqual([(await incidents.get(id))?.state, fixture.gatewayCalls, asked], ["outcomeUnknown", [], ["incident-instance"]]);
      assert.deepEqual((await incidents.listUndeliveredAuditEvents()).map(({ event }) => event.outcome), ["outcomeUnknown"]);
      await incidents.acknowledgeAuditEvent(`event-${id}-outcomeUnknown`);
    }
  });
});

test("a Worker that sends a cancellation first knows whose end it met", async () => {
  const closed = (status: string) => async (commandId: string) =>
    ({ kind: "processClosed", commandId, receipt: { processInstanceId: "incident-instance", status } });
  for (const [answer, engineResult] of [
    [closed("cancelled"), { kind: "processClosed", status: "cancelled" }],
    [closed("running"), { kind: "processStopped" }],
    [async (commandId: string) => ({ kind: "tooManyOpenSteps", commandId }), { kind: "tooManyOpenSteps" }],
  ] as const) await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const binding = cancellationBinding("reserved-cancellation");
    await incidents.reserve(binding, incidentAudit(binding, "reserved"));
    await incidents.acknowledgeAuditEvent(incidentAudit(binding, "reserved").eventId);
    const { reconciliation } = recoveryFixture(processes, incidents, answer);
    const submission = await reconciliation.reconcileAction(binding.actionId, attempt);
    if (submission.kind !== "submission") assert.fail(submission.kind);
    await submission.apply(unusedSession);
    const answered = await submission.continue();
    if (answered.kind !== "complete") assert.fail(answered.kind);
    await answered.apply(unusedSession);
    assert.deepEqual((await incidents.get(binding.actionId))?.result,
      { state: "rejected", actionId: binding.actionId, interaction: binding.interaction, engineResult });
  });
});

test("a stale terminal candidate is complete without touching another action", async () => {
  await withStore(async ({ processes, incidents }) => {
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const terminal = incidentBinding("terminal-action");
    const other = incidentBinding("other-action");
    await incidents.reserve(terminal, incidentAudit(terminal, "reserved"));
    await incidents.reserve(other, incidentAudit(other, "reserved"));
    await incidents.beginSubmission(terminal.actionId, terminal);
    await incidents.recordOutcome(terminal, committed(terminal), incidentAudit(terminal, "committed"));
    const fixture = recoveryFixture(processes, incidents);

    const prepared = await fixture.reconciliation.reconcileAction(terminal.actionId, attempt);
    assert.equal(prepared.kind, "complete");
    if (prepared.kind !== "complete") assert.fail("terminal action did not complete");
    await prepared.apply(unusedSession);
    assert.equal(fixture.gatewayCalls.length, 0);
    assert.equal((await incidents.get(other.actionId))?.state, "reserved");
    assert.deepEqual(
      (await incidents.listUndeliveredAuditEvents()).map(({ event }) => event.actionId),
      [terminal.actionId, other.actionId, terminal.actionId],
    );
  });
});

function recoveryFixture(
  processes: SqliteProcessInstanceRepository,
  incidents: SqliteIncidentActionRepository,
  answer?: (commandId: string, sendBeforeEpochMs: number) => Promise<unknown>,
  isReleased = async (_processInstanceId: string) => false,
  observeIncidents: () => Promise<unknown> = async () => ({ status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] }),
) {
  const delivered: IncidentAuditOutboxItem[] = [];
  const gatewayCalls: unknown[] = [];
  const outbox = new IncidentActionAuditOutboxService(incidents, {
    record: async (item) => {
      delivered.push(structuredClone(item));
      return delivered.length;
    },
  });
  const gateway = {
    observeIncidents,
    submitIncidentOperation: async (request: unknown, sendBeforeEpochMs: number) => {
      gatewayCalls.push(structuredClone(request));
      const commandId = (request as { stimulus: { commandId: string } }).stimulus.commandId;
      if (answer !== undefined) return answer(commandId, sendBeforeEpochMs);
      return { kind: "semantic", commandId, outcome: "committed", code: null };
    },
    releaseHeldStep: async (request: HeldStepRelease, sendBeforeEpochMs: number) => {
      gatewayCalls.push({ ...structuredClone(request), sendBeforeEpochMs });
      return { kind: "over", commandId: request.commandId };
    },
    cancelInstance: async (request: InstanceCancellation, sendBeforeEpochMs: number) => {
      gatewayCalls.push({ ...structuredClone(request), sendBeforeEpochMs });
      return answer?.(request.commandId, sendBeforeEpochMs);
    },
  };
  const mutations = new IncidentMutationService({
    inPersonsTime: withoutPerson,
    reportFailure: () => undefined,
    isReleased,
    aggregation: new IncidentAggregationService({ repository: processes, gateway, hasUnrecordedInstances: async () => false, reportUnread: (failure) => assert.fail(failure) }),
    repository: incidents,
    gateway,
    outbox,
    recovery: sqliteRecovery(incidents),
    auditEvents: {
      create: (seed) => ({
        ...structuredClone(seed),
        eventId: `event-${seed.actionId}-${seed.outcome}`,
        recordedAt: {
          reserved: "2026-08-17T00:00:00.001Z",
          committed: "2026-08-17T00:00:00.002Z",
          rejected: "2026-08-17T00:00:00.003Z",
          indeterminate: "2026-08-17T00:00:00.004Z",
          outcomeUnknown: "2026-08-17T00:00:00.005Z",
        }[seed.outcome],
      }),
    },
  });
  return {
    delivered,
    gatewayCalls,
    outbox,
    reconciliation: new IncidentActionReconciliationService(incidents, mutations),
  };
}

const attempt = { get deadlineEpochMs() { return Date.now() + 10_000; } };

const unusedSession = {
  query: async () => assert.fail("SQLite recovery test must not query PostgreSQL"),
} as PostgresqlSession;

function sqliteRecovery(
  incidents: SqliteIncidentActionRepository,
): IncidentActionRecoveryRepository {
  return {
    applyRecoverySubmission: async (_session, expected) => {
      const current = await requireExpected(incidents, expected);
      if (current === null || current.state !== expected.state) return false;
      const applied = await incidents.beginSubmission(
        expected.binding.actionId,
        expected.binding,
      );
      assert.equal(applied.kind, "acquired");
      return true;
    },
    applyRecoveryOutcome: async (_session, expected, result, audit) => {
      const current = await requireExpected(incidents, expected);
      if (current === null || current.state !== expected.state) return;
      const applied = await incidents.recordOutcome(
        expected.binding,
        result,
        audit,
      );
      assert.equal(applied.kind, "recorded");
    },
  };
}

async function requireExpected(
  incidents: SqliteIncidentActionRepository,
  expected: StoredIncidentAction,
): Promise<StoredIncidentAction | null> {
  const current = await incidents.get(expected.binding.actionId);
  if (current !== null) assert.deepEqual(current.binding, expected.binding);
  return current;
}

function committed(binding: IncidentActionBinding): IncidentActionResult {
  return {
    state: "committed",
    actionId: binding.actionId,
    interaction: structuredClone(binding.interaction),
  };
}

function indeterminate(binding: IncidentActionBinding): IncidentActionResult {
  return {
    state: "indeterminate",
    actionId: binding.actionId,
    interaction: structuredClone(binding.interaction),
  };
}

async function withStore(
  run: (fixture: Readonly<{
    databaseFile: string;
    processes: SqliteProcessInstanceRepository;
    incidents: SqliteIncidentActionRepository;
  }>) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-incident-recovery-"));
  const databaseFile = join(root, "operate.sqlite");
  const processes = new SqliteProcessInstanceRepository(databaseFile);
  const incidents = new SqliteIncidentActionRepository(databaseFile);
  try {
    await run({ databaseFile, processes, incidents });
  } finally {
    incidents.close();
    processes.close();
    await rm(root, { recursive: true, force: true });
  }
}
