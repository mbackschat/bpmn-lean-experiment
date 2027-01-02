import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import {
  PostgresqlIncidentActionRepository,
  PostgresqlOperateRecoveryFenceError,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import {
  firstPage,
  headOnlyPage,
  registration,
  secondPage,
} from "../execution-publication-fixture.ts";
import {
  occurrenceFirstPage,
  occurrenceRegistration,
  occurrenceSecondPage,
  taskOccurrence,
} from "../flow-node-occurrence-fixture.ts";
import {
  incidentAudit,
  incidentBinding,
} from "../support/incident-action-repository-contract.ts";
import {
  processPublication,
} from "../support/process-instance-repository-contract.ts";
import {
  createOperateTestRuntime,
  migrateOperateDatabase,
  resetOperateDatabase,
} from "./postgresql-operate-test-support.ts";
import {
  observeExecution,
  observeOccurrence,
  prepareExecution,
  prepareOccurrence,
  readExecution,
  readOccurrences,
} from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL Operate concurrency requires the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-concurrency", 24);

  before(async () => await migrateOperateDatabase(baseUrl));
  beforeEach(async () => await resetOperateDatabase(runtime));
  after(async () => await runtime.close());

  test("concurrent distinct audit events allocate the exact contiguous source prefix", async () => {
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(
      processPublication("incident-instance", "Incident_Process"),
    );
    const runtimes = Array.from({ length: 10 }, (_, index) =>
      createOperateTestRuntime(baseUrl, `operate-audit-${index}`, 2));
    try {
      await Promise.all(runtimes.map(async (independent, index) => {
        const binding = incidentBinding(`audit-action-${index}`);
        const result = await new PostgresqlIncidentActionRepository(independent)
          .reserve(binding, incidentAudit(binding, "reserved"));
        assert.equal(result.kind, "reserved");
      }));
      const repository = new PostgresqlIncidentActionRepository(runtime);
      assert.deepEqual(
        (await repository.listUndeliveredAuditEvents()).map(({ ordinal }) => ordinal),
        Array.from({ length: 10 }, (_, index) => index + 1),
      );
      assert.equal(
        (await runtime.query({
          text: `
            SELECT head::text AS head
            FROM bpmn_platform.operate_incident_action_audit_source_head
            WHERE singleton = true
          `,
        })).rows[0]?.head,
        "10",
      );
    } finally {
      await Promise.all(runtimes.map(async (independent) => await independent.close()));
    }
  });

  test("an unrelated Process ID proceeds while another registration row is locked", async () => {
    const processes = new PostgresqlProcessInstanceRepository(runtime);
    await processes.recordConfirmed(processPublication("locked-instance"));
    await processes.recordConfirmed(processPublication("unrelated-instance"));
    let reportLocked!: () => void;
    let releaseLock!: () => void;
    const locked = new Promise<void>((resolve) => { reportLocked = resolve; });
    const release = new Promise<void>((resolve) => { releaseLock = resolve; });
    const owner = runtime.withDedicatedSession(async (session) => {
      await session.query({ text: "BEGIN ISOLATION LEVEL READ COMMITTED" });
      try {
        await session.query({
          text: `
            SELECT process_instance_id
            FROM bpmn_platform.operate_process_instances
            WHERE process_instance_id = $1
            FOR UPDATE
          `,
          values: [Buffer.from("locked-instance", "utf8")],
        });
        reportLocked();
        await release;
      } finally {
        await session.query({ text: "ROLLBACK" });
      }
    });
    await locked;
    try {
      await Promise.race([
        processes.recordObservation("unrelated-instance", "indeterminate"),
        new Promise<never>((_resolve, reject) => {
          setTimeout(() => reject(new Error("unrelated Process row blocked")), 1_000);
        }),
      ]);
    } finally {
      releaseLock();
      await owner;
    }
  });

  test("same action ID racing across changed incident identity is reclassified", async () => {
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(
      processPublication("incident-instance", "Incident_Process"),
    );
    const exact = incidentBinding("identity-race");
    const changed = withChangedIncidentElementId(exact, "Changed_Task");
    const left = createOperateTestRuntime(baseUrl, "operate-action-identity-left", 2);
    const right = createOperateTestRuntime(baseUrl, "operate-action-identity-right", 2);
    try {
      const results = await Promise.all([
        new PostgresqlIncidentActionRepository(left)
          .reserve(exact, incidentAudit(exact, "reserved")),
        new PostgresqlIncidentActionRepository(right)
          .reserve(changed, incidentAudit(changed, "reserved")),
      ]);
      assert.deepEqual(
        results.map(({ kind }) => kind).toSorted(),
        ["conflict", "reserved"],
      );
    } finally {
      await Promise.all([left.close(), right.close()]);
    }
  });

  // The worker asked while the action was `submitting`; by the time its answer is applied another sender's was lost.
  test("a recovery's success ends an action another sender left undecided, its refusal does not", async () => {
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(
      processPublication("incident-instance", "Incident_Process"),
    );
    const incidents = new PostgresqlIncidentActionRepository(runtime);
    for (const [late, ends] of [["committed", "committed"], ["outcomeUnknown", "indeterminate"]] as const) {
      const binding = incidentBinding(`recovery-${late}`);
      const result = <State extends "committed" | "indeterminate" | "outcomeUnknown">(state: State) =>
        ({ state, actionId: binding.actionId, interaction: binding.interaction });
      await incidents.reserve(binding, incidentAudit(binding, "reserved"));
      const asked = await incidents.beginSubmission(binding.actionId, binding);
      if (asked.kind !== "acquired") assert.fail(asked.kind);
      await incidents.recordOutcome(binding, result("indeterminate"), incidentAudit(binding, "indeterminate"));
      await runtime.transaction(async (session) => {
        await incidents.applyRecoveryOutcome(session, asked.action, result(late), incidentAudit(binding, late));
      });
      assert.deepEqual(await incidents.get(binding.actionId), { binding, state: ends, result: result(ends) });
      assert.deepEqual(
        (await incidents.listUndeliveredAuditEvents()).filter(({ event }) => event.actionId === binding.actionId).map(({ event }) => event.outcome),
        ["reserved", "indeterminate", ...ends === "committed" ? [ends] : []],
      );
    }
  });

  test("competing exact and changed execution suffixes retain one complete winner", async () => {
    const processes = new PostgresqlProcessInstanceRepository(runtime);
    const ordinal = await processes.recordConfirmed({
      instance: registration.instance,
      locator: registration.locator,
    });
    const exactRegistration = { ...registration, ordinal };
    await observeExecution(runtime, exactRegistration, firstPage());
    const changed = withChangedExecutionCommand(secondPage(), "changed-command");
    const exactSuffix = await prepareExecution(runtime, exactRegistration, secondPage());
    const changedSuffix = await prepareExecution(runtime, exactRegistration, changed);
    const left = createOperateTestRuntime(baseUrl, "operate-e1-left", 2);
    const right = createOperateTestRuntime(baseUrl, "operate-e1-right", 2);
    try {
      const outcomes = await Promise.allSettled([
        left.transaction(exactSuffix),
        right.transaction(changedSuffix),
      ]);
      requireOneFenced(outcomes);
      const retained = await readExecution(runtime, registration.instance.processInstanceId);
      assert.equal(retained?.headRevision, 3);
      assert.equal(retained?.batches.length, 2);
    } finally {
      await Promise.all([left.close(), right.close()]);
    }
  });

  test("a writer that waited for another one judges what that one left, not what it saw before it waited", async () => {
    const ordinal = await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed({
      instance: registration.instance,
      locator: registration.locator,
    });
    const exactRegistration = { ...registration, ordinal };
    await observeExecution(runtime, exactRegistration, firstPage());
    const suffix = await prepareExecution(runtime, exactRegistration, secondPage());
    const sameHead = await prepareExecution(runtime, exactRegistration, headOnlyPage(2, true));
    const waiting = createOperateTestRuntime(baseUrl, "operate-e1-waiting", 2);
    try {
      let waited: Promise<PromiseSettledResult<void>[]> | undefined;
      await runtime.transaction(async (session) => {
        await suffix(session);
        waited = Promise.allSettled([waiting.transaction(sameHead)]);
        await waitForLock(runtime, "operate-e1-waiting");
      });
      const [outcome] = await waited!;
      assert.ok(outcome?.status === "rejected" && outcome.reason instanceof PostgresqlOperateRecoveryFenceError);
      const retained = await readExecution(runtime, registration.instance.processInstanceId);
      assert.deepEqual([retained?.headRevision, retained?.batches.length], [3, 2]);
    } finally {
      await waiting.close();
    }
  });

  test("competing changed occurrence suffixes preserve one terminal row", async () => {
    const processes = new PostgresqlProcessInstanceRepository(runtime);
    const ordinal = await processes.recordConfirmed({
      instance: occurrenceRegistration.instance,
      locator: occurrenceRegistration.locator,
    });
    const exactRegistration = { ...occurrenceRegistration, ordinal };
    await observeExecution(runtime, exactRegistration, firstPage());
    await observeOccurrence(runtime, exactRegistration, occurrenceFirstPage());
    await observeExecution(runtime, exactRegistration, secondPage());
    const completing = await prepareOccurrence(runtime, exactRegistration, occurrenceSecondPage());
    const cancelling = await prepareOccurrence(runtime, exactRegistration, cancellingSecondPage());
    const left = createOperateTestRuntime(baseUrl, "operate-occurrence-left", 2);
    const right = createOperateTestRuntime(baseUrl, "operate-occurrence-right", 2);
    try {
      const outcomes = await Promise.allSettled([
        left.transaction(completing),
        right.transaction(cancelling),
      ]);
      requireOneFenced(outcomes);
      const retained = await readOccurrences(runtime, registration.instance.processInstanceId);
      assert.equal(retained?.occurrences.length, 2);
      assert.equal(
        retained?.occurrences[1]?.terminal,
        outcomes[0]?.status === "fulfilled" ? "completed" : "cancelled",
      );
    } finally {
      await Promise.all([left.close(), right.close()]);
    }
  });
}

function requireOneFenced(outcomes: readonly PromiseSettledResult<void>[]): void {
  const rejected = outcomes.filter((outcome) => outcome.status === "rejected");
  assert.equal(rejected.length, 1);
  assert.ok(rejected[0]?.reason instanceof PostgresqlOperateRecoveryFenceError);
}

/** Returns once a statement of `applicationName` waits for a lock; the server says so. */
async function waitForLock(runtime: PostgresqlRuntime, applicationName: string): Promise<void> {
  for (let attempt = 0; attempt < 100; attempt += 1) {
    const waiting = await runtime.query({
      text: "SELECT 1 FROM pg_stat_activity WHERE application_name = $1 AND wait_event_type = 'Lock'",
      values: [applicationName],
    });
    if (waiting.rows.length > 0) return;
    await runtime.query({ text: "SELECT pg_sleep(0.01)" });
  }
  assert.fail(`${applicationName} never waited for a lock`);
}

function withChangedIncidentElementId(
  exact: ReturnType<typeof incidentBinding>,
  elementId: string,
): ReturnType<typeof incidentBinding> {
  const changed = structuredClone(exact);
  const writable = changed as unknown as {
    incident: {
      id: { effectId: { elementId: string } };
      effect: { id: { elementId: string } };
    };
    interaction: { incidentId: { effectId: { elementId: string } } };
  };
  writable.incident.id.effectId.elementId = elementId;
  writable.incident.effect.id.elementId = elementId;
  writable.interaction.incidentId.effectId.elementId = elementId;
  return changed;
}

function withChangedExecutionCommand(
  exact: ReturnType<typeof secondPage>,
  commandId: string,
): ReturnType<typeof secondPage> {
  const changed = structuredClone(exact);
  const batch = changed.batches[0];
  if (batch === undefined) throw new TypeError("fixture has no execution batch");
  (batch as unknown as { commandId: string }).commandId = commandId;
  return changed;
}

function cancellingSecondPage(): ReturnType<typeof occurrenceSecondPage> {
  const page = occurrenceSecondPage();
  const batch = page.batches[0]!;
  return {
    ...page,
    batches: [{
      ...batch,
      transitions: [{ revision: 3, started: [], ended: [{ occurrence: taskOccurrence, terminal: "cancelled" }] }],
    }],
  };
}
