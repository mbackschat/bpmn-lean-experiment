/** What somebody dealt with leaves both shared lists at once. Until its instance is read again, that is told as out of date and what is left of it as perhaps over. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";
import { setTimeout } from "node:timers/promises";

import type { IncidentAuditActionKind } from "@bpmn-lean/platform-contracts";
import { PostgresqlIncidentActionRepository } from "@bpmn-lean/platform-operate";
import type { BoundIncidentAction, IncidentActionBinding, IncidentActionResult } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlWorkRepository } from "@bpmn-lean/platform-work";
import type { WorkCompletionBinding, WorkTaskReference } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { incidentAudit } from "../../../../modules/operate/test/support/incident-action-repository-contract.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { claimInput, completionAudit, completionBinding } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { failedEffect, heldStep, snapshotLists } from "./support/snapshot-lists.ts";

type Outcome = "committed" | "rejected" | "indeterminate";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("finished entries require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "finished-entries");
  const { start, lists, reviewed, turn, round } = snapshotLists(runtime);

  before(async () => {
    await create();
    await migrate();
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control,
          bpmn_platform.operate_incident_snapshot_generations, bpmn_platform.operate_incident_actions,
          bpmn_platform.work_processes, bpmn_platform.work_snapshot_control, bpmn_platform.work_snapshot_generations,
          bpmn_platform.work_claims, bpmn_platform.work_actions, bpmn_platform.work_completions, bpmn_platform.work_audit_outbox CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1);
        INSERT INTO bpmn_platform.work_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1)
      `,
    });
  });

  function retryOf(id: string): BoundIncidentAction {
    const { instance: hostingInstance, locator } = processPublication(id);
    const { incident: { effect: { id: effectId, descriptor }, ...failure } } = failedEffect(id);
    const incident = { ...failure, effect: { id: effectId, descriptor, arguments: [] } } as const;
    return { actionId: `retry-${id}`, actorId: "otto", hostingInstance, locator, incident, interaction: { kind: "retryIncident", incidentId: incident.id } };
  }

  /** Sends Retry for the instance's incident and records what the engine answered. */
  async function retry(id: string, outcome: Outcome, over: PostgresqlRuntime = runtime): Promise<void> {
    await operate(retryOf(id), outcome, over);
  }

  async function operate(binding: IncidentActionBinding, outcome: Outcome, over: PostgresqlRuntime = runtime): Promise<void> {
    const repository = new PostgresqlIncidentActionRepository(over);
    const { actionId, interaction } = binding;
    await repository.reserve(binding, incidentAudit(binding, "reserved"));
    await repository.beginSubmission(actionId, binding);
    const result: IncidentActionResult = outcome === "rejected"
      ? { state: outcome, actionId, interaction, engineResult: { kind: "semantic", outcome: "rejected" } }
      : { state: outcome, actionId, interaction };
    assert.equal((await repository.recordOutcome(binding, result, incidentAudit(binding, outcome))).kind, "recorded");
  }

  /** Claims the instance's task, completes it and records what the engine answered. */
  async function complete(id: string, outcome: Outcome, over: PostgresqlRuntime = runtime): Promise<void> {
    const repository = new PostgresqlWorkRepository(over);
    const task: WorkTaskReference = { hostingProcessInstanceId: id, taskId: { processInstanceId: id, elementId: "Review", activation: 1 } };
    const own = <Event extends object>(event: Event) => ({ ...event, ...task });
    const { audit: { claimed, idempotent, conflict }, ...claim } = claimInput(`claim-${id}`, "ada", 0, `claim-${id}`);
    await repository.claimTask({ ...claim, task, audit: { claimed: own(claimed), idempotent: own(idempotent), conflict: own(conflict) } });
    const binding: WorkCompletionBinding = { ...completionBinding(`complete-${id}`), actorId: "ada", task };
    assert.equal((await repository.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") })).kind, "reserved");
    await repository.beginCompletionSubmission(binding.actionId, binding);
    assert.equal((await repository.recordCompletionOutcome({
      binding, audit: completionAudit(binding, outcome),
      outcome: outcome === "rejected" ? { kind: "semanticRejected", outcome } : { kind: outcome },
    })).kind, "recorded");
  }

  /** A database whose transaction stops after the first statement that has `text` in it, and `value` among its values if one is named. */
  function pausedAfter(text: string, value?: string): Readonly<{ database: PostgresqlRuntime; reached: Promise<void>; goOn: () => void }> {
    const [reached, further] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
    const transaction: PostgresqlRuntime["transaction"] = async (run) => await runtime.transaction(async (session) => await run({
      query: async (query) => {
        const result = await session.query(query);
        if (query.text.includes(text) && (value === undefined || query.values?.includes(value))) {
          reached.resolve();
          await further.promise;
        }
        return result as never;
      },
    }));
    const database: PostgresqlRuntime = {
      transaction,
      query: runtime.query.bind(runtime),
      withDedicatedSession: runtime.withDedicatedSession.bind(runtime),
      databaseClockEpochMs: runtime.databaseClockEpochMs.bind(runtime),
      close: runtime.close.bind(runtime),
    };
    return { database, reached: reached.promise, goOn: further.resolve };
  }

  async function somebodyWaitsForALock(): Promise<void> {
    for (;;) {
      const { rows } = await runtime.query({ text: "SELECT 1 FROM pg_stat_activity WHERE datname = current_database() AND wait_event_type = 'Lock'" });
      if (rows.length > 0) return;
      await setTimeout(20);
    }
  }

  for (const [index, finish, outbox] of [[0, retry, "operate_incident_action_audit_outbox"], [1, complete, "work_audit_outbox"]] as const) {
    const list = lists()[index];
    const told = async (of: Pick<typeof list, "read"> = list) => (await of.read()).told.toSorted();

    test(`${list.name}: what somebody finished is gone at the next look, at every server and while a reading is shared`, async () => {
      const servers = [list, lists({ sharedForMs: 60_000 })[index], lists({ sharedForMs: 60_000 })[index]];
      await start("done", "open");
      await turn(list);
      for (const server of servers) assert.deepEqual(await told(server), ["done", "open"]);
      await finish("done", "committed");
      for (const server of servers) assert.deepEqual(await told(server), ["open"]);
    });

    test(`${list.name}: a reading that was under way does not bring it back, and one that began afterwards shows what the engine then has`, async () => {
      await start("done", "open");
      const answers = [];
      for (const key of await list.list()) answers.push(await list.prepare(key));
      await finish("done", "committed");
      for (const answer of answers) if ("apply" in answer && answer.apply !== undefined) await runtime.transaction(answer.apply);
      assert.deepEqual(await told(), ["open"]);
      // The engine here still has it open, as one does that was restored from a backup.
      await turn(list);
      assert.deepEqual(await told(), ["done", "open"]);
    });

    test(`${list.name}: whichever of the reading and the outcome is stored first, it is gone`, async () => {
      const ids = Array.from({ length: 12 }, (_, number) => `done-${String(number).padStart(2, "0")}`);
      await start(...ids);
      const keys = await list.list();
      assert.equal(keys.length, ids.length);
      for (const [number, key] of keys.entries()) {
        const answer = await list.prepare(key);
        assert.ok("apply" in answer && answer.apply !== undefined);
        await Promise.all([runtime.transaction(answer.apply), finish(ids[number]!, "committed")]);
      }
      assert.deepEqual(await told(), []);
    });

    test(`${list.name}: a commit that has its number but is not visible yet is missed by no reading, although another one follows`, { timeout: 20_000 }, async () => {
      const shared = lists({ sharedForMs: 60_000 })[index];
      await start("first", "open", "second");
      await turn(list);
      await setTimeout(3);
      const nextRound = await list.list(1);
      assert.equal(nextRound.length, 3);
      const { database, reached, goOn } = pausedAfter(`INSERT INTO bpmn_platform.${outbox}`, "committed");
      const first = finish("first", "committed", database);
      await reached;
      const second = finish("second", "committed");
      // Were the second one to get the next number and commit, a reading from here on would take the first one for known.
      await Promise.race([second, somebodyWaitsForALock()]);
      assert.ok((await told(shared)).includes("first"));
      const answers = [];
      for (const key of nextRound) answers.push(await list.prepare(key));
      goOn();
      await Promise.all([first, second]);
      assert.deepEqual(await told(shared), ["open"]);
      for (const answer of answers) if ("apply" in answer && answer.apply !== undefined) await runtime.transaction(answer.apply);
      assert.deepEqual(await told(), ["open"]);
    });

    test(`${list.name}: what the engine refused, or gave no answer to, stays`, async () => {
      const shared = lists({ sharedForMs: 60_000 })[index];
      await start("refused", "unknown");
      await turn(list);
      assert.deepEqual(await told(shared), ["refused", "unknown"]);
      await finish("refused", "rejected");
      await finish("unknown", "indeterminate");
      for (const server of [list, shared]) assert.deepEqual(await told(server), ["refused", "unknown"]);
    });
  }

  const act = async (id: string, interaction: Exclude<IncidentActionBinding["interaction"], { kind: "retryIncident" }>) => {
    const { incident, interaction: _retry, ...common } = retryOf(id);
    await operate((interaction.kind === "cancelIncidentProcess" ? { ...common, incident, interaction } : { ...common, interaction }) as IncidentActionBinding, "committed");
  };
  const [both, held] = [["held-1", "held-2"], ["held-2"]];
  type Family = readonly [commit: (id: string) => Promise<void>, cause: string, incidents: readonly string[], heldSteps: readonly string[], tasks: readonly string[]];
  // Every kind of action that the two action tables hold. The compiler asks for a new one here.
  const families: Readonly<Record<IncidentAuditActionKind | "completeTask", Family>> = {
    completeTask: [async (id) => { await complete(id, "committed"); }, "taskCompleted", both, both, held],
    retryIncident: [async (id) => { await retry(id, "committed"); }, "notReadYet", held, both, both],
    releaseHeldStep: [async (id) => { await act(id, { kind: "releaseHeldStep", heldStepId: heldStep(id).id }); }, "notReadYet", both, held, both],
    cancelInstance: [async (id) => { await act(id, { kind: "cancelInstance", processInstanceId: id }); }, "notReadYet", held, held, held],
    cancelIncidentProcess: [async (id) => { await act(id, { kind: "cancelIncidentProcess", incidentId: failedEffect(id).incident.id, processInstanceId: id }); }, "notReadYet", held, held, held],
  };
  for (const [kind, [commit, cause, incidents, steps, tasks]] of Object.entries(families)) {
    test(`${kind}: both lists lack at the next look what it ended, and say of the rest of its instance that it may be over, until a reading that began afterwards`, async () => {
      const [own, shared] = [lists(), lists({ sharedForMs: 60_000 })];
      await start("held-1", "held-2");
      for (const list of own) await turn(list);
      const seen = async ([incidentList, workList]: typeof own) => {
        const [first, second] = [await incidentList.read(), await workList.read()];
        const causes = [first, second].map(({ unread }) => unread.map(({ cause, processInstances }) => [cause, processInstances]));
        return [first.told.toSorted(), first.held.toSorted(), second.told.toSorted(), first.mayBeOver, second.mayBeOver, ...causes];
      };
      const whole = [both, both, both, [], [], [], []];
      const ofIt = (ids: readonly string[]) => ids.filter((id) => id === "held-1");
      const outdated = [incidents, steps, tasks, ofIt([...incidents, ...steps]), ofIt(tasks), [[cause, 1]], [[cause, 1]]];
      assert.deepEqual(await seen(shared), whole);
      // Their readings begin before the action and are stored after it.
      await runtime.query({ text: "SELECT pg_sleep(0.003)" });
      const early = [];
      for (const list of own) for (const key of await list.list(1)) early.push(await list.prepare(key));
      await commit("held-1");
      for (const each of [own, shared]) assert.deepEqual(await seen(each), outdated);
      for (const answer of early) if ("apply" in answer && answer.apply !== undefined) await runtime.transaction(answer.apply);
      for (const each of [own, shared]) assert.deepEqual(await seen(each), outdated, "a reading from before the action does not end it");
      await runtime.query({ text: "SELECT pg_sleep(0.003)" });
      for (const list of own) await turn(list, 1);
      // The engine of this test still has everything open.
      for (const each of [own, shared]) assert.deepEqual(await seen(each), whole);
    });
  }

  test("the tasks beside a completed one of a parallel review say that they may be over, and are gone with the reading that finds the review over", async () => {
    const [, own] = lists();
    const [, shared] = lists({ sharedForMs: 60_000 });
    await start("parallel", "open");
    await turn(own);
    const told = async () => {
      const seen = [];
      for (const list of [own, shared]) {
        const { told: open, mayBeOver, unread } = await list.read();
        seen.push([open.toSorted(), mayBeOver, unread.map(({ cause }) => cause)]);
      }
      return seen;
    };
    const whole = [["open", "parallel", "parallel", "parallel"], [], []];
    assert.deepEqual(await told(), [whole, whole]);
    await complete("parallel", "committed");
    reviewed.add("parallel");
    const outdated = [["open", "parallel", "parallel"], ["parallel", "parallel"], ["taskCompleted"]];
    assert.deepEqual(await told(), [outdated, outdated], "nothing but the next reading tells whether the review goes on");
    await round(own);
    assert.deepEqual(await told(), [[["open"], [], []], [["open"], [], []]]);
  });

  test("a late repeat of a Retry and the engine's commit of it never wait for each other", { timeout: 20_000 }, async () => {
    await start("done");
    const binding = retryOf("done");
    const late = pausedAfter("FROM bpmn_platform.operate_incident_actions");
    const repeated = new PostgresqlIncidentActionRepository(late.database).reserve(binding, incidentAudit(binding, "reserved"));
    await late.reached;
    const first = pausedAfter("UPDATE bpmn_platform.operate_incident_actions", "committed");
    const recorded = retry("done", "committed", first.database);
    await first.reached;
    late.goOn();
    await somebodyWaitsForALock();
    first.goOn();
    const [repeat, record] = await Promise.allSettled([repeated, recorded]);
    assert.deepEqual([record.status, repeat.status === "fulfilled" ? repeat.value.kind : repeat.reason], ["fulfilled", "retained"]);
  });
}
