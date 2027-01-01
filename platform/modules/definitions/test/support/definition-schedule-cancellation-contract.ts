/**
 * A cancelled Schedule never fires, whatever create call was under way when it was cancelled, and a reservation the host
 * never answered for is settled by what the host reports. Run against every Schedule store with the real engine gateway on
 * the in-process host.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import {
  BpmnDefinitionScheduleGateway,
  BpmnEngineGateway,
  DefinitionCompilationStatus,
  DefinitionRegistrationStatus,
} from "@bpmn-lean/platform-engine-gateway";
import type { EngineHostRuntime } from "@bpmn-lean/platform-engine-gateway";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { createMemoryEngineHostRuntime, firingWorkflowId } from "@bpmn-lean/platform-engine-gateway/testing";
import {
  ConfirmedProcessInstancePublicationService,
  DefinitionScheduleConflict,
  DefinitionScheduleConflictError,
  DefinitionScheduleNotInForceError,
  DefinitionScheduleService,
  DefinitionScheduleState,
  InMemoryConfirmedProcessInstanceRepository,
  PostgresqlDefinitionsRecoveryStepKind,
  definitionScheduleIdTaken,
  definitionScheduleOutcomeUnknown,
  definitionScheduleUnconfirmed,
  definitionScheduleUnserved,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionScheduleHost,
  ExactArtifactStore,
  NewDefinitionMetadata,
  PostgresqlDefinitionsRecoveryStepResult,
} from "@bpmn-lean/platform-definitions";

import { contractScheduleId } from "./definition-schedule-engine-change-contract.ts";
import type { EngineChangeScheduleStore } from "./definition-schedule-engine-change-contract.ts";

const profile = "schedule-cancellation";
const due = 2_000;
const dueAt = new Date(due).toISOString();
/** Long after the occurrence, by every clock involved. */
const longAfter = 1_000_000;
/** Longer than Temporal keeps a Schedule that has nothing left to do. */
const forgottenAfter = 8 * 24 * 3_600_000;
const hostScheduleId = "host-schedule";

/** Holds one call until `release`, and tells when it was reached. */
function gate() {
  let release = (): void => undefined;
  let enter = (): void => undefined;
  const released = new Promise<void>((resolve) => { release = resolve; });
  const reached = new Promise<void>((resolve) => { enter = resolve; });
  return { reached, release, pass: async () => { enter(); await released; } };
}

export function registerScheduleCancellationContract(
  name: string,
  open: (metadata: NewDefinitionMetadata, bytes: Uint8Array) => Promise<EngineChangeScheduleStore>,
): void {
  const scenario = (title: string, run: (fixture: Awaited<ReturnType<typeof scheduleFixture>>) => Promise<void>) => {
    test(`${name}: ${title}`, async () => {
      const fixture = await scheduleFixture(open);
      try {
        await run(fixture);
      } finally {
        await fixture.close();
      }
    });
  };

  scenario("a request held before its create call creates nothing after the cancellation", async (fixture) => {
    await fixture.reserveInterrupted();
    const held = gate();
    const stale = fixture.service({ beforeArtifacts: held.pass }).put({ ...fixture.reference, dueAt });
    await held.reached;
    assert.equal((await fixture.service().delete(fixture.reference))?.status, DefinitionScheduleState.Cancelled);
    const created = fixture.host.schedules.created.length;
    held.release();
    assert.equal((await stale).schedule.status, DefinitionScheduleState.Cancelled);
    assert.equal(fixture.host.schedules.created.length, created);
    assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "paused"]);
  });

  scenario("the engine's ID that another installation holds is told as that until it is free, and a cancellation is kept until then", async (fixture) => {
    const { schedules } = fixture.host;
    const own = schedules.stored;
    await fixture.reserveInterrupted("after");
    schedules.stored = (request) => ({ ...own(request)!, taskQueue: "of-the-other" });
    const refused = async (request: Promise<unknown>, state: DefinitionScheduleState): Promise<void> => {
      await assert.rejects(request, notInForce(definitionScheduleIdTaken, state));
    };
    const isRead = async (cancelling: boolean): Promise<void> => { await fixture.isTold(definitionScheduleIdTaken, cancelling); };
    /** Asked for again after ever longer pauses, since the other one may stay for months. */
    const isAskedLater = async (): Promise<void> => {
      const failures = await fixture.recover();
      assert.deepEqual(failures.map((failure) => [fixture.waitsLonger(failure), diagnosisOf(fixture.causeOf(failure))]), [[true, FailureDiagnosis.PlannedStartIdTaken]]);
    };
    await refused(fixture.service().put({ ...fixture.reference, dueAt }), DefinitionScheduleState.CreatingHost);
    await isRead(false);
    await isAskedLater();
    await refused(fixture.service().delete(fixture.reference), DefinitionScheduleState.Cancelling);
    await isRead(true);
    await isAskedLater();
    const instanceId = await fixture.instanceId();
    assert.deepEqual(fixture.diagnoses(), Array.from({ length: 6 }, () => [FailureDiagnosis.PlannedStartIdTaken, instanceId]), "each request tells the operator log, which holds repeats back");
    assert.deepEqual([schedules.created.length, schedules.paused, schedules.deleted], [1, [], []], "the other one is left alone");

    await schedules.delete(hostScheduleId);
    schedules.stored = own;
    assert.equal((await fixture.service().delete(fixture.reference))?.status, DefinitionScheduleState.Cancelled);
  });

  for (const [who, late] of [
    ["request", (fixture) => fixture.service().get(fixture.reference)],
    ["recovery", async (fixture) => { await fixture.recover(); }],
  ] as ReadonlyArray<readonly [string, (fixture: Awaited<ReturnType<typeof scheduleFixture>>) => Promise<unknown>]>) {
    scenario(`the create call a ${who} already sent leaves no Schedule that fires after the cancellation`, async (fixture) => {
      await fixture.reserveInterrupted();
      const held = gate();
      fixture.beforeNextCreate(held.pass);
      const stale = late(fixture);
      await held.reached;
      assert.equal((await fixture.service().delete(fixture.reference))?.status, DefinitionScheduleState.Cancelled);
      await fixture.recover();
      held.release();
      await stale;
      assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "paused"]);
      await assert.rejects(fixture.host.schedules.fire(hostScheduleId), /no active Schedule/u);
    });
  }

  for (const [who, late] of [
    ["request", (fixture) => fixture.service().delete(fixture.reference)],
    ["recovery", async (fixture) => { await fixture.recover(1); }],
  ] as ReadonlyArray<readonly [string, (fixture: Awaited<ReturnType<typeof scheduleFixture>>) => Promise<unknown>]>) {
    for (const answered of [true, false]) {
      scenario(`the paused create a ${who} sent before the cleanup is removed after it, its reply ${answered ? "received" : "lost"}`, async (fixture) => {
        await fixture.reserveInterrupted();
        await fixture.schedules.requestCancellation(fixture.reference);
        fixture.at(longAfter);
        const held = gate();
        fixture.beforeNextCreate(held.pass, answered);
        const stale = late(fixture).catch((error: unknown) => assert.match(String(error), /reply was lost/u));
        await held.reached;
        await fixture.service().delete(fixture.reference);
        assert.equal((await fixture.schedules.get(fixture.reference))?.cleanupComplete, true);
        held.release();
        await stale;
        assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "absent"]);
      });

      scenario(`the paused create a ${who} sent is removed while another's cleanup is not yet recorded, its reply ${answered ? "received" : "lost"}`, async (fixture) => {
        await fixture.reserveInterrupted();
        await fixture.schedules.requestCancellation(fixture.reference);
        fixture.at(longAfter);
        const [held, deleted] = [gate(), gate()];
        fixture.beforeNextCreate(held.pass, answered);
        const stale = late(fixture).catch((error: unknown) => assert.match(String(error), /reply was lost/u));
        await held.reached;
        const cleaning = fixture.service({ delete: async (request) => {
          const gone = await fixture.gateway.delete(request);
          await deleted.pass();
          return gone;
        } }).delete(fixture.reference);
        await deleted.reached;
        held.release();
        await stale;
        deleted.release();
        await cleaning;
        assert.equal((await fixture.schedules.get(fixture.reference))?.cleanupComplete, true);
        assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "absent"]);
      });
    }
  }

  for (const cancelled of [false, true]) {
    scenario(`a firing whose Schedule Temporal forgot before its row learned of it is ${cancelled ? "no cancellation" : "started, not missed"}`, async (fixture) => {
      await fixture.reserveInterrupted("after");
      fixture.at(due);
      await fixture.host.schedules.fire(hostScheduleId);
      fixture.at(due + forgottenAfter);
      await fixture.host.schedules.delete(hostScheduleId);
      if (cancelled) await assert.rejects(fixture.service().delete(fixture.reference), DefinitionScheduleConflictError);
      else assert.deepEqual(await fixture.recover(), []);
      assert.equal((await fixture.schedules.get(fixture.reference))?.state, DefinitionScheduleState.Started);
    });

    scenario(`a reservation ${cancelled ? "being cancelled" : "recovered"} once Temporal may have forgotten its Schedule stays undecided`, async (fixture) => {
      await fixture.reserveInterrupted();
      if (cancelled) await fixture.schedules.requestCancellation(fixture.reference);
      fixture.at(due + forgottenAfter);
      assert.equal((await fixture.recover()).length, 1);
      assert.equal((await fixture.schedules.get(fixture.reference))?.state,
        cancelled ? DefinitionScheduleState.Cancelling : DefinitionScheduleState.CreatingHost);
    });
  }

  for (const answered of [true, false]) {
    scenario(`a schedule whose ${answered ? "" : "unanswered "}creation Temporal forgot is told as unknown, and its deletion takes it away without calling it cancelled`, async (fixture) => {
      if (answered) await fixture.service().put({ ...fixture.reference, dueAt });
      else await fixture.reserveInterrupted("after");
      fixture.at(due + forgottenAfter);
      await fixture.host.schedules.delete(hostScheduleId);
      const unknown = await fixture.service().get(fixture.reference);
      assert.deepEqual([unknown?.status, unknown?.instance], [definitionScheduleOutcomeUnknown, null]);
      assert.deepEqual(fixture.diagnoses(), [[FailureDiagnosis.PlannedStartForgotten, await fixture.instanceId()]]);
      assert.deepEqual((await fixture.service().list(fixture.reference)).schedules, [unknown]);
      assert.deepEqual(await fixture.service().put({ ...fixture.reference, dueAt }), { created: false, schedule: unknown });
      assert.deepEqual(await fixture.service().delete(fixture.reference), unknown);
      assert.deepEqual(await fixture.observed(), [undefined, "absent"]);
      assert.deepEqual((await fixture.service().list(fixture.reference)).schedules, []);
      assert.equal(await fixture.service().delete(fixture.reference), null);
      assert.deepEqual(await fixture.recover(), []);
      assert.deepEqual(await fixture.observed(), [undefined, "absent"], "recovery finds nothing to do for the row that is gone");
    });
  }

  for (const began of [true, false]) {
    scenario(`a schedule whose firing failed ${began ? "after its instance began is told as started" : "without an instance is told as unknown, and can be taken away"}`, async (fixture) => {
      await fixture.service().put({ ...fixture.reference, dueAt });
      fixture.at(due);
      const { command } = fixture.host.population;
      fixture.host.population.command = async (...sent) => {
        if (began) await command(...sent);
        return { refused: "the answer was lost" };
      };
      await assert.rejects(fixture.host.schedules.fire(hostScheduleId), /the answer was lost/u);
      const { schedules: [told, ...others] } = await fixture.service().list(fixture.reference);
      assert.deepEqual([told?.status, others], [began ? DefinitionScheduleState.Started : definitionScheduleOutcomeUnknown, []]);
      assert.deepEqual(fixture.diagnoses(), began ? [] : [[FailureDiagnosis.PlannedStartFailed, await fixture.instanceId()]]);
      if (!began) assert.deepEqual(await fixture.service().delete(fixture.reference), told);
      assert.deepEqual(await fixture.observed(), [began ? DefinitionScheduleState.Started : undefined, "absent"]);
    });
  }

  scenario("a schedule planned anew under the ID of one that two people take away at a time is not cancelled", async (fixture) => {
    await fixture.service().put({ ...fixture.reference, dueAt });
    fixture.at(due + forgottenAfter);
    await fixture.host.schedules.delete(hostScheduleId);
    const held = gate();
    const slow = fixture.service({ delete: async (request) => {
      const gone = await fixture.gateway.delete(request);
      await held.pass();
      return gone;
    } }).delete(fixture.reference);
    await held.reached;
    const stored = await fixture.schedules.get(fixture.reference);
    assert(stored !== null);
    assert.equal((await fixture.service().delete(fixture.reference))?.status, definitionScheduleOutcomeUnknown);
    const later = { ...stored, dueAt: new Date(due + 2 * forgottenAfter).toISOString(), identity: { ...stored.identity, processInstanceId: "timer:later" } };
    await fixture.schedules.reserve({ reference: later.reference, definition: later.definition, timerStart: later.timerStart, dueAt: later.dueAt, identity: later.identity });
    held.release();
    assert.equal(await slow, null, "the entry it was asked to take away is gone");
    const planned = await fixture.schedules.get(fixture.reference);
    assert.deepEqual([planned?.state, planned?.dueAt], [DefinitionScheduleState.Creating, later.dueAt]);
  });

  scenario("a schedule that vanished before its instant is told as not confirmed, not as unknown, and stays until its instant has passed", async (fixture) => {
    await fixture.service().put({ ...fixture.reference, dueAt });
    await fixture.host.schedules.delete(hostScheduleId);
    await fixture.isTold(definitionScheduleUnconfirmed, false);
    await assert.rejects(fixture.service().put({ ...fixture.reference, dueAt }), notInForce(definitionScheduleUnconfirmed, DefinitionScheduleState.Scheduled));
    await assert.rejects(fixture.service().delete(fixture.reference), notInForce(definitionScheduleUnconfirmed, DefinitionScheduleState.Cancelling));
    await fixture.isTold(definitionScheduleUnconfirmed, true);
    const instanceId = await fixture.instanceId();
    assert.deepEqual(fixture.diagnoses(), Array.from({ length: 6 }, () => [FailureDiagnosis.PlannedStartUnconfirmed, instanceId]), "each request tells the operator log, which holds repeats back");
    const recovered = (await fixture.recover()).map((failure) => diagnosisOf(fixture.causeOf(failure)));
    assert.ok(recovered.length === 1 && (recovered[0] === FailureDiagnosis.PlannedStartUnconfirmed || recovered[0] === FailureDiagnosis.PlannedStartForgotten), "whoever recovers it says why; the worker compares no clock");
    assert.equal((await fixture.schedules.get(fixture.reference))?.state, DefinitionScheduleState.Cancelling, "told and not stored");
    fixture.at(due + 1);
    assert.equal((await fixture.service().delete(fixture.reference))?.status, definitionScheduleOutcomeUnknown);
    assert.deepEqual((await fixture.service().list(fixture.reference)).schedules, []);
  });

  scenario("a schedule that somebody paused at the host is told as not confirmed, and its cancellation is confirmed", async (fixture) => {
    await fixture.service().put({ ...fixture.reference, dueAt });
    await fixture.host.schedules.pause(hostScheduleId);
    await fixture.isTold(definitionScheduleUnconfirmed, false);
    assert.equal((await fixture.service().delete(fixture.reference))?.status, DefinitionScheduleState.Cancelled);
  });

  for (const [who, late] of [
    ["reading", async (fixture) => assert.equal(await fixture.service().get(fixture.reference), null)],
    ["list", async (fixture) => assert.deepEqual((await fixture.service().list(fixture.reference)).schedules, [])],
    ["recovery", async (fixture) => { await fixture.recover(1); }],
  ] as ReadonlyArray<readonly [string, (fixture: Awaited<ReturnType<typeof scheduleFixture>>) => Promise<unknown>]>) {
    scenario(`the paused create a ${who} sent for a schedule that somebody took away meanwhile is removed`, async (fixture) => {
      await fixture.reserveInterrupted();
      await fixture.schedules.requestCancellation(fixture.reference);
      fixture.at(due + forgottenAfter);
      const held = gate();
      fixture.beforeNextCreate(held.pass);
      const stale = late(fixture);
      await held.reached;
      assert.equal((await fixture.service().delete(fixture.reference))?.status, definitionScheduleOutcomeUnknown);
      held.release();
      await stale;
      assert.deepEqual(await fixture.observed(), [undefined, "absent"]);
    });
  }

  scenario("a cancelled Schedule is deleted once a late create could no longer fire", async (fixture) => {
    await fixture.service().put({ ...fixture.reference, dueAt });
    await fixture.service().delete(fixture.reference);
    fixture.at(due + 30_000);
    await fixture.recover();
    assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "paused"]);
    fixture.at(longAfter);
    assert.deepEqual(await fixture.recover(), []);
    assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "absent"]);
    assert.equal((await fixture.schedules.get(fixture.reference))?.cleanupComplete, true);
    const [request] = fixture.host.schedules.created;
    assert(request !== undefined);
    await fixture.host.schedules.create(request);
    assert.deepEqual((await fixture.host.schedules.describe(hostScheduleId))?.nextActionEpochMs, []);
  });

  for (const interrupted of [true, false]) {
    scenario(`a cancellation of ${interrupted ? "an unanswered" : "a"} creation whose pause was applied but not answered is recovered`, async (fixture) => {
      if (interrupted) await fixture.reserveInterrupted();
      else await fixture.service().put({ ...fixture.reference, dueAt });
      const { gateway } = fixture;
      const losing = (stop: DefinitionScheduleHost["pause"]) => async (...request: Parameters<typeof stop>) => {
        await stop(...request);
        throw new Error("the pause's answer was lost");
      };
      const lost = fixture.service({
        pause: losing((request) => gateway.pause(request)),
        hold: losing((request) => gateway.hold(request)),
      });
      await assert.rejects(lost.delete(fixture.reference), /answer was lost/u);
      assert.deepEqual(await fixture.recover(), []);
      assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "paused"]);
    });
  }

  scenario("a reservation first created after its instant is missed, by what the host keeps of it", async (fixture) => {
    await fixture.reserveInterrupted();
    fixture.at(longAfter);
    assert.deepEqual(await fixture.recover(), []);
    assert.equal((await fixture.schedules.get(fixture.reference))?.state, DefinitionScheduleState.Missed);
  });

  /** The instances that run, by every firing of whatever Schedule. */
  const instancesOf = async ({ host }: Awaited<ReturnType<typeof scheduleFixture>>, ...fired: readonly string[]): Promise<readonly unknown[]> =>
    await Promise.all(fired.map(async (scheduleId) => await host.schedules.fire(scheduleId).then(() => "fired", (error: Error) => /no active Schedule/u.test(error.message) ? "stopped" : error)));

  scenario("a date whose planned start was cancelled is planned again, and a create call of the cancelled one that arrives only then fires nothing", async (fixture) => {
    await fixture.reserveInterrupted();
    const held = gate();
    fixture.beforeNextCreate(held.pass);
    const stale = fixture.service().get(fixture.reference);
    await held.reached;
    assert.equal((await fixture.service().delete(fixture.reference))?.status, DefinitionScheduleState.Cancelled);
    const again = { ...fixture.reference, scheduleId: "again" };
    const { created, schedule } = await fixture.service().put({ ...again, dueAt });
    assert.deepEqual([created, schedule.status], [true, DefinitionScheduleState.Scheduled]);
    held.release();
    assert.equal((await stale)?.status, DefinitionScheduleState.Cancelled);

    fixture.at(due);
    assert.deepEqual(await instancesOf(fixture, hostScheduleId, "host-again"), ["stopped", "fired"]);
    const instanceId = await fixture.instanceId();
    const started = await fixture.service().get(again);
    assert.deepEqual([started?.status, started?.instance?.processInstanceId], [DefinitionScheduleState.Started, instanceId], "the date's one instance");
    // The Schedule of the cancelled one goes once its instant is long past, and its entry stays what it was.
    fixture.at(longAfter);
    assert.deepEqual((await fixture.service().list(fixture.reference)).schedules.map(({ scheduleId, status }) => [scheduleId, status]),
      [["again", DefinitionScheduleState.Started], [contractScheduleId, DefinitionScheduleState.Cancelled]]);
    assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "absent"]);
  });

  for (const [who, commandOf, outcome] of [
    ["the process's own timer, which sends the command of the planned start's own firing", firingWorkflowId, DefinitionScheduleState.Started],
    ["a firing under another name", () => "another firing", DefinitionScheduleState.Refused],
  ] as const) {
    scenario(`a date planned again that was started already by ${who} starts no second instance and ends as ${outcome}`, async (fixture) => {
      await fixture.service().put({ ...fixture.reference, dueAt });
      await fixture.service().delete(fixture.reference);
      const again = { ...fixture.reference, scheduleId: "again" };
      await fixture.service().put({ ...again, dueAt });
      fixture.at(due);
      const request = fixture.host.schedules.created.at(-1)!;
      const { deploymentId, startEvent, dueMs } = request.firing;
      await fixture.host.population.command("timerStart", { commandId: commandOf(request), deploymentId, startEvent, dueMs });
      assert.deepEqual(await instancesOf(fixture, "host-again"), ["fired"]);
      const told = await fixture.service().get(again);
      assert.deepEqual([told?.status, told?.instance?.processInstanceId, told !== null && "refusal" in told ? told.refusal : undefined],
        outcome === DefinitionScheduleState.Started ? [outcome, await fixture.instanceId(), undefined] : [outcome, undefined, "timer-start-occurrence-consumed"]);
      assert.equal((await fixture.host.processes.instancesSince(fixture.host.taskQueue, null, null)).chains.length, 1);
    });
  }

  scenario("of two who plan a cancelled date again at once one does, and the other is told of that one", async (fixture) => {
    await fixture.service().put({ ...fixture.reference, dueAt });
    await fixture.service().delete(fixture.reference);
    const answers = await Promise.allSettled(["one", "two"].map(async (scheduleId) => await fixture.service().put({ ...fixture.reference, scheduleId, dueAt })));
    const [made, ...others] = answers.flatMap((answer) => answer.status === "fulfilled" ? [answer.value.schedule] : []);
    assert.deepEqual([made?.status, others], [DefinitionScheduleState.Scheduled, []]);
    const [refusal] = answers.flatMap((answer) => answer.status === "rejected" ? [answer.reason as unknown] : []);
    assert.ok(refusal instanceof DefinitionScheduleConflictError);
    assert.deepEqual([refusal.conflict, refusal.scheduleId], [DefinitionScheduleConflict.DateHeld, made?.scheduleId]);
    fixture.at(due);
    assert.deepEqual(await instancesOf(fixture, hostScheduleId, `host-${made!.scheduleId}`), ["stopped", "fired"]);
  });

  scenario("a repeated request or cancellation of a cancelled planned start leaves the one that was planned again alone", async (fixture) => {
    await fixture.service().put({ ...fixture.reference, dueAt });
    const cancelled = await fixture.service().delete(fixture.reference);
    const again = { ...fixture.reference, scheduleId: "again" };
    await fixture.service().put({ ...again, dueAt });
    const made = fixture.host.schedules.created.length;
    assert.deepEqual(await fixture.service().put({ ...fixture.reference, dueAt }), { created: false, schedule: cancelled });
    assert.deepEqual(await fixture.service().delete(fixture.reference), cancelled);
    assert.equal(fixture.host.schedules.created.length, made);
    assert.equal((await fixture.service().get(again))?.status, DefinitionScheduleState.Scheduled);
    fixture.at(due);
    assert.deepEqual(await instancesOf(fixture, hostScheduleId, "host-again"), ["stopped", "fired"]);
  });

  scenario("a date is not planned again while the cancellation of its planned start is not confirmed", async (fixture) => {
    await fixture.service().put({ ...fixture.reference, dueAt });
    await assert.rejects(fixture.service({ pause: async () => { throw new Error("the engine is away"); } }).delete(fixture.reference), /the engine is away/u);
    const again = { ...fixture.reference, scheduleId: "again", dueAt };
    await assert.rejects(fixture.service().put(again), (error: unknown) => error instanceof DefinitionScheduleConflictError &&
      error.conflict === DefinitionScheduleConflict.DateNotFreed && error.scheduleId === contractScheduleId);
    assert.equal(await fixture.schedules.get(again), null);
    assert.equal((await fixture.service().delete(fixture.reference))?.status, DefinitionScheduleState.Cancelled);
    assert.equal((await fixture.service().put(again)).schedule.status, DefinitionScheduleState.Scheduled);
  });

  scenario("a cancelled planned start whose action had won keeps its date", async (fixture) => {
    await fixture.service().put({ ...fixture.reference, dueAt });
    fixture.at(due);
    await fixture.host.schedules.fire(hostScheduleId);
    await assert.rejects(fixture.service().delete(fixture.reference), (error: unknown) => error instanceof DefinitionScheduleConflictError &&
      error.conflict === DefinitionScheduleConflict.PastCancelling);
    fixture.at(1_000);
    await assert.rejects(fixture.service().put({ ...fixture.reference, scheduleId: "again", dueAt }), (error: unknown) =>
      error instanceof DefinitionScheduleConflictError && error.conflict === DefinitionScheduleConflict.DateHeld);
  });

  /**
   * The row's Schedule beside another one of its date that no row names, as after an older database was put back. Temporal let
   * the other one's action begin the date's firing Workflow, whose ID both have, and never counts the row's.
   */
  const besideAnother = async (fixture: Awaited<ReturnType<typeof scheduleFixture>>) => {
    await fixture.service().put({ ...fixture.reference, dueAt });
    const { schedules } = fixture.host;
    const [own] = schedules.created;
    assert(own !== undefined);
    await schedules.create({ ...own, scheduleId: "host-other" });
    const { stored } = schedules;
    schedules.stored = (request) => {
      const record = stored(request);
      return record === null || request.scheduleId !== hostScheduleId ? record : { ...record, remainingActions: 0, nextActionEpochMs: [] };
    };
    fixture.at(longAfter);
    return { otherFires: async () => { await schedules.fire("host-other"); } };
  };

  for (const cancelled of [false, true]) {
    scenario(`a schedule whose date another Schedule started ${cancelled ? "is past cancelling and " : ""}is recovered as started with the date's one instance`, async (fixture) => {
      const { otherFires } = await besideAnother(fixture);
      await otherFires();
      if (cancelled) await fixture.schedules.requestCancellation(fixture.reference);
      assert.deepEqual(await fixture.recover(), []);
      assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Started, "absent"]);
      assert.equal((await fixture.service().get(fixture.reference))?.instance?.processInstanceId, await fixture.instanceId());
      assert.equal((await fixture.host.processes.instancesSince(fixture.host.taskQueue, null, null)).chains.length, 1);
      assert.deepEqual(fixture.host.schedules.deleted, [hostScheduleId], "the other Schedule is nobody's here");
    });

    scenario(`a ${cancelled ? "cancelled " : ""}schedule that recovery gave up as not confirmed ends as started at the first reading once its date has an answer`, async (fixture) => {
      const { otherFires } = await besideAnother(fixture);
      if (cancelled) await fixture.schedules.requestCancellation(fixture.reference);
      const given = await fixture.recover();
      assert.deepEqual(given.map((failure) => diagnosisOf(fixture.causeOf(failure))), [FailureDiagnosis.PlannedStartUnconfirmed]);
      await fixture.isTold(definitionScheduleUnconfirmed, cancelled);
      await otherFires();
      const told = await fixture.service().get(fixture.reference);
      assert.deepEqual([told?.status, told?.instance?.processInstanceId], [DefinitionScheduleState.Started, await fixture.instanceId()]);
    });
  }

  scenario("a schedule whose date another Schedule's firing still asks about stays scheduled and is asked for again, however late", async (fixture) => {
    const { otherFires } = await besideAnother(fixture);
    const { firing } = fixture.host.schedules;
    fixture.host.schedules.firing = async () => ({ kind: "running" });
    assert.deepEqual(await fixture.recover(), []);
    assert.equal((await fixture.service().get(fixture.reference))?.status, DefinitionScheduleState.Scheduled);
    fixture.host.schedules.firing = firing;
    await otherFires();
    assert.deepEqual(await fixture.recover(), []);
    assert.equal((await fixture.schedules.get(fixture.reference))?.state, DefinitionScheduleState.Started);
  });

  scenario("a schedule whose date Temporal does not answer for is not given up, and the next recovery settles it", async (fixture) => {
    const { otherFires } = await besideAnother(fixture);
    await otherFires();
    const { firing } = fixture.host.schedules;
    fixture.host.schedules.firing = () => Promise.reject(new Error("Temporal does not answer"));
    const [failure, ...others] = await fixture.recover();
    assert.deepEqual([fixture.waitsLonger(failure), String(fixture.causeOf(failure)), others], [true, "Error: Temporal does not answer", []]);
    assert.equal((await fixture.schedules.get(fixture.reference))?.state, DefinitionScheduleState.Scheduled);
    fixture.host.schedules.firing = firing;
    assert.deepEqual(await fixture.recover(), []);
    assert.equal((await fixture.schedules.get(fixture.reference))?.state, DefinitionScheduleState.Started);
  });

  scenario("a deployment that stopped serving the program creates no missing Schedule, and still cancels the reservation", async (fixture) => {
    await fixture.reserveInterrupted();
    fixture.serve({ timers: false });
    const [failure, ...others] = await fixture.recover();
    assert.deepEqual([fixture.waitsLonger(failure), diagnosisOf(fixture.causeOf(failure)), others], [true, FailureDiagnosis.PlannedStartUnserved, []], "it may serve it again only after months");
    await fixture.isTold(definitionScheduleUnserved, false);
    await assert.rejects(fixture.service().put({ ...fixture.reference, dueAt }), notInForce(definitionScheduleUnserved, DefinitionScheduleState.CreatingHost));
    assert.deepEqual(fixture.host.schedules.created, []);
    assert.equal((await fixture.service().delete(fixture.reference))?.status, DefinitionScheduleState.Cancelled);
    assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Cancelled, "paused"]);
  });

  scenario("a schedule that the deployment did not serve is planned at the next reading once it does", async (fixture) => {
    await fixture.reserveInterrupted();
    fixture.serve({ timers: false });
    await fixture.isTold(definitionScheduleUnserved, false);
    fixture.serve({ timers: true });
    assert.equal((await fixture.service().get(fixture.reference))?.status, DefinitionScheduleState.Scheduled);
    assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Scheduled, "running"]);
  });

  scenario("a deployment that stopped serving the program still reads and cancels an existing Schedule", async (fixture) => {
    await fixture.reserveInterrupted("after");
    fixture.serve({ timers: false });
    assert.deepEqual(await fixture.recover(), []);
    assert.deepEqual(await fixture.observed(), [DefinitionScheduleState.Scheduled, "running"]);
    assert.equal((await fixture.service().delete(fixture.reference))?.status, DefinitionScheduleState.Cancelled);
  });
}

const notInForce = (status: DefinitionScheduleNotInForceError["status"], state: DefinitionScheduleState) => (error: unknown): boolean =>
  error instanceof DefinitionScheduleNotInForceError && error.status === status && error.record.state === state;

const diagnosisOf = (error: unknown): unknown => error instanceof DiagnosedFailure ? error.diagnosis : error;

type Overrides = Partial<DefinitionScheduleHost> & Readonly<{ beforeArtifacts?: () => Promise<void> }>;

async function scheduleFixture(open: (metadata: NewDefinitionMetadata, bytes: Uint8Array) => Promise<EngineChangeScheduleStore>) {
  const bytes = new Uint8Array(await readFile(new URL("../../../../../scenarios/timer-start-event/process.bpmn", import.meta.url)));
  let now = 1_000;
  const { host } = createMemoryEngineHostRuntime({ taskQueue: profile, now: () => now });
  const waiting: Array<Readonly<{ step: () => Promise<void>; answered: boolean }>> = [];
  const schedules: EngineHostRuntime["host"]["schedules"] = {
    ...host.schedules,
    firing: (workflowId) => host.schedules.firing(workflowId),
    create: async (request) => {
      const next = waiting.shift();
      await next?.step();
      const creation = await host.schedules.create(request);
      if (next?.answered === false) throw new Error("the create's reply was lost");
      return creation;
    },
  };
  let served = host.served;
  const failures: unknown[] = [];
  const observedHost = { ...host, schedules, get served() { return served; } };
  const options = { maxSourceBytes: 1_048_576, host: observedHost, profileRelations: () => [] };
  const definitions = new BpmnEngineGateway(options);
  const compiled = await definitions.compileDefinition({ bytes, resources: [], sourceId: "timer.bpmn", expectedSha256: undefined, semanticProfile: profile });
  if (compiled.status !== DefinitionCompilationStatus.Accepted) throw new Error("the witness model must compile");
  const store = await open({
    processId: compiled.definition.processId, source: compiled.source, semanticProfile: profile,
    startCapabilities: compiled.startCapabilities, sourceOverlay: null,
  }, bytes);
  const { definition } = store;
  const registered = await definitions.registerDefinitionVersion({
    bytes, resources: [], sourceId: definition.source.id, expectedSha256: definition.source.sha256, semanticProfile: profile,
    expectedProcessId: definition.processId, version: definition.version,
  });
  if (registered.status !== DefinitionRegistrationStatus.Registered) throw new Error("the witness version must register");
  const gateway = new BpmnDefinitionScheduleGateway({
    limits: { maxBytes: options.maxSourceBytes },
    host: observedHost, profileRelations: options.profileRelations,
  });
  const service = ({ beforeArtifacts, ...changed }: Overrides = {}) => {
    const artifacts: ExactArtifactStore = {
      put: (artifact) => store.artifacts.put(artifact),
      get: async (sha256) => { await beforeArtifacts?.(); return await store.artifacts.get(sha256); },
    };
    return new DefinitionScheduleService({
      reportFailure: (error) => { failures.push(error); },
      artifacts,
      definitions: store.definitions,
      schedules: store.schedules,
      host: {
        validateDefinition: (request) => gateway.validateDefinition(request),
        occurrences: (request) => gateway.occurrences(request),
        createOrCompare: (request) => gateway.createOrCompare(request),
        inspect: (request) => gateway.inspect(request),
        pause: (request) => gateway.pause(request),
        hold: (request) => gateway.hold(request),
        delete: (request) => gateway.delete(request),
        ...changed,
      },
      identities: { hostScheduleId: ({ scheduleId }) => scheduleId === contractScheduleId ? hostScheduleId : `host-${scheduleId}` },
      now: () => now,
      confirmedInstances: new ConfirmedProcessInstancePublicationService({
        reportFailure: () => undefined,
        repository: new InMemoryConfirmedProcessInstanceRepository(),
        operate: { recordConfirmedProcessInstance: async () => undefined },
        work: { recordConfirmedProcessInstance: async () => undefined },
      }),
      locators: { canonicalLocator: () => assert.fail("a Schedule mints no locator") },
    });
  };
  const reference = { processId: definition.processId, version: definition.version, scheduleId: contractScheduleId };
  return {
    reference, gateway, service,
    /** The instance that the reserved occurrence starts. */
    instanceId: async () => (await store.schedules.get(reference))?.identity.processInstanceId,
    /** What the operator log was told, each with the instance it concerns. */
    diagnoses: () => failures.map((error) => error instanceof DiagnosedFailure ? [error.diagnosis, error.processInstanceId] : error),
    /** That the item and the list tell the one schedule so. */
    isTold: async (status: DefinitionScheduleNotInForceError["status"], cancelling: boolean): Promise<void> => {
      const read = await service().get(reference);
      assert.deepEqual([read?.status, read?.instance, read !== null && "cancelling" in read && read.cancelling], [status, null, cancelling]);
      assert.deepEqual((await service().list(reference)).schedules, [read]);
    },
    host,
    schedules: store.schedules,
    at: (epochMs: number) => { now = epochMs; },
    serve: (changed: Partial<typeof served>) => { served = { ...served, ...changed }; },
    beforeNextCreate: (step: () => Promise<void>, answered = true) => { waiting.push({ step, answered }); },
    /** Whether recovery tries again after `failure` without asking at a fixed pace: a local platform does at its next start, the worker after ever longer pauses. */
    waitsLonger: (failure: unknown) => failure instanceof Error ||
      (failure as PostgresqlDefinitionsRecoveryStepResult).kind === PostgresqlDefinitionsRecoveryStepKind.Undecided,
    causeOf: (failure: unknown) => {
      if (failure instanceof Error) return failure;
      const result = failure as PostgresqlDefinitionsRecoveryStepResult;
      return "cause" in result ? result.cause?.error : undefined;
    },
    recover: (steps?: number) => store.recover(service(), gateway, steps),
    /** Leaves the row reserved at the host, the platform having stopped before or after its create call. */
    reserveInterrupted: async (when: "before" | "after" = "before") => {
      const stopped = service({ createOrCompare: async (request) => {
        if (when === "after") await gateway.createOrCompare(request);
        throw new Error("interrupted");
      } });
      await assert.rejects(stopped.put({ ...reference, dueAt }), /interrupted/u);
    },
    observed: async () => {
      const stored = await host.schedules.describe(hostScheduleId);
      return [(await store.schedules.get(reference))?.state, stored === null ? "absent" : stored.paused ? "paused" : "running"];
    },
    close: store.close,
  };
}
