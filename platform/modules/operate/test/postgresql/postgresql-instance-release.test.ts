import assert from "node:assert/strict";
import { after, afterEach, before, beforeEach, test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  OperatePostgresqlRecoveryFamily, PostgresqlEnginePopulationRepository, PostgresqlExecutionProjectionReader, PostgresqlExecutionRecoveryStep, PostgresqlFlowNodeMetricsReader,
  PostgresqlFlowNodeOccurrenceRecoveryStep, PostgresqlInstanceReleaseRepository, PostgresqlOperateRecoveryCandidateSource, PostgresqlOperateRecoveryFenceError, PostgresqlProcessInstanceRepository, readPostgresqlHistoryLosses,
} from "@bpmn-lean/platform-operate";
import type { InstanceReleaseWritten } from "@bpmn-lean/platform-operate";

import { completedPage, firstPage, pageOf, registration } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../flow-node-occurrence-fixture.ts";
import { knownEngine } from "../support/engine-population-repository-contract.ts";
import { day, exerciseContradictedInstance, exerciseDamagedCounts, exerciseDamagedInFront, exerciseMistakenDecoder, exerciseRefusedReleases, exerciseRelease, exerciseUnknownInstances, exerciseWhoReleased, hour, releaseId, write } from "../support/instance-release-repository-contract.ts";
import type { InstanceReleaseStore } from "../support/instance-release-repository-contract.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { assertListsAreWhole, candidateKey, confirmedLongAgo, observeExecution, observeOccurrence, prepareExecution, prepareOccurrence, readExecution, readOccurrences, unsettledHistories } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL instance releases require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-instance-release", 8);
  const repository = new PostgresqlInstanceReleaseRepository(runtime);
  const instances = new PostgresqlProcessInstanceRepository(runtime);
  const population = new PostgresqlEnginePopulationRepository(runtime);
  before(async () => { await migrateOperateDatabase(baseUrl); });
  beforeEach(async () => { await resetOperateDatabase(runtime); });
  afterEach(async () => { await assertListsAreWhole(runtime); });
  after(async () => { await resetOperateDatabase(runtime); await runtime.close(); });

  const ask = async (text: string, ...values: unknown[]) => (await runtime.query({ text, values })).rows;
  const exact = async (id: string) => (await instances.getRegistration(id))!;
  const damageCounts = async (id: string) => {
    await ask("INSERT INTO bpmn_platform.operate_step_contributions VALUES ($1, '{}') ON CONFLICT (process_instance_id) DO UPDATE SET contribution_json = '{}'", Buffer.from(id));
  };
  const store: InstanceReleaseStore = {
    asksUntilAnswered: true,
    repository,
    now: async () => await runtime.databaseClockEpochMs(),
    register: async (processInstanceId, version = 1) => {
      await instances.recordConfirmed({ instance: { ...registration.instance, processInstanceId, definition: { ...registration.instance.definition, version } }, locator: registration.locator });
    },
    observe: async (id, what) => {
      const registered = await exact(id);
      if (what === "endedOutside") {
        const step = await new PostgresqlExecutionRecoveryStep({ runtime, gateway: { observe: async () => ({ kind: "unavailable", stopped: "endedOutsideEngine" }) } }).prepare(candidateKey(registered));
        await runtime.transaction(step.kind === "undecided" && step.apply !== undefined ? step.apply : assert.fail(step.kind));
        return;
      }
      await observeExecution(runtime, registered, pageOf(firstPage(), id));
      await observeOccurrence(runtime, registered, pageOf(occurrenceFirstPage(), id));
      if (what === "running") return;
      await observeExecution(runtime, registered, pageOf(completedPage(), id));
      await observeOccurrence(runtime, await exact(id), pageOf(occurrenceSecondPage(), id));
    },
    close: async (id) => { await instances.recordObservation(id, "closed"); },
    // Without a reading the time of the registration stays, which is none of a reading.
    unknown: async (id, since, readAt) => {
      await ask("UPDATE bpmn_platform.operate_process_instances SET unknown_to_engine_since_epoch_ms = $2, history_read_at_epoch_ms = COALESCE($3::bigint, history_read_at_epoch_ms) WHERE process_instance_id = $1", Buffer.from(id), since, readAt);
    },
    engine: async (known) => { await population.replace((await population.read()).revision, known, 1); },
    watch: async (id, asksAt, recordedAt) => {
      await ask("UPDATE bpmn_platform.operate_released_instance_watch SET asks_at_epoch_ms = $2 WHERE process_instance_id = $1", Buffer.from(id), asksAt);
      await ask("UPDATE bpmn_platform.operate_instance_releases SET recorded_at_epoch_ms = $1", recordedAt);
    },
    totals: async (version) => {
      const [row] = await ask("SELECT instances::int, with_gap::int, released::int, without_steps::int FROM bpmn_platform.operate_step_population_totals WHERE definition_version = $1", version);
      return row === undefined ? [0, 0, 0, 0] : Object.values(row).map(Number);
    },
    damage: async (id) => { await ask("UPDATE bpmn_platform.operate_process_instances SET public_identity_json = '{}' WHERE process_instance_id = $1", Buffer.from(id)); },
    contradict: async (id) => { await ask("UPDATE bpmn_platform.operate_process_instances SET source_sha256 = repeat('0', 64) WHERE process_instance_id = $1", Buffer.from(id)); },
    damageCounted: async (id) => {
      await ask("UPDATE bpmn_platform.operate_process_instances SET counted = true WHERE process_instance_id = $1", Buffer.from(id));
      await damageCounts(id);
    },
    damageRelease: async (id) => { await ask("UPDATE bpmn_platform.operate_instance_releases SET recorded_at_epoch_ms = 9007199254740991 WHERE release_id = $1", id); },
    found: async (processInstanceId) => (await instances.search({ processInstanceId, limit: 1 }))[0]!.released,
    ask,
    stored: async (id) => {
      const execution = await readExecution(runtime, id);
      const steps = await readOccurrences(runtime, id);
      return [(await instances.getRegistration(id))?.observation, execution?.status, execution?.headRevision, steps?.status, steps?.headRevision];
    },
  };
  /** An engine found for long, and instances of a version that it has not known for long. */
  const lost = async (ids: readonly string[], version = 1) => {
    const now = await store.now();
    const { known } = await population.read();
    if (known === null) await store.engine({ ...knownEngine, sameSinceEpochMs: now - 2 * hour });
    for (const id of ids) {
      await store.register(id, version);
      await store.unknown(id, now - 2 * hour, null);
    }
  };
  const answers = (written: readonly InstanceReleaseWritten[]) => written.map((one) => one.kind === "refused" && one.refused.reason === "unknownInstancesChanged" ? one.refused.changed : one.kind);

  test("PostgreSQL tells which instances are unknown, and which of them too early", async () => { await exerciseUnknownInstances(store); });
  test("PostgreSQL tells by the guide's query who released an instance", async () => { await exerciseWhoReleased(store); });
  test("PostgreSQL offers for release what a release can read", async () => { await exerciseContradictedInstance(store); });
  test("PostgreSQL offers the sound instances behind 200 damaged ones", async () => { await exerciseDamagedInFront(store); });
  test("PostgreSQL hides one instance alone at a mistake in the program", async () => { await exerciseMistakenDecoder(store); });
  test("PostgreSQL releases no instance that would leave a wrong sum", async () => { await exerciseDamagedCounts(store); });
  test("PostgreSQL releases every named instance or none", async () => { await exerciseRefusedReleases(store); });
  test("PostgreSQL ends a released instance for good and looks for it again", async () => { await exerciseRelease(store); });

  test("of two operators who release an instance at once one does, and the other is told so", async () => {
    await lost(["a", "b", "c"]);
    const both = await Promise.all([
      repository.release(write(["a", "b"], { releaseId: releaseId(1) })), repository.release(write(["c", "b"], { releaseId: releaseId(2), actorId: "another" })),
    ]);
    assert.deepEqual(answers(both).toSorted((left, right) => Number(left === "released") - Number(right === "released")), [[{ processInstanceId: "b", why: "released" }], "released"]);
    assert.equal((await repository.read(day)).releases.length, 1);
    assert.deepEqual(await store.totals(1), [2, 2, 2, 0]);
  });

  test("the same request sent twice at once writes one release, and both get it", async () => {
    await lost(["a", "b"]);
    const both = await Promise.all([repository.release(write(["a", "b"])), repository.release(write(["b", "a"]))]);
    assert.deepEqual(answers(both).toSorted(), ["released", "stored"]);
    const disjoint = [["c"], ["d"]] as const;
    await lost(["c", "d"]);
    const sameId = await Promise.all(disjoint.map((ids) => repository.release(write(ids, { releaseId: releaseId(2) }))));
    assert.deepEqual(answers(sameId).toSorted(), ["released", "stored"], "one ID, whatever instances are named");
    assert.deepEqual(await store.totals(1), [3, 3, 3, 0]);
  });

  test("two releases that meet two versions in opposite order do not wait for each other for ever", async () => {
    for (let round = 0; round < 5; round += 1) {
      const id = (name: string) => `${name}-${String(round)}`;
      await lost([id("a"), id("d")], 1);
      await lost([id("b"), id("c")], 2);
      const both = await Promise.all([
        repository.release(write([id("a"), id("b")], { releaseId: releaseId(2 * round) })), repository.release(write([id("c"), id("d")], { releaseId: releaseId(2 * round + 1) })),
      ]);
      assert.deepEqual(answers(both), ["released", "released"]);
    }
    assert.deepEqual([await store.totals(1), await store.totals(2)], [[10, 10, 10, 0], [10, 10, 10, 0]]);
  });

  test("counts that nobody can read keep no instance from being released while no sum holds them, and are told once", async () => {
    await lost(["a", "b"]);
    await observeExecution(runtime, await exact("b"), pageOf(firstPage(), "b"));
    await observeOccurrence(runtime, await exact("b"), pageOf(occurrenceFirstPage(), "b"));
    await store.unknown("b", await store.now() - 2 * hour, 1);
    await damageCounts("b");
    assert.equal((await repository.read(day)).instances.length, 2);
    const written = await repository.release(write(["a", "b"]));
    assert.deepEqual(written.kind === "released" && written.damagedCounts?.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId]), [[FailureDiagnosis.StepCountsDamaged, "b"]]);
    assert.deepEqual([await store.totals(1), (await store.stored("b"))[1]], [[2, 2, 2, 0], "released"]);
  });

  test("200 instances are released at once", async () => {
    const ids = Array.from({ length: 200 }, (_, index) => `one-${String(index)}`);
    await lost(ids);
    assert.equal((await repository.release(write(ids))).kind, "released");
    assert.deepEqual(await store.totals(1), [200, 200, 200, 0]);
  });

  test("a page of an instance that came back and its release exclude each other, whichever is first", async () => {
    await lost(["page-first", "release-first"]);
    const pages = new Map(await Promise.all(["page-first", "release-first"].map(async (id) =>
      [id, await prepareExecution(runtime, await exact(id), pageOf(firstPage(), id))] as const)));
    await runtime.transaction(pages.get("page-first")!);
    assert.deepEqual(answers([await repository.release(write(["page-first", "release-first"]))]), [[{ processInstanceId: "page-first", why: "known" }]]);
    assert.deepEqual(await store.stored("release-first"), ["active", undefined, undefined, undefined, undefined], "none is released");
    assert.equal((await repository.release(write(["release-first"]))).kind, "released");
    await assert.rejects(runtime.transaction(pages.get("release-first")!), PostgresqlOperateRecoveryFenceError);
    assert.deepEqual(await store.stored("release-first"), ["closed", "released", 0, "lost", 0]);
    const step = await new PostgresqlExecutionRecoveryStep({ runtime, gateway: { observe: async () => assert.fail("a released instance is asked for") } }).prepare(new TextEncoder().encode("release-first"));
    assert.equal(step.kind, "complete");
    await lost(["at-once"]);
    const page = await prepareExecution(runtime, await exact("at-once"), pageOf(firstPage(), "at-once"));
    const [written, applied] = await Promise.allSettled([repository.release(write(["at-once"], { releaseId: releaseId(2) })), runtime.transaction(page)]);
    assert.ok(written.status === "fulfilled");
    if (applied.status === "rejected") assert.ok(applied.reason instanceof PostgresqlOperateRecoveryFenceError);
    assert.deepEqual([written.value.kind, applied.status], written.value.kind === "released" ? ["released", "rejected"] : ["refused", "fulfilled"]);
  });

  test("steps read before a release are not written after it, and a transaction that ends before its end leaves nothing", async () => {
    await lost(["one"]);
    await observeExecution(runtime, await exact("one"), pageOf(firstPage(), "one"));
    await store.unknown("one", await store.now() - 2 * hour, 1);
    const steps = await prepareOccurrence(runtime, await exact("one"), pageOf(occurrenceFirstPage(), "one"));
    const before = await store.stored("one");
    const broken = new PostgresqlInstanceReleaseRepository({
      query: runtime.query.bind(runtime),
      transaction: async (run) => await runtime.transaction(async (session) => {
        await run(session);
        throw new Error("the process ends before the commit");
      }),
    });
    await assert.rejects(broken.release(write(["one"])), /before the commit/u);
    assert.deepEqual([await store.stored("one"), await repository.stored(releaseId(1)), await store.totals(1)], [before, null, [0, 0, 0, 0]]);
    assert.equal((await repository.release(write(["one"]))).kind, "released");
    await assert.rejects(runtime.transaction(steps));
    assert.deepEqual(await store.totals(1), [1, 1, 1, 0]);
  });

  test("the steps of an ended instance that Temporal deleted are given up once the engine was found for an hour, and the statistics are told again", async () => {
    await store.register("ended");
    await observeExecution(runtime, await exact("ended"), pageOf(firstPage(), "ended"));
    await observeOccurrence(runtime, await exact("ended"), pageOf(occurrenceFirstPage(), "ended"));
    await observeExecution(runtime, await exact("ended"), pageOf(completedPage(), "ended"));
    const now = await store.now();
    const engine = { ...knownEngine, sameSinceEpochMs: now - 2 * hour };
    const step = async () => {
      const { known } = await population.read();
      const prepared = await new PostgresqlFlowNodeOccurrenceRecoveryStep({
        runtime, gateway: { observe: async () => ({ kind: "notFound" }) },
        population: { look: async () => ({ look: "same", bound: true, known: { ...engine, firstRunId: known!.firstRunId }, failure: null }) },
      }).prepare(candidateKey(await exact("ended")));
      await runtime.transaction(prepared.kind === "undecided" && prepared.apply !== undefined ? prepared.apply : assert.fail(prepared.kind));
      return (await store.stored("ended")).slice(3);
    };
    for (const early of [{ ...engine, sameSinceEpochMs: now - hour + 60_000 }, { ...engine, sameSinceEpochMs: null }, { ...engine, olderSinceEpochMs: now }]) {
      await store.engine(early);
      assert.deepEqual(await step(), ["healthy", 2]);
    }
    const metrics = async () => {
      const answer = await new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 }).read(registration.instance.definition);
      return answer.kind === "available" && answer.read.value.kind === "available" ? answer.read.value.snapshot.population.withGap : "unavailable";
    };
    await confirmedLongAgo(runtime);
    assert.equal(await metrics(), 0, "it counts as it was read last");
    await store.engine(engine);
    assert.deepEqual(await step(), ["lost", 2]);
    assert.equal(await metrics(), 1);
    assert.deepEqual(await unsettledHistories(runtime), []);
  });

  test("an instance whose history was given up is named until its end is stored, and once it is unknown it can be released", async () => {
    await lost(["given-up", "ended", "beside"]);
    await store.observe("ended", "finished");
    for (const id of ["given-up", "ended"]) {
      await store.unknown(id, null, null);
      await ask("INSERT INTO bpmn_platform.operate_history_faults (process_instance_id, part, code, evidence, noticed_at_epoch_ms) VALUES ($1, 'execution', 'changedOverlap', '{}'::bytea, 1)", Buffer.from(id));
    }
    try {
      assert.deepEqual(await repository.givenUp(10), ["given-up"]);
      const before = await store.now();
      await repository.noteUnknown(["given-up", "ended"]);
      const { readings } = await repository.held(["given-up", "ended"]);
      const noted = readings.get("given-up");
      assert.ok(noted?.kind === "unknown" && noted.unknownSinceEpochMs >= before);
      assert.deepEqual(readings.get("ended"), { kind: "ended" });
      await store.unknown("given-up", before - 2 * hour, null);
      await repository.noteUnknown(["given-up"]);
      assert.deepEqual((await repository.held(["given-up"])).readings.get("given-up"), { kind: "unknown", unknownSinceEpochMs: before - 2 * hour, lastReadAtEpochMs: null });
      const givenUp = async () => (await readPostgresqlHistoryLosses(runtime, hour)).recovery!.givenUp.first.map(({ processInstanceId }) => processInstanceId).toSorted();
      assert.deepEqual(await givenUp(), ["ended", "given-up"]);
      assert.equal((await repository.release(write(["given-up"]))).kind, "released");
      assert.deepEqual([await repository.givenUp(10), await givenUp()], [[], ["ended"]]);
    } finally {
      await ask("DELETE FROM bpmn_platform.recovery_leases");
    }
  });

  test("an instance that is over and whose end was never read counts as it was read last until its release, then with the gap, and its history stays readable", async () => {
    const metrics = async () => {
      const answer = await new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 }).read(registration.instance.definition);
      if (answer.kind !== "available" || answer.read.value.kind !== "available") return "unavailable";
      const { population: { processInstances, withoutSteps, withGap, notYetCounted, released, stopped }, flowNodes } = answer.read.value.snapshot;
      return { processInstances, withoutSteps, withGap, notYetCounted, released, stopped: Object.values(stopped), steps: flowNodes.length };
    };
    await lost(["ended"]);
    await store.register("finished");
    await store.observe("finished", "finished");
    await store.observe("ended", "running");
    // The search found that it ended, and Temporal deleted it before the rest was read.
    await store.close("ended");
    await store.unknown("ended", await store.now() - 2 * hour, 1);
    await confirmedLongAgo(runtime);
    assert.deepEqual(await metrics(), { processInstances: 2, withoutSteps: 0, withGap: 0, notYetCounted: 0, released: 0, stopped: [0, 0, 0], steps: 2 });
    const reader = new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 60_000 });
    const old = await reader.page("ended", { afterRevision: 0 });
    assert.deepEqual(old.kind === "available" ? [old.read.value.current?.state.status, old.read.freshness?.observedAfterEpochMs] : old, ["running", 1], "its last known state, with the age");
    assert.equal((await reader.export("ended")).kind, "unavailable");
    assert.equal((await repository.read(day)).unknown, 1);

    assert.equal((await repository.release(write(["ended"]))).kind, "released");
    assert.deepEqual(await metrics(), { processInstances: 2, withoutSteps: 0, withGap: 1, notYetCounted: 0, released: 1, stopped: [0, 0, 0], steps: 2 });
    const page = await reader.page("ended", { afterRevision: 0 });
    assert.ok(page.kind === "available");
    assert.deepEqual([page.read.value.headRevision, page.read.value.current?.released, page.read.value.current?.state.status], [2, true, "running"]);
    const exported = await reader.export("ended");
    assert.equal(exported.kind === "available" && exported.read.value.envelope.current.released, true);
    assert.equal((await repository.read(day)).unknown, 0);
    assert.equal((await readPostgresqlHistoryLosses(runtime, hour)).recovery!.atRisk.instances, 0);
    assert.deepEqual(await unsettledHistories(runtime), []);
    assert.deepEqual(await new PostgresqlOperateRecoveryCandidateSource(runtime).listCandidateKeys(OperatePostgresqlRecoveryFamily.StepStatistics, 10), []);
  });
}
