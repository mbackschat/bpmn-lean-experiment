/** The release of instances that the engine does not know: when it is refused, what it asks the engine, and what it leaves in local mode. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import type { EnginePopulationLook } from "@bpmn-lean/platform-contracts";
import {
  EnginePopulationService, ExecutionPublicationReconciliationService, FlowNodeMetricsAggregationService, FlowNodeOccurrenceReconciliationService, InstanceReleaseService, SqliteStepStatisticsRepository,
} from "@bpmn-lean/platform-operate";
import type { KnownEnginePopulation } from "@bpmn-lean/platform-operate";

import { completedPage, firstPage, pageOf, registration } from "./execution-publication-fixture.ts";
import { occurrenceFirstPage } from "./flow-node-occurrence-fixture.ts";
import { knownEngine } from "./support/engine-population-repository-contract.ts";
import { day, exerciseContradictedInstance, exerciseDamagedCounts, exerciseDamagedInFront, exerciseMistakenDecoder, exerciseRefusedReleases, exerciseRelease, exerciseUnknownInstances, exerciseWhoReleased, hour, releaseId } from "./support/instance-release-repository-contract.ts";
import { sqliteInstanceReleaseStore } from "./support/sqlite-instance-release-store.ts";

type Answer = "missing" | "running" | "ended" | "undecided" | "otherInstance";

/** Local mode with an engine found for two hours that does not know "a" and "b" for as long. */
async function platform() {
  const local = sqliteInstanceReleaseStore();
  const { store, at } = local;
  const known: KnownEnginePopulation = { ...knownEngine, sameSinceEpochMs: at.now - 2 * hour };
  const engine = {
    looks: [] as (Readonly<{ look?: EnginePopulationLook }> & Partial<KnownEnginePopulation>)[], answers: new Map<string, Answer | (() => Answer)>(), asked: [] as string[], looked: 0, silent: false,
    /** Told after each question, as something that happens meanwhile. */
    meanwhile: async () => {},
  };
  await store.engine(known);
  for (const id of ["a", "b"]) {
    await store.register(id);
    await store.unknown(id, at.now - 2 * hour, null);
  }
  const options: ConstructorParameters<typeof InstanceReleaseService>[0] = {
    repository: store.repository,
    population: { look: async () => {
      // The last one stays.
      const { look = "same", ...over } = engine.looks[Math.min(engine.looked, engine.looks.length - 1)] ?? {};
      engine.looked += 1;
      return { look, bound: true, known: look === "unanswered" ? known : { ...known, ...over }, failure: look === "unanswered" ? { error: new Error("no answer") } : null };
    } },
    engine: {
      historyRetentionMs: async () => day,
      instanceStart: async (id, committed) => {
        assert.equal(committed, true);
        engine.asked.push(id);
        const told = engine.answers.get(id) ?? "missing";
        const answer = typeof told === "function" ? told() : told;
        await engine.meanwhile();
        return answer === "missing" || answer === "undecided" || answer === "otherInstance" ? { status: answer } : { status: "committed", directIntent: { protocol: "direct", intentSha256: "1".repeat(64) }, ended: answer === "ended" };
      },
    },
  };
  const service = new InstanceReleaseService(options);
  const release = async (ids: readonly string[], { actor = "operator", id = releaseId(1), ...request }: { actor?: string; id?: string; temporalPutBack?: true } = {}) =>
    await service.release(actor, id, { processInstanceIds: [...ids], ...request });
  const untouched = async () => (await Promise.all(["a", "b"].map(store.stored))).every(([observation, status]) => observation === "active" && status === undefined);
  return { ...local, known, engine, options, service, release, untouched };
}
const changed = (...entries: readonly (readonly [string, string])[]) =>
  ({ kind: "refused", refused: { reason: "unknownInstancesChanged", changed: entries.map(([processInstanceId, why]) => ({ processInstanceId, why })) } });

test("local mode tells which instances are unknown, and which of them too early", async () => { await exerciseUnknownInstances(sqliteInstanceReleaseStore().store); });
test("local mode tells by the guide's query who released an instance", async () => { await exerciseWhoReleased(sqliteInstanceReleaseStore().store); });
test("local mode offers for release what a release can read", async () => { await exerciseContradictedInstance(sqliteInstanceReleaseStore().store); });
test("local mode offers the sound instances behind 200 damaged ones", async () => { await exerciseDamagedInFront(sqliteInstanceReleaseStore().store); });
test("local mode hides one instance alone at a mistake in the program", async () => { await exerciseMistakenDecoder(sqliteInstanceReleaseStore().store); });
test("local mode releases no instance that would leave a wrong sum", async () => { await exerciseDamagedCounts(sqliteInstanceReleaseStore().store); });
test("local mode releases every named instance or none", async () => { await exerciseRefusedReleases(sqliteInstanceReleaseStore().store); });
test("local mode ends a released instance for good and looks for it again", async () => { await exerciseRelease(sqliteInstanceReleaseStore().store); });

test("an instance whose stored identity is damaged is counted in every list and reported once", async () => {
  const { service, store, at, options } = await platform();
  const listed = async (lists = service) => {
    const { reading, failures } = await lists.list();
    return [reading.unreadable.length, failures.map((error) => error instanceof DiagnosedFailure && error.processInstanceId)];
  };
  await store.damage("a");
  assert.deepEqual([await listed(), await listed()], [[1, ["a"]], [1, []]]);
  await store.damage("b");
  assert.deepEqual([await listed(), await listed()], [[2, ["b"]], [2, []]]);
  assert.deepEqual(await listed(new InstanceReleaseService(options)), [2, ["a", "b"]], "a server that starts tells them again");
  // One that is no longer among them and comes back is news.
  await store.unknown("a", null, null);
  assert.deepEqual(await listed(), [1, []]);
  await store.unknown("a", at.now - 2 * hour, null);
  assert.deepEqual(await listed(), [2, ["a"]]);
});

test("a record that is damaged after the list was shown refuses the release by its name, and the others are released then", async () => {
  for (const isLate of [false, true]) {
    const { service, store, engine, release } = await platform();
    assert.equal((await service.list()).reading.instances.length, 2);
    if (isLate) engine.meanwhile = async () => { await store.contradict("b"); };
    else await store.contradict("b");
    assert.deepEqual(await release(["a", "b"]), changed(["b", "unreadable"]), isLate ? "while the engine is asked" : "before the click");
    assert.deepEqual((await store.stored("a")).slice(0, 2), ["active", undefined]);
    const { reading, failures } = await service.list();
    assert.deepEqual([reading.instances.length, failures.map((error) => error instanceof DiagnosedFailure && error.processInstanceId)], [1, ["b"]], "the log names it");
    assert.equal((await release(["a"], { id: releaseId(2) })).kind, "released");
  }
});

test("a release asks the engine for each instance between two looks, and the same request again is answered without asking", async () => {
  const { engine, release, store, at } = await platform();
  const released = { kind: "released", recordedAtEpochMs: at.now };
  assert.deepEqual(await release(["a", "b"]), released);
  assert.deepEqual([engine.asked, engine.looked], [["a", "b"], 2]);
  at.now += hour;
  assert.deepEqual(await release(["b", "a"]), released);
  assert.deepEqual(await release(["a"]), { kind: "conflict" });
  assert.deepEqual(await release(["a", "b"], { temporalPutBack: true }), { kind: "conflict" });
  assert.deepEqual(await release(["a", "b"], { actor: "another" }), { kind: "forbidden" });
  assert.deepEqual([engine.asked.length, engine.looked], [2, 2]);
  assert.equal((await store.repository.read(day)).releases.length, 1);
});

test("an hour counts from when the instance was missed and from when the engine was found, whichever is later", async () => {
  for (const [missedAgo, foundAgo, kind] of [[hour, hour, "released"], [hour - 1, 9 * hour, "refused"], [9 * hour, hour - 1, "refused"]] as const) {
    const { store, at, engine, release, known } = await platform();
    await store.unknown("a", at.now - missedAgo, null);
    engine.looks = [{ sameSinceEpochMs: at.now - foundAgo }];
    await store.engine({ ...known, sameSinceEpochMs: at.now - foundAgo });
    const answer = await release(["a"]);
    assert.equal(answer.kind, kind);
    if (kind === "refused") assert.deepEqual([answer, engine.asked], [changed(["a", "tooRecent"]), []]);
  }
});

test("nothing is released unless both looks find the engine of the store without a gap between them", async () => {
  const cases: readonly (readonly [Readonly<Awaited<ReturnType<typeof platform>>["engine"]["looks"]>, object, number])[] = [
    ...(["other", "absent", "ended"] as const).flatMap((look) => [
      [[{ look }], { kind: "refused", refused: { reason: "populationNotConfirmed", population: look } }, 0],
      [[{}, { look }], { kind: "refused", refused: { reason: "populationNotConfirmed", population: look } }, 2],
    ] as const),
    [[{}, { firstRunId: "run-2" }], { kind: "unanswered", cause: undefined }, 2],
    [[{}, { sameSinceEpochMs: 3 }], { kind: "unanswered", cause: undefined }, 2],
  ];
  for (const [looks, answer, asked] of cases) {
    const { engine, release, untouched } = await platform();
    engine.looks = [...looks];
    assert.deepEqual([await release(["a", "b"]), engine.asked.length, await untouched()], [answer, asked, true]);
  }
  for (const looks of [[{ look: "unanswered" }], [{}, { look: "unanswered" }]] as const) {
    const { engine, release, untouched } = await platform();
    engine.looks = [...looks];
    assert.deepEqual([(await release(["a", "b"])).kind, await untouched()], ["unanswered", true]);
  }
});

test("an older state of Temporal needs a second answer, also when it appears while the engine is asked", async () => {
  const older = { reason: "temporalStateOlder", olderSince: "1970-01-01T00:00:09.000Z" };
  const { engine, release, store, known, untouched } = await platform();
  engine.looks = [{ olderSinceEpochMs: 9_000 }];
  await store.engine({ ...known, olderSinceEpochMs: 9_000 });
  assert.deepEqual([await release(["a"]), engine.asked], [{ kind: "refused", refused: older }, []]);
  assert.equal((await release(["a"], { temporalPutBack: true })).kind, "released");
  assert.equal((await store.repository.audit("a"))?.temporalPutBack, true);

  const later = await platform();
  later.engine.meanwhile = async () => { await later.store.engine({ ...later.known, olderSinceEpochMs: 9_000 }); };
  assert.deepEqual([await later.release(["a"]), await later.untouched()], [{ kind: "refused", refused: older }, true]);
  assert.equal(await untouched(), false);
});

test("an instance that Temporal knows again, ended or not, keeps the others from being released and is unknown no more", async () => {
  for (const answer of ["running", "ended"] as const) {
    const { engine, release, store, untouched } = await platform();
    engine.answers.set("b", answer);
    assert.deepEqual([await release(["a", "b"]), await untouched()], [changed(["b", "known"]), true]);
    assert.deepEqual((await store.repository.read(day)).instances.map(({ instance }) => instance.processInstanceId), ["a"]);
    assert.equal((await release(["a"])).kind, "released");
  }
  const { engine, release, untouched, store } = await platform();
  for (const answer of ["undecided", "otherInstance"] as const) {
    engine.answers.set("b", answer);
    assert.deepEqual([(await release(["a", "b"])).kind, await untouched()], ["unanswered", true], answer);
  }
  engine.answers.set("b", () => { throw new Error("no connection"); });
  await assert.rejects(release(["a", "b"]), /no connection/u);
  assert.deepEqual([await untouched(), (await store.repository.read(day)).unknown], [true, 2]);
});

test("an instance that comes back, or is released by another operator, while the engine is asked is not released", async () => {
  const back = await platform();
  back.engine.meanwhile = async () => { await back.executions.applyPage((await back.instances.getRegistration("a"))!, pageOf(firstPage(), "a")); };
  assert.deepEqual(await back.release(["a", "b"]), changed(["a", "known"]));
  assert.deepEqual([await back.store.stored("a"), await back.store.stored("b")], [["active", "healthy", 2, undefined, undefined], ["active", undefined, undefined, undefined, undefined]]);

  const two = await platform();
  const answers = await Promise.all([two.release(["a", "b"]), two.release(["b"], { id: releaseId(2), actor: "another" })]);
  assert.deepEqual(answers.map(({ kind }) => kind).toSorted(), ["refused", "released"]);
  assert.deepEqual(answers.find(({ kind }) => kind === "refused"), changed(["b", "released"]));
  const same = await platform();
  assert.deepEqual((await Promise.all([same.release(["a", "b"]), same.release(["b", "a"])])).map(({ kind }) => kind), ["released", "released"]);
  assert.equal((await same.store.repository.read(day)).releases.length, 1);
});

test("a request that another one with its ID overtakes gets the answer of that one", async () => {
  const { options, release, store, at } = await platform();
  let first = true;
  // The second request finds no release of its ID, and the first commits before the second reads what is held.
  const overtaken = new InstanceReleaseService({
    ...options,
    repository: new Proxy(store.repository, { get: (target, name) => {
      const member: unknown = Reflect.get(target, name);
      if (typeof member !== "function") return member;
      return async (...values: unknown[]) => {
        if (name === "held" && first) {
          first = false;
          assert.equal((await release(["a", "b"])).kind, "released");
        }
        return await (member as (...given: unknown[]) => unknown).apply(target, values);
      };
    } }),
  });
  assert.deepEqual(await overtaken.release("operator", releaseId(1), { processInstanceIds: ["b", "a"] }), { kind: "released", recordedAtEpochMs: at.now });
  assert.equal((await store.repository.read(day)).releases.length, 1);
});

test("an instance whose history was given up is noted as unknown or known, some of them every ten minutes", async (context) => {
  context.mock.timers.enable({ apis: ["Date"], now: 1 });
  const { options, engine, store } = await platform();
  const noted: unknown[] = [];
  const repository = new Proxy(store.repository, { get: (target, name) => {
    if (name === "givenUp") return async () => ["gone", "back", "silent"];
    if (name === "noteUnknown" || name === "noteKnown") return async (ids: readonly string[]) => { noted.push([name, ids]); };
    const member: unknown = Reflect.get(target, name);
    return typeof member === "function" ? (member as (...given: unknown[]) => unknown).bind(target) : member;
  } });
  const asking = new InstanceReleaseService({ ...options, repository });
  engine.answers.set("back", "running").set("silent", "undecided");
  engine.looks = [{ look: "other" }];
  await asking.askSetAside(Date.now() + 1_000);
  assert.deepEqual([noted, engine.asked], [[], []], "a wrong server knows none of them");
  engine.looks = [];
  await asking.askSetAside(Date.now() + 1_000);
  const once = [["noteUnknown", ["gone"]], ["noteKnown", ["back"]]];
  assert.deepEqual(noted, once);
  await asking.askSetAside(Date.now() + 1_000);
  assert.deepEqual(noted, once);
  context.mock.timers.tick(600_000);
  await asking.askSetAside(Date.now() + 1_000);
  assert.deepEqual(noted, [...once, ...once]);
});

test("a released instance is looked for once a day for a month, and one that runs again is told and changes nothing", async () => {
  const { service, engine, release, store, at } = await platform();
  await release(["a", "b"]);
  const ask = async () => {
    engine.asked.length = 0;
    const failure = await service.askSetAside(Date.now() + 1_000);
    return [failure === null, engine.asked.toSorted()];
  };
  assert.deepEqual(await ask(), [true, []]);
  at.now += day;
  engine.looks = [{ look: "unanswered" }];
  assert.deepEqual(await ask(), [false, []]);
  engine.looks = [{ look: "other" }];
  assert.deepEqual(await ask(), [true, []], "a wrong server knows none of them");
  engine.looks = [];
  engine.answers.set("a", "undecided");
  assert.deepEqual(await ask(), [true, ["a", "b"]]);
  assert.deepEqual(await ask(), [true, []], "the one without an answer does not stand before the others");
  at.now += hour;
  engine.answers.set("a", "running");
  assert.deepEqual(await ask(), [true, ["a"]], "and is asked for after an hour");
  const { runningAgain } = await store.repository.read(day);
  assert.deepEqual([runningAgain.count, runningAgain.first.map(({ processInstanceId }) => processInstanceId)], [1, ["a"]]);
  assert.deepEqual((await store.stored("a")).slice(0, 2), ["closed", "released"]);
  engine.answers.set("b", "ended");
  at.now += day;
  assert.deepEqual(await ask(), [true, ["a", "b"]]);
  assert.equal((await store.repository.read(day)).runningAgain.count, 1, "one that has ended needs nobody");
  engine.answers.set("a", "otherInstance");
  at.now += day;
  assert.deepEqual(await ask(), [true, ["a", "b"]]);
  assert.equal((await store.repository.read(day)).runningAgain.count, 1, "no answer changes nothing");
  engine.answers.set("a", "running");
  at.now += 28 * day;
  assert.deepEqual(await ask(), [true, ["a"]], "one that runs is asked for until it ended");
  engine.answers.set("a", "ended");
  at.now += day;
  assert.deepEqual(await ask(), [true, ["a"]]);
  assert.equal((await store.repository.read(day)).runningAgain.count, 0);
  at.now += day;
  assert.deepEqual(await ask(), [true, []]);
});

test("the statistics of a version that an unknown instance closed are told again after its release, with the gap", async () => {
  const { store, release, instances, executions, occurrences, databaseFile, at } = await platform();
  let known = true;
  let asked = 0;
  const gateway = { observe: async () => { asked += 1; return { kind: known ? "unavailable" : "notFound" }; } };
  const reconciliation = new ExecutionPublicationReconciliationService({ registrations: instances, publications: executions, gateway });
  const statistics = new SqliteStepStatisticsRepository(databaseFile);
  const metrics = async () => {
    const answer = await new FlowNodeMetricsAggregationService({
      definitions: { get: async () => registration.instance.definition }, statistics, executions: reconciliation,
      occurrences: new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway }),
    }).get({ processId: "Process_1", version: 1 });
    return answer?.kind === "available" ? answer.snapshot.population : answer?.kind;
  };
  try {
    await store.register("finished");
    await store.observe("finished", "finished");
    await store.observe("a", "running");
    await store.close("a");
    await store.repository.noteKnown(["b"]);
    assert.equal(await metrics(), "unavailable");
    assert.equal((await store.repository.read(day)).unknown, 0, "an engine that has no answer does not say that it does not know them");
    known = false;
    assert.equal(await metrics(), "unavailable");
    assert.equal((await reconciliation.reconcile("b")).kind, "unavailable");
    const { unknown, instances: named } = await store.repository.read(day);
    assert.deepEqual([unknown, named.map(({ unknownSinceEpochMs, lastReadAtEpochMs }) => [unknownSinceEpochMs, lastReadAtEpochMs])], [2, [[at.now, at.now], [at.now, null]]]);
    at.now += hour;
    assert.equal((await release(["a", "b"])).kind, "released");
    asked = 0;
    assert.deepEqual(await metrics(), {
      processInstances: 3, label: "allRetainedEvidence", stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 }, withoutSteps: 0, notYetCounted: 0, withGap: 2, released: 2,
    });
    assert.equal((await reconciliation.reconcile("a")).kind, "available");
    assert.equal(asked, 0, "the engine is asked for a released instance no more");
    const page = await executions.page("a", { afterRevision: 0 });
    assert.deepEqual([page?.headRevision, page?.current?.released], [2, true]);
    assert.equal((await executions.export("a"))?.current?.released, true);
    assert.equal(await executions.page("b", { afterRevision: 0 }), null, "nothing was ever read of it");
    const exact = (await instances.getRegistration("a"))!;
    assert.equal((await executions.applyPage(exact, { ...pageOf(firstPage(), "a") })).status, "released");
    assert.equal((await reconciliation.rebuild("a")).kind, "available");
  } finally {
    statistics.close();
  }
});

test("the steps of an ended instance that Temporal deleted are given up once its engine was found for an hour, and the statistics are told again", async () => {
  const { store, engine, options, instances, executions, occurrences, databaseFile, at, known } = await platform();
  await store.register("ended");
  const exact = (await instances.getRegistration("ended"))!;
  await executions.applyPage(exact, pageOf(firstPage(), "ended"));
  await occurrences.applyPage(exact, pageOf(occurrenceFirstPage(), "ended"));
  await executions.applyPage(exact, pageOf(completedPage(), "ended"));
  for (const id of ["a", "b"]) await store.repository.noteKnown([id]);
  let steps = "notFound";
  const reconciliation = new ExecutionPublicationReconciliationService({ registrations: instances, publications: executions, gateway: { observe: async () => ({ kind: "unavailable" }) } });
  const service = new FlowNodeOccurrenceReconciliationService({
    publications: occurrences, gateway: { observe: async () => ({ kind: steps } as never) },
    population: options.population,
  });
  const statistics = new SqliteStepStatisticsRepository(databaseFile);
  const metrics = async () => {
    const answer = await new FlowNodeMetricsAggregationService({
      definitions: { get: async () => registration.instance.definition }, statistics, executions: reconciliation, occurrences: service,
    }).get({ processId: "Process_1", version: 1 });
    return answer?.kind === "available" ? answer.snapshot.population.withGap : answer?.kind;
  };
  const status = async () => (await occurrences.get("ended"))?.status;
  try {
    assert.equal((await store.repository.release({ releaseId: releaseId(9), actorId: "operator", request: { processInstanceIds: ["ended"] }, firstRunId: known.firstRunId, retentionMs: day })).kind, "refused");
    for (const [looks, stored] of [
      [[{ look: "other" }], known], [[{ look: "absent" }], known], [[{ look: "unanswered" }], known], [[], { ...known, sameSinceEpochMs: at.now - hour + 1 }],
      [[], { ...known, sameSinceEpochMs: null }], [[], { ...known, olderSinceEpochMs: 1 }], [[], { ...known, firstRunId: "run-2" }],
    ] as const) {
      engine.looks = [...looks];
      await store.engine(stored);
      assert.equal((await service.reconcile(exact, 3)).kind, "unavailable");
      assert.notEqual(await status(), "lost", JSON.stringify([looks, stored]));
    }
    engine.looks = [];
    await store.engine(known);
    steps = "unavailable";
    assert.equal((await service.reconcile(exact, 3)).kind, "unavailable");
    assert.notEqual(await status(), "lost", "an engine that has no answer does not say that it does not know it");
    steps = "notFound";
    assert.equal((await service.reconcile((await instances.getRegistration("a"))!)).kind, "unavailable", "of one that is not over the release decides");
    assert.equal((await service.reconcile(exact, 3)).kind, "lost");
    assert.deepEqual([await status(), (await occurrences.get("ended"))?.headRevision, (await store.totals(1)).slice(0, 2)], ["lost", 2, [1, 1]]);
    for (const id of ["a", "b"]) {
      await store.observe(id, "finished");
    }
    assert.equal(await metrics(), 1);
  } finally {
    statistics.close();
  }
});

test("the look that a release relies on is written before the release judges it", async () => {
  const { store, population, at, known } = await platform();
  const engine = new EnginePopulationService({
    repository: population, hasRegisteredVersion: async () => true,
    engine: { sighting: async () => ({ kind: "running", firstRunId: known.firstRunId, runStartedMs: 1, historyLength: 1 }) },
  });
  await store.engine({ ...known, seenRunStartedAtEpochMs: 9, seenHistoryLength: 9 });
  const { look, known: found } = await engine.look();
  assert.deepEqual([look, found?.olderSinceEpochMs], ["same", at.now]);
  const written = await store.repository.release({ releaseId: releaseId(1), actorId: "operator", request: { processInstanceIds: ["a"] }, firstRunId: known.firstRunId, retentionMs: day });
  assert.ok(written.kind === "refused" && written.refused.reason === "temporalStateOlder");
});
