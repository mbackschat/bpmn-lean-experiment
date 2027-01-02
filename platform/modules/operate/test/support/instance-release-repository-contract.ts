import assert from "node:assert/strict";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { InstanceReleaseRequest } from "@bpmn-lean/platform-contracts";
import type { InstanceReleaseRepository, InstanceReleaseWrite, KnownEnginePopulation } from "@bpmn-lean/platform-operate";

import { printedStatements } from "../../../../../scripts/backup-guide-commands.ts";
import { registration } from "../execution-publication-fixture.ts";
import { mistake, withMistakeAt } from "../../../../contracts/test/support/mistaken-decoder.ts";
import { knownEngine } from "./engine-population-repository-contract.ts";

export const hour = 3_600_000;
export const day = 24 * hour;
export const releaseId = (last: number) => `0d9f6b54-6f0e-4a5b-9a53-${String(last).padStart(12, "0")}`;

/** One store with its writers. A time is one of the store's own clock. */
export type InstanceReleaseStore = Readonly<{
  repository: InstanceReleaseRepository;
  /** Whether a released instance is asked for until an answer came after its 30 days, as where ended instances can be deleted. */
  asksUntilAnswered: boolean;
  now(): Promise<number>;
  register(processInstanceId: string, version?: number): Promise<void>;
  /** Stores the first page and its steps, or the instance to its end, or that it ended outside the engine. */
  observe(processInstanceId: string, what: "running" | "finished" | "endedOutside"): Promise<void>;
  close(processInstanceId: string): Promise<void>;
  unknown(processInstanceId: string, sinceEpochMs: number | null, readAtEpochMs: number | null): Promise<void>;
  engine(known: KnownEnginePopulation): Promise<void>;
  /** Makes the released instance due at a time, and its release one of another time. */
  watch(processInstanceId: string, asksAtEpochMs: number, recordedAtEpochMs: number): Promise<void>;
  /** The totals of a version: instances, those with a gap, released, without steps. */
  totals(version: number): Promise<readonly number[]>;
  /** Stores an identity of the instance that nobody can read. */
  damage(processInstanceId: string): Promise<void>;
  /** Stores another digest of the file beside an identity that can be read. */
  contradict(processInstanceId: string): Promise<void>;
  /** Has the sums of the version hold the instance by step counts that nobody can read. */
  damageCounted(processInstanceId: string): Promise<void>;
  /** Stores a time of the release that is no date. */
  damageRelease(releaseId: string): Promise<void>;
  /** What the search tells of its release. */
  found(processInstanceId: string): Promise<Readonly<{ recordedAtEpochMs: number; lastReadAtEpochMs: number | null }> | null>;
  /** The rows of one statement in the words of PostgreSQL. */
  ask(statement: string): Promise<readonly Readonly<Record<string, unknown>>[]>;
  /** What is stored of the instance: its registration, the execution with its head, and the occurrences with theirs. */
  stored(processInstanceId: string): Promise<readonly unknown[]>;
}>;

export const write = (processInstanceIds: readonly string[], over: Partial<InstanceReleaseWrite> & Pick<InstanceReleaseRequest, "temporalPutBack"> = {}): InstanceReleaseWrite => {
  const { temporalPutBack, ...rest } = over;
  return {
    releaseId: releaseId(1), actorId: "operator\u0000", firstRunId: "run-1", retentionMs: day,
    request: { processInstanceIds: [...processInstanceIds], ...(temporalPutBack === undefined ? {} : { temporalPutBack }) }, ...rest,
  };
};

const nobody = { count: 0, first: [] };
const named = (processInstanceId: string, version = 1) => ({ ...registration.instance, processInstanceId, definition: { ...registration.instance.definition, version } });

/** Which instances are unknown: every one without a stored end, the ones missing too early first. */
export async function exerciseUnknownInstances(store: InstanceReleaseStore): Promise<void> {
  const { repository } = store;
  assert.deepEqual(await repository.read(day), { withoutEnd: 0, unknown: 0, tooEarly: 0, instances: [], unreadable: [], releases: [], unreadableReleases: [], runningAgain: nobody });
  const now = await store.now();
  for (const id of ["known", "early", "late", "border", "unread", "searched", "finished", "outside"]) await store.register(id);
  for (const id of ["known", "early", "late", "border"]) await store.observe(id, "running");
  await store.observe("finished", "finished");
  await store.observe("outside", "endedOutside");
  await store.close("searched");
  const [noted, since] = [600_000, now - 2 * hour];
  await store.unknown("early", since + 1, since - hour);
  await store.unknown("late", since, since - day - noted - 1);
  await store.unknown("border", since + 2, since + 2 - day - noted);
  await store.unknown("unread", since + 3, null);
  await store.unknown("searched", since + 4, null);
  await store.unknown("outside", since, since - hour);
  const reading = await repository.read(day);
  assert.deepEqual([reading.withoutEnd, reading.unknown, reading.tooEarly], [6, 5, 4]);
  assert.deepEqual(reading.instances.map(({ instance, unknownSinceEpochMs, lastReadAtEpochMs }) => [instance.processInstanceId, unknownSinceEpochMs, lastReadAtEpochMs]), [
    ["early", since + 1, since - hour], ["border", since + 2, since + 2 - day - noted], ["unread", since + 3, null], ["searched", since + 4, null],
    ["late", since, since - day - noted - 1],
  ]);
  assert.deepEqual(reading.instances[0]!.instance, named("early"));
  assert.equal((await repository.read(null)).tooEarly, 5, "nobody can tell that Temporal deleted it after its retention period");
  const { readings } = await repository.held(["known", "early", "unread", "finished", "outside", "nobody"]);
  assert.deepEqual(Object.fromEntries(readings), {
    known: { kind: "known" }, early: { kind: "unknown", unknownSinceEpochMs: since + 1, lastReadAtEpochMs: since - hour },
    unread: { kind: "unknown", unknownSinceEpochMs: since + 3, lastReadAtEpochMs: null }, finished: { kind: "ended" }, outside: { kind: "ended" },
  });
  await repository.noteKnown(["early", "unread"]);
  assert.deepEqual((await repository.read(day)).instances.map(({ instance }) => instance.processInstanceId), ["border", "searched", "late"]);
  await store.damage("searched");
  const { unknown, instances, unreadable } = await repository.read(day);
  assert.deepEqual([unknown, instances.map(({ instance }) => instance.processInstanceId)], [3, ["border", "late"]], "one damaged row leaves the others to be released");
  assert.deepEqual(unreadable.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId]), [[FailureDiagnosis.InstanceIdentityUnreadable, "searched"]]);
}

/** The guide's query for who released an instance, which names nobody for another one. */
export async function exerciseWhoReleased(store: InstanceReleaseStore): Promise<void> {
  const since = await store.now() - 2 * hour;
  await store.engine({ ...knownEngine, sameSinceEpochMs: since });
  for (const id of ["a", "ab"]) {
    await store.register(id);
    await store.unknown(id, since, null);
  }
  assert.equal((await store.repository.release(write(["a"], { actorId: "operator-a" }))).kind, "released");
  const [, released] = await printedStatements("Who acted on an instance");
  const asked = async (id: string) => (await store.ask(released!.replace("the ID of the instance", id))).map(({ actor, recorded_at_epoch_ms }) => [actor, Number(recorded_at_epoch_ms) > since]);
  assert.deepEqual([await asked("a"), await asked("ab")], [[["operator-a", true]], []]);
}

/** What the list offers can be released: an instance whose record a release could not read is counted and told, refuses a release that names it, and the others go. */
export async function exerciseContradictedInstance(store: InstanceReleaseStore): Promise<void> {
  const { repository } = store;
  const now = await store.now();
  await store.engine({ ...knownEngine, sameSinceEpochMs: now - 2 * hour });
  for (const id of ["a", "b", "c"]) {
    await store.register(id);
    await store.unknown(id, now - 2 * hour, null);
  }
  await store.contradict("b");
  assert.deepEqual([...(await repository.held(["b"])).readings], [["b", { kind: "unreadable" }]]);
  assert.deepEqual(await repository.release(write(["a", "b", "c"])), { kind: "refused", refused: { reason: "unknownInstancesChanged", changed: [{ processInstanceId: "b", why: "unreadable" }] } });
  assert.deepEqual([await repository.stored(releaseId(1)), (await repository.read(day)).unknown], [null, 3], "nothing is released together with one that cannot be read");
  const { unknown, instances, unreadable } = await repository.read(day);
  const offered = instances.map(({ instance }) => instance.processInstanceId);
  assert.deepEqual([unknown, offered, unreadable.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId])],
    [3, ["a", "c"], [[FailureDiagnosis.InstanceIdentityUnreadable, "b"]]]);
  assert.equal((await repository.release(write(offered))).kind, "released");
  const left = await repository.read(day);
  assert.deepEqual([left.unknown, left.instances, left.unreadable.length], [1, [], 1]);
}

/** However many records in front cannot be read, the sound instances behind them are offered, 200 at once. */
export async function exerciseDamagedInFront(store: InstanceReleaseStore): Promise<void> {
  const { repository } = store;
  const now = await store.now();
  await store.engine({ ...knownEngine, sameSinceEpochMs: now - 2 * hour });
  const named = (kind: string, count: number) => Array.from({ length: count }, (_, index) => `${kind}${String(index).padStart(3, "0")}`);
  const [damaged, sound] = [named("damaged", 200), named("sound", 201)];
  for (const [ids, since] of [[damaged, now - 3 * hour], [sound, now - 2 * hour]] as const) {
    for (const id of ids) {
      await store.register(id);
      await store.unknown(id, since, null);
    }
  }
  for (const id of damaged) await store.damage(id);
  const read = async () => {
    const { unknown, instances, unreadable } = await repository.read(day);
    return [unknown, instances.map(({ instance }) => instance.processInstanceId), unreadable.map(({ processInstanceId }) => processInstanceId)];
  };
  assert.deepEqual(await read(), [401, sound.slice(0, 200), damaged]);
  assert.equal((await repository.release(write(["sound000", "sound001"]))).kind, "released");
  assert.deepEqual(await read(), [399, sound.slice(2), damaged]);
}

/** A mistake in the program at one instance hides that one alone and is not told as damage. Whoever names it gets the mistake itself. */
export async function exerciseMistakenDecoder(store: InstanceReleaseStore): Promise<void> {
  const { repository } = store;
  const now = await store.now();
  await store.engine({ ...knownEngine, sameSinceEpochMs: now - 2 * hour });
  for (const id of ["a", "b", "c"]) {
    await store.register(id);
    await store.unknown(id, now - 2 * hour, null);
  }
  const { unknown, instances, unreadable } = await withMistakeAt("b", async () => await repository.read(day));
  assert.deepEqual([unknown, instances.map(({ instance }) => instance.processInstanceId), unreadable.map(({ diagnosis, processInstanceId, cause }) => [diagnosis, processInstanceId, cause])],
    [3, ["a", "c"], [[FailureDiagnosis.RecordNotUnderstood, "b", mistake]]]);
  await withMistakeAt("b", async () => { await assert.rejects(repository.release(write(["a", "b"])), mistake); });
  assert.deepEqual([await repository.stored(releaseId(1)), (await repository.read(day)).unreadable], [null, []]);
}

/** An instance that the sums hold by counts nobody can read could never be taken out of them, so releasing it would leave a wrong sum for good. */
export async function exerciseDamagedCounts(store: InstanceReleaseStore): Promise<void> {
  const { repository } = store;
  const now = await store.now();
  await store.engine({ ...knownEngine, sameSinceEpochMs: now - 2 * hour });
  for (const id of ["a", "b", "c"]) {
    await store.register(id);
    await store.unknown(id, now - 2 * hour, null);
  }
  await store.damageCounted("b");
  const { instances, unreadable } = await repository.read(day);
  assert.deepEqual([instances.map(({ instance }) => instance.processInstanceId), unreadable.map(({ processInstanceId }) => processInstanceId)], [["a", "c"], ["b"]]);
  const before = await store.stored("b");
  assert.deepEqual(await repository.release(write(["a", "b", "c"])), { kind: "refused", refused: { reason: "unknownInstancesChanged", changed: [{ processInstanceId: "b", why: "unreadable" }] } });
  assert.deepEqual(await store.totals(1), [0, 0, 0, 0]);
  assert.equal((await repository.release(write(["a", "c"]))).kind, "released");
  assert.deepEqual([await store.totals(1), await store.stored("b")], [[2, 2, 2, 0], before]);
}

/** Each reason alone lets nothing be written, also for the instances beside it. */
export async function exerciseRefusedReleases(store: InstanceReleaseStore): Promise<void> {
  const { repository } = store;
  const now = await store.now();
  const engine = { ...knownEngine, sameSinceEpochMs: now - 2 * hour };
  for (const id of ["lost", "known", "recent", "finished", "outside"]) await store.register(id);
  await store.observe("finished", "finished");
  await store.observe("outside", "endedOutside");
  await store.unknown("lost", now - 2 * hour, null);
  await store.unknown("recent", now - hour + 60_000, null);
  await store.engine(engine);
  const before = [null, await store.stored("lost"), await store.totals(1)];
  const refused = async (id: string) => {
    const written = await repository.release(write(["lost", id]));
    return written.kind === "refused" && written.refused.reason === "unknownInstancesChanged" ? written.refused.changed : written;
  };
  for (const [id, why] of [["known", "known"], ["recent", "tooRecent"], ["finished", "ended"], ["outside", "ended"], ["nobody", "unrecorded"]] as const) {
    assert.deepEqual(await refused(id), [{ processInstanceId: id, why }]);
  }
  assert.deepEqual(await repository.release(write(["lost"], { firstRunId: "run-2" })), { kind: "unconfirmed" });
  await store.engine({ ...engine, sameSinceEpochMs: null });
  assert.deepEqual(await repository.release(write(["lost"])), { kind: "unconfirmed" });
  await store.engine({ ...engine, sameSinceEpochMs: now - hour + 60_000 });
  assert.deepEqual(await repository.release(write(["lost"])), { kind: "refused", refused: { reason: "unknownInstancesChanged", changed: [{ processInstanceId: "lost", why: "tooRecent" }] } });
  await store.engine({ ...engine, olderSinceEpochMs: now - 60_000 });
  assert.deepEqual(await repository.release(write(["lost"])), { kind: "refused", refused: { reason: "temporalStateOlder", olderSince: new Date(now - 60_000).toISOString() } });
  assert.deepEqual([await repository.stored(releaseId(1)), await store.stored("lost"), await store.totals(1)], before);
  assert.equal((await repository.release(write(["lost"], { temporalPutBack: true }))).kind, "released");
  assert.equal((await repository.audit("lost"))?.temporalPutBack, true);
}

/** What a release changes of an instance that was read and of one that never was, and what it leaves. */
export async function exerciseRelease(store: InstanceReleaseStore): Promise<void> {
  const { repository } = store;
  const now = await store.now();
  await store.engine({ ...knownEngine, sameSinceEpochMs: now - 2 * hour });
  for (const [id, version] of [["read", 1], ["unread", 1], ["other", 2], ["beside", 1]] as const) await store.register(id, version);
  for (const id of ["read", "beside"]) await store.observe(id, "running");
  await store.close("other");
  await store.unknown("read", now - 2 * hour, now - 2 * hour - 2 * day);
  await store.unknown("unread", now - 3 * hour, null);
  await store.unknown("other", now - 3 * hour, null);
  const beside = await store.stored("beside");
  const written = await repository.release(write(["unread", "other", "read"]));
  assert.ok(written.kind === "released" && written.recordedAtEpochMs >= now);
  const recordedAt = new Date(written.recordedAtEpochMs).toISOString();
  assert.deepEqual(await store.stored("read"), ["closed", "released", 2, "lost", 2], "the steps stay");
  assert.deepEqual(await store.stored("unread"), ["closed", "released", 0, "lost", 0]);
  assert.deepEqual(await store.stored("beside"), beside);
  assert.deepEqual([await store.totals(1), await store.totals(2)], [[2, 2, 2, 0], [1, 1, 1, 0]]);
  const reading = await repository.read(day);
  assert.deepEqual([reading.withoutEnd, reading.unknown, reading.instances], [1, 0, []]);
  assert.deepEqual(reading.releases, [{ releaseId: releaseId(1), actorId: "operator\u0000", recordedAt, instances: 3, temporalPutBack: false }]);
  assert.deepEqual(await repository.audit("read"), { releaseId: releaseId(1), actorId: "operator\u0000", recordedAt, cause: "expected", temporalPutBack: false });
  assert.equal((await repository.audit("unread"))?.cause, "tooEarly");
  assert.deepEqual([await store.found("read"), await store.found("unread"), await store.found("beside")], [
    { recordedAtEpochMs: written.recordedAtEpochMs, lastReadAtEpochMs: now - 2 * hour - 2 * day }, { recordedAtEpochMs: written.recordedAtEpochMs, lastReadAtEpochMs: null }, null,
  ]);
  assert.equal(await repository.audit("beside"), null);
  const stored = await repository.stored(releaseId(1));
  assert.deepEqual({ ...stored, processInstanceIds: stored?.processInstanceIds.toSorted() }, {
    releaseId: releaseId(1), actorId: "operator\u0000", recordedAtEpochMs: written.recordedAtEpochMs, temporalPutBack: false, processInstanceIds: ["other", "read", "unread"],
  });
  assert.deepEqual(await repository.release(write(["beside"])), { kind: "stored", release: stored }, "the ID is taken, whatever is asked under it");
  assert.deepEqual(await repository.release(write(["read"], { releaseId: releaseId(2) })), {
    kind: "refused", refused: { reason: "unknownInstancesChanged", changed: [{ processInstanceId: "read", why: "released" }] },
  });

  assert.deepEqual(await repository.dueReleased(10), [], "the engine was asked just now");
  await store.watch("read", now, now);
  await store.watch("unread", now - 1, now);
  await store.watch("other", now - 2, now);
  assert.deepEqual([await repository.dueReleased(10), await repository.dueReleased(1)], [["other", "unread", "read"], ["other"]]);
  await repository.noteReleased(["unread", "read"], ["read"], []);
  assert.deepEqual(await repository.dueReleased(10), ["other"], "each is asked for once a day");
  await store.watch("read", now, now);
  await repository.noteReleased([], [], ["read", "other"]);
  assert.deepEqual(await repository.dueReleased(10), [], "one without an answer is put off");
  assert.deepEqual((await repository.read(day)).runningAgain, { count: 1, first: [named("read")] });
  assert.deepEqual(await store.stored("read"), ["closed", "released", 2, "lost", 2], "nothing else changes");
  for (const id of ["other", "unread", "read"]) await store.watch(id, now, now - 31 * day);
  assert.deepEqual(await repository.dueReleased(10), store.asksUntilAnswered ? ["other", "read"] : ["read"], "one that runs again is asked for until it ended, and one without any answer until it has one");
  await repository.noteReleased(["read"], ["read"], []);
  assert.equal((await repository.read(day)).runningAgain.count, 1);
  await repository.noteReleased(["other"], ["other"], []);
  await store.damage("read");
  const { count, first, damaged } = (await repository.read(day)).runningAgain;
  assert.deepEqual([count, first, damaged?.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId])],
    [2, [named("other", 2)], [[FailureDiagnosis.InstanceRecordDamaged, "read"]]], "a damaged record hides itself alone");
  await store.unknown("beside", now - 2 * hour, null);
  const besideNow = await store.stored("beside");
  assert.deepEqual(await repository.release(write(["beside", "read"], { releaseId: releaseId(2) })), {
    kind: "refused", refused: { reason: "unknownInstancesChanged", changed: [{ processInstanceId: "read", why: "released" }] },
  }, "what has become of it is told also where its record cannot be read");
  assert.deepEqual([await repository.stored(releaseId(2)), await store.stored("beside")], [null, besideNow]);
  await store.watch("read", now, now);
  assert.ok((await repository.dueReleased(10)).includes("read"), "the engine is still asked for it");
  assert.equal((await repository.release(write(["beside"], { releaseId: releaseId(2) }))).kind, "released");
  await store.damageRelease(releaseId(1));
  const { releases, unreadableReleases } = await repository.read(day);
  assert.deepEqual([releases.map(({ releaseId: id, instances }) => [id, instances]), unreadableReleases.map(({ diagnosis, entry }) => [diagnosis, entry])],
    [[[releaseId(2), 1]], [[FailureDiagnosis.InstanceReleaseDamaged, { kind: "instanceRelease", releaseId: releaseId(1) }]]], "a damaged release hides itself alone");
  assert.equal((await store.stored("unread"))[1], "released", "its instances stay released");
  await repository.noteReleased(["other", "read"], [], []);
  assert.deepEqual((await repository.read(day)).runningAgain, nobody);
}
