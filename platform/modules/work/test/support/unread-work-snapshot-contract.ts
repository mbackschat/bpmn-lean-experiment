import assert from "node:assert/strict";
import { test } from "node:test";

import {
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  PostgresqlWorkSnapshotReader,
  PostgresqlWorkSnapshotRecoveryStep,
  PostgresqlWorkSnapshotStepKind,
  unansweredTasksGraceMs,
  WorkPostgresqlRecoveryFamily,
} from "@bpmn-lean/platform-work";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { publication } from "./work-repository-contract.ts";

const maxAgeMs = 60_000;
const nothing = { tasks: [], unsupportedTasks: [], unread: [] };

/** An empty database, and a way to let time pass for everything stored in the snapshot tables. */
export type UnreadWorkSnapshotFixture = Readonly<{
  runtime: PostgresqlRuntime;
  pass(milliseconds: number): Promise<void>;
}>;

export const readNothing = { status: "open", openUserTasks: [], unsupportedTasks: [] } as const;
export const damaged = { status: "unreadable", cause: new TypeError("secret") } as const;
export const silent = { status: "unavailable" } as const;

export function publicationOf(processInstanceId: string) {
  return { ...publication, instance: { ...publication.instance, processInstanceId } };
}

/** The life of a snapshot item whose instance cannot be read, turn by turn of one worker. */
export function registerUnreadWorkSnapshotContract(label: string, create: () => Promise<UnreadWorkSnapshotFixture>): void {
  async function platform() {
    const { runtime, pass } = await create();
    const answers = new Map<string, unknown>();
    const asked: string[] = [];
    const ended = new Set<string>();
    const candidates = new PostgresqlWorkRecoveryCandidateSource(runtime);
    const step = new PostgresqlWorkSnapshotRecoveryStep({
      runtime,
      maxTasks: 10,
      ends: { hasKnownEnd: async (id) => ended.has(id) },
      catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
      gateway: {
        observeOpenWork: async ({ hostingProcessInstanceId: id }) => {
          asked.push(id);
          return answers.get(id) as never;
        },
      },
    });
    const reader = new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs, reportUnread: () => assert.fail("no stored row is damaged") });
    const list = async (refreshAfterMs = maxAgeMs, limit = 10) =>
      await candidates.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkSnapshot, limit, refreshAfterMs);
    const prepare = async (key: Uint8Array) => await step.prepare(key, { deadlineEpochMs: Date.now() + 10_000 });
    return {
      runtime, answers, ended, list, prepare, pass,
      start: async (id: string, answer: unknown = readNothing) => {
        await new PostgresqlWorkRepository(runtime).recordConfirmedProcessInstance(publicationOf(id));
        answers.set(id, answer);
      },
      /** Prepares every candidate once, applies each result, and settles what that decided; returns the instances it asked. */
      turn: async (refreshAfterMs = maxAgeMs) => {
        for (const key of await list(refreshAfterMs)) {
          const result = await prepare(key);
          if ("apply" in result) await runtime.transaction(result.apply);
          else assert.fail(`the step ended as ${result.kind}`);
        }
        await list(refreshAfterMs);
        return asked.splice(0).toSorted();
      },
      read: async () => (await reader.read()).value,
      unread: async () => (await reader.read()).value.unread.map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause]),
    };
  }

  test(`${label}: a damaged instance neither fails the list nor hides, and leaves it when it has ended`, async () => {
    const p = await platform();
    await p.start("damaged", damaged);
    await p.start("good");
    await p.turn();
    const first = await p.read();
    assert.deepEqual(await p.unread(), [["damaged", "unreadable"]]);
    assert.ok(!JSON.stringify(first).includes("secret"));

    // It is an answer, so nothing asks again before the next generation, which keeps the time of the first failure.
    assert.deepEqual(await p.turn(), []);
    await p.pass(maxAgeMs + 1);
    assert.deepEqual(await p.turn(), ["damaged", "good"]);
    const since = (await p.read()).unread[0]?.sinceEpochMs;
    assert.equal(since, (first.unread[0]?.sinceEpochMs ?? 0) - (maxAgeMs + 1));

    p.answers.set("damaged", { status: "closed" });
    await p.pass(maxAgeMs + 1);
    await p.turn();
    assert.deepEqual(await p.read(), nothing);
  });

  test(`${label}: one silent instance is told from its first silence on, and a silent engine leaves the last list, which says how old it is`, async () => {
    const p = await platform();
    await p.start("silent", silent);
    await p.start("good");
    await p.turn();
    // The first round still waits for it, and is told as far as it has come.
    assert.deepEqual(await p.unread(), [["silent", "unanswered"]]);
    await p.pass(unansweredTasksGraceMs + 1);
    await p.turn();
    const { aged, unread } = await p.read();
    assert.deepEqual(await p.unread(), [["silent", "unanswered"]]);
    assert.equal(aged, undefined);

    // Now nobody answers: no generation completes, however long the grace is over, and the last one is told with its age.
    p.answers.set("good", silent);
    await p.pass(maxAgeMs + 1);
    for (let turn = 0; turn < 3; turn += 1) {
      await p.turn();
      await p.pass(unansweredTasksGraceMs + 1);
    }
    const old = await p.read();
    assert.deepEqual([old.aged?.processInstances, old.aged?.ofProcessInstances], [1, 2]);
    assert.ok(Date.now() - old.aged!.oldestEpochMs > maxAgeMs && old.aged!.nothingReadSinceEpochMs === old.aged!.oldestEpochMs);
    assert.deepEqual(await p.unread(), [["silent", "unanswered"]]);
    assert.notDeepEqual(old.unread, unread, "the time of the first silence went back with the clock");
  });

  test(`${label}: an earlier mark is no answer, so an engine that is away beside a damaged instance marks nobody else`, async () => {
    const p = await platform();
    await p.start("damaged", damaged);
    await p.start("good");
    await p.turn();
    p.answers.set("damaged", silent);
    p.answers.set("good", silent);
    await p.pass(maxAgeMs + 1);
    for (let turn = 0; turn < 3; turn += 1) {
      await p.turn();
      await p.pass(unansweredTasksGraceMs + 1);
    }
    assert.deepEqual([(await p.read()).aged?.processInstances, await p.unread()], [1, [["damaged", "unreadable"]]]);

    // The engine is back, and what it told of the damage before it went silent is still what the list tells.
    p.answers.set("good", readNothing);
    await p.turn();
    assert.deepEqual(await p.unread(), [["damaged", "unreadable"]]);

    // That was a round ago now, and in all of this one the instance has been silent.
    await p.pass(maxAgeMs + 1);
    await p.turn();
    assert.deepEqual(await p.unread(), [["damaged", "unanswered"]]);
  });

  test(`${label}: an instance the engine does not know is told as such, also where there is no other`, async () => {
    const p = await platform();
    await p.start("lost", { status: "unknown" });
    await p.turn();
    await p.pass(unansweredTasksGraceMs + 1);
    await p.turn();
    assert.deepEqual(await p.unread(), [["lost", "unknown"]]);
    await p.start("good");
    await p.turn();
    await p.turn();
    assert.deepEqual(await p.unread(), [["lost", "unknown"]]);
  });

  test(`${label}: an instance the engine does not know leaves the list once its end is known, which is no answer of the engine`, async () => {
    const p = await platform();
    await p.start("lost", { status: "unknown" });
    await p.start("silent", silent);
    p.ended.add("silent");
    await p.turn();
    await p.pass(unansweredTasksGraceMs + 1);
    p.ended.add("lost");
    assert.deepEqual(await p.turn(), ["lost", "silent"]);
    assert.equal((await new PostgresqlWorkRepository(p.runtime).getProcessRegistration("lost"))?.observation, "closed");
    assert.deepEqual(await p.unread(), [["silent", "unanswered"]]);

    await p.start("good");
    await p.turn();
    await p.turn();
    assert.deepEqual(await p.unread(), [["silent", "unanswered"]], "the end is asked for only where the engine does not know the instance");
    await p.pass(maxAgeMs + 1);
    assert.deepEqual(await p.turn(), ["good", "silent"], "nobody asks for it again");
  });

  test(`${label}: a start does not wait again for an instance already unread, whose answer completes the present list`, async () => {
    const p = await platform();
    await p.start("silent", silent);
    await p.start("good");
    await p.turn();
    await p.pass(unansweredTasksGraceMs + 1);
    await p.turn();
    const { unread } = await p.read();
    await p.start("new");
    await p.turn();
    assert.deepEqual((await p.read()).unread, unread);

    p.answers.set("silent", readNothing);
    assert.deepEqual(await p.turn(), ["silent"]);
    assert.deepEqual(await p.read(), nothing);
    assert.deepEqual(await p.turn(), []);
  });

  test(`${label}: an answer for a generation that was replaced meanwhile changes nothing, and the instance stays a candidate`, async () => {
    const p = await platform();
    await p.start("silent", silent);
    await p.start("good");
    await p.turn();
    await p.pass(unansweredTasksGraceMs + 1);
    await p.turn();
    p.answers.set("silent", readNothing);
    const [key] = await p.list();
    assert.ok(key);
    const late = await p.prepare(key);
    assert.equal(late.kind, PostgresqlWorkSnapshotStepKind.Complete);
    if (late.kind !== PostgresqlWorkSnapshotStepKind.Complete) return;

    await p.pass(maxAgeMs + 1);
    assert.equal((await p.list()).length, 2);
    await p.runtime.transaction(late.apply);
    assert.equal((await p.list()).length, 2);
    await p.turn();
    assert.deepEqual(await p.read(), nothing);
  });

  test(`${label}: the first answer of an instance goes to the next list and leaves the one being served readable`, async () => {
    const p = await platform();
    await p.start("silent", silent);
    await p.start("good");
    await p.turn();
    await p.pass(unansweredTasksGraceMs + 1);
    await p.turn();
    assert.deepEqual(await p.unread(), [["silent", "unanswered"]]);

    // The worker replaces a list well before it is too old to be served, and this successor still waits for "good".
    p.answers.set("silent", readNothing);
    p.answers.set("good", silent);
    await p.pass(1_000);
    assert.deepEqual(await p.turn(500), ["good", "silent"]);
    assert.deepEqual(await p.unread(), [["silent", "unanswered"]]);
  });

  test(`${label}: a population that grows as fast as it is read still completes a list`, async () => {
    const p = await platform();
    for (const id of ["a", "b", "c"]) await p.start(id);
    const completed = async () => (await p.runtime.query({
      text: "SELECT completed_generation FROM bpmn_platform.work_snapshot_control",
    })).rows[0]?.completed_generation ?? null;
    // Every pass takes one instance in and reads one, and one more has started before it.
    let passes = 0;
    while (await completed() === null) {
      passes += 1;
      assert.ok(passes <= 4, "the list waits for instances that started after its first answer");
      await p.start(`later-${String(passes)}`);
      const [key] = await p.list(maxAgeMs, 1);
      assert.ok(key);
      const result = await p.prepare(key);
      assert.equal(result.kind, PostgresqlWorkSnapshotStepKind.Complete);
      if (result.kind === PostgresqlWorkSnapshotStepKind.Complete) await p.runtime.transaction(result.apply);
    }
  });

  test(`${label}: an item another worker settled after it was listed is done, not damaged`, async () => {
    const p = await platform();
    await p.start("one");
    await p.start("two");
    const keys = await p.list();
    const both = await Promise.all(keys.map(p.prepare));
    for (const [index, result] of both.entries()) {
      assert.equal(result.kind, PostgresqlWorkSnapshotStepKind.Complete);
      if (result.kind !== PostgresqlWorkSnapshotStepKind.Complete) return;
      await p.runtime.transaction(result.apply);
      // The generation still builds after the first, and is complete after the second.
      const again = await p.prepare(keys[index]!);
      assert.equal(again.kind, PostgresqlWorkSnapshotStepKind.Complete);
      if (again.kind === PostgresqlWorkSnapshotStepKind.Complete) await p.runtime.transaction(again.apply);
    }
    assert.deepEqual(await p.read(), nothing);
  });
}
