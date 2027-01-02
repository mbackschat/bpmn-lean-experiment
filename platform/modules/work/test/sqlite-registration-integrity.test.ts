import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { SqliteWorkRepository } from "@bpmn-lean/platform-work";

import { mistake, withMistakeAt } from "../../../contracts/test/support/mistaken-decoder.ts";

test("an exact duplicate confirmed registration is retained", async () => {
  await withRepository(async (repository) => {
    const publication = confirmedPublication("duplicate");
    await repository.recordConfirmedProcessInstance(publication);
    await repository.recordConfirmedProcessInstance(structuredClone(publication));
    assert.deepEqual(await repository.listNonclosed(10), [{
      ...publication,
      observation: "indeterminate",
      place: 1,
    }]);
  });
});

test("a delayed active observation cannot reopen closed Work", async () => {
  await assertClosedAbsorbs("active");
});

test("a delayed indeterminate observation cannot reopen closed Work", async () => {
  await assertClosedAbsorbs("indeterminate");
});

test("lists what is not closed in turn, and never reads what is", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-work-registration-"));
  const file = join(root, "work.sqlite");
  const repository = new SqliteWorkRepository(file);
  try {
    for (const id of ["d", "a", "c", "b"]) await repository.recordConfirmedProcessInstance(confirmedPublication(id));
    await repository.recordObservation("b", "closed");
    const database = new DatabaseSync(file);
    database.exec("UPDATE work_processes SET public_instance_json = 'unreadable' WHERE process_instance_id = 'b'");
    database.close();
    const ids = async (...page: Parameters<SqliteWorkRepository["listNonclosed"]>) =>
      (await repository.listNonclosed(...page)).map(({ instance }) => instance.processInstanceId);
    assert.deepEqual(await ids(10), ["d", "a", "c"]);
    assert.deepEqual(await ids(2), ["d", "a"]);
    const [first] = await repository.listNonclosed(1);
    assert.deepEqual(await ids(1, first), ["a"]);
    await assert.rejects(repository.listNonclosed(0), TypeError);
  } finally {
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
});

// It once refused the whole list. That kept everybody from every task because of one row, so it is told beside the others now.
test("a damaged registration, also one under an empty identity, is told beside the others and never left out in silence", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-work-registration-"));
  const file = join(root, "work.sqlite");
  const repository = new SqliteWorkRepository(file);
  try {
    for (const id of ["a", "b", "cut", "c"]) await repository.recordConfirmedProcessInstance(confirmedPublication(id));
    const database = new DatabaseSync(file);
    database.exec("UPDATE work_processes SET process_instance_id = '' WHERE process_instance_id = 'a'");
    database.exec("UPDATE work_processes SET public_instance_json = '{' WHERE process_instance_id = 'cut'");
    database.close();
    const [first] = await repository.listNonclosed(1);
    assert.equal(first?.instance.processInstanceId, "b");
    assert.deepEqual((await repository.listNonclosed(1, first)).map(({ instance }) => instance.processInstanceId), ["c"]);
    assert.deepEqual((await repository.listUnreadable()).map(({ processInstanceId }) => processInstanceId), ["", "cut"]);
    await assert.rejects(repository.getProcessRegistration("cut"));
  } finally {
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("a readable registration that contradicts its confirmed start is refused like a damaged one, and none is recorded by the comparison", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-work-registration-"));
  const file = join(root, "work.sqlite");
  const repository = new SqliteWorkRepository(file, 1);
  const database = new DatabaseSync(file);
  try {
    for (const id of ["sound", "wrong", "cut"]) await repository.recordConfirmedProcessInstance(confirmedPublication(id));
    database.exec("UPDATE work_processes SET work_locator = 'another' WHERE process_instance_id = 'wrong'");
    database.exec("UPDATE work_processes SET work_locator = '' WHERE process_instance_id = 'cut'");
    assert.equal((await repository.getProcessRegistration("wrong"))?.locator, "another", "it can be read as right");
    assert.ok((await repository.replayConfirmed(confirmedPublication("cut")))?.damage instanceof TypeError);

    for (const id of ["sound", "absent"]) assert.equal(await repository.replayConfirmed(confirmedPublication(id)), null);
    const contradicting = await repository.replayConfirmed(confirmedPublication("wrong"));
    assert.match(String(contradicting?.damage), /contradicts its confirmed start/u);
    assert.equal(contradicting?.held?.locator, "another");
    repository.refuse("wrong", contradicting?.damage);
    await assert.rejects(repository.getProcessRegistration("wrong"), /contradicts its confirmed start/u);
    assert.deepEqual((await repository.listNonclosed(10)).map(({ instance }) => instance.processInstanceId), ["sound"]);
    assert.deepEqual((await repository.listUnreadable()).map(({ processInstanceId }) => processInstanceId), ["wrong", "cut"]);

    database.exec("BEGIN EXCLUSIVE");
    await assert.rejects(repository.replayConfirmed(confirmedPublication("sound")), { code: "ERR_SQLITE_ERROR", errcode: 5 });
  } finally {
    database.close();
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("a mistake anywhere in the comparison with a confirmed start is told as one, and leaves the registration uncompared", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmedProcessInstance(confirmedPublication("hit"));
    let sound = 0;
    for (; ; sound += 1) {
      const found = await withMistakeAt("hit", async () => await repository.replayConfirmed(confirmedPublication("hit")), sound);
      if (found === null) break;
      assert.deepEqual(found, { damage: mistake, mayBeSound: true });
    }
    assert.ok(sound > 1, "the comparison was met too");
    // Nobody compared it, so it may contradict its start: it is held back until a start compares it, and not as damaged.
    repository.refuse("hit", mistake);
    assert.deepEqual([await repository.listNonclosed(10), await repository.listUnreadable()], [[], [{ processInstanceId: "hit", cause: mistake }]]);
    await assert.rejects(repository.getProcessRegistration("hit"), mistake);
  });
});

test("a mistake while one registration is decoded leaves it alone out of the list, and fails who asks for it", async () => {
  await withRepository(async (repository) => {
    for (const id of ["first", "hit", "last"]) await repository.recordConfirmedProcessInstance(confirmedPublication(id));
    await withMistakeAt("hit", async () => {
      assert.deepEqual((await repository.listNonclosed(2)).map(({ instance }) => instance.processInstanceId), ["first", "last"]);
      assert.deepEqual(await repository.listUnreadable(), [{ processInstanceId: "hit", cause: mistake }]);
      await assert.rejects(repository.getProcessRegistration("hit"), mistake);
    });
    assert.deepEqual(await repository.listUnreadable(), []);
  });
});

async function assertClosedAbsorbs(
  delayed: "active" | "indeterminate",
): Promise<void> {
  await withRepository(async (repository) => {
    const publication = confirmedPublication(delayed);
    await repository.recordConfirmedProcessInstance(publication);
    await repository.recordObservation(publication.instance.processInstanceId, "closed");
    await repository.recordObservation(publication.instance.processInstanceId, delayed);
    assert.equal((await repository.getProcessRegistration(publication.instance.processInstanceId))?.observation, "closed");
  });
}

async function withRepository(
  run: (repository: SqliteWorkRepository) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-work-registration-"));
  const repository = new SqliteWorkRepository(join(root, "work.sqlite"));
  try {
    await run(repository);
  } finally {
    await repository.close();
    await rm(root, { recursive: true, force: true });
  }
}

function confirmedPublication(processInstanceId: string) {
  return {
    instance: {
      processInstanceId,
      definition: {
        processId: "Registration_Process",
        version: 1,
        source: {
          kind: "bpmnSource" as const,
          id: "registration.bpmn",
          sha256: "a".repeat(64),
          byteLength: 42,
          declaredEncoding: null,
          decodedAs: "UTF-8" as const,
        },
        semanticProfile: "profile-1",
        startCapabilities: { messageStarts: [], timerStarts: [] },
        sourceOverlay: null,
      },
    },
    locator: `locator:${processInstanceId}`,
  };
}
