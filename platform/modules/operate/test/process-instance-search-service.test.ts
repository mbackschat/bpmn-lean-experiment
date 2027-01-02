import assert from "node:assert/strict";
import { test } from "node:test";

import {
  ProcessInstanceSearchService,
} from "@bpmn-lean/platform-operate";
import type {
  ProcessInstanceRepository,
  ProcessInstanceRepositoryQuery,
  FoundProcessInstance,
  HostedInstance,
  StoredBusinessKey,
  UnreadableProcessInstance,
} from "@bpmn-lean/platform-operate";
import { FailureDiagnosis, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type {
  DiagnosedFailure,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

test("records through the structural async publisher contract", async () => {
  const repository = new MemoryRepository();
  const service = new ProcessInstanceSearchService(repository, (failure) => assert.fail(failure), nobodyKnown);

  await service.recordConfirmedProcessInstance(publication(instance("instance-1", 1)));

  assert.equal(repository.rows.length, 1);
  assert.equal(repository.rows[0]?.instance.processInstanceId, "instance-1");
});

test("pages newest-first with an opaque stable insertion boundary", async () => {
  const repository = new MemoryRepository();
  const service = new ProcessInstanceSearchService(repository, (failure) => assert.fail(failure), nobodyKnown);
  await repository.recordConfirmed(publication(instance("oldest", 1)));
  await repository.recordConfirmed(publication(instance("middle", 2)));
  await repository.recordConfirmed(publication(instance("newest", 3)));

  const first = await service.searchProcessInstances({ limit: 2 });
  assert.deepEqual(
    first.instances.map(({ processInstanceId }) => processInstanceId),
    ["newest", "middle"],
  );
  assert.deepEqual([first.takenUp, first.released], [["middle"], [{ processInstanceId: "newest", releasedAt: "1970-01-02T00:00:00.000Z", lastReadAt: null }]]);
  assert.match(first.nextCursor ?? "", /^v1\.[A-Za-z0-9_-]+$/u);
  assert.notEqual(first.nextCursor, "2");
  if (first.nextCursor === null) {
    assert.fail("the first page must expose its older-row cursor");
  }

  await repository.recordConfirmed(publication(instance("inserted-between-pages", 4)));
  const second = await service.searchProcessInstances({
    cursor: first.nextCursor,
    limit: 2,
  });
  assert.deepEqual(
    second.instances.map(({ processInstanceId }) => processInstanceId),
    ["oldest"],
  );
  assert.deepEqual([second.takenUp, second.nextCursor], [[], null]);
  assert.deepEqual(second.released, [{ processInstanceId: "oldest", releasedAt: "1970-01-02T00:00:00.000Z", lastReadAt: "1970-01-01T00:00:00.000Z" }]);
});

test("applies exact filters and validates direct service input", async () => {
  const repository = new MemoryRepository();
  const service = new ProcessInstanceSearchService(repository, (failure) => assert.fail(failure), nobodyKnown);
  await repository.recordConfirmed(publication(instance("first", 1, "Alpha", "a".repeat(64))));
  await repository.recordConfirmed(publication(instance("second", 2, "Beta", "b".repeat(64))));
  await repository.recordConfirmed(publication(instance("third", 2, "Alpha", "b".repeat(64))));

  assert.deepEqual(
    (await service.searchProcessInstances({ processId: "Alpha" })).instances.map(
      ({ processInstanceId }) => processInstanceId,
    ),
    ["third", "first"],
  );
  assert.deepEqual(
    (await service.searchProcessInstances({
      processInstanceId: "second",
      processId: "Beta",
      version: 2,
      sourceSha256: "b".repeat(64),
    })).instances.map(({ processInstanceId }) => processInstanceId),
    ["second"],
  );
  await assert.rejects(
    () => service.searchProcessInstances({ limit: 101 }),
    /limit must be an integer from 1 through 100/u,
  );
  await assert.rejects(
    () => service.searchProcessInstances({ sourceSha256: "B".repeat(64) }),
    /lowercase SHA-256/u,
  );
  await assert.rejects(
    () => service.searchProcessInstances({ cursor: "v1.not-an-ordinal" }),
    /cursor/u,
  );
});

test("names business keys only where it is asked to, the instance's own and that of a called one which was searched for", async () => {
  const repository = new MemoryRepository();
  const service = new ProcessInstanceSearchService(repository, (failure) => assert.fail(failure), nobodyKnown);
  for (const [id, businessKey] of [["order", "4711"], ["without", undefined], ["other", "4712"]] as const) {
    await repository.recordConfirmed(publication(instance(id, 1)));
    if (businessKey !== undefined) repository.keys.push({ hostingProcessInstanceId: id, processInstanceId: id, processId: "Process_Search", businessKey });
  }
  for (const [hostingProcessInstanceId, processInstanceId] of [["other", "second"], ["other", "first"], ["order", "third"]] as const) {
    repository.keys.push({ hostingProcessInstanceId, processInstanceId, processId: "Items", businessKey: "4711" });
  }
  const failures: unknown[] = [];
  const keys = { reportUnread: (failure: unknown) => { failures.push(failure); } };

  assert.equal(Object.hasOwn(await service.searchProcessInstances({}), "businessKeys"), false);
  await assert.rejects(service.searchProcessInstances({ businessKey: "4711" }), TypeError);
  assert.deepEqual((await service.searchProcessInstances({}, keys)).businessKeys, [
    { processInstanceId: "other", businessKey: "4712" }, { processInstanceId: "order", businessKey: "4711" },
  ]);
  const found = await service.searchProcessInstances({ businessKey: "4711" }, keys);
  assert.deepEqual(found.instances.map(({ processInstanceId }) => processInstanceId), ["other", "order"]);
  assert.deepEqual(found.businessKeys, [
    { processInstanceId: "other", businessKey: "4712", called: { processId: "Items", businessKey: "4711" } },
    { processInstanceId: "order", businessKey: "4711" },
  ]);
  const none = await service.searchProcessInstances({ businessKey: "471" }, keys);
  assert.deepEqual([none.instances, none.businessKeys, failures], [[], [], []]);
});

test("a list of instances goes on without keys that cannot be read, and says so to who reads the failures", async () => {
  const repository = new MemoryRepository();
  const service = new ProcessInstanceSearchService(repository, (failure) => assert.fail(failure), nobodyKnown);
  await repository.recordConfirmed(publication(instance("order", 1)));
  const failures: unknown[] = [];
  const keys = { reportUnread: (failure: unknown) => { failures.push(failure); } };

  repository.damaged = 1;
  assert.deepEqual((await service.searchProcessInstances({}, keys)).businessKeys, []);
  assert.equal(failures.length, 1);
  repository.keysAway = true;
  const page = await service.searchProcessInstances({}, keys);
  assert.deepEqual([page.instances.length, Object.hasOwn(page, "businessKeys"), failures.length], [1, false, 2]);
});

test("a damaged row between two pages neither ends the paging nor comes twice, and each page counts its own", async () => {
  const repository = Object.assign(new MemoryRepository(), {
    search: async ({ beforeOrdinal = Infinity, limit }: ProcessInstanceRepositoryQuery, passOver?: (row: UnreadableProcessInstance) => void) =>
      [6, 5, 4, 3, 2, 1].filter((ordinal) => ordinal < beforeOrdinal).slice(0, limit).flatMap((ordinal) => {
        if (![5, 4, 3].includes(ordinal)) return [{ ordinal, instance: instance(`sound-${String(ordinal)}`, 1), takenUp: false, released: null }];
        const cause = new UndecodableValueError("cut");
        if (passOver === undefined) throw cause;
        passOver({ ordinal, processInstanceId: `damaged-${String(ordinal)}`, cause });
        return [];
      }),
  });
  const reported: DiagnosedFailure[] = [];
  const service = new ProcessInstanceSearchService(repository, (failure) => { reported.push(failure); }, nobodyKnown);
  const all = async (limit: number) => {
    const pages: unknown[] = [];
    for (let cursor: string | null | undefined; cursor !== null;) {
      const page = await service.searchProcessInstances({ limit, ...(cursor === undefined ? {} : { cursor }) });
      pages.push([page.instances.map(({ processInstanceId }) => processInstanceId), page.unnamed]);
      cursor = page.nextCursor;
    }
    return pages;
  };

  assert.deepEqual(await all(2), [[["sound-6"], 1], [[], 2], [["sound-2", "sound-1"], undefined]]);
  assert.deepEqual(await all(3), [[["sound-6"], 2], [["sound-2", "sound-1"], 1]]);
  assert.deepEqual(await all(6), [[["sound-6", "sound-2", "sound-1"], 3]]);
  // Each is named at every reading; the log tells it once (`createFailureReporter`).
  assert.deepEqual(reported.slice(0, 3).map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId]),
    ["damaged-5", "damaged-4", "damaged-3"].map((id) => [FailureDiagnosis.InstanceRecordDamaged, id]));
  // Whoever looks for exactly this one must not be told that there is none.
  await assert.rejects(service.searchProcessInstances({ processInstanceId: "damaged-4" }), /cut/u);
});

test("tells who started the listed instances only where it is asked to, and one that cannot be read counts as not known and is reported", async () => {
  const repository = new MemoryRepository();
  for (const id of ["by anna", "by a date", "before the update", "damaged", "on another page"]) await repository.recordConfirmed(publication(instance(id, 1)));
  const asked: string[][] = [];
  const cause = new UndecodableValueError("a starter of another kind");
  let isAway = false;
  const service = new ProcessInstanceSearchService(repository, (failure) => assert.fail(failure), { startersOf: async (ids, reportUnreadable) => {
    asked.push([...ids]);
    if (isAway) throw cause;
    if (ids.includes("damaged")) reportUnreadable(cause);
    return new Map([["by anna", "anna"], ["by a date", null]]);
  } });
  const failures: DiagnosedFailure[] = [];
  const shown = { reportUnread: (failure: DiagnosedFailure) => { failures.push(failure); } };

  for (const keys of [undefined, shown]) assert.equal(Object.hasOwn(await service.searchProcessInstances({}, keys), "startedBy"), false);
  assert.deepEqual(asked, [], "nobody reads the names for a person who may not see them");
  const { cursor } = { cursor: (await service.searchProcessInstances({ limit: 1 })).nextCursor! };
  const page = await service.searchProcessInstances({ cursor }, undefined, shown);
  assert.deepEqual(page.startedBy, [{ processInstanceId: "by a date", person: null }, { processInstanceId: "by anna", person: "anna" }]);
  assert.deepEqual(asked, [["damaged", "before the update", "by a date", "by anna"]]);
  assert.deepEqual(failures.map(({ diagnosis, cause: why }) => [diagnosis, why]), [[FailureDiagnosis.StartersUnreadable, cause]]);

  isAway = true;
  const without = await service.searchProcessInstances({}, undefined, shown);
  assert.deepEqual([without.instances.length, without.startedBy, failures.length], [5, [], 2], "the list goes on, and who started them is not known");
});

const nobodyKnown = { startersOf: async () => new Map<string, string | null>() };

class MemoryRepository implements ProcessInstanceRepository {
  readonly rows: Array<FoundProcessInstance & {
    locator: string;
    observation: "active" | "closed" | "indeterminate";
  }> = [];

  async recordConfirmed(candidate: Readonly<{
    instance: PublicProcessInstanceIdentity;
    locator: string;
  }>): Promise<number> {
    const ordinal = this.rows.length + 1;
    this.rows.push({
      ordinal,
      takenUp: candidate.instance.processInstanceId === "middle",
      released: ({ oldest: { recordedAtEpochMs: 86_400_000, lastReadAtEpochMs: 0 }, newest: { recordedAtEpochMs: 86_400_000, lastReadAtEpochMs: null } } as const)[candidate.instance.processInstanceId] ?? null,
      instance: structuredClone(candidate.instance),
      locator: candidate.locator,
      observation: "active",
    });
    return ordinal;
  }

  async takeUp(): Promise<void> {
    throw new Error("no test takes an instance up through the search");
  }

  readonly keys: StoredBusinessKey[] = [];
  damaged = 0;
  keysAway = false;

  async readBusinessKeys(instances: readonly HostedInstance[]) {
    if (this.keysAway) throw new Error("the keys are away");
    return {
      keys: this.keys.filter((key) => instances.some((asked) =>
        asked.hostingProcessInstanceId === key.hostingProcessInstanceId && asked.processInstanceId === key.processInstanceId)),
      damaged: this.damaged,
    };
  }

  async findCalledWithBusinessKey(hosts: readonly string[], businessKey: string) {
    return hosts.flatMap((host) => this.keys.filter((key) =>
      key.hostingProcessInstanceId === host && key.processInstanceId !== host && key.businessKey === businessKey).slice(0, 1));
  }

  async getRegistration(processInstanceId: string) {
    return structuredClone(this.rows.find(({ instance: value }) =>
      value.processInstanceId === processInstanceId
    ) ?? null);
  }

  async recordObservation(
    processInstanceId: string,
    observation: "active" | "closed" | "indeterminate",
  ): Promise<void> {
    const row = this.rows.find(({ instance: value }) =>
      value.processInstanceId === processInstanceId
    );
    if (row === undefined) throw new Error("unknown registration");
    row.observation = observation;
  }

  async search(
    query: ProcessInstanceRepositoryQuery,
  ): Promise<ReadonlyArray<FoundProcessInstance>> {
    return this.rows.toReversed().filter(({ ordinal, instance: candidate }) =>
      (query.beforeOrdinal === undefined || ordinal < query.beforeOrdinal) &&
      (query.processInstanceId === undefined ||
        candidate.processInstanceId === query.processInstanceId) &&
      (query.businessKey === undefined ||
        this.keys.some((key) => key.hostingProcessInstanceId === candidate.processInstanceId && key.businessKey === query.businessKey)) &&
      (query.processId === undefined ||
        candidate.definition.processId === query.processId) &&
      (query.version === undefined || candidate.definition.version === query.version) &&
      (query.sourceSha256 === undefined ||
        candidate.definition.source.sha256 === query.sourceSha256)
    ).slice(0, query.limit).map((row) => structuredClone(row));
  }
}

function publication(instanceValue: PublicProcessInstanceIdentity) {
  return {
    instance: instanceValue,
    locator: `bpmn-process-work-v1:${instanceValue.processInstanceId}`,
  };
}

function instance(
  processInstanceId: string,
  version: number,
  processId = "Process_Search",
  sha256 = "a".repeat(64),
): PublicProcessInstanceIdentity {
  return {
    processInstanceId,
    definition: {
      processId,
      version,
      source: {
        kind: "bpmnSource",
        id: `source-${version}`,
        sha256,
        byteLength: 21,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "search-profile",
      startCapabilities: {
        messageStarts: [],
        timerStarts: [],
      },
      sourceOverlay: null,
    },
  };
}
