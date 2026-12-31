import assert from "node:assert/strict";
import { test } from "node:test";

import type {
  ProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";

import { mistake, withMistakeAt } from "../../../../contracts/test/support/mistaken-decoder.ts";

export type ProcessRepositoryContractFixture = Readonly<{
  repository: ProcessInstanceRepository;
  dispose: () => Promise<void>;
}>;

export function processPublication(
  processInstanceId: string,
  processId = "Process_Operate",
) {
  return {
    instance: {
      processInstanceId,
      definition: {
        processId,
        version: 1,
        source: {
          kind: "bpmnSource",
          id: `source-${processId}`,
          sha256: "a".repeat(64),
          byteLength: 7,
          declaredEncoding: null,
          decodedAs: "UTF-8",
        },
        semanticProfile: "profile-operate-postgresql",
        startCapabilities: { messageStarts: [], timerStarts: [] },
        sourceOverlay: null,
      },
    },
    locator: `locator:${processInstanceId}`,
  } as const;
}

export function registerProcessInstanceRepositoryContract(
  label: string,
  create: () => Promise<ProcessRepositoryContractFixture>,
): void {
  test(`${label} marks an instance that was taken up for good, closed where its chain has ended, and no other`, async () => {
    const fixture = await create();
    try {
      const { repository } = fixture;
      const [runs, ended, own, itself] = ["runs \u0000", "ended", "own", "by itself"].map((id) => processPublication(id));
      await repository.recordConfirmed(own!);
      for (const _ of [1, 2]) await repository.takeUp(itself!, true, false);
      for (const _ of [1, 2]) {
        await repository.takeUp(runs!, false, true);
        await repository.takeUp(ended!, true, true);
      }
      await repository.recordConfirmed(runs!);
      await assert.rejects(repository.takeUp({ ...runs!, locator: "changed" }, false, true), { name: "ProcessInstanceIdentityIntegrityError" });
      assert.deepEqual((await repository.search({ limit: 10 })).map(({ instance, takenUp }) => [instance.processInstanceId, takenUp]),
        [["ended", true], ["runs \u0000", true], ["by itself", false], ["own", false]]);
      assert.deepEqual((await repository.listNonclosed(10)).map(({ instance }) => instance.processInstanceId), ["own", "runs \u0000"]);
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} preserves exact retries, conflicts, filters, and stable pages`, async () => {
    const fixture = await create();
    try {
      const first = processPublication("instance-\u00001", "Process_\u0000A");
      const second = processPublication("instance-2", "Process_B");
      const caller = structuredClone(first);
      const recording = fixture.repository.recordConfirmed(caller);
      Object.assign(caller.instance, { processInstanceId: "mutated-after-call" });
      const firstOrdinal = await recording;
      assert.equal(
        await fixture.repository.recordConfirmed(first),
        firstOrdinal,
      );
      const secondOrdinal = await fixture.repository.recordConfirmed(second);
      assert.ok(secondOrdinal > firstOrdinal);
      await assert.rejects(
        fixture.repository.recordConfirmed({ ...first, locator: "changed" }),
        { name: "ProcessInstanceIdentityIntegrityError" },
      );
      assert.deepEqual(
        (await fixture.repository.search({ processId: "Process_\u0000A", limit: 10 }))
          .map(({ instance }) => instance.processInstanceId),
        ["instance-\u00001"],
      );
      assert.deepEqual(
        (await fixture.repository.search({
          beforeOrdinal: secondOrdinal,
          limit: 1,
        })).map(({ ordinal }) => ordinal),
        [firstOrdinal],
      );
      const retained = await fixture.repository.getRegistration("instance-\u00001");
      assert.equal(retained?.locator, first.locator);
      if (retained !== null) {
        Object.assign(retained.instance.definition.source, { id: "mutated-result" });
      }
      assert.equal(
        (await fixture.repository.getRegistration("instance-\u00001"))?.instance
          .definition.source.id,
        first.instance.definition.source.id,
      );
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} passes over one instance alone at a mistake in the program, and fails who asks for it`, async () => {
    const { repository, dispose } = await create();
    try {
      for (const id of ["first", "hit", "last"]) await repository.recordConfirmed(processPublication(id));
      await withMistakeAt("hit", async () => {
        const passedOver: unknown[] = [];
        const found = await repository.search({ limit: 10 }, ({ processInstanceId, cause }) => { passedOver.push([processInstanceId, cause]); });
        assert.deepEqual([found.map(({ instance }) => instance.processInstanceId), passedOver], [["last", "first"], [["hit", mistake]]]);
        await assert.rejects(repository.search({ processInstanceId: "hit", limit: 1 }), mistake);
      });
    } finally {
      await dispose();
    }
  });

  test(`${label} keeps closed observation absorbing and population cuts bounded`, async () => {
    const fixture = await create();
    try {
      const publication = processPublication("closed-instance");
      await fixture.repository.recordConfirmed(publication);
      await fixture.repository.recordObservation("closed-instance", "closed");
      await fixture.repository.recordObservation("closed-instance", "active");
      await fixture.repository.recordObservation("closed-instance", "indeterminate");
      assert.equal(
        (await fixture.repository.getRegistration("closed-instance"))?.observation,
        "closed",
      );
      assert.deepEqual(await fixture.repository.listNonclosed(1), []);
      for (const id of ["open-1", "open-2", "open-3"]) await fixture.repository.recordConfirmed(processPublication(id));
      const [first] = await fixture.repository.listNonclosed(1);
      assert.deepEqual((await fixture.repository.listNonclosed(5, first)).map(({ instance }) => instance.processInstanceId), ["open-2", "open-3"]);
      await assert.rejects(
        fixture.repository.recordObservation("unknown-instance", "active"),
        { name: "ProcessInstanceIdentityIntegrityError" },
      );
    } finally {
      await fixture.dispose();
    }
  });
}
