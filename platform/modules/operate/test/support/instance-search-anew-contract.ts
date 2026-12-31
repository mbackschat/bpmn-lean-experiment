/** The statement that the backup guide prints under "Beginning the search for instances anew", run on a search with a row that nobody can read. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import { InstanceSearchService } from "@bpmn-lean/platform-operate";
import type { InstanceSearchRepository } from "@bpmn-lean/platform-operate";

import { guide, printedBlocks } from "../../../../../scripts/backup-guide-commands.ts";
import { knownEngine } from "./engine-population-repository-contract.ts";
import { orderVersion } from "./instance-search-repository-contract.ts";

/** Where a store keeps the name of an instance: in the row and once more in an index of the table, of which a failing disk can hit one alone. */
export type DamagedPlace = "index" | "table" | "index and table";

export type SearchedStore = Readonly<{
  repository: InstanceSearchRepository;
  /** Runs one statement in the words of the guide, which are those of PostgreSQL. */
  run(statement: string): Promise<void>;
  /** Changes the first byte of the name of an instance that was found to one of no text. */
  damage?(processInstanceId: string, place: DamagedPlace): Promise<void>;
  close(): Promise<void>;
}>;

/** `places` are those that `damage` of this store can change. */
export function registerSearchAnewContract(name: string, open: () => Promise<SearchedStore>, places: readonly DamagedPlace[] = []): void {
  for (const place of [null, ...places]) test(`${name}: a search begun anew takes up the instance whose ${place === null ? "row could not be read" : `name is damaged in its ${place}`}, finds the others again and takes up none twice`, async () => {
    const { repository, run, damage, close } = await open();
    try {
      const { nowEpochMs } = await repository.read();
      const day = 86_400_000;
      /** The instances of the engine by the version they run, of which the platform has those in `versions`. */
      const running = new Map([["known", 4], ["cut", 5], ["waits", 5], ["of a version nobody has", 6]]);
      const versions = new Set([4, 5]);
      const [recorded, takenUp, damaged, listedFrom] = [new Set(["known"]), [] as string[], [] as DiagnosedFailure[], [] as (number | null)[]];
      const service = new InstanceSearchService({
        repository, reportDamaged: (failure) => { damaged.push(failure); },
        population: { known: async () => knownEngine, look: async () => ({ look: "same", bound: true, known: knownEngine, failure: null }) },
        engine: {
          instancesSince: async (since, _page, _sendBefore, isShort = false) => {
            if (!isShort) listedFrom.push(since);
            const instances = [...running].map(([processInstanceId, version]) => ({ processInstanceId, startedAtEpochMs: nowEpochMs - day, definition: orderVersion(version), deploymentId: null }));
            return { instances: instances.filter(({ startedAtEpochMs }) => since === null || startedAtEpochMs >= since), foreign: 0, next: null };
          },
          instanceStart: async () => ({ status: "committed", directIntent: null, ended: false }),
          deployedVersion: async () => null,
        },
        recordedInstances: async (ids) => ({ recorded: new Set(ids.filter((id) => recorded.has(id))), open: new Set() }),
        version: async (processId, version) => !versions.has(version) ? null : {
          registration: "registered",
          definition: { processId, version, source: { sha256: "5f".repeat(32) }, semanticProfile: "cibseven-2.2.0", sourceOverlay: null } as DeployedDefinitionVersion,
        },
        deployments: { known: async () => null, of: async () => ({ versions: new Map(), failure: null }), unregistered: async () => null },
        takeUp: async ({ instance }) => {
          takenUp.push(instance.processInstanceId);
          recorded.add(instance.processInstanceId);
          return true;
        },
      });
      const round = async () => { while ((await service.step(Date.now() + 60_000)).again); };
      const told = async () => {
        const { looking, versions: missing } = await service.tell();
        return [looking, missing.map(({ version, instances }) => [version, instances])];
      };
      await service.step(Date.now() + 60_000);
      if (place === null) await run("UPDATE bpmn_platform.operate_unrecorded_instances SET definition_json = '{' WHERE process_instance_id = convert_to('cut', 'UTF8')");
      else await damage!("cut", place);
      // A name that a row and its index do not share ends each round with an error of the database.
      await round().catch((error: unknown) => { if (place === null) throw error; });
      if (place === null) assert.deepEqual([takenUp, await service.hasUnrecorded()], [["waits"], true]);
      if (place === null) assert.deepEqual([...new Set(damaged.map(({ diagnosis, processInstanceId }) => `${String(diagnosis === FailureDiagnosis.InstanceSearchDamaged)} ${String(processInstanceId)}`))], ["true cut"]);

      const [anew, ...others] = await printedBlocks(guide, "Beginning the search for instances anew", "sql");
      assert.equal(others.length, 0);
      await run(anew!);
      assert.deepEqual(await told(), [true, []], "the page Incidents says that the platform is still looking");
      damaged.length = 0;
      listedFrom.length = 0;
      await service.step(Date.now() + 60_000);
      assert.equal(await service.hasUnrecorded(), true, "the task list says so as well once the first is found");
      await round();
      assert.deepEqual([listedFrom[0], takenUp.toSorted(), damaged], [null, ["cut", "waits"], []]);
      assert.deepEqual(await told(), [false, [[6, 1]]]);
    } finally {
      await close();
    }
  });
}
