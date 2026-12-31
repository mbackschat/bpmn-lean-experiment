import { join } from "node:path";

import { SqliteAuditRepository, SqliteIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import {
  SqliteConfirmedProcessInstanceRepository, SqliteDefinitionRepository, SqliteDefinitionScheduleRepository, SqliteMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";
import { SqliteIncidentActionRepository } from "@bpmn-lean/platform-operate";
import { SqliteWorkRepository } from "@bpmn-lean/platform-work";

const makers: Readonly<Record<string, (file: string) => void | Promise<void>>> = {
  "definitions.sqlite": (file) => {
    for (const Store of [SqliteDefinitionRepository, SqliteConfirmedProcessInstanceRepository, SqliteDefinitionScheduleRepository, SqliteMessageStartPublicationRepository]) new Store(file).close();
  },
  "process-instances.sqlite": (file) => { new SqliteIncidentActionRepository(file).close(); },
  "work.sqlite": (file) => new SqliteWorkRepository(file).close(),
  "audit.sqlite": (file) => { new SqliteAuditRepository(file).close(); },
  "incident-audit.sqlite": (file) => { new SqliteIncidentAuditRepository(file).close(); },
};

/** The files of a local data directory, in the order in which a first start makes them. */
export const localStoreNames: readonly string[] = Object.keys(makers);

/** Makes local stores as a first start does, before anything is stored in them. */
export async function makeLocalStores(dataDirectory: string, names = localStoreNames): Promise<void> {
  for (const name of names) await makers[name]!(join(dataDirectory, name));
}
