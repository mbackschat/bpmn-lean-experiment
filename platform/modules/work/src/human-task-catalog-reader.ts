import {
  decodeHumanTaskCatalogV1,
} from "@bpmn-lean/platform-contracts";
import type {
  HumanTaskCatalogBindingIdentityV1,
  HumanTaskCatalogV1,
  HumanTaskDefinitionV1,
  PublicProcessInstanceIdentity,
  PublicWorkTaskId,
} from "@bpmn-lean/platform-contracts";

/** Narrow Product 2 port for one immutable source-bound catalog. */
export interface HumanTaskCatalogReader {
  readHumanTaskCatalog(
    identity: HumanTaskCatalogBindingIdentityV1,
  ): Promise<HumanTaskCatalogV1 | null>;
}

export type BoundHumanTaskDefinitionV1 = Readonly<{
  catalogIdentity: HumanTaskCatalogBindingIdentityV1;
  taskDefinition: HumanTaskDefinitionV1;
}>;

export function catalogIdentityFor(
  instance: PublicProcessInstanceIdentity,
): HumanTaskCatalogBindingIdentityV1 {
  return {
    processId: instance.definition.processId,
    version: instance.definition.version,
    sourceSha256: instance.definition.source.sha256,
    semanticProfile: instance.definition.semanticProfile,
  };
}

/**
 * The form of a task for a list, which one unreadable catalog must not keep back: `null` stands for that too, so whoever
 * opens the task reads its form again (`readBoundHumanTaskDefinitionByIdentity`). `null` also for a task of a called
 * process: the hosting instance's catalog describes the caller's tasks alone, and a called process of another file may use
 * the same element id for a task of its own.
 */
export async function readListedHumanTaskDefinition(
  reader: HumanTaskCatalogReader,
  instance: PublicProcessInstanceIdentity,
  { processInstanceId, elementId }: PublicWorkTaskId,
): Promise<BoundHumanTaskDefinitionV1 | null> {
  if (processInstanceId !== instance.processInstanceId) return null;
  return await readBoundHumanTaskDefinitionByIdentity(reader, catalogIdentityFor(instance), elementId).catch(() => null);
}

/** `null` only where the version has no catalog or its catalog no such task; throws where the catalog cannot be read or is another version's. */
export async function readBoundHumanTaskDefinitionByIdentity(
  reader: HumanTaskCatalogReader,
  catalogIdentity: HumanTaskCatalogBindingIdentityV1,
  elementId: string,
): Promise<BoundHumanTaskDefinitionV1 | null> {
  const candidate = await reader.readHumanTaskCatalog(catalogIdentity);
  if (candidate === null) return null;
  const catalog = decodeHumanTaskCatalogV1(structuredClone(candidate));
  if (
    catalog.processId !== catalogIdentity.processId ||
    catalog.sourceSha256 !== catalogIdentity.sourceSha256 ||
    catalog.semanticProfile !== catalogIdentity.semanticProfile
  ) {
    throw new Error("the stored form catalog belongs to another definition version");
  }
  const taskDefinition = catalog.tasks.find((task) => task.elementId === elementId);
  return taskDefinition === undefined
    ? null
    : { catalogIdentity, taskDefinition };
}
