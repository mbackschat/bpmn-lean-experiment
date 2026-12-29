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
 * Missing, corrupt, mismatched, or element-incomplete catalogs fail closed. So does a task of a called process: the
 * hosting instance's catalog describes the caller's tasks alone, and a called process of another file may use the same
 * element id for a task of its own.
 */
export async function readBoundHumanTaskDefinition(
  reader: HumanTaskCatalogReader,
  instance: PublicProcessInstanceIdentity,
  { processInstanceId, elementId }: PublicWorkTaskId,
): Promise<BoundHumanTaskDefinitionV1 | null> {
  if (processInstanceId !== instance.processInstanceId) return null;
  const catalogIdentity = catalogIdentityFor(instance);
  return readBoundHumanTaskDefinitionByIdentity(reader, catalogIdentity, elementId);
}

export async function readBoundHumanTaskDefinitionByIdentity(
  reader: HumanTaskCatalogReader,
  catalogIdentity: HumanTaskCatalogBindingIdentityV1,
  elementId: string,
): Promise<BoundHumanTaskDefinitionV1 | null> {
  let catalog: HumanTaskCatalogV1;
  try {
    const candidate = await reader.readHumanTaskCatalog(catalogIdentity);
    if (candidate === null) return null;
    catalog = decodeHumanTaskCatalogV1(structuredClone(candidate));
  } catch {
    return null;
  }
  if (
    catalog.processId !== catalogIdentity.processId ||
    catalog.sourceSha256 !== catalogIdentity.sourceSha256 ||
    catalog.semanticProfile !== catalogIdentity.semanticProfile
  ) {
    return null;
  }
  const taskDefinition = catalog.tasks.find((task) => task.elementId === elementId);
  return taskDefinition === undefined
    ? null
    : { catalogIdentity, taskDefinition };
}
