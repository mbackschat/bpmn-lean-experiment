import {
  decodeHumanTaskCatalogV1,
} from "@bpmn-lean/platform-contracts";
import type {
  HumanTaskCatalogBindingIdentityV1,
  HumanTaskCatalogV1,
  HumanTaskDefinitionV1,
  PublicProcessInstanceIdentity,
  PublicCalledProcess,
  PublicWorkTask,
} from "@bpmn-lean/platform-contracts";

/** Narrow Product 2 port for immutable source-bound catalogs. */
export interface HumanTaskCatalogReader {
  readHumanTaskCatalog(
    identity: HumanTaskCatalogBindingIdentityV1,
  ): Promise<HumanTaskCatalogV1 | null>;
  /** The stored version of the file that brought `called` into the program of `hosting`, `null` where the platform does not have it. */
  readCalledDefinition(
    hosting: Readonly<{ processId: string; version: number }>,
    called: PublicCalledProcess,
  ): Promise<HumanTaskCatalogBindingIdentityV1 | null>;
}

export type BoundHumanTaskDefinitionV1 = Readonly<{
  catalogIdentity: HumanTaskCatalogBindingIdentityV1;
  taskDefinition: HumanTaskDefinitionV1;
}>;

function catalogIdentityFor(
  instance: PublicProcessInstanceIdentity,
): HumanTaskCatalogBindingIdentityV1 {
  return {
    processId: instance.definition.processId,
    version: instance.definition.version,
    sourceSha256: instance.definition.source.sha256,
    semanticProfile: instance.definition.semanticProfile,
  };
}

type TaskOfInstance = Pick<PublicWorkTask["task"], "id" | "calledProcess">;

/**
 * The stored version whose file has the element of `task`: the instance's own one, or for a task of a called process the one that the
 * engine names with it. `null` for a version that the platform does not have, and for a called process of the caller's own file, of
 * which the caller's catalog tells nothing. The caller's file may use the same element id for a task of its own.
 */
export async function definitionOfTask(
  reader: Pick<HumanTaskCatalogReader, "readCalledDefinition">,
  instance: PublicProcessInstanceIdentity,
  { id, calledProcess }: TaskOfInstance,
): Promise<HumanTaskCatalogBindingIdentityV1 | null> {
  if (id.processInstanceId === instance.processInstanceId) return catalogIdentityFor(instance);
  const { processId, version } = instance.definition;
  return calledProcess === undefined ? null : await reader.readCalledDefinition({ processId, version }, calledProcess);
}

/** The form of a task; throws where nobody can tell now whether it has one. */
export async function readHumanTaskDefinition(
  reader: HumanTaskCatalogReader,
  instance: PublicProcessInstanceIdentity,
  task: TaskOfInstance,
): Promise<BoundHumanTaskDefinitionV1 | null> {
  const definition = await definitionOfTask(reader, instance, task);
  return definition === null ? null : await readBoundHumanTaskDefinitionByIdentity(reader, definition, task.id.elementId);
}

/**
 * The form of a task for a list, which one unreadable catalog must not keep back: `null` stands for that too, so whoever
 * opens the task reads its form again (`readHumanTaskDefinition`).
 */
export async function readListedHumanTaskDefinition(
  reader: HumanTaskCatalogReader,
  instance: PublicProcessInstanceIdentity,
  task: TaskOfInstance,
): Promise<BoundHumanTaskDefinitionV1 | null> {
  return await readHumanTaskDefinition(reader, instance, task).catch(() => null);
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
