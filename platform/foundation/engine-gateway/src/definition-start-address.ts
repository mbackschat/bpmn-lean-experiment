import { createHash } from "node:crypto";

const processInstanceDomain = "bpmn-platform-start-instance";

/** A start as its caller names it: `startId` is the caller's own, unique within one definition version. */
export type DefinitionStartPublicReference = Readonly<{
  processId: string;
  version: number;
  startId: string;
}>;

/**
 * The semantic process-instance identity of one start. A repeat of the start derives the same identity, and so the same
 * stored row and the same Workflow ID. The prefix keeps it apart from every other producer's instance identities.
 */
export function definitionStartProcessInstanceId({ processId, version, startId }: DefinitionStartPublicReference): string {
  for (const [name, value] of Object.entries({ processId, startId })) {
    if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
      throw new TypeError(`${name} must be nonempty well-formed Unicode`);
    }
  }
  if (!Number.isSafeInteger(version) || version <= 0) throw new TypeError("version must be a positive safe integer");
  const digest = createHash("sha256").update(JSON.stringify([processInstanceDomain, processId, version, startId]), "utf8").digest("hex");
  return `${processInstanceDomain}-sha256:${digest}`;
}
