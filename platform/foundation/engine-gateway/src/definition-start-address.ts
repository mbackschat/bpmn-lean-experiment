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
 * stored row and the same Workflow ID. It has the layout of a UUID, version 8 (RFC 9562, §5.8), because people read it and
 * pass it on: 122 bits of a SHA-256 digest. No other producer names an instance so: the names from a Message start, a Timer
 * start and a Call begin with a text of their own.
 */
export function definitionStartProcessInstanceId({ processId, version, startId }: DefinitionStartPublicReference): string {
  for (const [name, value] of Object.entries({ processId, startId })) {
    if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
      throw new TypeError(`${name} must be nonempty well-formed Unicode`);
    }
  }
  if (!Number.isSafeInteger(version) || version <= 0) throw new TypeError("version must be a positive safe integer");
  const bytes = createHash("sha256").update(JSON.stringify([processInstanceDomain, processId, version, startId]), "utf8").digest().subarray(0, 16);
  bytes.writeUInt8((bytes.readUInt8(6) & 0x0f) | 0x80, 6);
  bytes.writeUInt8((bytes.readUInt8(8) & 0x3f) | 0x80, 8);
  return bytes.toString("hex").replace(/^(.{8})(.{4})(.{4})(.{4})(.{12})$/u, "$1-$2-$3-$4-$5");
}
