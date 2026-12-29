const definitionsBasePath = "/api/v1/definitions";

/** Public collection endpoint for deployment and definition listing. */
export function definitionsCollectionPath(): string {
  return definitionsBasePath;
}

/** Public endpoint listing every version of one BPMN process identifier. */
export function definitionVersionsPath(processId: string): string {
  return `${definitionProcessPath(processId)}/versions`;
}

/** Public endpoint returning the exact admitted source bytes for one version. */
export function definitionVersionSourcePath(
  processId: string,
  version: number,
): string {
  return `${definitionVersionPath(processId, version)}/source`;
}

/** Public endpoint returning the resolved diagram presentation for one exact version. */
export function definitionVersionPresentationPath(
  processId: string,
  version: number,
): string {
  return `${definitionVersionPath(processId, version)}/presentation`;
}

/** Public endpoint returning what the engine accepted of one exact version and does not execute. */
export function definitionNoticesPath(processId: string, version: number): string {
  return `${definitionVersionPath(processId, version)}/notices`;
}

/**
 * Public endpoint of one start of one exact definition version, under the identity `startId` that its caller chose. It must
 * be unique among all starts that the engine's population ever got for this process and version number, and not only among
 * those in the platform's database, also after data was lost or restored. `.` and `..` name no start, since a URL drops them.
 */
export function definitionVersionStartPath(
  processId: string,
  version: number,
  startId: string,
): string {
  if (startId.length === 0) {
    throw new TypeError("startId must not be empty");
  }
  if (!startId.isWellFormed()) {
    throw new TypeError("startId must contain well-formed Unicode");
  }
  return `${definitionVersionPath(processId, version)}/starts/${encodeURIComponent(startId)}`;
}

function definitionProcessPath(processId: string): string {
  if (typeof processId !== "string" || processId.length === 0) {
    throw new TypeError("processId must not be empty");
  }
  if (!processId.isWellFormed()) {
    throw new TypeError("processId must contain well-formed Unicode");
  }
  return `${definitionsBasePath}/${encodeURIComponent(processId)}`;
}

export function definitionVersionPath(processId: string, version: number): string {
  if (!Number.isSafeInteger(version) || version <= 0) {
    throw new RangeError("version must be a positive safe integer");
  }
  return `${definitionVersionsPath(processId)}/${version}`;
}
