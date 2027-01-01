import type {
  ResolvedBpmnDiagramPresentation,
} from "@bpmn-lean/platform-contracts";

export type DefinitionPresentationDownloadPort = Readonly<{
  createObjectUrl(blob: Blob): string;
  click(objectUrl: string, fileName: string): void;
  revokeObjectUrl(objectUrl: string): void;
}>;

const browserDownloadPort: DefinitionPresentationDownloadPort = {
  createObjectUrl: (blob) => URL.createObjectURL(blob),
  click(objectUrl, fileName) {
    const link = document.createElement("a");
    link.href = objectUrl;
    link.download = fileName;
    document.body.append(link);
    link.click();
    link.remove();
  },
  revokeObjectUrl: (objectUrl) => URL.revokeObjectURL(objectUrl),
};

/** Has the browser save `file`, which has arrived whole, under `fileName`. */
export function saveFile(file: Blob, fileName: string, port: DefinitionPresentationDownloadPort = browserDownloadPort): void {
  const objectUrl = port.createObjectUrl(file);
  try {
    port.click(objectUrl, fileName);
  } finally {
    port.revokeObjectUrl(objectUrl);
  }
}

/** Downloads the verified resolved presentation, never source bytes or a raw DI sidecar. */
export function downloadDefinitionPresentation(
  presentation: ResolvedBpmnDiagramPresentation,
  port: DefinitionPresentationDownloadPort = browserDownloadPort,
): void {
  const bytes = new TextEncoder().encode(presentation.presentationBpmnXml);
  saveFile(new Blob([bytes], { type: "application/bpmn+xml" }), presentationFileName(presentation), port);
}

function presentationFileName(
  presentation: ResolvedBpmnDiagramPresentation,
): string {
  const portableProcessId = presentation.definition.processId
    .replace(/[^A-Za-z0-9._-]+/gu, "-")
    .slice(0, 80)
    .replace(/^[._-]+|[._-]+$/gu, "");
  const baseName = portableProcessId.length === 0 ? "process" : portableProcessId;
  return `${baseName}-v${presentation.definition.version}-diagrammed.bpmn`;
}
