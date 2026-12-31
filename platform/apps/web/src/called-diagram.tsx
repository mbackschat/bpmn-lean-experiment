import type { DeployedDefinitionVersion, PublicCalledProcess } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { useCallback, useEffect, useState } from "react";

import { DefinitionDiagram } from "./definition-diagram.tsx";
import type { DefinitionDiagramHighlight } from "./definition-diagram.tsx";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { usePagePart } from "./page-part.ts";
import type { PartView } from "./page-part.ts";

type CalledDiagramProps = Readonly<{
  api: Pick<DefinitionApiClient, "getCalledDefinition" | "getPresentation">;
  hosting: DeployedDefinitionVersion;
  called: PublicCalledProcess;
  highlight: DefinitionDiagramHighlight;
  onMissingElementIds?: (elementIds: readonly string[]) => void;
}>;

/** The diagram of the file that brought `called` into the program of `hosting`, and words alone where the platform does not have that file. */
export function CalledDiagram(props: CalledDiagramProps) {
  const { hosting, called } = props;
  return <KeyedCalledDiagram key={JSON.stringify([hosting.processId, hosting.version, called.processId, called.version, called.sourceSha256])} {...props} />;
}

function KeyedCalledDiagram(props: CalledDiagramProps) {
  const { api } = props;
  // The key above holds one question, and a later reading of the same instance is no reason to ask it again.
  const [{ hosting, called }] = useState(props);
  const { view, load } = usePagePart(useCallback(async () => ({ file: await api.getCalledDefinition(hosting, called) }), [api, hosting, called]));
  useEffect(() => { void load(); }, [load]);
  return <CalledDiagramView {...props} view={view} onReadAgain={() => { void load(); }} />;
}

export function CalledDiagramView({ api, called, highlight, onMissingElementIds, view, onReadAgain }: Omit<CalledDiagramProps, "hosting"> & Readonly<{
  view: PartView<Readonly<{ file: DeployedDefinitionVersion | null }>>;
  onReadAgain: () => void;
}>) {
  const name = <><code>{called.processId}</code>, version {called.version}</>;
  if (view === null) return <p role="status">Looking for the file of the called process {name}…</p>;
  if (view === "unknown") {
    return (
      <>
        <p role="status">Which file the called process {name} came with could not be read, so no diagram is shown.</p>
        <Button variant={ButtonVariant.Secondary} onPress={onReadAgain}>Look for the file again</Button>
      </>
    );
  }
  const { file } = view;
  if (file === null) {
    return <p role="status">The platform does not have the file of the called process {name}, so no diagram is shown. Once that file is deployed here again, its diagram is shown.</p>;
  }
  return (
    <>
      <p>
        The called process {name}, has a file of its own, whose diagram this is.
        {file.processId === called.processId && file.version === called.version ? null
          : <> The file is listed under Definitions as <code>{file.processId}</code>, version {file.version}.</>}
      </p>
      <DefinitionDiagram api={api} definition={file} highlight={highlight} {...(onMissingElementIds === undefined ? {} : { onMissingElementIds })} />
    </>
  );
}
