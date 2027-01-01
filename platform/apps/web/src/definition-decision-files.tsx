import { definitionDecisionFilePath } from "@bpmn-lean/platform-contracts";
import type { DefinitionDecisionFilesResponse, DeployedDefinitionVersion, PublicDecision } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { useEffect, useState } from "react";

import type { DefinitionApiClient } from "./definitions-api.ts";
import styles from "./definition-decision-files.module.css";

type Reading = Readonly<{ answer: DefinitionDecisionFilesResponse } | { error: string }> | null;

/** The DMN files a version was deployed with. A version without any shows nothing, as do its first moments. */
export function DefinitionDecisionFiles({ api, definition }: Readonly<{
  api: Pick<DefinitionApiClient, "listDecisionFiles">;
  definition: DeployedDefinitionVersion;
}>) {
  const [reading, setReading] = useState<Reading>(null);
  const [attempt, setAttempt] = useState(0);
  useEffect(() => {
    let current = true;
    setReading(null);
    void api.listDecisionFiles(definition).then(
      (answer) => { if (current) setReading({ answer }); },
      (cause: unknown) => { if (current) setReading({ error: cause instanceof Error ? cause.message : "Unknown platform failure" }); },
    );
    return () => { current = false; };
  }, [api, attempt, definition]);

  if (reading === null) return null;
  if ("error" in reading) {
    return (
      <section className={styles.panel} aria-label="Decision tables">
        <p className={styles.error} role="alert">The decision tables of this version could not be read: {reading.error}</p>
        <Button everyPress variant={ButtonVariant.Secondary} onPress={() => setAttempt((count) => count + 1)}>Read decision tables again</Button>
      </section>
    );
  }
  return <DecisionFileList answer={reading.answer} />;
}

export function DecisionFileList({ answer: { processId, version, files } }: Readonly<{ answer: DefinitionDecisionFilesResponse }>) {
  if (files.length === 0) return null;
  return (
    <section className={styles.panel} aria-labelledby="decision-files-heading">
      <h2 id="decision-files-heading">Decision tables</h2>
      <p>This version always uses these files. To change a table, deploy the process again with the changed file: that makes a new version, and running instances keep theirs.</p>
      <ul className={styles.files}>
        {files.map((file) => (
          <li key={file.name}>
            <a href={definitionDecisionFilePath(processId, version, file.name)} download={file.name}>{file.name}</a>
            <dl>
              <div>
                <dt>Decision IDs</dt>
                {file.decisions.map((decision) => <dd key={decision.id}><code>{decision.id}</code><Elsewhere decision={decision} /></dd>)}
              </div>
              <div><dt>SHA-256</dt><dd><code>{file.sha256}</code></dd></div>
            </dl>
          </li>
        ))}
      </ul>
    </section>
  );
}

/** Every process keeps its own copy of a decision, so the same ID may answer differently in another one. */
function Elsewhere({ decision: { elsewhere } }: Readonly<{ decision: PublicDecision }>) {
  if (elsewhere.length === 0) return null;
  return (
    <p className={styles.elsewhere}>
      The newest version of {elsewhere.length === 1 ? "another process" : `${String(elsewhere.length)} other processes`} has this decision in a different file:{" "}
      {elsewhere.map(({ processId, version }, index) => <span key={processId}>{index === 0 ? null : "; "}<code>{processId}</code>, version {version}</span>)}.
    </p>
  );
}
