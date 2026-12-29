import type { LostDefinitionVersionsResponse } from "@bpmn-lean/platform-contracts";
import { useEffect, useState } from "react";

import type { DefinitionApiClient } from "./definitions-api";

const listed = (items: readonly (string | number)[]): string => new Intl.ListFormat("en").format(items.map(String));

/** Asks for the lost versions each time the form opens: what somebody restores leaves the list. */
export function LostVersionsQuestion({ api, disabled }: Readonly<{ api: DefinitionApiClient; disabled: boolean }>) {
  const [lost, setLost] = useState<LostDefinitionVersionsResponse | "unknown" | null>(null);
  useEffect(() => {
    let left = false;
    api.listLostVersions().then((answer) => { if (!left) setLost(answer); }, () => { if (!left) setLost("unknown"); });
    return () => { left = true; };
  }, [api]);
  if (lost === null) return <p>Asking the engine for lost versions…</p>;
  if (lost === "unknown") {
    return <p role="status">The engine did not say whether it has versions that this platform lost. A deployment asks it again and stores nothing without an answer.</p>;
  }
  return <LostVersions lost={lost} disabled={disabled} />;
}

export function LostVersions({ lost: { versions, unreadableDeployments }, disabled }: Readonly<{ lost: LostDefinitionVersionsResponse; disabled: boolean }>) {
  return (
    <>
      {versions.length === 0 ? null : (
        <>
          <div role="status">
            <p>The engine has versions that this platform lost, probably because its database was restored from a backup. Their instances go on, but the platform cannot show them.</p>
            <ul>
              {versions.map(({ processId, version, deployment, current, sourceSha256, semanticProfile, sourceOverlayId, decisionFiles }) => (
                <li key={deployment}>
                  Version {version} of {processId}{current ? ", the current one" : ""}: the file with the checksum <code>{sourceSha256}</code>, profile {semanticProfile}
                  {sourceOverlayId === null ? "" : `, source overlay ${sourceOverlayId}`}
                  {decisionFiles.length === 0 ? null : <>, {decisionFiles.length === 1 ? "a DMN file" : `${String(decisionFiles.length)} DMN files`} with the checksum{decisionFiles.length === 1 ? "" : "s"} <code>{listed(decisionFiles)}</code></>}
                </li>
              ))}
            </ul>
            <p>A new version of such a process replaces the current one, and what the current one had scheduled ends and does not come back.</p>
          </div>
          <label>
            Store the file as
            <select name="asVersion" disabled={disabled} defaultValue="">
              <option value="">A new version</option>
              {versions.map(({ processId, version, deployment }) => <option key={deployment} value={version}>Restore as version {version} of {processId}</option>)}
            </select>
          </label>
          <p>Restoring shows the version and its instances here again. It does not make the file the current version: the engine goes on with the one it has. The version with the highest number of its process also comes back without this choice, by its file alone.</p>
        </>
      )}
      {unreadableDeployments.length === 0 ? null : (
        <p role="status">
          The engine has {unreadableDeployments.length === 1 ? "one more deployment" : `${String(unreadableDeployments.length)} more deployments`} whose process and version nobody can read, under
          the number{unreadableDeployments.length === 1 ? "" : "s"} {listed(unreadableDeployments)}. If this platform lost {unreadableDeployments.length === 1 ? "it" : "one of them"}, a new version can get the number that it had.
        </p>
      )}
    </>
  );
}
