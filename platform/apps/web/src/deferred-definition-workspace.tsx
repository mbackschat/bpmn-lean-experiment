import { Activity, useEffect, useMemo, useRef, useState } from "react";
import { Button } from "@bpmn-lean/platform-ui-kit";

import { decodeTimerStartWish } from "@bpmn-lean/platform-contracts";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { DefinitionApiClient } from "./definitions-api.ts";
import type { DefinitionDeploymentInput } from "./definitions-api.ts";
import { CorrelatedMessageApiClient } from "./correlated-message-api.ts";
import { DefinitionScheduleApiClient } from "./definition-schedule-api.ts";
import {
  DefinitionWorkspace,
} from "./definition-workspace.tsx";
import { MessageStartPublicationApiClient } from "./message-start-publication-api.ts";
import { ProcessShowcasePanel } from "./process-showcase-panel.tsx";
import type { DefinitionSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import styles from "./definition-workspace.module.css";
import type { OperatorRight } from "./signed-in-person.ts";
import { useListedDefinitions } from "./use-listed-definitions.ts";

export type DeferredDefinitionWorkspaceProps = Readonly<{
  navigation?: WorkspaceNavigation<DefinitionSearch>;
  origin: string;
  operator: OperatorRight;
  /** `found` tells that the start was answered from an instance that the platform found in the engine. */
  onOpenInstance?: (instance: PublicProcessInstanceIdentity, found: boolean) => void;
}>;

export function DeferredDefinitionWorkspace({
  origin,
  navigation,
  operator,
  onOpenInstance,
}: DeferredDefinitionWorkspaceProps) {
  const api = useMemo(() => new DefinitionApiClient(origin), [origin]);
  const correlatedMessageApi = useMemo(
    () => new CorrelatedMessageApiClient(origin),
    [origin],
  );
  const messageStartPublicationApi = useMemo(
    () => new MessageStartPublicationApiClient(origin),
    [origin],
  );
  const scheduleApi = useMemo(() => new DefinitionScheduleApiClient(origin), [origin]);
  const [localCatalog, setLocalCatalog] = useState(false);
  const showCatalog = navigation === undefined ? localCatalog : navigation.search.view === "showcases";
  const listed = useListedDefinitions(api, navigation, !showCatalog, operator.askAgain);
  const navigationRef = useRef(navigation);
  navigationRef.current = navigation;
  const setShowCatalog = (show: boolean) => {
    if (navigation === undefined) setLocalCatalog(show);
    else {
      const { view, model, ...search } = navigation.search;
      navigation.navigate(show ? { ...search, view: "showcases" } : search);
    }
  };
  const exploreButton = useRef<HTMLButtonElement>(null);
  const workspace = useRef<HTMLDivElement>(null);
  const returnFocus = useRef<"explore" | "start" | null>(null);

  useEffect(() => {
    if (showCatalog || returnFocus.current === null) return;
    const target = returnFocus.current === "explore" ? exploreButton.current
      : workspace.current?.querySelector<HTMLElement>("#start-heading");
    if (target === null || target === undefined) return;
    returnFocus.current = null;
    target.focus();
  }, [showCatalog, listed.selected, listed.loading]);

  return <>
    {showCatalog ? (
    <ProcessShowcasePanel
      api={api}
      operator={operator}
      definitions={listed.definitions}
      {...(navigation === undefined ? {} : { navigation })}
      onBack={() => { returnFocus.current = "explore"; setShowCatalog(false); void listed.refresh(); }}
      onPrepared={async (definition) => {
        if (!await listed.refresh(definition)) throw new Error("The prepared definition could not be loaded. Return to Definitions and refresh.");
        returnFocus.current = "start";
        if (navigationRef.current === undefined) setLocalCatalog(false);
        else navigationRef.current.navigate({ process: definition.processId, version: definition.version, tab: "start" });
      }}
    />
    ) : null}
    <Activity mode={showCatalog ? "hidden" : "visible"}>
    <div ref={workspace} className={styles.catalogWorkspace}>
    <Button everyPress ref={exploreButton} onPress={() => { listed.stopReading(); setShowCatalog(true); }}>Explore process showcases</Button>
    <DefinitionWorkspace
      api={api}
      operator={operator}
      {...(navigation === undefined ? {} : { navigation })}
      correlatedMessageApi={correlatedMessageApi}
      definitions={listed.definitions}
      deployment={listed.deployment}
      timerChoice={listed.timerChoice}
      error={listed.error}
      loading={listed.loading}
      notReadSinceMs={listed.notReadSinceMs}
      oldSinceMs={listed.oldSinceMs}
      messageStartPublicationApi={messageStartPublicationApi}
      onDeploy={(event) => {
        event.preventDefault();
        const form = new FormData(event.currentTarget);
        return listed.deploy(() => readDefinitionDeploymentInput(form));
      }}
      onOpenDefinition={listed.openDefinition}
      {...(onOpenInstance === undefined ? {} : { onOpenInstance })}
      onSelectVersion={listed.selectVersion}
      scheduleApi={scheduleApi}
      selected={listed.selected}
      versions={listed.versions}
      pendingVersions={listed.pendingVersions}
      unnamedDefinitions={listed.unnamedDefinitions}
      unnamedVersions={listed.unnamedVersions}
    />
    </div>
    </Activity>
  </>;
}

/** Captures literal form selection before file reads; filenames select no overlay identity. */
export async function readDefinitionDeploymentInput(form: FormData): Promise<DefinitionDeploymentInput> {
  const source = form.get("source");
  const semanticProfile = form.get("semanticProfile");
  const overlay = form.get("sourceOverlay");
  const id = form.get("sourceOverlayId");
  const sha256 = form.get("sourceOverlaySha256");
  if (!(source instanceof File) || source.size === 0) throw new TypeError("Choose a nonempty BPMN XML file.");
  if (typeof semanticProfile !== "string" || semanticProfile.length === 0) throw new TypeError("Enter the exact semantic profile ID.");
  const sourceId = source.name;
  const restored = form.get("asVersion");
  const asVersion = typeof restored === "string" && restored !== "" ? { asVersion: Number(restored) } : {};
  const wish = form.get("timerStart");
  const timerStart = wish === null || wish === "" ? {} : { timerStart: decodeTimerStartWish(wish, "The choice for the timer") };
  // A file field without a choice submits one file without a name.
  const chosen = form.getAll("decisionFiles").filter((file) => file instanceof File && (file.name.length > 0 || file.size > 0)) as File[];
  if (chosen.some(({ size }) => size === 0)) throw new TypeError("Choose nonempty DMN files.");
  const hasOverlay = overlay instanceof File && (overlay.name.length > 0 || overlay.size > 0);
  if (!hasOverlay && (id === null || id === "") && (sha256 === null || sha256 === "")) {
    return { bytes: new Uint8Array(await source.arrayBuffer()), sourceId, semanticProfile, ...asVersion, ...timerStart, ...await decisionFilesOf(chosen) };
  }
  if (!hasOverlay || !(overlay instanceof File) || typeof id !== "string" || id.length === 0 || typeof sha256 !== "string" || sha256.length === 0) {
    throw new TypeError("Supply the source overlay file, ID and SHA-256 together.");
  }
  if (overlay.size === 0 || overlay.size > 65_536) throw new TypeError("Choose a nonempty source overlay file of at most 65536 bytes.");
  if (!id.isWellFormed() || Array.from(id).length > 256) throw new TypeError("Source overlay ID must contain 1–256 well-formed Unicode characters.");
  if (!/^[0-9a-f]{64}$/u.test(sha256)) throw new TypeError("Source overlay SHA-256 must contain exactly 64 lowercase hexadecimal characters.");
  const [bytes, overlayBytes] = await Promise.all([source.arrayBuffer(), overlay.arrayBuffer()]);
  return {
    bytes: new Uint8Array(bytes), sourceId, semanticProfile, ...asVersion, ...timerStart,
    sourceOverlay: { id, sha256, bytes: new Uint8Array(overlayBytes) },
    ...await decisionFilesOf(chosen),
  };
}

async function decisionFilesOf(chosen: readonly File[]): Promise<Pick<DefinitionDeploymentInput, "decisionFiles">> {
  if (chosen.length === 0) return {};
  return { decisionFiles: await Promise.all(chosen.map(async (file) => ({ name: file.name, bytes: new Uint8Array(await file.arrayBuffer()) }))) };
}
