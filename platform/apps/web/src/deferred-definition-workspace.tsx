import { Activity, useCallback, useEffect, useMemo, useRef, useState } from "react";
import type { FormEvent } from "react";
import { Button } from "@bpmn-lean/platform-ui-kit";

import { DefinitionDeployStatus, PublicApiErrorCode, decodeTimerStartWish } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionDeployResult,
  DefinitionVersionListResponse,
  DeployedDefinitionVersion,
  PublicProcessInstanceIdentity,
  TimerStartWish,
} from "@bpmn-lean/platform-contracts";

import { DefinitionApiClient, DefinitionApiError } from "./definitions-api.ts";
import type { DefinitionDeploymentInput } from "./definitions-api.ts";
import { CorrelatedMessageApiClient } from "./correlated-message-api.ts";
import { DefinitionScheduleApiClient } from "./definition-schedule-api.ts";
import {
  DefinitionWorkspace,
} from "./definition-workspace.tsx";
import { MessageStartPublicationApiClient } from "./message-start-publication-api.ts";
import { ProcessShowcasePanel } from "./process-showcase-panel.tsx";
import { LatestRequest } from "./latest-request.ts";
import { adviseUnlessRefused, lookBeforeDeployingAgain } from "./definition-submission-advice.ts";
import type { DefinitionSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import styles from "./definition-workspace.module.css";

export type DeferredDefinitionWorkspaceProps = Readonly<{
  navigation?: WorkspaceNavigation<DefinitionSearch>;
  origin: string;
  /** `found` tells that the start was answered from an instance that the platform found in the engine. */
  onOpenInstance?: (instance: PublicProcessInstanceIdentity, found: boolean) => void;
}>;

export function DeferredDefinitionWorkspace({
  origin,
  navigation,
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
  const [definitions, setDefinitions] = useState<ReadonlyArray<DeployedDefinitionVersion>>([]);
  const [{ versions, pending }, setListed] = useState<Pick<DefinitionVersionListResponse, "versions" | "pending">>({ versions: [] });
  const showVersions = useCallback((listed: ReadonlyArray<DeployedDefinitionVersion>, waiting: ReadonlyArray<number> = []) => { setListed({ versions: listed, pending: waiting }); }, []);
  const [selected, setSelected] = useState<DeployedDefinitionVersion | null>(null);
  const [deployment, setDeployment] = useState<DefinitionDeployResult | null>(null);
  const [timerChoice, setTimerChoice] = useState<TimerStartWish | null>(null);
  const [loading, setLoading] = useState(true);
  const [error, setError] = useState<string | null>(null);
  const [localCatalog, setLocalCatalog] = useState(false);
  const showCatalog = navigation === undefined ? localCatalog : navigation.search.view === "showcases";
  const navigationRef = useRef(navigation);
  navigationRef.current = navigation;
  const setShowCatalog = (show: boolean) => {
    if (navigation === undefined) setLocalCatalog(show);
    else {
      const { view, model, ...search } = navigation.search;
      navigation.navigate(show ? { ...search, view: "showcases" } : search);
    }
  };
  const routeProcess = navigation?.search.process;
  const routeVersion = navigation?.search.version;
  const requests = useRef(new LatestRequest());
  const selectedDefinition = useRef<DeployedDefinitionVersion | null>(null);
  const exploreButton = useRef<HTMLButtonElement>(null);
  const workspace = useRef<HTMLDivElement>(null);
  const returnFocus = useRef<"explore" | "start" | null>(null);

  const selectDefinition = useCallback((definition: DeployedDefinitionVersion | null) => {
    selectedDefinition.current = definition;
    setSelected(definition);
  }, []);

  const openDefinition = useCallback(async (definition: DeployedDefinitionVersion) => {
    if (navigationRef.current !== undefined) {
      const { process, version } = navigationRef.current.search;
      // The refresh effect observes these keys; unchanged keys retain their current loader.
      if (process !== definition.processId || version !== definition.version) {
        requests.current.invalidate();
        selectDefinition(null);
        showVersions([]);
      }
      navigationRef.current.navigate({ process: definition.processId, version: definition.version });
      return;
    }
    const generation = requests.current.begin();
    setError(null);
    setLoading(true);
    selectDefinition(definition);
    showVersions([definition]);
    try {
      const response = await api.listVersions(definition.processId);
      if (!requests.current.isCurrent(generation)) return;
      showVersions(response.versions, response.pending);
      selectDefinition(response.versions.at(-1) ?? definition);
    } catch (cause: unknown) {
      if (requests.current.isCurrent(generation)) setError(errorMessage(cause));
    } finally {
      if (requests.current.isCurrent(generation)) setLoading(false);
    }
  }, [api, selectDefinition, showVersions]);

  const refresh = useCallback(async (preferred?: DeployedDefinitionVersion) => {
    const generation = requests.current.begin();
    setLoading(true);
    setError(null);
    try {
      const response = await api.listDefinitions();
      if (!requests.current.isCurrent(generation)) return false;
      setDefinitions(response.definitions);
      const route = navigationRef.current;
      const exact = preferred ?? (route === undefined ? selectedDefinition.current : null);
      const requested = route?.search.process;
      const next = exact ?? (requested === undefined ? response.definitions[0] : response.definitions.find((entry) => entry.processId === requested));
      if (requested !== undefined && next === undefined) throw new Error("Definition unavailable. This process is not in the published definition list.");
      if (next === undefined) {
        showVersions([]);
        selectDefinition(null);
      } else {
        const response = await api.listVersions(next.processId);
        if (!requests.current.isCurrent(generation)) return false;
        showVersions(response.versions, response.pending);
        const version = preferred?.version ?? route?.search.version;
        const resolved = version === undefined ? exact ?? response.versions.at(-1) ?? next : response.versions.find((entry) => entry.version === version);
        if (resolved === undefined) throw new Error("Definition version unavailable. Choose a retained version.");
        selectDefinition(resolved);
        if (route !== undefined && (route.search.process !== resolved.processId || route.search.version !== resolved.version)) {
          route.navigate({ ...route.search, process: resolved.processId, version: resolved.version }, true);
        }
      }
      return true;
    } catch (cause: unknown) {
      if (requests.current.isCurrent(generation)) { selectDefinition(null); showVersions([]); setError(errorMessage(cause)); }
      return false;
    } finally {
      if (requests.current.isCurrent(generation)) setLoading(false);
    }
  }, [api, selectDefinition, showVersions]);

  useEffect(() => {
    void refresh();
    return () => requests.current.invalidate();
  }, [refresh, routeProcess, routeVersion]);
  useEffect(() => {
    if (showCatalog || returnFocus.current === null) return;
    const target = returnFocus.current === "explore" ? exploreButton.current
      : workspace.current?.querySelector<HTMLElement>("#start-heading");
    if (target === null || target === undefined) return;
    returnFocus.current = null;
    target.focus();
  }, [showCatalog, selected, loading]);

  async function deploy(event: FormEvent<HTMLFormElement>): Promise<boolean> {
    event.preventDefault();
    const form = new FormData(event.currentTarget);
    const generation = requests.current.begin();
    setLoading(true);
    setError(null);
    setDeployment(null);
    try {
      const input = await readDefinitionDeploymentInput(form);
      const result = await adviseUnlessRefused(lookBeforeDeployingAgain, false, api.deploy(input));
      if (!requests.current.isCurrent(generation)) return false;
      setDeployment(result);
      setTimerChoice(input.timerStart ?? null);
      switch (result.status) {
        case DefinitionDeployStatus.Deployed:
          return await refresh(result.definition);
        case DefinitionDeployStatus.Rejected:
          return false;
        default:
          return assertNever(result);
      }
    } catch (cause: unknown) {
      if (!requests.current.isCurrent(generation)) return false;
      // The version is stored, so the form closes over it: nothing of it is to be sent again.
      const stored = cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.VersionPending && await refresh();
      setError(errorMessage(cause));
      return stored;
    } finally {
      if (requests.current.isCurrent(generation)) setLoading(false);
    }
  }
  return <>
    {showCatalog ? (
    <ProcessShowcasePanel
      api={api}
      definitions={definitions}
      {...(navigation === undefined ? {} : { navigation })}
      onBack={() => { returnFocus.current = "explore"; setShowCatalog(false); void refresh(); }}
      onPrepared={async (definition) => {
        if (!await refresh(definition)) throw new Error("The prepared definition could not be loaded. Return to Definitions and refresh.");
        returnFocus.current = "start";
        if (navigationRef.current === undefined) setLocalCatalog(false);
        else navigationRef.current.navigate({ process: definition.processId, version: definition.version, tab: "start" });
      }}
    />
    ) : null}
    <Activity mode={showCatalog ? "hidden" : "visible"}>
    <div ref={workspace} className={styles.catalogWorkspace}>
    <Button ref={exploreButton} onPress={() => { requests.current.invalidate(); setLoading(false); setShowCatalog(true); }}>Explore process showcases</Button>
    <DefinitionWorkspace
      api={api}
      {...(navigation === undefined ? {} : { navigation })}
      correlatedMessageApi={correlatedMessageApi}
      definitions={definitions}
      deployment={deployment}
      timerChoice={timerChoice}
      error={error}
      loading={loading}
      messageStartPublicationApi={messageStartPublicationApi}
      onDeploy={deploy}
      onOpenDefinition={openDefinition}
      {...(onOpenInstance === undefined ? {} : { onOpenInstance })}
      onSelectVersion={(definition) => {
        if (navigation !== undefined) navigation.navigate({ ...navigation.search, process: definition.processId, version: definition.version });
        else {
          requests.current.invalidate();
          setLoading(false);
          selectDefinition(definition);
        }
      }}
      scheduleApi={scheduleApi}
      selected={navigation !== undefined && selected !== null && (
        (routeProcess !== undefined && selected.processId !== routeProcess) ||
        (routeVersion !== undefined && selected.version !== routeVersion)
      ) ? null : selected}
      versions={versions}
      pendingVersions={pending ?? []}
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

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown platform failure";
}

function assertNever(value: never): never {
  throw new Error(`unexpected definition result: ${String(value)}`);
}
