import { useCallback, useEffect, useRef, useState } from "react";
import type { FormEvent } from "react";

import { decodeProcessInstanceSearchRequest } from "@bpmn-lean/platform-contracts";
import type {
  ListedInstanceBusinessKeys,
  ProcessInstanceSearchPage,
  ProcessInstanceSearchRequest,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, DataTable, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";

import type { ProcessInstanceSearchApi } from "./process-instance-search-api.ts";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { businessKeySearchHelpText, listedBusinessKeyLines, nothingFound, typedBusinessKey } from "./business-key-search.ts";
import type { ProcessExecutionApi } from "./process-execution-api.ts";
import type { OperatorAuditApi } from "./operator-audit-api.ts";
import {
  ProcessExecutionDetailLoadKind,
  ProcessExecutionDetailLoader,
  rereadDelay,
  ProcessInstanceExecutionDetailBoundary,
} from "./process-instance-execution-detail.tsx";
import type {
  ProcessExecutionDetailSelection,
  InstanceRelease,
} from "./process-instance-execution-detail.tsx";
import { releasedLabel } from "./process-stop-label.ts";
import styles from "./process-instance-search-panel.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import type { OperationsSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import { starterLine, startersOf } from "./instance-starter.ts";
import type { InstanceStarters } from "./instance-starter.ts";
import { LatestRequest } from "./latest-request.ts";
import { findProcessShowcase } from "./process-showcase-catalog.ts";
import { readAgainWhileSeen } from "./read-again.ts";
import { isRefusedReading } from "./refused-reading.ts";
import { WhyMissing } from "./why-missing.ts";

export type ProcessInstanceSearchPanelProps = Readonly<{
  api: ProcessInstanceSearchApi;
  definitionApi: Pick<DefinitionApiClient, "getCalledDefinition" | "getPresentation">;
  executionApi: ProcessExecutionApi;
  incidentApi: Pick<IncidentOperationsApi, "submitAction" | "listFailingInstances" | "getInstanceWaitingSteps">;
  operatorAuditApi: OperatorAuditApi;
  isActive: boolean;
  initialInstance?: PublicProcessInstanceIdentity;
  /** Whether the answer that led to `initialInstance` said that the platform found it in the engine. */
  initialFound?: boolean;
  navigation?: WorkspaceNavigation<OperationsSearch>;
  /** Leads to the form that sends a Message, with an instance. Absent for a person who may send it none. */
  onSendMessage?: (processInstanceId: string) => void;
}>;

/** Global search surface for confirmed Product 2 starts and their public identity only. */
export function ProcessInstanceSearchPanel({
  api,
  definitionApi,
  executionApi,
  incidentApi,
  operatorAuditApi,
  isActive,
  initialInstance,
  initialFound = false,
  navigation,
  onSendMessage,
}: ProcessInstanceSearchPanelProps) {
  const [processInstanceId, setProcessInstanceId] = useState("");
  const [processId, setProcessId] = useState("");
  const [version, setVersion] = useState("");
  const [sourceSha256, setSourceSha256] = useState("");
  const [businessKey, setBusinessKey] = useState("");
  /** Whether an answer has shown that the person may see business keys, which only the platform knows. */
  const [seesKeys, setSeesKeys] = useState(false);
  const [keys, setKeys] = useState<ReadonlyMap<string, ListedInstanceBusinessKeys>>(new Map());
  const [instances, setInstances] = useState<
    ReadonlyArray<PublicProcessInstanceIdentity>
  >([]);
  const [takenUp, setTakenUp] = useState<ReadonlySet<string>>(new Set());
  const [starters, setStarters] = useState<InstanceStarters>(new Map());
  const [released, setReleased] = useState<ReadonlyMap<string, InstanceRelease>>(new Map());
  const [activeRequest, setActiveRequest] = useState<
    ProcessInstanceSearchRequest | null
  >(null);
  const [nextCursor, setNextCursor] = useState<string | null>(null);
  const [unnamed, setUnnamed] = useState(0);
  const [searched, setSearched] = useState(false);
  const [busy, setBusy] = useState<"search" | "more" | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [detail, setDetail] = useState<ProcessExecutionDetailSelection>(null);
  const detailLoader = useRef(new ProcessExecutionDetailLoader());
  const shownDetail = useRef(detail);
  useEffect(() => { shownDetail.current = detail; });
  const returnFocusKey = useRef<string | null>(null);
  const restoreFocus = useRef(false);
  const rowRefs = useRef(new Map<string, HTMLButtonElement>());
  const collectionHeading = useRef<HTMLHeadingElement>(null);
  const consumedInitialInstance = useRef<PublicProcessInstanceIdentity | undefined>(undefined);
  const [lookupError, setLookupError] = useState<string | null>(null);
  const routed = navigation !== undefined;
  const routeInstance = navigation?.search.instance;
  const filterInstance = navigation?.search.filterInstance;
  const filterProcess = navigation?.search.process;
  const filterVersion = navigation?.search.version;
  const filterSource = navigation?.search.source;
  const filterBusinessKey = navigation?.search.key;
  const filterKey = JSON.stringify([filterInstance, filterProcess, filterVersion, filterSource, filterBusinessKey]);
  const previousFilterKey = useRef(filterKey);
  const collectionRequests = useRef(new LatestRequest());

  const noteMarks = useCallback((page: ProcessInstanceSearchPage): void => {
    // An answer without them is one to somebody who may not see them, or no longer.
    setStarters((known) => page.startedBy === undefined ? new Map() : new Map([...known, ...startersOf(page)]));
    if (page.released.length > 0) setReleased((known) => new Map([...known, ...page.released.map((release) => [release.processInstanceId, release] as const)]));
    if (page.takenUp.length > 0) setTakenUp((known) => new Set([...known, ...page.takenUp]));
  }, []);

  const noteKeys = useCallback(({ businessKeys }: ProcessInstanceSearchPage, listed: "all" | "more" | "none"): void => {
    if (businessKeys !== undefined) setSeesKeys(true);
    if (listed === "none") return;
    const added = (businessKeys ?? []).map((entry) => [entry.processInstanceId, entry] as const);
    setKeys((known) => new Map(listed === "more" ? [...known, ...added] : added));
  }, []);

  /** Tells why nothing came. What was listed before stays, unless the platform refuses it to this person. */
  const noteFailure = useCallback((cause: unknown): void => {
    setError(errorMessage(cause));
    if (!isRefusedReading(cause)) return;
    setSeesKeys(false);
    setInstances([]);
    setKeys(new Map());
    setStarters(new Map());
    setUnnamed(0);
    setActiveRequest(null);
    setNextCursor(null);
    setSearched(false);
  }, []);

  useEffect(() => {
    if (!isActive || seesKeys || routeInstance !== undefined) return;
    let current = true;
    // The answer says by a member of its own whether the person may see keys, and the form shows its field for one only then.
    api.search({ limit: 1 }).then((page) => { if (current) noteKeys(page, "none"); }, () => undefined);
    return () => { current = false; };
  }, [api, isActive, noteKeys, routeInstance, seesKeys]);

  const runSearch = useCallback(async (request: ProcessInstanceSearchRequest): Promise<void> => {
    const generation = collectionRequests.current.begin();
    setBusy("search");
    try {
      const page = await api.search(request);
      if (!collectionRequests.current.isCurrent(generation)) return;
      setError(null);
      setInstances(page.instances);
      noteMarks(page);
      noteKeys(page, "all");
      setUnnamed(page.unnamed ?? 0);
      setActiveRequest(request);
      setNextCursor(page.nextCursor);
      setSearched(true);
    } catch (cause: unknown) {
      if (collectionRequests.current.isCurrent(generation)) noteFailure(cause);
    } finally {
      if (collectionRequests.current.isCurrent(generation)) setBusy(null);
    }
  }, [api, noteFailure, noteKeys, noteMarks]);

  useEffect(() => {
    if (!isActive && !routed) detailLoader.current.clear(executionApi, setDetail);
  }, [executionApi, isActive, routed]);

  useEffect(() => {
    if (routed || !isActive || initialInstance === undefined || consumedInitialInstance.current === initialInstance) return;
    consumedInitialInstance.current = initialInstance;
    returnFocusKey.current = null;
    restoreFocus.current = false;
    void detailLoader.current.load(initialInstance, executionApi, setDetail);
  }, [executionApi, initialInstance, isActive, routed]);

  const initialId = initialInstance?.processInstanceId;
  useEffect(() => {
    if (!isActive || initialId === undefined) return;
    let current = true;
    // No list led to this instance, so no answer has told yet who started it.
    api.search({ processInstanceId: initialId, limit: 1 }).then((page) => { if (current) noteMarks(page); }, () => undefined);
    return () => { current = false; };
  }, [api, initialId, isActive, noteMarks]);

  useEffect(() => {
    if (!routed || !isActive) return;
    const shown = shownDetail.current;
    if (shown !== null && shown.kind !== ProcessExecutionDetailLoadKind.Pending
      && (shown.kind === ProcessExecutionDetailLoadKind.Current ? shown.instance : shown.requested).processInstanceId === routeInstance) {
      // The reader is back from another tab: the page stands, and with it a cancellation whose outcome is still open.
      void detailLoader.current.refresh(shown, executionApi, setDetail);
      return () => { detailLoader.current.invalidate(executionApi); };
    }
    let current = true;
    detailLoader.current.clear(executionApi, setDetail);
    setLookupError(null);
    if (routeInstance === undefined) return;
    void (async () => {
      try {
        let instance = initialInstance?.processInstanceId === routeInstance ? initialInstance : undefined;
        if (instance === undefined) {
          const page = await api.search({ processInstanceId: routeInstance, limit: 2 });
          if (!current) return;
          noteMarks(page);
          instance = page.instances.find((candidate) => candidate.processInstanceId === routeInstance);
        }
        if (instance === undefined) throw new Error("No matching public Process instance was found.");
        await detailLoader.current.load(instance, executionApi, setDetail);
      } catch (cause: unknown) {
        if (current) setLookupError(errorMessage(cause));
      }
    })();
    return () => {
      current = false;
      detailLoader.current.invalidate(executionApi);
    };
  }, [api, executionApi, initialInstance, isActive, noteMarks, routeInstance, routed]);

  useEffect(() => {
    if (!routed || !isActive || routeInstance !== undefined) return;
    const changed = previousFilterKey.current !== filterKey;
    previousFilterKey.current = filterKey;
    setProcessInstanceId(filterInstance ?? "");
    setProcessId(filterProcess ?? "");
    setVersion(filterVersion === undefined ? "" : String(filterVersion));
    setSourceSha256(filterSource ?? "");
    setBusinessKey(filterBusinessKey ?? "");
    if ([filterInstance, filterProcess, filterVersion, filterSource, filterBusinessKey].every((filter) => filter === undefined)) {
      setBusy(null);
      if (changed) void runSearch({ limit: 2 });
      return () => { collectionRequests.current.invalidate(); };
    }
    try {
      void runSearch(processInstanceSearchRequest({
        processInstanceId: filterInstance ?? "", processId: filterProcess ?? "",
        version: filterVersion === undefined ? "" : String(filterVersion), sourceSha256: filterSource ?? "", businessKey: filterBusinessKey ?? "",
      }));
    } catch (cause: unknown) {
      setError(errorMessage(cause));
    }
    return () => { collectionRequests.current.invalidate(); };
  }, [filterBusinessKey, filterInstance, filterKey, filterProcess, filterSource, filterVersion, isActive, routeInstance, routed, runSearch]);

  useEffect(() => {
    if (!isActive || detail === null || detail.kind === ProcessExecutionDetailLoadKind.Pending) return;
    const polled = detail.kind === ProcessExecutionDetailLoadKind.Current
      && (Object.hasOwn(detail.publication.current.state, "openMultiInstances")
        || findProcessShowcase(detail.instance.definition)?.showcase?.mode === "guided");
    const delay = rereadDelay(detail, polled);
    if (delay === null) return;
    // Nobody reads a page that is not seen. `delay` counts the failures already, and each reading gives another `detail`.
    return readAgainWhileSeen(document, delay, async () => { await detailLoader.current.refresh(detail, executionApi, setDetail); return true; });
  }, [detail, executionApi, isActive]);

  useEffect(() => () => {
    collectionRequests.current.invalidate();
    detailLoader.current.clear(executionApi, setDetail);
    consumedInitialInstance.current = undefined;
  }, [executionApi]);

  useEffect(() => {
    if (detail !== null || !restoreFocus.current || (routed && routeInstance !== undefined)) return;
    restoreFocus.current = false;
    const row = returnFocusKey.current === null
      ? undefined
      : rowRefs.current.get(returnFocusKey.current);
    requestAnimationFrame(() => { (row ?? collectionHeading.current)?.focus(); });
  }, [detail, routeInstance, routed]);

  function backToCollection(): void {
    restoreFocus.current = true;
    if (navigation !== undefined) {
      const { instance: _instance, view: _view, ...search } = navigation.search;
      navigation.navigate(search);
    }
    detailLoader.current.clear(executionApi, setDetail);
    setLookupError(null);
  }

  const detailInstance = detail !== null && detail.kind === ProcessExecutionDetailLoadKind.Current
    ? detail.instance : detail?.requested;
  if (routed && routeInstance !== undefined && detailInstance?.processInstanceId !== routeInstance) {
    return (
      <section className={styles.panel}>
        <h2>Process instance</h2>
        <Button everyPress variant={ButtonVariant.Secondary} onPress={backToCollection}>Back to Process instances</Button>
        {lookupError === null
          ? <p role="status">Finding the public Process instance…</p>
          : <p role="alert">Process instance unavailable. {lookupError}</p>}
      </section>
    );
  }

  if (detail !== null && (!routed || routeInstance !== undefined)) {
    return (
      <ProcessInstanceExecutionDetailBoundary
        api={executionApi}
        definitionApi={definitionApi}
        incidentApi={incidentApi}
        isActive={isActive}
        operatorAuditApi={operatorAuditApi}
        onBack={backToCollection}
        onReadAgain={(shown) => {
          if (shown.kind !== ProcessExecutionDetailLoadKind.Pending) void detailLoader.current.refresh(shown, executionApi, setDetail);
        }}
        state={detail}
        takenUp={detailInstance !== undefined
          && (takenUp.has(detailInstance.processInstanceId) || (initialFound && detailInstance.processInstanceId === initialInstance?.processInstanceId))}
        startedBy={detailInstance === undefined ? null : starterLine(starters, detailInstance.processInstanceId)}
        released={detailInstance === undefined ? null : released.get(detailInstance.processInstanceId) ?? null}
        {...(navigation === undefined ? {} : { navigation })}
        {...(onSendMessage === undefined ? {} : { onSendMessage })}
      />
    );
  }

  async function search(event: FormEvent<HTMLFormElement>): Promise<void> {
    event.preventDefault();
    // A field that is not shown is not searched by, although an address that somebody sent may have filled it.
    const typedKey = seesKeys ? businessKey : "";
    let request: ProcessInstanceSearchRequest;
    try {
      request = decodeProcessInstanceSearchRequest(processInstanceSearchRequest({ processInstanceId, processId, version, sourceSha256, businessKey: typedKey }));
    } catch (cause: unknown) {
      setError(errorMessage(cause));
      return;
    }
    if (navigation !== undefined) {
      const { filterInstance: _filterInstance, process: _process, version: _version, source: _source, key: _key, ...rest } = navigation.search;
      const changed = processInstanceId !== (filterInstance ?? "") || processId !== (filterProcess ?? "") ||
        version !== (filterVersion === undefined ? "" : String(filterVersion)) || sourceSha256 !== (filterSource ?? "") ||
        request.businessKey !== filterBusinessKey;
      navigation.navigate({
        ...rest,
        ...(request.processInstanceId === undefined ? {} : { filterInstance: request.processInstanceId }),
        ...(request.processId === undefined ? {} : { process: request.processId }),
        ...(request.version === undefined ? {} : { version: request.version }),
        ...(request.sourceSha256 === undefined ? {} : { source: request.sourceSha256 }),
        ...(request.businessKey === undefined ? {} : { key: request.businessKey }),
      });
      if (changed) return;
    }
    await runSearch(request);
  }

  async function loadMore(): Promise<void> {
    if (activeRequest === null || nextCursor === null) {
      return;
    }
    const generation = collectionRequests.current.begin();
    setBusy("more");
    try {
      const accumulatedIds = new Set(
        instances.map(({ processInstanceId: id }) => id),
      );
      const page = await api.loadMore(
        activeRequest,
        nextCursor,
        accumulatedIds,
      );
      if (!collectionRequests.current.isCurrent(generation)) return;
      setError(null);
      setInstances((current) => [...current, ...page.instances]);
      noteMarks(page);
      noteKeys(page, "more");
      setUnnamed((known) => known + (page.unnamed ?? 0));
      setNextCursor(page.nextCursor);
    } catch (cause: unknown) {
      if (collectionRequests.current.isCurrent(generation)) noteFailure(cause);
    } finally {
      if (collectionRequests.current.isCurrent(generation)) setBusy(null);
    }
  }

  return (
    <section
      className={styles.panel}
      aria-labelledby="process-instance-search-heading"
    >
      <div className={styles.heading}>
        <div>
          <p className={styles.eyebrow}>Find an instance</p>
          <h2 id="process-instance-search-heading" ref={collectionHeading} tabIndex={-1}>Process instances</h2>
          <p>Instances started through this app, including scheduled and message-triggered starts, and those the platform found in the engine after a restore.</p>
        </div>
      </div>

      <form
        data-only-shows
        className={styles.form}
        onSubmit={(event) => { void search(event); }}
      >
        <label>
          Process-instance ID
          <input
            name="processInstanceId"
            type="text"
            value={processInstanceId}
            onChange={(event) => { setProcessInstanceId(event.currentTarget.value); }}
          />
        </label>
        <label>
          Process ID
          <input
            name="processId"
            type="text"
            value={processId}
            onChange={(event) => { setProcessId(event.currentTarget.value); }}
          />
        </label>
        <label>
          Version
          <input
            name="version"
            type="number"
            min={1}
            step={1}
            value={version}
            onChange={(event) => { setVersion(event.currentTarget.value); }}
          />
        </label>
        <label>
          Source digest
          <input
            name="sourceSha256"
            type="text"
            minLength={64}
            maxLength={64}
            pattern="[0-9a-f]{64}"
            value={sourceSha256}
            onChange={(event) => { setSourceSha256(event.currentTarget.value); }}
          />
        </label>
        {seesKeys ? (
          <div className={styles.keyField}>
            <label>
              Business key
              <input
                name="businessKey"
                type="text"
                value={businessKey}
                aria-describedby="business-key-search-help"
                onChange={(event) => { setBusinessKey(event.currentTarget.value); }}
              />
            </label>
            <p id="business-key-search-help">{businessKeySearchHelpText}</p>
          </div>
        ) : null}
        <Button everyPress type="submit" isPending={busy !== null}>
          {busy === "search" ? "Searching…" : "Search"}
        </Button>
      </form>

      {error === null ? null : <p className={styles.error} role="alert">{error}</p>}
      <UnnamedInstances unnamed={unnamed} hasMore={nextCursor !== null} isFiltered={activeRequest !== null && [activeRequest.processId, activeRequest.version, activeRequest.sourceSha256].some((filter) => filter !== undefined)} />
      {searched && instances.length === 0 && unnamed === 0 ? (
        <NothingFound request={activeRequest ?? {}} />
      ) : (
        <ProcessInstanceSearchTable
          instances={instances}
          takenUp={takenUp}
          released={released}
          keys={keys}
          starters={starters}
          onOpen={(instance, row) => {
            returnFocusKey.current = instance.processInstanceId;
            rowRefs.current.set(instance.processInstanceId, row);
            if (navigation === undefined) void detailLoader.current.load(instance, executionApi, setDetail);
            else navigation.navigate({ ...navigation.search, instance: instance.processInstanceId, view: "overview" });
          }}
          registerRow={(processInstanceId, row) => {
            if (row === null) rowRefs.current.delete(processInstanceId);
            else rowRefs.current.set(processInstanceId, row);
          }}
        />
      )}
      {nextCursor === null ? null : (
        <Button everyPress
          className={styles.loadMore!}
          variant={ButtonVariant.Secondary}
          isPending={busy !== null}
          onPress={() => { void loadMore(); }}
        >
          {busy === "more" ? "Loading…" : "Load more"}
        </Button>
      )}
    </section>
  );
}

/** What the list lacks. A person looking for one of these must not take it for one that never was. Whether it matches a filter, nobody can say. */
export function UnnamedInstances({ unnamed, hasMore, isFiltered }: Readonly<{ unnamed: number; hasMore: boolean; isFiltered: boolean }>) {
  if (unnamed === 0) return null;
  const missing = isFiltered ? "may be missing" : unnamed === 1 ? "is missing" : "are missing";
  return (
    <p role="status">
      {hasMore ? "So far, " : ""}{unnamed === 1 ? `1 Process instance ${missing} here, because the platform cannot read its record.` : `${unnamed} Process instances ${missing} here, because the platform cannot read their records.`}
      {" "}The log of the platform server names {unnamed === 1 ? "it" : "them"}.
    </p>
  );
}

/** The place of an empty list. */
export function NothingFound({ request }: Readonly<{ request: ProcessInstanceSearchRequest }>) {
  const { sentences, reasons } = nothingFound(request);
  return (
    <div className={styles.empty}>
      {sentences.map((sentence) => <p key={sentence}>{sentence}</p>)}
      <WhyMissing reasons={reasons} />
    </div>
  );
}

export function ProcessInstanceSearchTable({
  instances,
  takenUp = new Set(),
  released = new Map(),
  keys = new Map(),
  starters = new Map(),
  onOpen = () => undefined,
  registerRow = () => undefined,
}: Readonly<{
  instances: ReadonlyArray<PublicProcessInstanceIdentity>;
  /** The IDs of those that the platform found in the engine. */
  takenUp?: ReadonlySet<string>;
  /** Those that an operator released, by their IDs. */
  released?: ReadonlyMap<string, InstanceRelease>;
  /** The business keys that the person may see, by the instances' IDs. */
  keys?: ReadonlyMap<string, ListedInstanceBusinessKeys>;
  /** Who started them, as far as the person may see it. */
  starters?: InstanceStarters;
  onOpen?: (instance: PublicProcessInstanceIdentity, row: HTMLButtonElement) => void;
  registerRow?: (processInstanceId: string, row: HTMLButtonElement | null) => void;
}>) {
  if (instances.length === 0) {
    return null;
  }
  return (
    <DataTable
      aria-label="Process instances"
      rows={instances}
      rowId={(instance) => instance.processInstanceId}
      responsiveMode={DataTableResponsiveMode.Cards}
      rowDetails={{ title: "Technical details", content: (instance) => <>
        <p>These identifiers help match this run to the exact process definition.</p>
        <dl className={styles.technical}>
          <dt>BPMN process ID</dt><dd><code>{instance.definition.processId}</code></dd>
          <dt>BPMN file</dt><dd>{instance.definition.source.id}</dd>
          <dt>File fingerprint (SHA-256)</dt><dd><code>{instance.definition.source.sha256}</code></dd>
          <dt>Execution profile</dt><dd><code>{instance.definition.semanticProfile}</code></dd>
        </dl>
      </> }}
      columns={[{
        id: "process", header: "Process", responsiveLabel: "Process",
        cell: (instance) => <strong>{findProcessShowcase(instance.definition)?.title ?? instance.definition.processId}</strong>,
      }, {
        id: "instance", header: "Instance ID", responsiveLabel: "Instance ID",
        cell: (instance) => <><code>{instance.processInstanceId}</code>{takenUp.has(instance.processInstanceId) ? <p>Found in the engine</p> : null}{released.has(instance.processInstanceId) ? <p>{releasedLabel}</p> : null}{[...listedBusinessKeyLines(keys.get(instance.processInstanceId)), starterLine(starters, instance.processInstanceId)].map((line) => line === null ? null : <p className={styles.businessKey} key={line}>{line}</p>)}</>,
      }, {
        id: "version", header: "Definition version", responsiveLabel: "Definition version",
        cell: (instance) => <span>{instance.definition.version}</span>,
      }, {
        id: "action", header: "Action", responsiveLabel: "Action",
        cell: (instance) => <Button everyPress
          variant={ButtonVariant.Secondary}
          ref={(row) => { registerRow(instance.processInstanceId, row); }}
          onPress={(event) => {
            const row = event.target;
            if (row instanceof HTMLButtonElement) onOpen(instance, row);
          }}
          aria-label={`View details ${instance.processInstanceId}`}
        >View details</Button>,
      }]}
    />
  );
}

/** Builds exact optional filters with the panel's fixed two-row pagination witness. */
export function processInstanceSearchRequest(fields: Readonly<{
  processInstanceId: string;
  processId: string;
  version: string;
  sourceSha256: string;
  businessKey?: string;
}>): ProcessInstanceSearchRequest {
  const businessKey = typedBusinessKey(fields.businessKey ?? "");
  return {
    limit: 2,
    ...(fields.processInstanceId === ""
      ? {}
      : { processInstanceId: fields.processInstanceId }),
    ...(fields.processId === "" ? {} : { processId: fields.processId }),
    ...(fields.version === "" ? {} : { version: Number(fields.version) }),
    ...(fields.sourceSha256 === "" ? {} : { sourceSha256: fields.sourceSha256 }),
    ...(businessKey === undefined ? {} : { businessKey }),
  };
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown platform failure";
}
