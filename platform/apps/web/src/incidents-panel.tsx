import { createRef, useCallback, useEffect, useRef, useState } from "react";
import type { RefObject } from "react";

import type { PublicAgedReadings, PublicIncident, PublicIncidentSnapshot, PublicListedHeldStep, PublicUnreadInstances, PublicUnsupportedIncident, PublicUntakenSteps, PublicWaitingSteps } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import {
  IncidentDetailLoader,
  IncidentDetailLoadBoundary,
  IncidentDetailLoadKind,
} from "./incident-detail-load.tsx";
import type { IncidentDetailSelection } from "./incident-detail-load.tsx";
import { FailingInstancesSection, tellsFailingInstance, useFailingInstances } from "./failing-instances.tsx";
import { FailedSignalsSection, tellsSignal } from "./failed-signals.tsx";
import type { FailingInstancesView } from "./failing-instances.tsx";
import { EnginePopulationSection, tellsForeignEngine, useEnginePopulation } from "./engine-population.tsx";
import type { EnginePopulationView } from "./engine-population.tsx";
import { InstanceSearchSection, tellsUnrecordedInstance, useInstanceSearch } from "./instance-search.tsx";
import type { InstanceSearchView } from "./instance-search.tsx";
import { HistoryLossesSection, mayLoseSteps, useHistoryLosses } from "./history-losses.tsx";
import type { HistoryLossesView } from "./history-losses.tsx";
import { HistoryDeletionSection } from "./history-deletion.tsx";
import { useHistoryDeletion, useHistoryDeletionChanges } from "./use-history-deletion.ts";
import type { HistoryDeletionChanges, HistoryDeletionView } from "./use-history-deletion.ts";
import { UnknownInstancesSection, tellsUnknownInstance, useInstanceReleases, useUnknownInstances } from "./unknown-instances.tsx";
import type { InstanceReleases, UnknownInstancesView } from "./unknown-instances.tsx";
import { FindEntries } from "./find-entries.tsx";
import { HeldSteps, useHeldStepReleases } from "./held-steps.tsx";
import { incidentSearchResult } from "./operations-search.ts";
import type { SearchResult } from "./list-search.ts";
import { OmittedEntries } from "./partial-lists.tsx";
import { WhyMissing } from "./why-missing.ts";
import { RefreshNote } from "./refresh-note.tsx";
import { isRefusedReading } from "./refused-reading.ts";
import type { HeldStepReleases } from "./held-steps.tsx";
import { StandingEngineSection, tellsStandingEngine } from "./standing-engine.tsx";
import { NoUnansweredMessages, UnansweredMessagesSection, tellsUnansweredMessage } from "./unanswered-messages.tsx";
import { CutSignalsSection, WaitingRoomSection, scarceWaitingRoom } from "./engine-limits.tsx";
import { StoppedInstancesSection } from "./stopped-instances.tsx";
import { useStoppedInstances } from "./use-stopped-instances.ts";
import type { OlderStoppedInstances, StoppedInstancesView } from "./use-stopped-instances.ts";
import { LatestRequest } from "./latest-request.ts";
import { IncidentCollection } from "./incident-collection.tsx";
import { incidentKey, namedIncidentOf } from "./incident-key.ts";
import type { NamedIncident } from "./incident-key.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import type { DefinitionApiClient } from "./definitions-api.ts";
import styles from "./incidents-panel.module.css";
import { readAgainWhileFresh, useOldSince } from "./answer-age.ts";
import type { AnswerAge, Aging } from "./answer-age.ts";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";
import { AgedReadings, awaitsReadings, CheckedInstances, LostRecords, NewInstances, NotReadAgain, OldReading, UnreadInstances } from "./unread-instances.tsx";
import { UnsupportedIncidents } from "./unsupported-incidents.tsx";
import { UntakenStepsSection } from "./untaken-steps.tsx";
import { WaitingStepsSection } from "./waiting-steps.tsx";
import type { OperationsSearch, WorkspaceNavigation } from "./navigation/route-search.ts";

export type IncidentsPanelProps = Readonly<{
  api: IncidentOperationsApi;
  definitionApi: Pick<DefinitionApiClient, "getCalledDefinition" | "getPresentation">;
  isActive: boolean;
  navigation?: WorkspaceNavigation<OperationsSearch>;
}>;

export function IncidentsPanel({
  api,
  definitionApi,
  isActive,
  navigation,
}: IncidentsPanelProps) {
  const [incidents, setIncidents] = useState<PublicIncidentSnapshot["incidents"]>([]);
  const [unsupported, setUnsupported] = useState<readonly PublicUnsupportedIncident[]>([]);
  const [held, setHeld] = useState<readonly PublicListedHeldStep[]>([]);
  const [untaken, setUntaken] = useState<PublicUntakenSteps | null>(null);
  const [waiting, setWaiting] = useState<PublicWaitingSteps | null>(null);
  const [unread, setUnread] = useState<PublicUnreadInstances | null>(null);
  const [aged, setAged] = useState<PublicAgedReadings | null>(null);
  const [age, setAge] = useState<AnswerAge>();
  const oldSinceEpochMs = useOldSince(age);
  const [askedSinceEpochMs, setAskedSinceEpochMs] = useState<number | null>(null);
  const [lostRecords, setLostRecords] = useState<number | null>(null);
  const [lostTaskRecords, setLostTaskRecords] = useState<number | null>(null);
  const [omitted, setOmitted] = useState<OmittedCounts>({});
  const [localFind, setLocalFind] = useState<string>();
  const find = navigation === undefined ? localFind : navigation.search.find;
  const latestFind = useRef(find);
  latestFind.current = find;
  /** The search whose answer is shown, `null` for the whole list, with what it says of itself. */
  const [answered, setAnswered] = useState<Readonly<{ find: string; result: SearchResult }> | null>(null);
  const [detailSelection, setDetailSelection] = useState<IncidentDetailSelection>(null);
  const [loading, setLoading] = useState(true);
  /** When the list that is shown came, `null` before the first one. */
  const [readAtMs, setReadAtMs] = useState<number | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [isRefused, setIsRefused] = useState(false);
  const [announcement, setAnnouncement] = useState<string | null>(null);
  const requests = useRef(new LatestRequest());
  const detailLoader = useRef(new IncidentDetailLoader());
  const heading = useRef<HTMLHeadingElement>(null);
  const returnFocusKey = useRef<string | null>(null);
  const restoreCollectionFocus = useRef<Readonly<{ rowKey: string | null }> | null>(null);
  const rowRefs = useRef(new Map<string, RefObject<HTMLButtonElement | null>>());
  const selectionGeneration = useRef(0);
  const retainedAction = useRef(false);
  const requestedIncident = useRef<NamedIncident | null>(null);
  const active = useRef(isActive);
  const [lookupError, setLookupError] = useState<string | null>(null);
  const routed = navigation !== undefined;
  const routeIncident = navigation?.search.incident;
  const latestNavigation = useRef(navigation);
  latestNavigation.current = navigation;

  const { view: failing, load: loadFailing, loadAgain: loadFailingAgain } = useFailingInstances(api);
  const { view: losses, load: loadLosses, loadAgain: loadLossesAgain } = useHistoryLosses(api);
  const { view: deletion, load: loadDeletion, loadAgain: loadDeletionAgain } = useHistoryDeletion(api);
  const deletionChanges = useHistoryDeletionChanges(api, loadDeletion);
  const { view: stopped, isAged: isStoppedAged, older: olderStopped, load: loadStopped, loadAgain: loadStoppedAgain, loadOlder: loadOlderStopped } = useStoppedInstances(api);
  const { view: engine, load: loadEngine, loadAgain: loadEngineAgain } = useEnginePopulation(api);
  const { view: search, load: loadSearch, loadAgain: loadSearchAgain } = useInstanceSearch(api);
  const { view: unknown, load: loadUnknown } = useUnknownInstances(api);

  const show = useCallback((snapshot: Aging<PublicIncidentSnapshot>, sought: string | undefined) => {
    setReadAtMs(Date.now());
    setIsRefused(false);
    setAnswered(sought === undefined ? null : { find: sought, result: incidentSearchResult(sought, snapshot) });
    setIncidents(snapshot.incidents);
    setUnsupported(snapshot.unsupportedIncidents ?? []);
    setHeld(snapshot.heldSteps ?? []);
    setUntaken(snapshot.untakenSteps ?? null);
    setWaiting(snapshot.waitingSteps ?? null);
    setUnread(snapshot.unread ?? null);
    setAged(snapshot.aged ?? null);
    setAge(snapshot.age);
    setAskedSinceEpochMs(snapshot.everyInstanceAskedSinceEpochMs ?? null);
    setLostRecords(snapshot.lostRecords ?? null);
    setLostTaskRecords(snapshot.lostTaskRecords ?? null);
    setOmitted({ incidents: snapshot.omittedIncidents, heldSteps: snapshot.omittedHeldSteps });
  }, []);

  /** Shows why the list may not be read, in the place of all that was shown of it. */
  const refuse = useCallback((refusal: Error) => {
    show({ incidents: [] }, undefined);
    setReadAtMs(null);
    setIsRefused(true);
    setError(collectionErrorMessage(refusal));
  }, [show]);

  /** The snapshot as it is shown now, or `null` when none came or a later reading took its place. */
  const loadCollection = useCallback(async (focusHeading = false): Promise<PublicIncidentSnapshot | null> => {
    const generation = requests.current.begin();
    setLoading(true);
    void loadFailing();
    void loadLosses();
    void loadDeletion();
    void loadStopped();
    void loadEngine();
    void loadSearch();
    void loadUnknown();
    try {
      const sought = latestFind.current;
      const snapshot = await api.listIncidents(sought);
      if (!requests.current.isCurrent(generation)) return null;
      show(snapshot, sought);
      setError(null);
      if (focusHeading && active.current) queueFocus(heading.current);
      return snapshot;
    } catch (cause: unknown) {
      if (requests.current.isCurrent(generation)) {
        if (isRefusedReading(cause)) refuse(cause);
        else {
          setIsRefused(false);
          setError(collectionErrorMessage(cause));
        }
      }
      return null;
    } finally {
      if (requests.current.isCurrent(generation)) setLoading(false);
    }
  }, [api, loadDeletion, loadEngine, loadFailing, loadLosses, loadSearch, loadStopped, loadUnknown, refuse, show]);
  // The matches of a search do not tell whether a hold still stands, so a release that ends in doubt looks at the whole list.
  const releases = useHeldStepReleases(api, useCallback(async () => {
    const snapshot = await loadCollection();
    return latestFind.current === undefined ? snapshot : await api.listIncidents().catch(() => null);
  }, [api, loadCollection]));
  // The list of the unknown instances last, so that its answer is awaited and no other reading takes its place.
  const instanceReleases = useInstanceReleases(api, unknown, useCallback(async () => { await Promise.all([loadCollection(), loadUnknown()]); }, [loadCollection, loadUnknown]));

  const openIncident = useCallback(async (incident: NamedIncident): Promise<void> => {
    if (retainedAction.current) return;
    selectionGeneration.current += 1;
    requestedIncident.current = incident;
    returnFocusKey.current = incidentKey(incident);
    setError(null);
    await detailLoader.current.load(
      incident,
      (incidentId) => api.getIncident(incidentId),
      setDetailSelection,
    );
  }, [api]);

  useEffect(() => {
    active.current = isActive;
    if (!isActive) {
      requests.current.invalidate();
      if (!routed && !retainedAction.current) {
        selectionGeneration.current += 1;
        requestedIncident.current = null;
        detailLoader.current.clear(setDetailSelection);
      }
      return;
    }
    if (!routed) void loadCollection();
    if (!routed && requestedIncident.current !== null && !retainedAction.current) {
      void openIncident(requestedIncident.current);
    }
    return () => {
      active.current = false;
      requests.current.invalidate();
      // Activity hides effects without discarding state; obsolete reads must not publish on return.
      detailLoader.current.clear(() => undefined);
    };
  }, [find, isActive, loadCollection, openIncident, routed]);

  // While the page stands open, its list and its other parts are read again. The unknown instances are not: a person chooses among
  // them, and what was chosen must not change meanwhile.
  const isOpen = isActive && !loading && detailSelection === null && !(routed && routeIncident !== undefined);
  const { isFailing, isReadingOld } = useReadAgain({
    isReading: loading, isOn: isOpen, readAtMs,
    afterMs: isRefused ? null : awaitsReadings(unread) || aged !== null ? readAgainAfterMs.waiting : readAgainWhileFresh(age, readAgainAfterMs.quiet),
    read: useCallback(async () => {
      const generation = requests.current.begin();
      try {
        const sought = latestFind.current;
        const snapshot = await api.listIncidents(sought);
        if (!requests.current.isCurrent(generation)) return;
        show(snapshot, sought);
        setError(null);
      } catch (cause: unknown) {
        if (!isRefusedReading(cause)) {
          setIsRefused(false);
          throw cause;
        }
        if (requests.current.isCurrent(generation)) refuse(cause);
      } finally {
        // An instance that stops takes its entries out of the list, so they are not to be gone without a word.
        await loadStoppedAgain();
      }
    }, [api, loadStoppedAgain, refuse, show]),
  });
  useReadAgain({
    isOn: isOpen, readAtMs: null, afterMs: readAgainAfterMs.quiet,
    read: useCallback(async () => { await Promise.all([loadFailingAgain(), loadLossesAgain(), loadEngineAgain(), loadSearchAgain(), loadDeletionAgain()]); },
      [loadDeletionAgain, loadEngineAgain, loadFailingAgain, loadLossesAgain, loadSearchAgain]),
  });

  useEffect(() => {
    if (!routed || !isActive || retainedAction.current) return;
    selectionGeneration.current += 1;
    requestedIncident.current = null;
    detailLoader.current.clear(setDetailSelection);
    setLookupError(null);
    if (routeIncident === undefined) {
      void loadCollection();
      return;
    }
    // The list may be missing, or may not show the incident: a link opens it by its own identity.
    const named = namedIncidentOf(routeIncident);
    if (named === null) {
      setLookupError("This link names no incident.");
      return;
    }
    void openIncident(named);
    return () => {
      detailLoader.current.clear(() => undefined);
    };
  }, [find, isActive, loadCollection, openIncident, routeIncident, routed]);

  useEffect(() => {
    const pending = restoreCollectionFocus.current;
    if (loading || detailSelection !== null || pending === null || (routed && routeIncident !== undefined)) return;
    const frame = requestAnimationFrame(() => {
      restoreCollectionFocus.current = null;
      const row = pending.rowKey === null
        ? null
        : rowRefs.current.get(pending.rowKey)?.current ?? null;
      (row ?? heading.current)?.focus();
    });
    return () => { cancelAnimationFrame(frame); };
  }, [detailSelection, incidents, loading, routeIncident, routed]);

  function backToCollection(): void {
    if (retainedAction.current) return;
    selectionGeneration.current += 1;
    requestedIncident.current = null;
    restoreCollectionFocus.current = { rowKey: returnFocusKey.current };
    clearRouteSelection();
    detailLoader.current.clear(setDetailSelection);
  }

  function clearRouteSelection(): void {
    const currentNavigation = latestNavigation.current;
    if (currentNavigation === undefined) return;
    const { incident: _incident, view: _view, ...search } = currentNavigation.search;
    currentNavigation.navigate(search);
    setLookupError(null);
  }

  async function committed(message: string, generation: number): Promise<void> {
    if (selectionGeneration.current !== generation) return;
    selectionGeneration.current += 1;
    requestedIncident.current = null;
    setAnnouncement(message);
    restoreCollectionFocus.current = { rowKey: null };
    clearRouteSelection();
    detailLoader.current.clear(setDetailSelection);
    if (active.current && !routed) await loadCollection(true);
  }

  const selectedIncident = detailSelection?.kind === IncidentDetailLoadKind.Current
    ? detailSelection.incident : detailSelection?.requested;
  if (routed && routeIncident !== undefined && (selectedIncident === undefined || incidentKey(selectedIncident) !== routeIncident)) {
    return (
      <section className={styles.panel}>
        <h2>Incident</h2>
        <Button everyPress variant={ButtonVariant.Secondary} onPress={backToCollection}>Back to incidents</Button>
        {lookupError === null
          ? <p role="status">Finding the current public incident…</p>
          : <p role="alert">Incident unavailable. {lookupError}</p>}
      </section>
    );
  }

  if (detailSelection !== null && (!routed || routeIncident !== undefined)) {
    const generation = selectionGeneration.current;
    return (
      <IncidentDetailLoadBoundary
        api={api}
        definitionApi={definitionApi}
        state={detailSelection}
        {...(navigation === undefined ? {} : { navigation })}
        onBack={backToCollection}
        onCommitted={(message) => { void committed(message, generation); }}
        onRetentionChange={(retained) => {
          if (selectionGeneration.current === generation) {
            retainedAction.current = retained;
            navigation?.retainSelection(retained && requestedIncident.current !== null ? incidentKey(requestedIncident.current) : null);
          }
        }}
        onRetry={(incident) => { void openIncident(incident); }}
      />
    );
  }

  // What another search found is not shown under this one.
  const isAnswered = answered?.find === find;
  const seek = (next: string | undefined): void => {
    if (next === find) {
      void loadCollection();
    } else if (navigation === undefined) {
      setLocalFind(next);
    } else {
      const { find: _find, ...others } = navigation.search;
      navigation.navigate(next === undefined ? others : { ...others, find: next });
    }
  };
  return (
    <IncidentsOverview
      find={find} onFind={seek} result={isAnswered ? answered?.result ?? null : null}
      incidents={isAnswered ? incidents : []} unsupported={isAnswered ? unsupported : []} held={isAnswered ? held : []} untaken={untaken} waiting={waiting} unread={unread} aged={aged} oldSinceEpochMs={oldSinceEpochMs} askedSinceEpochMs={askedSinceEpochMs} lostRecords={lostRecords} lostTaskRecords={lostTaskRecords} omitted={isAnswered ? omitted : {}} failing={failing} losses={losses} stopped={stopped} olderStopped={olderStopped} isStoppedAged={isStoppedAged} loadOlderStopped={() => { void loadOlderStopped(); }} engine={engine} search={search} unknown={unknown} instanceReleases={instanceReleases} deletion={deletion} deletionChanges={deletionChanges}
      loading={loading || (!isAnswered && error === null)} shown={readAtMs !== null && isAnswered} notReadSinceMs={isFailing && error === null ? readAtMs : null} oldSinceMs={isReadingOld && (!isFailing || loading) && error === null && isAnswered ? readAtMs : null} error={error} announcement={announcement} heading={heading} releases={releases}
      {...(navigation === undefined ? {} : { openInstance: (instance: string) => { navigation.navigate({ instance }); } })}
      onSelect={(incident) => {
        if (navigation === undefined) void openIncident(incident);
        else navigation.navigate({ ...navigation.search, incident: incidentKey(incident), view: "overview" });
      }}
      rowRef={(incident) => {
        const key = incidentKey(incident);
        const existing = rowRefs.current.get(key);
        if (existing !== undefined) return existing;
        const created = createRef<HTMLButtonElement>();
        rowRefs.current.set(key, created);
        return created;
      }}
    />
  );
}

/** How many entries the list has beyond those it shows. */
type OmittedCounts = Readonly<{ incidents?: number | undefined; heldSteps?: number | undefined }>;

type IncidentsOverviewProps = Readonly<{
  /** The search that is on, with its result once it is there. */
  find: string | undefined;
  onFind: (find: string | undefined) => void;
  result: SearchResult | null;
  incidents: PublicIncidentSnapshot["incidents"];
  unsupported: readonly PublicUnsupportedIncident[];
  held: readonly PublicListedHeldStep[];
  untaken: PublicUntakenSteps | null;
  waiting: PublicWaitingSteps | null;
  unread: PublicUnreadInstances | null;
  aged: PublicAgedReadings | null;
  /** Since when the list may have changed, where it has become old on the page. */
  oldSinceEpochMs?: number | null;
  askedSinceEpochMs?: number | null;
  lostRecords: number | null;
  /** Of the list of open tasks, which has records of its own. The incidents are whole without them. */
  lostTaskRecords: number | null;
  omitted: OmittedCounts;
  failing: FailingInstancesView;
  losses: HistoryLossesView;
  stopped: StoppedInstancesView;
  olderStopped?: OlderStoppedInstances;
  isStoppedAged?: boolean;
  loadOlderStopped?: () => void;
  engine: EnginePopulationView;
  search: InstanceSearchView;
  unknown: UnknownInstancesView;
  instanceReleases: InstanceReleases;
  deletion: HistoryDeletionView;
  deletionChanges: HistoryDeletionChanges;
  loading: boolean;
  /** Whether a snapshot stands on the page, which another reading leaves in its place. */
  shown: boolean;
  /** Since when the list could not be read again, `null` where it could. */
  notReadSinceMs: number | null;
  /** Since when the list is as it is, where that is long ago and it is being read again. */
  oldSinceMs: number | null;
  error: string | null;
  announcement: string | null;
  heading: RefObject<HTMLHeadingElement | null>;
  releases: HeldStepReleases;
  openInstance?: (processInstanceId: string) => void;
  onSelect(incident: PublicIncident): void;
  rowRef(incident: PublicIncident): RefObject<HTMLButtonElement | null>;
}>;

/** All that asks for an operator, on one page. Of an empty page it says so, unless something else on it does. */
export function IncidentsOverview({
  find, onFind, result, incidents, unsupported, held, untaken, waiting, unread, aged, oldSinceEpochMs = null, askedSinceEpochMs = null, lostRecords, lostTaskRecords, omitted, failing, losses, stopped, olderStopped = "idle", isStoppedAged = false, loadOlderStopped, engine, search, unknown, instanceReleases, deletion, deletionChanges, loading, shown, notReadSinceMs, oldSinceMs, error, announcement, heading, releases, openInstance, onSelect, rowRef,
}: IncidentsOverviewProps) {
  const opening = openInstance === undefined ? {} : { openInstance };
  const urgent = mayLoseSteps(losses);
  const unknownSection = <UnknownInstancesSection view={unknown} releases={instanceReleases} {...opening} />;
  const isEmpty = incidents.length === 0 && unsupported.length === 0 && held.length === 0 && untaken === null && waiting === null;
  const lossesSection = <HistoryLossesSection view={losses} {...opening} />;
  return (
    <section className={styles.panel} data-ui="incident-collection" aria-labelledby="current-incidents-heading">
      <div className={styles.heading}>
        <div>
          <p className={styles.eyebrow}>Engine snapshot</p>
          <h2 id="current-incidents-heading" ref={heading} tabIndex={-1}>Current incidents</h2>
          <p>Inspect failed and held steps before selecting an operation.</p>
        </div>
      </div>
      <FindEntries
        label="Find an incident or held step"
        help="Enter words from the step name, step ID, Process ID, instance ID or business key. A part of a word is enough, and all words must match. The other parts of this page are not searched."
        find={find}
        onFind={onFind}
      />
      {find === undefined ? null : <p role="status">{result !== null ? result.sentence : loading ? "Searching…" : ""}</p>}
      {result === null ? null : <WhyMissing reasons={result.reasons} />}
      {announcement === null ? null : <p role="status" className={styles.success}>{announcement}</p>}
      {oldSinceMs !== null ? <OldReading sinceMs={oldSinceMs} />
        : !loading ? null
        : shown ? <RefreshNote>Loading current incidents…</RefreshNote>
          : find !== undefined ? null : <p role="status" className={styles.status}>Loading current incidents…</p>}
      {error === null ? null : <p role="alert" className={styles.error}>{error}</p>}
      <NotReadAgain sinceMs={notReadSinceMs} />
      <AgedReadings aged={aged} oldSinceEpochMs={notReadSinceMs !== null || oldSinceMs !== null ? null : oldSinceEpochMs} />
      <OmittedEntries entries={[
        { name: find === undefined ? "incidents" : "matching incidents", shown: incidents.length, omitted: omitted.incidents },
        { name: find === undefined ? "held steps" : "matching held steps", shown: held.length, omitted: omitted.heldSteps },
      ]}>
        They are those of the Process instances that the platform has known longest. {find === undefined
          ? "The others appear as these are dealt with. The search above finds them too."
          : "Add a word to see fewer."}
      </OmittedEntries>
      <LostRecords count={lostRecords} entries="incidents, held steps, untaken steps and waiting steps may be missing here">{lostTaskRecords === null ? lossHelp : null}</LostRecords>
      <LostRecords count={lostTaskRecords} entries="tasks may be missing on the Work page">{lossHelp}</LostRecords>
      {unread === null ? null : <UnreadInstances unread={unread} entries="Incidents, held steps, untaken steps and waiting steps" />}
      {find === undefined && (shown || !loading) && error === null && isEmpty && unread === null && lostRecords === null && !tellsFailingInstance(failing) && !tellsSignal(failing) && !tellsStandingEngine(failing) && !tellsUnansweredMessage(failing) && scarceWaitingRoom(failing) === null && !urgent && !tellsUnknownInstance(unknown) && !tellsForeignEngine(engine) && !tellsUnrecordedInstance(search)
        ? <p className={styles.empty}>{aged === null && oldSinceEpochMs === null ? "No current incidents." : "There were no incidents then."}</p>
        : null}
      {tellsForeignEngine(engine) ? <EnginePopulationSection view={engine} /> : null}
      {tellsUnrecordedInstance(search) ? <InstanceSearchSection view={search} /> : null}
      {tellsUnknownInstance(unknown) ? unknownSection : null}
      <StandingEngineSection view={failing} {...opening} />
      <UnansweredMessagesSection view={failing} {...opening} />
      <WaitingRoomSection view={failing} />
      {urgent ? lossesSection : null}
      {incidents.length === 0 ? null : <IncidentCollection {...(find === undefined ? {} : { label: "Matching incidents" })} incidents={incidents} onSelect={onSelect} rowRef={rowRef} />}
      <NewInstances unread={unread} entries="incidents, held steps, untaken steps and waiting steps" isEmpty={isEmpty} />
      <FailingInstancesSection view={failing} {...opening} />
      <StoppedInstancesSection view={stopped} isAged={isStoppedAged} older={olderStopped} {...(loadOlderStopped === undefined ? {} : { loadOlder: loadOlderStopped })} {...opening} />
      <CutSignalsSection view={failing} {...opening} />
      <FailedSignalsSection view={failing} {...opening} />
      {urgent ? null : lossesSection}
      {tellsUnknownInstance(unknown) ? null : unknownSection}
      <HeldSteps entries={held} releases={releases} />
      {waiting === null ? null : <WaitingStepsSection waiting={waiting} {...opening} />}
      {untaken === null ? null : <UntakenStepsSection untaken={untaken} {...opening} />}
      {unsupported.length === 0 ? null : <UnsupportedIncidents entries={unsupported} />}
      <CheckedInstances sinceEpochMs={askedSinceEpochMs} />
      {tellsUnrecordedInstance(search) ? null : <InstanceSearchSection view={search} />}
      {tellsForeignEngine(engine) ? null : <EnginePopulationSection view={engine} />}
      <NoUnansweredMessages view={failing} />
      <HistoryDeletionSection view={deletion} changes={deletionChanges} />
    </section>
  );
}

const lossHelp = "The instances themselves go on in the engine. The platform’s backup and restore guide describes how their records can be brought back, and how this notice ends afterwards.";

function queueFocus(element: HTMLElement | null): void {
  requestAnimationFrame(() => { element?.focus(); });
}

function collectionErrorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown incident collection failure";
}
