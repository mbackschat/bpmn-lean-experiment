import { useCallback, useEffect, useRef, useState } from "react";

import { DefinitionDeployStatus, PublicApiErrorCode } from "@bpmn-lean/platform-contracts";
import type { DefinitionDeployResult, DefinitionListResponse, DefinitionVersionListResponse, DeployedDefinitionVersion, TimerStartWish } from "@bpmn-lean/platform-contracts";
import { replaceEqualDeep } from "@tanstack/react-query";

import { adviseUnlessRefused, lookBeforeDeployingAgain, lookForEarlierDeployment } from "./definition-submission-advice.ts";
import { DefinitionApiError } from "./definitions-api.ts";
import type { DefinitionApiClient, DefinitionDeploymentInput } from "./definitions-api.ts";
import { LatestRequest } from "./latest-request.ts";
import type { DefinitionSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import { NotAdmittedError } from "./page-person.ts";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";

/**
 * The definitions, the versions of one of them and the chosen one, which the address names where there is a `navigation`. What is shown
 * stays when a reading fails, and is then read again by itself for as long as the page is seen (`isSeen`). It is never that of another
 * process or version than the asked one. `onForbidden` is told of a deployment that was refused because the person is not in the operations group.
 */
export function useListedDefinitions(
  api: Pick<DefinitionApiClient, "deploy" | "listDefinitions" | "listVersions">,
  navigation: WorkspaceNavigation<DefinitionSearch> | undefined,
  isSeen: boolean,
  onForbidden: () => void,
) {
  const [{ definitions, unnamed: unnamedDefinitions }, setDefinitions] = useState<DefinitionListResponse>({ definitions: [] });
  const [{ versions, pending, unnamed: unnamedVersions }, setListed] = useState<Omit<DefinitionVersionListResponse, "processId">>({ versions: [] });
  const shownVersions = useRef<readonly DeployedDefinitionVersion[]>([]);
  const shownPending = useRef<readonly number[]>([]);
  const showVersions = useCallback((listed: ReadonlyArray<DeployedDefinitionVersion>, waiting: ReadonlyArray<number> = [], unnamed?: number) => {
    shownVersions.current = listed;
    shownPending.current = waiting;
    setListed({ versions: listed, pending: waiting, ...(unnamed === undefined ? {} : { unnamed }) });
  }, []);
  const [selected, setSelected] = useState<DeployedDefinitionVersion | null>(null);
  const [deployment, setDeployment] = useState<DefinitionDeployResult | null>(null);
  const [timerChoice, setTimerChoice] = useState<TimerStartWish | null>(null);
  const [loading, setLoading] = useState(true);
  const [error, setError] = useState<string | null>(null);
  /** When the lists that are shown came, `null` before the first ones, and whether the last reading brought none. */
  const [readAtMs, setReadAtMs] = useState<number | null>(null);
  const [isUnread, setIsUnread] = useState(false);
  const navigationRef = useRef(navigation);
  navigationRef.current = navigation;
  const routeProcess = navigation?.search.process;
  const routeVersion = navigation?.search.version;
  const requests = useRef(new LatestRequest());
  const selectedDefinition = useRef<DeployedDefinitionVersion | null>(null);
  /** Whether a deployment was sent whose outcome nobody told, and no later one brought an answer about the model. */
  const mayBeStored = useRef(false);

  const selectDefinition = useCallback((definition: DeployedDefinitionVersion | null) => {
    selectedDefinition.current = definition;
    setSelected(definition);
  }, []);
  /** Selects `definition` and puts it into the address that names another one. */
  const choose = useCallback((definition: DeployedDefinitionVersion) => {
    // The same version read once more stays the same object, so that nothing below it, as a half-filled form, begins anew.
    selectDefinition(replaceEqualDeep(selectedDefinition.current, definition));
    const route = navigationRef.current;
    if (route !== undefined && (route.search.process !== definition.processId || route.search.version !== definition.version)) {
      route.navigate({ ...route.search, process: definition.processId, version: definition.version }, true);
    }
  }, [selectDefinition]);
  /** Puts a version that was just stored into the lists, of which that of the versions is of one process. */
  const addVersion = useCallback((added: DeployedDefinitionVersion) => {
    setDefinitions((listed) => listed.definitions.some(({ processId }) => processId === added.processId) ? listed
      : { ...listed, definitions: [...listed.definitions, added] });
    const others = shownVersions.current.filter(({ processId, version }) => processId === added.processId && version !== added.version);
    showVersions([...others, added].sort((left, right) => left.version - right.version),
      shownPending.current.filter((waiting) => others.some(({ version }) => version === waiting)));
  }, [showVersions]);

  const openDefinition = useCallback(async (definition: DeployedDefinitionVersion) => {
    if (navigationRef.current !== undefined) {
      const { process, version } = navigationRef.current.search;
      // The refresh effect observes these keys; unchanged keys retain their current loader. What is shown goes only with the address,
      // since a person with a half-filled form is asked first and may stay.
      if (process !== definition.processId || version !== definition.version) stopReading();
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
      showVersions(response.versions, response.pending, response.unnamed);
      selectDefinition(response.versions.at(-1) ?? definition);
    } catch (cause: unknown) {
      if (requests.current.isCurrent(generation)) setError(errorMessage(cause));
    } finally {
      if (requests.current.isCurrent(generation)) setLoading(false);
    }
  }, [api, selectDefinition, showVersions]);

  /** Reads both lists and shows them, unless a later reading took its place. Fails where one of them did not come. */
  const readLists = useCallback(async (generation: number, preferred?: DeployedDefinitionVersion): Promise<boolean> => {
    const response = await api.listDefinitions();
    if (!requests.current.isCurrent(generation)) return false;
    setDefinitions(response);
    const route = navigationRef.current;
    const exact = preferred ?? (route === undefined ? selectedDefinition.current : null);
    const requested = route?.search.process;
    const next = exact ?? (requested === undefined ? response.definitions[0] : response.definitions.find((entry) => entry.processId === requested));
    const version = preferred?.version ?? route?.search.version;
    // The newest version of the asked process may be the one that the list counts as unreadable, and the address names another.
    const unlisted = next === undefined && version !== undefined && response.unnamed !== undefined ? requested : undefined;
    const asked = next?.processId ?? unlisted;
    const answer = asked === undefined ? null : await api.listVersions(asked);
    if (!requests.current.isCurrent(generation)) return false;
    setReadAtMs(Date.now());
    setIsUnread(false);
    const listed = next === undefined && answer?.versions.length === 0 ? null : answer;
    const resolved = listed === null ? null
      : version === undefined ? exact ?? listed.versions.at(-1) ?? next ?? null : listed.versions.find((entry) => entry.version === version) ?? null;
    if (resolved === null) {
      showVersions([]);
      selectDefinition(null);
      if (listed !== null) setError("Definition version unavailable. Choose a retained version.");
      else if (requested !== undefined) setError("Definition unavailable. This process is not in the published definition list.");
      return listed === null && requested === undefined;
    }
    showVersions(listed!.versions, listed!.pending, listed!.unnamed);
    choose(resolved);
    return true;
  }, [api, choose, selectDefinition, showVersions]);

  /** Reads the lists for whoever comes to them or has changed them; tells whether what was asked for is shown. */
  const refresh = useCallback(async (preferred?: DeployedDefinitionVersion): Promise<boolean> => {
    const generation = requests.current.begin();
    setLoading(true);
    setError(null);
    try {
      return await readLists(generation, preferred);
    } catch (cause: unknown) {
      if (!requests.current.isCurrent(generation)) return false;
      // The answer that brought `preferred` says all of it, so a list that does not come takes nothing of it away.
      if (preferred !== undefined) addVersion(preferred);
      const known = preferred ?? knownVersion(shownVersions.current, navigationRef.current?.search ?? {}, selectedDefinition.current);
      setIsUnread(known !== null);
      if (known !== null) {
        setReadAtMs((at) => at ?? Date.now());
        choose(known);
        return true;
      }
      selectDefinition(null);
      showVersions([]);
      setError(errorMessage(cause));
      return false;
    } finally {
      if (requests.current.isCurrent(generation)) setLoading(false);
    }
  }, [addVersion, choose, readLists, selectDefinition, showVersions]);

  const { isFailing, isReadingOld } = useReadAgain({
    isReading: loading, isOn: isSeen && isUnread && !loading, afterMs: readAgainAfterMs.waiting, readAtMs, failuresBefore: 1,
    read: useCallback(async () => { await readLists(requests.current.begin()); }, [readLists]),
  });

  useEffect(() => {
    void refresh();
    return () => requests.current.invalidate();
  }, [refresh, routeProcess, routeVersion]);

  /** Deploys what `read` gives; tells whether its form is done with. */
  async function deploy(read: () => Promise<DefinitionDeploymentInput>): Promise<boolean> {
    const generation = requests.current.begin();
    setLoading(true);
    setError(null);
    setDeployment(null);
    const earlierMayBeStored = mayBeStored.current;
    try {
      const input = await read();
      mayBeStored.current = true;
      const result = await adviseUnlessRefused(lookBeforeDeployingAgain, false, api.deploy(input));
      mayBeStored.current = false;
      if (!requests.current.isCurrent(generation)) return false;
      setDeployment(result);
      setTimerChoice(input.timerStart ?? null);
      switch (result.status) {
        case DefinitionDeployStatus.Deployed:
          // The version is stored, whether or not the lists come now, so the form closes over it.
          await refresh(result.definition);
          return true;
        case DefinitionDeployStatus.Rejected:
          return false;
        default:
          return assertNever(result);
      }
    } catch (cause: unknown) {
      // A failure that leaves the outcome open comes with an advice, and so as another error.
      if (cause instanceof DefinitionApiError || cause instanceof NotAdmittedError) mayBeStored.current = earlierMayBeStored;
      const isForbidden = cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.Forbidden;
      if (isForbidden) onForbidden();
      if (!requests.current.isCurrent(generation)) return false;
      // The version is stored, so the form closes over it: nothing of it is to be sent again.
      const stored = cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.VersionPending;
      if (stored) await refresh();
      setError(isForbidden && earlierMayBeStored ? `${cause.message} ${lookForEarlierDeployment}` : errorMessage(cause));
      return stored;
    } finally {
      if (requests.current.isCurrent(generation)) setLoading(false);
    }
  }

  function selectVersion(definition: DeployedDefinitionVersion): void {
    if (navigation !== undefined) navigation.navigate({ ...navigation.search, process: definition.processId, version: definition.version });
    else {
      stopReading();
      selectDefinition(definition);
    }
  }

  function stopReading(): void {
    requests.current.invalidate();
    setLoading(false);
  }

  return {
    definitions, unnamedDefinitions, unnamedVersions, pendingVersions: pending ?? [], deployment, timerChoice, loading, error, refresh, openDefinition, selectVersion, stopReading, deploy,
    /** Since when the lists could not be read again, `null` where they could or where nothing is shown. */
    notReadSinceMs: isUnread && isFailing ? readAtMs : null,
    /** Since when they are as they are, where that is long ago and they are being read again. */
    oldSinceMs: isReadingOld && !isUnread && selected !== null ? readAtMs : null,
    // The address changes before the answer for it comes, and what is shown until then belongs to the former one.
    versions: versions.filter(({ processId }) => routeProcess === undefined || processId === routeProcess),
    selected: selected !== null && isNamedBy({ process: routeProcess, version: routeVersion }, selected) ? selected : null,
  };
}

type Named = Readonly<{ process?: string | undefined; version?: number | undefined }>;

const isNamedBy = ({ process, version }: Named, definition: DeployedDefinitionVersion): boolean =>
  (process === undefined || definition.processId === process) && (version === undefined || definition.version === version);

/** The version that `named` asks for among those of a list that was read before: the chosen one where it names none, and else the last. */
function knownVersion(listed: readonly DeployedDefinitionVersion[], named: Named, chosen: DeployedDefinitionVersion | null): DeployedDefinitionVersion | null {
  const asked = listed.filter((entry) => isNamedBy(named, entry));
  return asked.find((entry) => entry.processId === chosen?.processId && entry.version === chosen.version) ?? asked.at(-1) ?? null;
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unknown platform failure";
}

function assertNever(value: never): never {
  throw new Error(`unexpected definition result: ${String(value)}`);
}
