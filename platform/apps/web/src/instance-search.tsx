import { useCallback, useRef, useState } from "react";

import type { PublicInstanceSearch } from "@bpmn-lean/platform-contracts";

import styles from "./failing-instances.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { LatestRequest } from "./latest-request.ts";

const heading = "Instances without a record";

/** The last answer, `"unknown"` where it did not come, `null` before the first one. */
export type InstanceSearchView = PublicInstanceSearch | "unknown" | null;

type UnrecordedVersion = PublicInstanceSearch["versions"][number];

/** Whether instances run that the platform cannot show, or may run while it has not looked everywhere. */
export function tellsUnrecordedInstance(view: InstanceSearchView): boolean {
  return view !== null && view !== "unknown" && (view.looking || view.undecided > 0 || view.versions.length > 0);
}

/** Asks for the search beside the incidents: neither reading waits for the other or fails with it. */
export function useInstanceSearch(api: Pick<IncidentOperationsApi, "readInstanceSearch">) {
  const [view, setView] = useState<InstanceSearchView>(null);
  const requests = useRef(new LatestRequest());
  const load = useCallback(async (): Promise<void> => {
    const generation = requests.current.begin();
    let next: InstanceSearchView;
    try {
      next = await api.readInstanceSearch();
    } catch {
      next = "unknown";
    }
    if (requests.current.isCurrent(generation)) setView(next);
  }, [api]);
  return { view, load };
}

/** The instances of the engine that the platform has no record of, and what an operator can do about each version they run. */
export function InstanceSearchSection({ view }: Readonly<{ view: InstanceSearchView }>) {
  if (view === null) return null;
  return (
    <section className={styles.failing} data-ui="instance-search" aria-label={heading}>
      <h3>{heading}</h3>
      {view === "unknown"
        ? <p role="status">Whether instances run that the platform has no record of is not known: the platform could not find out. Reload the page to ask again.</p>
        : <Found view={view} />}
    </section>
  );
}

function Found({ view }: Readonly<{ view: PublicInstanceSearch }>) {
  const { looking, searchedAt, versions, moreVersions, startedByEngine, undecided, takenUp, foreign } = view;
  const count = (counted: readonly UnrecordedVersion[]): number => counted.reduce((sum, { instances }) => sum + instances, 0);
  // Those whose version is here are recorded one after another, and the others cannot be. While the search looks, others may wait that were not asked for.
  const waiting = count(versions.filter(({ state }) => state === "present"));
  const found = count(versions);
  const lost = found - waiting;
  return (
    <>
      {looking ? <p role="status">The platform is still looking for instances that it has no record of. Some may be missing in the lists.</p> : null}
      {lost === 0 ? null : (
        <p role="alert">
          The platform found {moreVersions ? "at least " : ""}{among(lost)} that it has no record of and cannot show, probably because its database was
          restored from a backup. The engine has them, but the lists, the tasks and the histories do not show them.
        </p>
      )}
      {waiting === 0 && takenUp === 0 ? null : (
        <p role="status">
          {takenUp === 0 ? null : <>The platform found {among(takenUp)} in the engine that it had no record of, and has taken {takenUp === 1 ? "it" : "them"} up: the lists show {takenUp === 1 ? "it" : "them"}, and the page of each says so. </>}
          {waiting === 0 ? null : <>{moreVersions ? "At least " : ""}{takenUp > 0 ? `${String(waiting)} more` : `${moreVersions ? among(waiting) : instances(waiting)} that the platform found in the engine`} {waiting === 1 ? "is" : "are"} still to be taken up. </>}
          {waiting === 0 && !looking ? null : <>Until all are taken up, the lists of tasks and incidents and the step statistics can be unavailable, because none of them leaves out an instance that the platform knows. The statistics need the history of each instance too, which is read afterwards, and a list stays unavailable while more instances run than it can hold.</>}
        </p>
      )}
      {versions.length === 0 ? null : <ul>{versions.map((version) => <li key={`${String(version.version)} ${version.sourceSha256} ${version.processId} ${version.state}`}><Version version={version} /></li>)}</ul>}
      {moreVersions ? <p>There are more versions than are listed here.</p> : null}
      {versions.some(({ state }) => state === "missing")
        ? <p>Deploy missing versions in the order of their numbers, before any other file of the same process: each deployment takes the next free number.</p> : null}
      {undecided === 0 ? null : <p role="status">{found === 0 ? `${instances(undecided)} without a record` : undecided === 1 ? "One more instance" : `${String(undecided)} more instances`} could not be asked yet whether {undecided === 1 ? "it" : "they"} really began.</p>}
      {startedByEngine === 0 ? null : (
        <p>The platform has no record of {among(startedByEngine)} that the engine began by itself, and does not show {startedByEngine === 1 ? "it" : "them"} in its lists.</p>
      )}
      {foreign === 0 ? null : <p>{foreign === 1 ? "One entry" : `${String(foreign)} entries`} in the engine's list {foreign === 1 ? "is" : "are"} no instance of this platform, or cannot be read by it.</p>}
      {searchedAt === null
        ? null : <p>{found === 0 && undecided === 0 && !looking ? "The platform has a record of every instance that was started with it" : "The platform has searched for everything that began"} before <time dateTime={searchedAt}>{new Date(searchedAt).toLocaleString()}</time>.</p>}
    </>
  );
}

function Version({ version: { processId, version, sourceSha256, state, instances: count } }: Readonly<{ version: UnrecordedVersion }>) {
  const run = `${instances(count)} ${count === 1 ? "runs" : "run"} version ${String(version)} of ${processId}`;
  switch (state) {
    case "present":
      return <>{run} and {count === 1 ? "is" : "are"} still to be taken up.</>;
    case "unconfirmed":
      return <>{run}, which the platform has, but the engine has not confirmed that version yet. Once it does, {count === 1 ? "it is" : "they are"} taken up.</>;
    case "missing":
      return <>{run}, which the platform does not have. Deploy the file with the checksum <code>{sourceSha256}</code> again, together with the DMN files it had, if any; it must become version {String(version)}.</>;
    case "replaced":
      return <>{run}, but the platform has something else as version {String(version)}: another file, profile or overlay than the one with the checksum <code>{sourceSha256}</code>, or other DMN files with it. It cannot show {count === 1 ? "this instance" : "these instances"}.</>;
  }
}

/** The count at the beginning of a sentence. */
function instances(count: number): string {
  return count === 1 ? "One instance" : among(count);
}

function among(count: number): string {
  return count === 1 ? "one instance" : `${String(count)} instances`;
}
