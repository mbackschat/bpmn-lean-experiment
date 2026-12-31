import { useCallback } from "react";

import type { PublicInstanceSearch } from "@bpmn-lean/platform-contracts";

import styles from "./failing-instances.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { usePagePart } from "./page-part.ts";
import type { PartView } from "./page-part.ts";

const heading = "Instances without a record";

export type InstanceSearchView = PartView<PublicInstanceSearch>;

type UnrecordedVersion = PublicInstanceSearch["versions"][number];
type UnrecordedDeployment = PublicInstanceSearch["deployments"][number];

/** Whether instances run that the platform cannot show, or may run while it has not looked everywhere. */
export function tellsUnrecordedInstance(view: InstanceSearchView): boolean {
  return view !== null && view !== "unknown" && (view.looking || view.undecided > 0 || view.versions.length > 0 || view.deployments.length > 0 || view.moreVersions || view.hasUnreadable === true);
}

/** Asks for the search beside the incidents: neither reading waits for the other or fails with it. */
export function useInstanceSearch(api: Pick<IncidentOperationsApi, "readInstanceSearch">) {
  return usePagePart(useCallback(async () => await api.readInstanceSearch(), [api]));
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
  const { looking, searchedAt, versions, deployments, moreVersions, hasUnreadable, undecided, takenUp, foreign } = view;
  const lacksSome = moreVersions || hasUnreadable === true;
  const count = (counted: readonly Readonly<{ instances: number }>[]): number => counted.reduce((sum, { instances }) => sum + instances, 0);
  // Those whose version is here are recorded one after another, and the others cannot be. While the search looks, others may wait that were not asked for.
  const waiting = count(versions.filter(({ state }) => state === "present"));
  const found = count(versions) + count(deployments);
  const lost = found - waiting;
  return (
    <>
      {looking ? <p role="status">The platform is still looking for instances that it has no record of. Some may be missing in the lists.</p> : null}
      {lost === 0 ? null : (
        <p role="alert">
          The platform found {lacksSome ? "at least " : ""}{among(lost)} that it has no record of and cannot show, probably because its database was
          restored from a backup. The engine has them, but the lists, the tasks and the histories do not show them.
        </p>
      )}
      {waiting === 0 && takenUp === 0 ? null : (
        <p role="status">
          {takenUp === 0 ? null : <>The platform found {among(takenUp)} in the engine that it had no record of, and has taken {takenUp === 1 ? "it" : "them"} up: the lists show {takenUp === 1 ? "it" : "them"}, and the page of each says so. </>}
          {waiting === 0 ? null : <>{lacksSome ? "At least " : ""}{takenUp > 0 ? `${String(waiting)} more` : `${lacksSome ? among(waiting) : instances(waiting)} that the platform found in the engine`} {waiting === 1 ? "is" : "are"} still to be taken up. Until then the lists do not show {waiting === 1 ? "its" : "their"} tasks and incidents. </>}
          {waiting === 0 && !looking ? null : <>The step statistics of a version can be unavailable until the history of each instance taken up was read. A list stays unavailable while more instances run than it can hold.</>}
        </p>
      )}
      {versions.length === 0 ? null : <ul>{versions.map((version) => <li key={`${String(version.version)} ${version.sourceSha256} ${version.processId} ${version.state}`}><Version version={version} /></li>)}</ul>}
      {deployments.length === 0 ? null : <ul>{deployments.map((deployment) => <li key={deployment.number}><Deployment deployment={deployment} /></li>)}</ul>}
      {moreVersions ? <p>There are more versions than are listed here.</p> : null}
      {hasUnreadable !== true ? null
        : <p role="alert">The platform found {found > 0 ? "more " : ""}instances that it has no record of, and cannot read which version they run{found > 0 ? ", so they are not listed here" : ""}. The lists, the tasks and the histories do not show them. Tell whoever runs the platform: its log names them within a day.</p>}
      {versions.some(({ state }) => state === "missing") || deployments.some(({ processId }) => processId !== null)
        ? <p>“Add BPMN definition” under Definitions names every version that the platform lost. There the file with the highest number of its process comes back by itself, and an older one once you choose the version to restore, in any order. Bring the versions back before you deploy anything new of the same process: a new version ends what the current one has scheduled.</p> : null}
      {undecided === 0 ? null : <p role="status">{found === 0 ? `${instances(undecided)} without a record` : undecided === 1 ? "One more instance" : `${String(undecided)} more instances`} could not be asked yet whether {undecided === 1 ? "it" : "they"} really began.</p>}
      {foreign === 0 ? null : <p>{foreign === 1 ? "One entry" : `${String(foreign)} entries`} in the engine's list {foreign === 1 ? "is" : "are"} no instance of this platform, or cannot be read by it.</p>}
      {searchedAt === null
        ? null : <p>{found === 0 && undecided === 0 && !looking && !lacksSome ? "The platform has a record of every instance that the engine holds and that began" : "The platform has searched for everything that began"} before <time dateTime={searchedAt}>{new Date(searchedAt).toLocaleString()}</time>.</p>}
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
      return <>{run}, which the platform does not have. Deploy the file with the checksum <code>{sourceSha256}</code> again as version {String(version)}, together with the DMN files it had, if any.</>;
    case "replaced":
      return <>{run}, but the platform has something else as version {String(version)}: another file, profile or overlay than the one with the checksum <code>{sourceSha256}</code>, or other DMN files with it. It cannot show {count === 1 ? "this instance" : "these instances"}.</>;
  }
}

/** What the engine began by itself tells its version by the engine's number alone, and only the engine knows the file behind it. */
function Deployment({ deployment: { number, processId, sourceSha256, instances: count } }: Readonly<{ deployment: UnrecordedDeployment }>) {
  if (processId === null) return <>{instances(count)} {count === 1 ? "runs" : "run"} a version that the platform could not match with one of its own yet: nobody told which file it is. The engine has it under the number {number}.</>;
  return <>{instances(count)} {count === 1 ? "runs" : "run"} a version of {processId} that the platform does not have. Deploy the file with the checksum <code>{sourceSha256}</code> again, together with the DMN files it had, if any, as the version that it was, unless somebody else deployed it to the same engine. The engine has it under the number {number}.</>;
}

/** The count at the beginning of a sentence. */
function instances(count: number): string {
  return count === 1 ? "One instance" : among(count);
}

function among(count: number): string {
  return count === 1 ? "one instance" : `${String(count)} instances`;
}
