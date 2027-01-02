import { DefinitionEngineState } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionCallsResponse,
  DeployedDefinitionVersion,
  PublicCallChange,
  PublicCalledVersion,
  PublicCallerInForce,
  PublicCallersInForce,
  PublicCallUpdate,
  PublicDeploymentSteps,
  PublicOlderCaller,
  PublicProcessVersion,
} from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { Link } from "@tanstack/react-router";
import { Fragment, useCallback, useEffect, useState } from "react";
import type { ReactNode } from "react";

import styles from "./definition-calls.module.css";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { usePagePart } from "./page-part.ts";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";
import { versionBeforeText } from "./timer-start-texts.ts";
import { UnnamedEntries } from "./unnamed-entries.tsx";

/** Which versions of other files' processes a version calls, and who calls its own. A version with neither shows nothing, as do its first moments. */
export function DefinitionCalls({ api, definition }: Readonly<{ api: Pick<DefinitionApiClient, "getCalls" | "getCallers">; definition: DeployedDefinitionVersion }>) {
  const { view, load } = useCallsOfVersion(api, definition);
  const further = useFurtherCallers(api, definition, view === null || view === "unknown" ? null : view.callersInForce);
  if (view === null) return null;
  const again = <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { void load(); }}>Read the calls again</Button>;
  if (view === "unknown") {
    return (
      <section className={styles.panel} aria-label="Calls between processes">
        <p role="status">What this version calls and which processes call it could not be read.</p>
        {again}
      </section>
    );
  }
  return <CallsOfVersion answer={view} again={view.state === DefinitionEngineState.Pending ? again : null} further={further} />;
}

export type FurtherCallers = Readonly<{ listed: readonly PublicCallerInForce[]; unnamed: number; nextCursor: string | null; isPending: boolean; hasFailed: boolean; load: () => Promise<void> }>;

/** The callers in force behind the first part, kept while that part ends at the same place: another end means that the order has changed. */
export function useFurtherCallers(api: Pick<DefinitionApiClient, "getCallers">, definition: DeployedDefinitionVersion, first: PublicCallersInForce | null): FurtherCallers {
  const start = first?.nextCursor ?? null;
  const [held, setHeld] = useState<Omit<FurtherCallers, "load"> & Readonly<{ start: string | null }>>({ start: null, listed: [], unnamed: 0, nextCursor: null, isPending: false, hasFailed: false });
  const { listed, unnamed, nextCursor, isPending, hasFailed } = held.start === start ? held : { listed: [], unnamed: 0, nextCursor: start, isPending: false, hasFailed: false };
  const load = async (): Promise<void> => {
    if (nextCursor === null) return;
    setHeld({ start, listed, unnamed, nextCursor, isPending: true, hasFailed: false });
    const next = await api.getCallers(definition, nextCursor).then(({ callersInForce }) => callersInForce, () => null);
    setHeld((now) => now.start !== start || now.nextCursor !== nextCursor ? now
      : { start, listed: next === null ? listed : [...listed, ...next.listed], unnamed: unnamed + (next?.unnamed ?? 0), nextCursor: next === null ? nextCursor : next.nextCursor, isPending: false, hasFailed: next === null });
  };
  return { listed, unnamed, nextCursor, isPending, hasFailed, load };
}

/** The calls, read again while the page stands open: sooner while the engine has not taken the version, which ends by itself. */
export function useCallsOfVersion(api: Pick<DefinitionApiClient, "getCalls">, definition: DeployedDefinitionVersion) {
  const { view, load, loadAgain } = usePagePart(useCallback(async () => await api.getCalls(definition), [api, definition]));
  useEffect(() => { void load(); }, [load]);
  const isAwaited = view !== null && view !== "unknown" && view.state === DefinitionEngineState.Pending;
  useReadAgain({ isOn: true, readAtMs: null, afterMs: isAwaited ? readAgainAfterMs.waiting : readAgainAfterMs.quiet, read: loadAgain });
  return { view, load };
}

export function CallsOfVersion({ answer, again, further }: Readonly<{ answer: DefinitionCallsResponse; again: ReactNode; further: FurtherCallers }>) {
  const { processId, version, state, refusal, areProcessesKnown, numbers, calls, callersInForce, olderCallers } = answer;
  const lacking = [(callersInForce.unnamed ?? 0) + further.unnamed, olderCallers.unnamed ?? 0] as const;
  // A caller that cannot be named still calls it.
  const isCalled = callersInForce.listed.length + olderCallers.listed.length + lacking[0] + lacking[1] > 0;
  const replaced = state === DefinitionEngineState.Refused ? refusal?.evidence ?? null : null;
  if (state !== DefinitionEngineState.Pending && calls !== null && calls.listed.length === 0 && !isCalled && areProcessesKnown && replaced === null) return null;
  const otherNumbers = numbers.filter((number) => number.processId !== processId || number.version !== version);
  return (
    <section className={styles.panel} aria-labelledby="definition-calls-heading">
      <h2 id="definition-calls-heading">Calls between processes</h2>
      {state === DefinitionEngineState.Pending ? (
        <>
          <PendingVersion answer={answer} />
          {again}
        </>
      ) : null}
      {replaced === null ? null : <p>This version cannot come into use any more. <strong>{replaced}</strong> If this one is to be the current one, send its file again.</p>}
      {areProcessesKnown ? null : state === DefinitionEngineState.Pending ? (
        <p>The platform cannot read its record of this version. Until it can, neither this version of <code>{processId}</code> nor a later one comes into use, and who calls another process of its file is not known. Tell whoever runs the platform: the log of the platform server names it.</p>
      ) : (
        <p>This version is from before an update of the platform, and its file cannot be read any more. If it contains a second process, who calls that one is not known.</p>
      )}
      {otherNumbers.length === 0 ? null : (
        <p>The engine counts every file with a process in it, so its numbers can differ from those of your uploads. In the engine this upload is {listOf(otherNumbers.map(
          (number) => <><code>{number.processId}</code> version {number.version}</>))}.</p>
      )}
      {calls === null ? <p>The engine no longer tells which versions this one calls.</p>
        : calls.listed.length === 0 ? null : <CalledVersions answer={answer} calls={calls} />}
      {callersInForce.listed.length === 0 ? null : <CallersInForce answer={answer} further={further} />}
      <UnnamedEntries count={lacking[0] === 0 ? undefined : lacking[0]} one="process that calls this one" many="processes that call this one">So this list of callers is not complete.</UnnamedEntries>
      {olderCallers.listed.length === 0 ? null : <OlderCallers callers={olderCallers} />}
      <UnnamedEntries count={lacking[1] === 0 ? undefined : lacking[1]} one="older version that calls this one" many="older versions that call this one">Instances of such a version that still run use this one.</UnnamedEntries>
      {isCalled ? (
        <p>
          An instance of a called process belongs to the instance that calls it: it is not listed under the called process, whose step counts leave it out.
          Instances that wait inside a calling process are not reached from here. Open the calling process.
        </p>
      ) : null}
    </section>
  );
}

/** What holds a version up and what ends it: by itself, by a deployment of another process, or by a later version of this one. */
function PendingVersion({ answer: { processId, version, waitsFor, refusal, needsOperator, areProcessesKnown, pendingCallers: { listed, more } } }: Readonly<{ answer: DefinitionCallsResponse }>) {
  return (
    <>
      <p>
        The engine has not taken this version yet, so it cannot be started or called.{version === 1 ? null : ` ${versionBeforeText}`}
        {refusal === null ? null : <> It cannot be taken with the processes it calls as they are now.</>}
        {!areProcessesKnown || (needsOperator !== true && refusal !== null) ? null
          : needsOperator === true ? <> The file is saved, so do not send it again. But the platform cannot read a record that it needs before the engine can take the version, and waiting alone does not change that. Tell whoever runs the platform: the log of the platform server names the record.</>
          : <> The platform asks for it again by itself. This can take up to five minutes.</>}
        {waitsFor === null ? null : <> It waits for <code>{waitsFor.processId}</code>, which it calls: {waitsFor.version === null
          ? <>a file of <code>{waitsFor.file}</code></> : <>version {waitsFor.version} of <code>{waitsFor.file}</code></>} was sent earlier and is not taken yet either.</>}
      </p>
      {refusal === null ? null : (
        <>
          <p><strong>{refusal.evidence ?? refusal.code}</strong></p>
          {needsOperator === true ? null : (
            <p>
              This version need not be sent again: once the reason is gone, the platform takes it by itself, which can take five minutes.
              To give it up, deploy a later version of <code>{processId}</code>, which takes its place.
            </p>
          )}
        </>
      )}
      {listed.length === 0 ? null : (
        <p>
          {listed.length + more === 1 ? "Another version waits" : "Other versions wait"} for this one:{" "}
          {listOf(listed.map((one) => <Link to="/definitions" search={{ process: one.processId, version: one.version }}><code>{one.processId}</code> version {one.version}</Link>))}
          {more === 0 ? null : <> and {more} more</>}.
        </p>
      )}
    </>
  );
}

function CalledVersions({ answer: { numbers }, calls }: Readonly<{ answer: DefinitionCallsResponse; calls: NonNullable<DefinitionCallsResponse["calls"]> }>) {
  // A file can hold a process of which a newer version came with another file, beside one that is still in force.
  const isInForce = ({ caller }: PublicCalledVersion): boolean => numbers.some(({ processId, version, newest }) => processId === caller.processId && version === caller.version && version === newest);
  const passed = new Map(calls.listed.filter((entry) => !isInForce(entry)).map(({ caller }) => [caller.processId, caller]));
  const current = calls.listed.filter(isInForce);
  const behind = current.find(({ available }) => available !== null);
  return (
    <>
      <h3>What this version calls</h3>
      {[...passed.values()].map((caller) => (
        <p key={caller.processId}>
          A newer version of <code>{caller.processId}</code> is deployed. Only instances of version {caller.version} that still run and starts that name it use this one, and what it calls stays as it is.
        </p>
      ))}
      {behind !== undefined ? <><Effect {...behind} steps={calls.steps} />{calls.steps.cycle === null && calls.steps.isUnknown !== true ? <Update caller={behind.caller} update={calls} /> : null}</>
        : current.length > 0 ? <p>These versions stay the same for this version, also when newer ones are deployed.</p> : null}
      <ul className={styles.entries}>
        {calls.listed.map(({ caller, path, available }) => {
          const { processId: called } = path.at(-1)!;
          return <li key={wayKey([caller, ...path])}><Way path={[caller, ...path]} />{available === null ? null : <>: <code>{called}</code> version {available} is available</>}</li>;
        })}
      </ul>
      {calls.more === 0 ? null : <p>{calls.more} more called versions are not listed. The page of each called version tells what that one calls.</p>}
    </>
  );
}

function CallersInForce({ answer: { numbers, callersInForce }, further }: Readonly<{ answer: DefinitionCallsResponse; further: FurtherCallers }>) {
  const known = new Set(callersInForce.listed.map(({ caller }) => caller.processId));
  // A deployment between two parts can move a caller into the second one, which then tells it twice.
  const listed = [...callersInForce.listed, ...further.listed.filter(({ caller }) => !known.has(caller.processId) && known.add(caller.processId))];
  const behind = listed.filter(({ available }) => available !== null);
  const current = listed.filter(({ available }) => available === null);
  const called = [...new Set(behind.map(({ path }) => path.at(-1)!.processId))];
  const count = `${String(callersInForce.behind)} ${callersInForce.behind === 1 ? "process still uses" : "processes still use"}`;
  return (
    <>
      <h3>Processes that call it</h3>
      {behind.length === 0 ? null : (
        <>
          <p><strong>{count} an older version of {called.length === 1 && (numbers.length === 1 || behind.length === callersInForce.behind) ? <code>{called[0]}</code> : "a process of this file"}.</strong></p>
          <ul className={styles.entries}>{behind.map((entry) => <CallerBehind key={keyOf(entry.caller)} entry={entry} />)}</ul>
        </>
      )}
      {current.length === 0 ? null : (
        <>
          <p>{callersInForce.total - callersInForce.behind === 1 ? "This process calls" : "These processes call"} the newest version:</p>
          <ul className={styles.entries}>{current.map(({ caller, path }) => <li key={keyOf(caller)}><Way path={[caller, ...path]} /></li>)}</ul>
        </>
      )}
      {further.nextCursor === null ? null : (
        <>
          <p>{listed.length} of {callersInForce.total} processes are listed, those that use an older version first.</p>
          {further.hasFailed ? <p role="status">The next processes could not be read.</p> : null}
          <Button everyPress variant={ButtonVariant.Secondary} isPending={further.isPending} onPress={() => { void further.load(); }}>Load more processes</Button>
        </>
      )}
    </>
  );
}

function CallerBehind({ entry }: Readonly<{ entry: PublicCallerInForce }>) {
  return (
    <li>
      <Effect caller={entry.caller} path={entry.path} available={entry.available} steps={entry.steps} />
      {entry.steps.cycle === null && entry.steps.isUnknown !== true ? <Update caller={entry.caller} update={entry} /> : null}
      <p>Now: <Way path={[entry.caller, ...entry.path]} /></p>
    </li>
  );
}

/** What the older version means for a person's instances, before any other fact. */
function Effect({ caller, path, available, steps }: Readonly<{
  caller: PublicProcessVersion; path: readonly PublicProcessVersion[]; available: number | null; steps: PublicDeploymentSteps;
}>) {
  const called = path.at(-1)!;
  const through = path.slice(0, -1);
  const isOneStep = steps.listed.length + steps.more === 1;
  return (
    <p>
      <code>{called.processId}</code> version {available} is deployed. <Version of={caller} /> still calls <Version of={called} />
      {through.length === 0 ? null : <> through {listOf(through.map((one) => <Version of={one} />))}</>}, even for instances started tomorrow.{" "}
      {steps.cycle !== null ? (
        <>
          Deploying again does not change that, however often: the file of <code>{steps.cycle.calledFrom}</code> calls <code>{steps.cycle.processId}</code>, which comes with the file
          of <code>{steps.cycle.file}</code>, and that file calls the first one in turn. Move <code>{steps.cycle.processId}</code> to a file of its own.
        </>
      ) : steps.isUnknown === true ? (
        <>What to deploy to use version {available} cannot be told, because the platform cannot read its record of a version on the way. Tell whoever runs the platform: the log of the platform server names it.</>
      ) : isOneStep ? <>Deploy a new version of <code>{caller.processId}</code> to use version {available}.</> : <>To use version {available}, deploy the files below in their order.</>}{" "}
      Existing instances of <code>{caller.processId}</code>, and starts that name version {caller.version}, keep version {called.version}.
    </p>
  );
}

/** Every version that would change, and the files to deploy where one is not enough. A person deploys each file: there is no button for all. */
function Update({ caller, update: { changes, steps } }: Readonly<{ caller: PublicProcessVersion; update: PublicCallUpdate }>) {
  return (
    <>
      {changes.listed.length === 0 ? <p>Deploying <code>{caller.processId}</code> alone would change nothing yet.</p> : (
        <>
          <p>Deploying <code>{caller.processId}</code> again would change now:</p>
          <ul>
            {changes.listed.map((change) => <li key={change.processId}><Change change={change} /></li>)}
            {changes.more === 0 ? null : <li>{changes.more} more, which the page of the new version lists</li>}
          </ul>
        </>
      )}
      <Steps steps={steps} />
    </>
  );
}

function Steps({ steps }: Readonly<{ steps: PublicDeploymentSteps }>) {
  if (steps.listed.length + steps.more < 2) return null;
  return (
    <ol>
      {steps.listed.map(({ processId, file }, index) => (
        <li key={file}>
          Deploy <code>{processId}</code>{file === processId ? null : <>, which is in the file of <code>{file}</code></>}
          {index === 0 ? ", and see on its page that the new version calls the newest ones." : ", and see that it calls the version deployed before."}
        </li>
      ))}
      {steps.more === 0 ? null : <li>{steps.more} more files, which this page lists once the first ones are deployed</li>}
    </ol>
  );
}

function Change({ change: { processId, from, to } }: Readonly<{ change: PublicCallChange }>) {
  const versions = (numbers: readonly number[]): string => `version${numbers.length === 1 ? "" : "s"} ${new Intl.ListFormat("en").format(numbers.map(String))}`;
  if (from.length === 0) return <><code>{processId}</code> {versions(to)}, not called so far</>;
  if (to.length === 0) return <><code>{processId}</code> {versions(from)} would no longer be called</>;
  return <><code>{processId}</code>: {versions(to)} instead of {versions(from)}</>;
}

function OlderCallers({ callers: { listed, more } }: Readonly<{ callers: Readonly<{ listed: readonly PublicOlderCaller[]; more: number }> }>) {
  return (
    <>
      <h3>Older versions that call it</h3>
      <p>Instances of these versions that still run use it, and so do starts that name one of them.</p>
      <ul className={styles.entries}>
        {listed.map(({ caller, called }) => <li key={keyOf(caller)}><Version of={caller} /> calls {listOf(called.map((one) => <Version of={one} />))}</li>)}
      </ul>
      {more === 0 ? null : <p>{more} more older versions are not listed. The page of each version tells what it calls.</p>}
    </>
  );
}

const keyOf = ({ processId, version }: PublicProcessVersion): string => `${processId}:${String(version)}`;
const wayKey = (path: readonly PublicProcessVersion[]): string => JSON.stringify(path.map(keyOf));

function Way({ path }: Readonly<{ path: readonly PublicProcessVersion[] }>) {
  return path.map((one, index) => <Fragment key={keyOf(one)}>{index === 0 ? null : <> <span aria-hidden="true">→</span><span className={styles.spoken}>calls</span> </>}<Version of={one} /></Fragment>);
}

/** A process by the engine's number, as a way to the page of the file it came with. */
function Version({ of: { processId, version, upload } }: Readonly<{ of: PublicProcessVersion }>) {
  const name = <><code>{processId}</code> version {version}</>;
  if (upload === null) return <>{name} (this platform does not know this version)</>;
  const isSame = upload.processId === processId && upload.version === version;
  return (
    <>
      <Link to="/definitions" search={{ process: upload.processId, version: upload.version }}>{name}</Link>
      {isSame ? null : <> (your upload {upload.version}{upload.processId === processId ? null : <> of <code>{upload.processId}</code></>})</>}
    </>
  );
}

function listOf(entries: readonly ReactNode[]): ReactNode {
  return entries.map((entry, index) => <Fragment key={index}>{index === 0 ? null : index === entries.length - 1 ? " and " : ", "}{entry}</Fragment>);
}
