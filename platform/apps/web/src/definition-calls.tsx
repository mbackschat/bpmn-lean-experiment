import { DefinitionEngineState } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionCallsResponse,
  DeployedDefinitionVersion,
  PublicCallChange,
  PublicCallerInForce,
  PublicCallUpdate,
  PublicOlderCaller,
  PublicProcessVersion,
} from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { Link } from "@tanstack/react-router";
import { Fragment, useCallback, useEffect } from "react";
import type { ReactNode } from "react";

import styles from "./definition-calls.module.css";
import type { DefinitionApiClient } from "./definitions-api.ts";
import { usePagePart } from "./page-part.ts";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";

/** Which versions of other files' processes a version calls, and who calls its own. A version with neither shows nothing, as do its first moments. */
export function DefinitionCalls({ api, definition }: Readonly<{ api: Pick<DefinitionApiClient, "getCalls">; definition: DeployedDefinitionVersion }>) {
  const { view, load } = useCallsOfVersion(api, definition);
  if (view === null) return null;
  const again = <Button variant={ButtonVariant.Secondary} onPress={() => { void load(); }}>Read the calls again</Button>;
  if (view === "unknown") {
    return (
      <section className={styles.panel} aria-label="Calls between processes">
        <p role="status">What this version calls and which processes call it could not be read.</p>
        {again}
      </section>
    );
  }
  return <CallsOfVersion answer={view} again={view.state === DefinitionEngineState.Pending ? again : null} />;
}

/** The calls, read again while the page stands open: sooner while the engine has not taken the version, which ends by itself. */
export function useCallsOfVersion(api: Pick<DefinitionApiClient, "getCalls">, definition: DeployedDefinitionVersion) {
  const { view, load, loadAgain } = usePagePart(useCallback(async () => await api.getCalls(definition), [api, definition]));
  useEffect(() => { void load(); }, [load]);
  const isAwaited = view !== null && view !== "unknown" && view.state === DefinitionEngineState.Pending;
  useReadAgain({ isOn: true, readAtMs: null, afterMs: isAwaited ? readAgainAfterMs.waiting : readAgainAfterMs.quiet, read: loadAgain });
  return { view, load };
}

export function CallsOfVersion({ answer, again }: Readonly<{ answer: DefinitionCallsResponse; again: ReactNode }>) {
  const { processId, version, state, waitsFor, numbers, calls, callersInForce, olderCallers } = answer;
  const isCalled = callersInForce.listed.length + olderCallers.listed.length > 0;
  if (state !== DefinitionEngineState.Pending && calls !== null && calls.listed.length === 0 && !isCalled) return null;
  const otherNumbers = numbers.filter((number) => number.processId !== processId || number.version !== version);
  return (
    <section className={styles.panel} aria-labelledby="definition-calls-heading">
      <h2 id="definition-calls-heading">Calls between processes</h2>
      {state === DefinitionEngineState.Pending ? (
        <>
          <p>
            The engine has not taken this version yet, so it cannot be started or called. The platform asks for it again by itself.
            {waitsFor === null ? null : <> It waits for <code>{waitsFor.processId}</code>, which it calls: {waitsFor.version === null
              ? <>a file of <code>{waitsFor.file}</code></> : <>version {waitsFor.version} of <code>{waitsFor.file}</code></>} was sent earlier and is not taken yet either.</>}
          </p>
          {again}
        </>
      ) : null}
      {otherNumbers.length === 0 ? null : (
        <p>The engine counts every file with a process in it, so its numbers can differ from those of your uploads. In the engine this upload is {listOf(otherNumbers.map(
          (number) => <><code>{number.processId}</code> version {number.version}</>))}.</p>
      )}
      {calls === null ? <p>The engine no longer tells which versions this one calls.</p>
        : calls.listed.length === 0 ? null : <CalledVersions answer={answer} calls={calls} />}
      {callersInForce.listed.length === 0 ? null : <CallersInForce callers={callersInForce} />}
      {olderCallers.listed.length === 0 ? null : <OlderCallers callers={olderCallers} />}
      {isCalled ? (
        <p>
          An instance of a called process belongs to the instance that calls it: it is not listed under the called process, whose step counts leave it out.
          Instances that wait inside a calling process are not reached from here. Open the calling process.
        </p>
      ) : null}
    </section>
  );
}

function CalledVersions({ answer: { processId, version, numbers }, calls }: Readonly<{ answer: DefinitionCallsResponse; calls: NonNullable<DefinitionCallsResponse["calls"]> }>) {
  const own = numbers.find((number) => number.processId === processId);
  const isInForce = numbers.some((number) => number.version === number.newest);
  const behind = calls.listed.find(({ available }) => available !== null);
  const caller: PublicProcessVersion = { processId, version: own?.version ?? version, upload: { processId, version } };
  return (
    <>
      <h3>What this version calls</h3>
      {!isInForce ? <p>A newer version is deployed. Only starts that name this one use it, and what it calls stays as it is.</p>
        : behind === undefined ? <p>These versions stay the same for this version, also when newer ones are deployed.</p>
          : <><Effect caller={caller} {...behind} steps={calls.steps} /><Update caller={caller} update={calls} /></>}
      <ul className={styles.entries}>
        {calls.listed.map(({ path, available }) => {
          const { processId: called } = path.at(-1)!;
          return <li key={wayKey(path)}><Way path={[caller, ...path]} />{available === null ? null : <>: <code>{called}</code> version {available} is available</>}</li>;
        })}
      </ul>
      {calls.more === 0 ? null : <p>{calls.more} more called versions are not listed. The page of each called version tells what that one calls.</p>}
    </>
  );
}

function CallersInForce({ callers: { listed, more } }: Readonly<{ callers: DefinitionCallsResponse["callersInForce"] }>) {
  const behind = listed.filter(({ available }) => available !== null);
  const current = listed.filter(({ available }) => available === null);
  const called = [...new Set(behind.map(({ path }) => path.at(-1)!.processId))];
  const count = `${behind.length === listed.length && more > 0 ? "At least " : ""}${String(behind.length)} ${behind.length === 1 ? "process still uses" : "processes still use"}`;
  return (
    <>
      <h3>Processes that call it</h3>
      {behind.length === 0 ? null : (
        <>
          <p><strong>{count} an older version of {called.length === 1 ? <code>{called[0]}</code> : "a process of this file"}.</strong></p>
          <ul className={styles.entries}>{behind.map((entry) => <CallerBehind key={keyOf(entry.caller)} entry={entry} />)}</ul>
        </>
      )}
      {current.length === 0 ? null : (
        <>
          <p>{current.length === 1 ? "This process calls" : "These processes call"} the newest version:</p>
          <ul className={styles.entries}>{current.map(({ caller, path }) => <li key={keyOf(caller)}><Way path={[caller, ...path]} /></li>)}</ul>
        </>
      )}
      {more === 0 ? null : <p>{more} more processes are not listed. Those that use an older version come first, and the page of each process tells what it calls.</p>}
    </>
  );
}

function CallerBehind({ entry }: Readonly<{ entry: PublicCallerInForce }>) {
  return (
    <li>
      <Effect caller={entry.caller} path={entry.path} available={entry.available} steps={entry.steps} />
      <Update caller={entry.caller} update={entry} />
      <p>Now: <Way path={[entry.caller, ...entry.path]} /></p>
    </li>
  );
}

/** What the older version means for a person's instances, before any other fact. */
function Effect({ caller, path, available, steps }: Readonly<{
  caller: PublicProcessVersion; path: readonly PublicProcessVersion[]; available: number | null; steps: PublicCallUpdate["steps"];
}>) {
  const called = path.at(-1)!;
  const through = path.slice(0, -1);
  const isOneStep = steps.listed.length + steps.more === 1;
  return (
    <p>
      <code>{called.processId}</code> version {available} is deployed. <Version of={caller} /> still calls <Version of={called} />
      {through.length === 0 ? null : <> through {listOf(through.map((one) => <Version of={one} />))}</>}, even for instances started tomorrow.{" "}
      {isOneStep ? <>Deploy a new version of <code>{caller.processId}</code> to use version {available}.</> : <>To use version {available}, deploy the files below in their order.</>}{" "}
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
      {steps.listed.length + steps.more < 2 ? null : (
        <ol>
          {steps.listed.map(({ processId, file }, index) => (
            <li key={processId}>
              Deploy <code>{processId}</code>{file === processId ? null : <>, which is in the file of <code>{file}</code></>}
              {index === 0 ? ", and see on its page that the new version calls the newest ones." : ", and see that it calls the version deployed before."}
            </li>
          ))}
          {steps.more === 0 ? null : <li>{steps.more} more files, which this page lists once the first ones are deployed</li>}
        </ol>
      )}
    </>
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
      <p>Only starts that name one of these versions use it.</p>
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
