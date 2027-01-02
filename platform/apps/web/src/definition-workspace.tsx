import { Link } from "@tanstack/react-router";
import { Button, ButtonVariant, InlineDisclosure, ModalDialog } from "@bpmn-lean/platform-ui-kit";
import { DefinitionDeployStatus, TimerStartSetter, TimerStartState, TimerStartWish, decodeTimerStartWish, engineTextMaximumBytes } from "@bpmn-lean/platform-contracts";
import type {
  DefinitionDeployResult,
  DefinitionNoticesResponse,
  DeployedDefinitionVersion,
  DeploymentNotice,
  PublicProcessInstanceIdentity,
  PublicTimerStart,
} from "@bpmn-lean/platform-contracts";
import { useEffect, useId, useRef, useState } from "react";
import type { FormEvent, ReactNode } from "react";

import { DefinitionCalls } from "./definition-calls.tsx";
import { DefinitionDecisionFiles } from "./definition-decision-files.tsx";
import { DefinitionDiagram } from "./definition-diagram";
import type { CorrelatedMessageApi } from "./correlated-message-api.ts";
import { CorrelatedMessagePanel } from "./correlated-message-panel.tsx";
import { DefinitionSchedulePanel } from "./definition-schedule-panel";
import { DefinitionStartAttempts } from "./definition-start-attempt.ts";
import { OpenRequests, tabStorage } from "./open-requests.ts";
import { DefinitionStartPanel } from "./definition-start-panel";
import type { DefinitionScheduleApiClient } from "./definition-schedule-api";
import type { DefinitionApiClient } from "./definitions-api";
import { EndedInstances } from "./ended-instances.tsx";
import { LostVersionsQuestion } from "./lost-versions.tsx";
import { UnnamedEntries } from "./unnamed-entries.tsx";
import type { MessageStartPublicationApiClient } from "./message-start-publication-api";
import { MessageStartPublicationPanel } from "./message-start-publication-panel";
import { versionFormKey } from "./navigation/route-search.ts";
import type { DefinitionSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import { OperatorOnly } from "./operator-only.tsx";
import { ProcessDescriptionLink } from "./process-description-link.tsx";
import { RefreshNote } from "./refresh-note.tsx";
import type { OperatorRight } from "./signed-in-person.ts";
import { NotReadAgain, OldReading } from "./unread-instances.tsx";
import { choiceText, notStartedAsChosenText, sourceText, stateText, zonedDate } from "./timer-start-texts.ts";
import styles from "./definition-workspace.module.css";

export type DefinitionWorkspaceProps = Readonly<{
  navigation?: WorkspaceNavigation<DefinitionSearch>;
  api: DefinitionApiClient;
  operator: OperatorRight;
  correlatedMessageApi: CorrelatedMessageApi;
  definitions: ReadonlyArray<DeployedDefinitionVersion>;
  deployment: DefinitionDeployResult | null;
  /** What was chosen for the timer at that deployment, `null` for no choice. */
  timerChoice: TimerStartWish | null;
  error: string | null;
  loading: boolean;
  /** Since when the lists could not be read again, `null` where that is not to be told. */
  notReadSinceMs: number | null;
  /** Since when they are as they are, where that is long ago and they are being read again. */
  oldSinceMs: number | null;
  messageStartPublicationApi: MessageStartPublicationApiClient;
  onDeploy: (event: FormEvent<HTMLFormElement>) => Promise<boolean>;
  onOpenDefinition: (definition: DeployedDefinitionVersion) => Promise<void>;
  onOpenInstance?: (instance: PublicProcessInstanceIdentity, found: boolean) => void;
  onSelectVersion: (definition: DeployedDefinitionVersion) => void;
  scheduleApi: DefinitionScheduleApiClient;
  selected: DeployedDefinitionVersion | null;
  versions: ReadonlyArray<DeployedDefinitionVersion>;
  /** The numbers among `versions` that the engine had not taken when they were read. */
  pendingVersions: ReadonlyArray<number>;
  /** How many processes, and versions of the shown one, the lists lack because their record is damaged. */
  unnamedDefinitions?: number | undefined;
  unnamedVersions?: number | undefined;
}>;

export function DefinitionWorkspace({
  api,
  operator,
  navigation,
  correlatedMessageApi,
  definitions,
  deployment,
  timerChoice,
  error,
  loading,
  notReadSinceMs,
  oldSinceMs,
  messageStartPublicationApi,
  onDeploy,
  onOpenDefinition,
  onOpenInstance,
  onSelectVersion,
  scheduleApi,
  selected,
  versions,
  pendingVersions,
  unnamedDefinitions,
  unnamedVersions,
}: DefinitionWorkspaceProps) {
  const [deployOpen, setDeployOpen] = useState(false);
  const [deploying, setDeploying] = useState(false);
  const [startAttempts] = useState(() => new DefinitionStartAttempts(undefined, undefined, new OpenRequests(tabStorage())));
  const isNothingSelected = selected === null;
  /* The panels cannot tell this themselves: their effects also end while the workspace is only hidden. */
  useEffect(() => { if (isNothingSelected) startAttempts.requests.hide(); }, [isNothingSelected, startAttempts]);
  async function submitDeployment(event: FormEvent<HTMLFormElement>) {
    event.preventDefault();
    if (deploying || operator.isOperator === false) return;
    setDeploying(true);
    try {
      if (await onDeploy(event)) setDeployOpen(false);
    } finally {
      setDeploying(false);
    }
  }
  return (
    <div className={styles.workspace}>
      <section data-only-shows className={styles.toolbar} aria-label="Definition selection">
        <label>
          Definition
          <select
            value={selected?.processId ?? ""}
            disabled={definitions.length === 0}
            onChange={(event) => {
              const definition = definitions.find(({ processId }) =>
                processId === event.currentTarget.value
              );
              if (definition !== undefined) void onOpenDefinition(definition);
            }}
          >
            {definitions.length === 0 ? <option value="">No definitions</option> : null}
            {definitions.map((definition) => (
              <option key={definition.processId} value={definition.processId}>
                {definition.processId}
              </option>
            ))}
          </select>
        </label>
        <label>
          Version
          <select
            value={selected?.version ?? ""}
            disabled={versions.length === 0}
            onChange={(event) => {
              const version = Number(event.currentTarget.value);
              const definition = versions.find((candidate) => candidate.version === version);
              if (definition !== undefined) onSelectVersion(definition);
            }}
          >
            {versions.map((version) => (
              <option key={version.version} value={version.version}>
                Version {version.version}{pendingVersions.includes(version.version) ? " (not in use yet)" : null}
              </option>
            ))}
          </select>
        </label>
      </section>
      <section className={styles.addDefinition} aria-label="Add a new definition">
        <OperatorOnly operator={operator} what="deploy a process model" otherwise="You can start the processes that are deployed.">
          <p>Or upload a new process model</p>
          {/* Asked again, so that whoever has left the group since hears it before choosing anything. */}
          <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { operator.askAgain(); setDeployOpen(true); }}>Add BPMN definition</Button>
        </OperatorOnly>
      </section>
      <ModalDialog isOpen={deployOpen} title="Add BPMN definition" isDismissable={!deploying} onCancel={() => setDeployOpen(false)}>
        <form onSubmit={(event) => { void submitDeployment(event); }}>
          <div className={styles.deployForm}>
            <p>Choose a BPMN file and the semantic profile it uses. If it has business rule tasks, choose all their DMN files in one selection. Deploying starts no instance, except by an active timer.</p>
            <label>
              BPMN XML file
              <input autoFocus disabled={deploying} name="source" type="file" accept=".bpmn,application/bpmn+xml,application/xml,text/xml" required />
            </label>
            <TimerStartChoice disabled={deploying}>
              <label>
                Semantic profile ID
                {/* guard-exception(7): PLAN P1: a placeholder naming the standards profile, which P1, whose exit extends guard 7 to the platform, replaces */}
                <input disabled={deploying} name="semanticProfile" type="text" placeholder="bpmn-2.0.2" required />
              </label>
            </TimerStartChoice>
            <label>
              DMN files (optional)
              <input disabled={deploying} name="decisionFiles" type="file" accept=".dmn,.xml,application/dmn+xml,application/xml,text/xml" multiple />
            </label>
            <label>
              Source overlay JSON file (optional)
              <input disabled={deploying} name="sourceOverlay" type="file" accept=".json,application/json" />
            </label>
            <p>If the model needs a source overlay, supply its exact file, ID and SHA-256 together.</p>
            <div className={styles.pair}>
              <label>
                Source overlay ID
                <input disabled={deploying} name="sourceOverlayId" type="text" />
              </label>
              <label>
                Source overlay SHA-256
                <input disabled={deploying} name="sourceOverlaySha256" type="text" />
              </label>
            </div>
            <LostVersionsQuestion api={api} disabled={deploying} />
            {error === null ? null : <p className={styles.error} role="alert">{error}</p>}
            {operator.isOperator !== false ? null : (
              <p className={styles.error} role="alert">You are not in the operations group now, and only its members can deploy a process model. What you chose stays here while this dialog is open. Ask one of them, or ask whoever runs the platform to add you to the group.</p>
            )}
            {deployment?.status === DefinitionDeployStatus.Rejected ? <DeploymentResult result={deployment} timerChoice={timerChoice} /> : null}
            {deploying ? <p role="status">Deploying… Please wait for the result before closing this dialog.</p> : null}
          </div>
          <div className={styles.deployActions}>
            <Button everyPress variant={ButtonVariant.Secondary} isDisabled={deploying} onPress={() => setDeployOpen(false)}>Cancel</Button>
            <Button everyPress type="submit" isPending={deploying} isDisabled={operator.isOperator === false}>Deploy definition</Button>
          </div>
        </form>
      </ModalDialog>
      {error === null || deployOpen ? null : <p className={styles.error} role="alert">{error}</p>}
      <UnnamedEntries count={unnamedDefinitions} one="process" many="processes" />
      <UnnamedEntries count={unnamedVersions} one="version of this process" many="versions of this process" />
      <NotReadAgain sinceMs={notReadSinceMs} what="The list of definitions and versions"> Later versions may be missing.</NotReadAgain>
      {!loading ? null
        : selected === null ? <p className={styles.loading} role="status">Refreshing definitions…</p>
          : oldSinceMs === null ? <RefreshNote>Refreshing definitions…</RefreshNote>
            : <OldReading sinceMs={oldSinceMs} what="The list of definitions and versions" />}
      {deployOpen ? null : <DeploymentResult result={deployment} timerChoice={timerChoice} />}
      {selected === null ? (
        <section className={styles.empty}>
          <p>Select {operator.isOperator === true ? "or deploy " : null}a definition to inspect it.</p>
        </section>
      ) : (
        <DefinitionDetails
          key={selected.processId}
          api={api}
          operator={operator}
          startAttempts={startAttempts}
          {...(navigation === undefined ? {} : { navigation })}
          correlatedMessageApi={correlatedMessageApi}
          definition={selected}
          {...(onOpenInstance === undefined ? {} : { onOpenInstance })}
          messageStartPublicationApi={messageStartPublicationApi}
          scheduleApi={scheduleApi}
          deployment={deployment}
        />
      )}
    </div>
  );
}

function DefinitionDetails({
  api,
  operator,
  startAttempts,
  navigation,
  correlatedMessageApi,
  definition,
  onOpenInstance,
  messageStartPublicationApi,
  scheduleApi,
  deployment,
}: Readonly<{
  navigation?: WorkspaceNavigation<DefinitionSearch>;
  api: DefinitionApiClient;
  operator: OperatorRight;
  startAttempts: DefinitionStartAttempts;
  correlatedMessageApi: CorrelatedMessageApi;
  definition: DeployedDefinitionVersion;
  onOpenInstance?: (instance: PublicProcessInstanceIdentity, found: boolean) => void;
  messageStartPublicationApi: MessageStartPublicationApiClient;
  scheduleApi: DefinitionScheduleApiClient;
  deployment: DefinitionDeployResult | null;
}>) {
  const [localTriggers, setLocalTriggers] = useState(false);
  const notices = useVersionNotices({ api, definition, deployment });
  const details = useRef<HTMLElement>(null);
  const triggers = useRef<HTMLDivElement>(null);
  const section = navigation?.search.tab;
  const triggersOpen = navigation === undefined ? localTriggers : section === "triggers";
  useEffect(() => {
    if (section === "start") details.current?.querySelector<HTMLElement>("#start-heading")?.focus();
    else if (section === "triggers") triggers.current?.querySelector<HTMLButtonElement>("button")?.focus();
  }, [section, definition.version]);
  return (
    <section ref={details} data-form-of-version={versionFormKey(definition.processId, definition.version)} className={styles.details} aria-label={`${definition.processId}, version ${definition.version}`}>
      <div className={styles.contextLinks}>
        {navigation === undefined ? null : <ProcessDescriptionLink definition={definition} search={navigation.search} />}
        <Link className={styles.metricsLink} to="/operations" search={{ tab: "metrics", process: definition.processId, version: definition.version }}>View process metrics</Link>
      </div>
      <DefinitionStartPanel
        key={`${definition.processId}:${definition.version}:${definition.source.sha256}:${definition.semanticProfile}`}
        api={api} attempts={startAttempts} definition={definition}
        {...(onOpenInstance === undefined ? {} : { onOpenInstance })}
      />
      <DefinitionDiagram api={api} definition={definition} />
      {/* The deployment told them once, perhaps to somebody else; whoever opens the version later reads them here. */}
      <NoticesReading key={`notices:${definition.processId}:${definition.version}`} reading={notices.reading} readAgain={notices.readAgain} />
      {notices.isToldByDeployment ? null : <EndedInstances reading={notices.reading} />}
      <DefinitionCalls key={`calls:${definition.processId}:${definition.version}`} api={api} definition={definition} />
      <DefinitionDecisionFiles key={`decision-files:${definition.processId}:${definition.version}`} api={api} definition={definition} />
      <div ref={triggers}>
        <InlineDisclosure title="Triggers" isExpanded={triggersOpen} onExpandedChange={(expanded) => {
          if (navigation === undefined) setLocalTriggers(expanded);
          else navigation.navigate({ ...navigation.search, tab: expanded ? "triggers" : "diagram" });
        }}>
          <div className={styles.triggerPanels}>
            <p>Start or continue processes through messages and schedules.</p>
            <CorrelatedMessagePanel key={`correlated-message:${definition.processId}:${definition.version}`} api={correlatedMessageApi} definition={definition} requests={startAttempts.requests} operator={operator} {...(onOpenInstance === undefined ? {} : { onOpenInstance })} />
            <MessageStartPublicationPanel key={`message-publication:${definition.processId}:${definition.version}`} api={messageStartPublicationApi} names={{ reading: notices.read, readAgain: notices.readAgain }} definition={definition} requests={startAttempts.requests} {...(onOpenInstance === undefined ? {} : { onOpenInstance })} />
            <DefinitionSchedulePanel key={`schedule:${definition.processId}:${definition.version}`} api={scheduleApi} definition={definition} operator={operator} />
          </div>
        </InlineDisclosure>
      </div>
    </section>
  );
}

/**
 * Nobody has read the model yet, so the choice is offered for every one and says when it matters. It stands beside the field given as
 * `children`, since a row of its own would make the form taller than the window.
 */
export function TimerStartChoice({ children, disabled }: Readonly<{ children?: ReactNode; disabled: boolean }>) {
  const explanation = useId();
  const [choice, setChoice] = useState<TimerStartWish | null>(null);
  return (
    <>
      <div className={styles.pair}>
        {children}
        <label>
          Timer, if the process has one
          <select name="timerStart" disabled={disabled} value={choice ?? ""} aria-describedby={explanation} onChange={({ currentTarget: { value } }) => {
            setChoice(value === "" ? null : decodeTimerStartWish(value, "The choice for the timer"));
          }}>
            <option value="">Same as the version before</option>
            <option value={TimerStartWish.Active}>Start instances by itself</option>
            <option value={TimerStartWish.Held}>Hold the timer</option>
          </select>
        </label>
      </div>
      <p id={explanation} aria-live="polite">{choiceText(choice)}</p>
    </>
  );
}

/** What the timer of the new version does now, and who decided that. */
function DeployedTimer({ timer, choice }: Readonly<{ timer: PublicTimerStart; choice: TimerStartWish | null }>) {
  const isNotAsChosen = choice === TimerStartWish.Active && timer.state === TimerStartState.Held && timer.setBy.by === TimerStartSetter.Recovered;
  return (
    <div className={styles.notices}>
      <p><strong>Timer:</strong> {stateText(timer)} {isNotAsChosen ? notStartedAsChosenText : `${sourceText(timer)}.`}</p>
      {timer.state === TimerStartState.Active && timer.nextDueAt !== null ? <p>Next start: {zonedDate(timer.nextDueAt)}.</p> : null}
      <Link className={styles.metricsLink} to="/operations" search={{ tab: "timers" }}>View timers in Operations</Link>
    </div>
  );
}

type NoticesAnswer = Readonly<{ answer: DefinitionNoticesResponse } | { error: string }>;

/** What came of asking for a version's notices, `null` until there is an answer or where its deployment told them already, and how to ask again. */
export type VersionNoticesReading = Readonly<{ reading: NoticesAnswer | null; readAgain: () => void }>;

type VersionNoticesProps = Readonly<{
  api: Pick<DefinitionApiClient, "getNotices">;
  definition: DeployedDefinitionVersion;
  /** The answer to a deployment that the page shows: the notices about its version stand there already. */
  deployment: DefinitionDeployResult | null;
}>;

/** With the answer itself as `read`, for what no deployment tells: the names of the Messages that start the process. */
export type VersionReading = VersionNoticesReading & Readonly<{ read: NoticesAnswer | null; isToldByDeployment: boolean }>;

export function useVersionNotices({ api, definition, deployment }: VersionNoticesProps): VersionReading {
  const told = deployment?.status === DefinitionDeployStatus.Deployed && deployment.definition.processId === definition.processId &&
    deployment.definition.version === definition.version;
  const isNeeded = !told || definition.startCapabilities.messageStarts.length > 0;
  const [held, setHeld] = useState<Readonly<{ of: DeployedDefinitionVersion; reading: NoticesAnswer }> | null>(null);
  const [attempt, setAttempt] = useState(0);
  useEffect(() => {
    let current = true;
    setHeld(null);
    if (!isNeeded) return undefined;
    void api.getNotices(definition).then(
      (answer) => { if (current) setHeld({ of: definition, reading: { answer } }); },
      (cause: unknown) => { if (current) setHeld({ of: definition, reading: { error: cause instanceof Error ? cause.message : "Unknown platform failure" } }); },
    );
    return () => { current = false; };
  }, [api, attempt, definition, isNeeded]);
  // The answer of another version stands in the state until the effect above has run.
  const read = held?.of === definition ? held.reading : null;
  return { reading: told ? null : read, read, isToldByDeployment: told, readAgain: () => setAttempt((count) => count + 1) };
}

export function NoticesReading({ reading, readAgain }: VersionNoticesReading) {
  // No word of the reading, which the line on ended instances has: most versions have no notice, and a line that comes and goes would move the panels below while they are pressed.
  if (reading === null) return null;
  if ("answer" in reading) return <NoticesOfVersion answer={reading.answer} />;
  return (
    <div className={styles.notices}>
      <p role="alert">The notices about this version could not be read: {reading.error}</p>
      <Button everyPress variant={ButtonVariant.Secondary} onPress={readAgain}>Read notices again</Button>
    </div>
  );
}

export function NoticesOfVersion({ answer: { notices, isRegisteredOtherwise } }: Readonly<{ answer: DefinitionNoticesResponse }>) {
  if (notices !== null) {
    return <>{isRegisteredOtherwise === undefined ? null : <EarlierReading hasNotices={notices.length > 0} />}<DeploymentNotices notices={notices} /></>;
  }
  return <div className={styles.notices}><p>This version&apos;s files cannot be read, so nobody can tell what of the model the engine ignores. Either the engine is set up otherwise than when they were deployed, or a stored file is missing or damaged. Asking again does not change that. Deploy the files again: the answer says why, or you get a version whose files can be read. If it fails without a reason, a stored file may be damaged, and deploying the same files does not repair it. Then tell an operator of the platform the process and the version.</p></div>;
}

/** Of a version whose start by hand is refused as `host.deployment.programChanged`, before anybody tries it. */
function EarlierReading({ hasNotices }: Readonly<{ hasNotices: boolean }>) {
  return (
    <div className={styles.notices}>
      <p>
        The engine keeps this version as it read the file earlier, and it reads the file differently now. Instances that run already, and those that a timer or another process starts, still follow the earlier reading
        {hasNotices ? ", so what the notices say may not hold for them" : ""}. You cannot start this version here any more: deploy the file again and start the new version.
      </p>
    </div>
  );
}

/** What the deployment accepted but will not execute; it is part of a success, so it carries no error role or color. */
function DeploymentNotices({ notices: all }: Readonly<{ notices: ReadonlyArray<DeploymentNotice> }>) {
  const heading = useId();
  const allRead = !all.some(({ code }) => code === "platform.deploymentUnreadable");
  const lost = all.map((notice) => platformSentence(notice, allRead)).filter((sentence) => sentence !== null);
  const notices = all.filter((notice) => platformSentence(notice, allRead) === null);
  if (notices.length === 0) return lost.length === 0 ? null : <div className={styles.notices}>{lost.map((sentence) => <p key={sentence}>{sentence}</p>)}</div>;
  return (
    <div className={styles.notices}>
      {lost.map((sentence) => <p key={sentence}>{sentence}</p>)}
      <p id={heading}><strong>{notices.length} notice{notices.length === 1 ? "" : "s"} about this model</strong></p>
      <ul aria-labelledby={heading}>
        {notices.map((notice, index) => <li key={`${notice.code}:${index}`}>{noticeSentence(notice)}</li>)}
      </ul>
    </div>
  );
}

/**
 * What the platform says of itself and its engine and of no element of the model, as of the versions that it lost and the engine has;
 * `null` for any other notice.
 * Which version was the current one is known only where every deployment of the engine could be read (`allRead`).
 */
function platformSentence({ code, element, detail }: DeploymentNotice, allRead: boolean): string | null {
  switch (code) {
    case "platform.versionRestored":
      return `The engine had this file as version ${detail} of ${element}, which this platform had lost. It has come back under that number.${allRead ? " The engine had it as the current version." : ""}`;
    case "platform.versionRestoredNotCurrent":
      return `The version has come back under its number. It is not the current one: the engine has a later one of ${element}, version ${detail}.`;
    case "platform.lostVersionReplaced":
      return `Version ${detail} of ${element}, which this platform does not have, was the ${allRead ? "current" : "last readable"} one and is replaced by this one. What it had scheduled has ended and does not come back. Its instances go on, and the platform cannot show them until you restore that version.`;
    case "platform.deploymentUnreadable":
      return `The engine has deployments whose process and version nobody can read. Its own numbers for them: ${detail}. If one was a version that this platform lost, the version deployed now can have got its number.`;
    case "platform.calls":
      return `${element} calls ${detail}. That stays so: it calls a later version only once it is deployed again itself.`;
    case "platform.calledHeldBack":
      return detail;
    case "platform.engineDeploymentsRunningOut":
      return `The engine has taken ${detail} deployments that it can ever take. After the last one it refuses every new version, while the versions it has can still be started. Every deployment counts, also one of an unchanged file: deploy only what changed, and tell the operator of this installation.`;
    default:
      return null;
  }
}

/** A code this page does not know still names what the engine reported, so a newer engine loses nothing here. */
function noticeSentence({ code, element, detail }: DeploymentNotice) {
  switch (code) {
    case "reader.dataArrowIgnored":
      return <>Task <code>{element}</code>: the data arrow drawn from <code>{detail}</code> is ignored, by CIB Seven and by this engine: the arrow itself passes nothing to the task and does not make it wait. If the task is in a loop, keep the arrow, because removing it can change when the loop ends.</>;
    case "reader.inputArrowIgnored":
      return <>Step <code>{element}</code>: the data arrow drawn from <code>{detail}</code> is ignored, by CIB Seven and by this engine: the arrow itself passes nothing to the step and does not make it wait.</>;
    case "reader.outputArrowIgnored":
      return <>Step <code>{element}</code>: the data arrow drawn to <code>{detail}</code> is ignored, by CIB Seven and by this engine: the arrow writes nothing to this data.</>;
    case "platform.taskWithoutGroup":
      if (detail === "assignee") {
        return <>Task <code>{element}</code>: it is for one person, and the model names no group beside them. Nobody else sees it in Tasks. If that person cannot do it, an operator has to free it under Claimed tasks, and then only members of the operations group can claim it. So it is from the beginning where an expression names nobody. Name one candidate group as well if others are to take over.</>;
      }
      return <>Task <code>{element}</code>: the model names no group for it, so only members of the operations group see it in Tasks, where they can claim and complete it. Name one candidate group for the people who are to do it.</>;
    case "platform.taskForOnePerson":
      return <>Task <code>{element}</code>: it is for one person first. Its candidate group sees nothing of it in Tasks until that person releases it or an operator frees it under Claimed tasks. Where an expression names nobody, the group sees it from the beginning. Leave the assignee out if the whole group is to see it at once.</>;
    case "platform.taskNotClaimable":
      return <>Task <code>{element}</code>: {claimHindrances[detail] ?? `its ${detail} is not supported`}, so nobody can claim it in Tasks. {unclaimedTaskText}</>;
    case "platform.taskPerhapsNotClaimable":
      return <>Task <code>{element}</code>: {claimHindrances[detail] ?? `its ${detail} is not supported`} if an expression says so as the task opens, and then nobody can claim it in Tasks. {unclaimedTaskText}</>;
    case "platform.entryNotKept":
    case "platform.entryNotDeclared":
    case "platform.fieldNamedLikeLoopCounter":
      return <>Task <code>{element}</code>: {detail}</>;
    case "platform.messageStartNeedsContent":
      return <>Start Event <code>{element}</code>: {detail}</>;
    case "engine.starterNotGiven":
      return <>Start Event <code>{element}</code>: an instance begun here does not know who started it, and <code>{detail}</code> stays empty. The process has an Event Sub-Process that begins on a condition without interrupting, and the name could begin it twice. Name the one variable the condition is about with <code>camunda:variableName</code>; this helps unless that is <code>{detail}</code> itself. Or mark the start Event <code>camunda:asyncBefore="true"</code>. That keeps the name too, but no start value begins such an Event Sub-Process once more then, and the start is answered before the first step has run.</>;
    case "reader.valueListIgnored":
      return <>Task <code>{element}</code>: its decision has a list of allowed values, first at <code>{detail}</code>. The list is not checked, by CIB Seven or by this engine: a value outside it is compared with the rules like any other.</>;
    case "reader.outputCollectionIgnored":
      return <>Step <code>{element}</code> is repeated and names the list <code>{detail}</code> for its results. That list is not filled, by CIB Seven or by this engine. Values that the repetitions store under one shared name replace each other, so only the last one stays. To keep them all, repeat a Sub-Process and put the step into it, not repeated itself. Give the step an input parameter for its result, such as <code>one</code>, and an output parameter that adds the result to a text that is there before the loop, such as <code>{"${all.concat(one)}"}</code>. All results together can have {engineTextMaximumBytes.toLocaleString("en-US")} plain letters. Nothing limits a single result, so a long one can leave no room for the others: use this for short answers.</>;
    case "reader.ignoredCollectionNamed":
      return <>Step <code>{element}</code> names the list <code>{detail}</code>, which the repeated step does not fill. If <code>{element}</code> reads the list and nothing else fills it, it finds none: it can then wait without end, fail, or go on without it.</>;
    case "reader.retryCycleIgnored":
      return <>Manual Task <code>{element}</code>: its retry cycle <code>{detail}</code> is ignored, by CIB Seven and by this engine. A job of this step that fails is run three times in all, without the pauses of the cycle, and is then shown as an incident. For a cycle that counts, draw the step as a task without a type instead: it does the same, and its cycle is read if it is asynchronous.</>;
    case "reader.retryCycleNotAsynchronous":
      return <>Step <code>{element}</code>: the retry cycle <code>{detail}</code> is ignored, by CIB Seven and by this engine, because the step, or the loop where the cycle stands, is not asynchronous. Work of this step that fails is run three times in all, without the pauses of the cycle, and is then shown as an incident. For the cycle to count, write <code>camunda:asyncBefore="true"</code> at the step or the loop, where the cycle stands.</>;
    case "reader.retryCycleNotInside":
      return <>Step <code>{element}</code>: the retry cycle <code>{detail}</code> is ignored, by CIB Seven and by this engine. It does not count for the steps inside or in the called Process. Write it at each of those steps that may fail, together with <code>camunda:asyncBefore="true"</code>.</>;
    case "reader.retryCycleOwnJobOnly":
      return <>Step <code>{element}</code>: the retry cycle <code>{detail}</code> counts here only for entering or leaving the step, not for work inside it or in the called Process. In CIB Seven it also counts for a step inside that runs before the next wait and before the next asynchronous continuation, if the outer step has an asynchronous start. Write the cycle at each of those steps that may fail as well, together with <code>camunda:asyncBefore="true"</code>.</>;
    case "reader.historyDaysNotUnderstood":
      return <>Process <code>{element}</code>: the value <code>{detail}</code> of <code>camunda:historyTimeToLive</code> was not understood. Instances of this version are never deleted. Write whole days, such as <code>P365D</code>, and deploy the file again. Instances that were started before stay with this version.</>;
    case "reader.historyDaysNameNotRead":
      return <>Process <code>{element}</code>: <code>{detail}</code> is not read, because its namespace is another than CIB Seven&apos;s. Only <code>camunda:historyTimeToLive</code> counts, with the prefix for <code>http://camunda.org/schema/1.0/bpmn</code>. Without it, instances of this version are never deleted. If its days are not the ones you want, write them there and deploy the file again. Instances that were started before stay with this version.</>;
    case "reader.historyDaysOfOtherProcess":
      return <>Only the days of Process <code>{element}</code> count for ended instances of this version, which is named after it. The file gives other Processes days too, and these count nowhere: <code>{detail}</code>. For a Process to have days of its own, deploy it in a file of its own.</>;
    default:
      return <>Element <code>{element}</code>: the engine reported a notice this page cannot explain, <code>{code}</code> about <code>{detail}</code>.</>;
  }
}

/** What keeps a task out of Tasks for good, by `UnsupportedTaskReason`. */
const claimHindrances: Readonly<Record<string, string>> = {
  assignee: "the name of the person it is for is not supported",
  candidateUsers: "it names candidate users",
  formFieldKey: "the name of its form field is not supported",
  formFieldType: "the type of its form field is not supported",
  formKey: "it uses a form key, which names a form of another application",
  groupName: "the name of its candidate group is not supported",
  severalFormFields: "its form has several fields",
  severalGroups: "it names several candidate groups",
};

/** True of every task that nobody can claim, whatever else keeps it out of Tasks besides the reason that the notice names. */
const unclaimedTaskText = "The instance then waits there until a program completes the task or an operator cancels the instance. For people to do it in Tasks, it needs one candidate group or one person as its assignee, no candidate users, no form key and at most one form field (camunda:formField), of type string or boolean. Without either, only the operations group can do it.";

/** The most findings shown of a refusal, since a large DMN file can have a hundred. */
const shownFindings = 20;

/** The engine's one diagnostic that judges nothing of the model. */
const noVerdictCode = "host.admission.noVerdict";

function DeploymentResult({ result, timerChoice }: Readonly<{ result: DefinitionDeployResult | null; timerChoice: TimerStartWish | null }>) {
  if (result === null) return null;
  switch (result.status) {
    case DefinitionDeployStatus.Deployed:
      return (
        <section className={`${styles.result} ${styles.accepted}`} aria-live="polite">
          <strong>Admitted and deployed</strong>
          <span>{result.definition.processId}, version {result.definition.version}</span>
          {result.timerStart === null ? null : <DeployedTimer timer={result.timerStart} choice={timerChoice} />}
          <DeploymentNotices notices={result.notices} />
          <EndedInstances reading={{ answer: result }} />
        </section>
      );
    case DefinitionDeployStatus.Rejected:
      return (
        <section className={`${styles.result} ${styles.rejected}`} aria-live="polite">
          <strong>Not deployed</strong>
          <p>
            {result.diagnostics.some(({ code }) => code === noVerdictCode) ? "The engine did not finish checking this model."
              : <>The engine returned {result.diagnostics.length} admission finding{result.diagnostics.length === 1 ? "" : "s"}.</>}
          </p>
          <ol>
            {result.diagnostics.slice(0, shownFindings).map((diagnostic, index) => (
              <li key={`${diagnostic.code}:${index}`}>
                <code>{diagnostic.code}</code>: {diagnostic.evidence}
                {diagnostic.element === null ? null : (
                  <small>Element <code>{diagnostic.element}</code></small>
                )}
              </li>
            ))}
          </ol>
          {result.diagnostics.length <= shownFindings ? null : <p>and {result.diagnostics.length - shownFindings} more</p>}
        </section>
      );
  }
}
