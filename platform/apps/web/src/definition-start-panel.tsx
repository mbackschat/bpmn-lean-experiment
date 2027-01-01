import { Fragment, useEffect, useId, useRef, useState } from "react";

import { ProcessInstanceStartStatus } from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  ProcessInstanceStartResult,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant, InlineDisclosure } from "@bpmn-lean/platform-ui-kit";

import type { DefinitionApiClient } from "./definitions-api";
import styles from "./definition-start-panel.module.css";
import { startBesideTimerText } from "./timer-start-texts.ts";
import { resolveMuePreviewAlphaStart } from "./mue-preview-alpha-start";
import { findProcessShowcase } from "./process-showcase-catalog.ts";
import { LatestRequest } from "./latest-request.ts";
import { refusedStartMessage } from "./start-refusal.ts";
import { stillAsking } from "./definition-start-attempt.ts";
import type { DefinitionStartAttempts } from "./definition-start-attempt.ts";
import { businessKeyHelpText, prepareDefinitionStartCommand } from "./definition-start-input.ts";
import type { DefinitionStartInput } from "./definition-start-input.ts";
import { isMeantClick, useListClicks, useSpentPress } from "./use-spent-press.ts";
import type { ListEntry } from "./use-spent-press.ts";
import { OpenRequestNotice } from "./open-request-notice.tsx";
import { OpenRequestKind } from "./open-requests.ts";

export type DefinitionStartPanelProps = Readonly<{
  api: DefinitionApiClient;
  /** The page's starts, which outlive this panel: another version gets another panel. */
  attempts: DefinitionStartAttempts;
  definition: DeployedDefinitionVersion;
  /** `found` tells that the start was answered from an instance that the platform found in the engine. */
  onOpenInstance?: (instance: PublicProcessInstanceIdentity, found: boolean) => void;
}>;

export function DefinitionStartPanel({
  api,
  attempts,
  definition,
  onOpenInstance,
}: DefinitionStartPanelProps) {
  const [result, setResult] = useState<ProcessInstanceStartResult | null>(null);
  const [starting, setStarting] = useState(false);
  const [undecided, setUndecided] = useState(false);
  const [isRepeat, setRepeat] = useState(false);
  const [error, setError] = useState<string | null>(null);
  const [inputs, setInputs] = useState<readonly (DefinitionStartInput & Readonly<{ id: number }>)[]>([]);
  const [businessKey, setBusinessKey] = useState("");
  const businessKeyHelp = useId();
  const nextInputId = useRef(0);
  const besideTimer = useId();
  const isTimed = definition.startCapabilities.timerStarts.length > 0;
  const addInputButton = useRef<HTMLButtonElement>(null);
  const startButton = useRef<HTMLButtonElement>(null);
  const anotherButton = useRef<HTMLButtonElement>(null);
  /** When “Start another” last took a click, by the clock of the events. */
  const anotherTakenAt = useRef(-Infinity);
  const businessKeyField = useRef<HTMLInputElement>(null);
  const startPending = useRef(false);
  const automaticNavigation = useRef(new LatestRequest());
  const spent = useSpentPress();
  const startAnother = useId();
  const typed = JSON.stringify([businessKey, inputs.map(({ name, value }) => [name, value])]);
  const isSpent = spent.isSpentOn(typed);
  /* The input rows, and what comes and goes above them: “Remove input” acts at once. */
  const rowClicks = useListClicks(JSON.stringify([isSpent]), inputs.map(({ id }): ListEntry => [String(id)]));
  useEffect(() => () => { automaticNavigation.current.invalidate(); }, []);
  /** This mounting of the panel, which stays the same while the panel is only hidden. */
  const [panel] = useState(() => ({}));
  useEffect(() => { attempts.requests.show(OpenRequestKind.Start, panel); }, [attempts, panel]);
  const alphaStart = resolveMuePreviewAlphaStart(definition);
  const showcase = findProcessShowcase(definition);
  const preset = showcase?.showcase?.start ?? alphaStart?.command ?? null;

  async function start(isAnother = false): Promise<void> {
    // “Start another” sends the values once more, which the Start button refuses.
    if (startPending.current || (!isAnother && spent.refuses(typed))) return;
    startPending.current = true;
    const navigationGeneration = automaticNavigation.current.begin();
    setStarting(true);
    setError(null);
    setResult(null);
    setRepeat(false);
    let isStarted = false;
    try {
      const started = await attempts.start(api, definition, prepareDefinitionStartCommand(inputs, preset, businessKey), () => { setUndecided(true); }, () => { setRepeat(true); });
      setResult(started);
      isStarted = started.status === ProcessInstanceStartStatus.Started;
      if (isStarted) spent.spend(typed);
      // An instance whose start data could not be verified is not opened by itself: its warning stands here.
      if (started.status === ProcessInstanceStartStatus.Started && started.contentCompared && showcase?.showcase?.mode === "guided"
        && automaticNavigation.current.isCurrent(navigationGeneration)) {
        onOpenInstance?.(started.instance, false);
      }
    } catch (cause: unknown) {
      setError(cause instanceof Error ? cause.message : "Unknown platform failure");
    } finally {
      if (!isStarted) {
        // Without an instance the Start button takes its press again, and “Start another” goes with its reason.
        spent.again();
        if (isAnother && anotherButton.current !== null && anotherButton.current === globalThis.document?.activeElement) startButton.current?.focus();
      }
      startPending.current = false;
      setStarting(false);
      setUndecided(false);
    }
  }

  return (
    <section className={styles.panel} aria-labelledby="start-heading">
      <div className={styles.layout}>
        <div>
          <h2 id="start-heading" tabIndex={-1}>Ready to start</h2>
          <p>
            Start a new instance of {showcase?.title ?? definition.processId}, version {definition.version}.
          </p>
        </div>
        <Button ref={startButton} variant={result?.status === ProcessInstanceStartStatus.Started ? ButtonVariant.Secondary : ButtonVariant.Primary} isPending={starting} {...(isTimed || isSpent ? { "aria-describedby": `${isTimed ? besideTimer : ""} ${isSpent ? startAnother : ""}`.trim() } : {})} {...(isSpent ? { "aria-disabled": true } : {})} onPress={() => { void start(); }}>
          {starting ? "Starting…" : `Start version ${definition.version}`}
        </Button>
      </div>
      <div className={styles.waiting} role="status">
        {isSpent ? <>
          <p id={startAnother}>So that a double click starts nothing twice, the Start button now waits. “Start another” starts one more instance with the same business key and values. Quick clicks on it count as one.</p>
          {/* A click and not a press, since only a click says which of a quick series it is. */}
          <Button ref={anotherButton} variant={ButtonVariant.Secondary} {...(starting ? { "aria-disabled": true } : {})} onClick={(event) => {
            if (!isMeantClick(event, anotherTakenAt.current)) return;
            anotherTakenAt.current = event.timeStamp;
            void start(true);
          }}>Start another</Button>
        </> : null}
      </div>
      <OpenRequestNotice requests={attempts.requests} kind={OpenRequestKind.Start} definition={definition} afterwards={businessKeyField} hasStartAnotherAbove={isSpent} />
      {undecided ? <p role="status">{stillAsking}</p> : null}
      {isTimed ? <p className={styles.besideTimer} id={besideTimer}>{startBesideTimerText} Operations, Timers, shows the timer&apos;s next start and whether it is held.</p> : null}
      <div className={styles.businessKey}>
        <label>
          Business key (optional)
          <input ref={businessKeyField} type="text" value={businessKey} disabled={starting} aria-describedby={businessKeyHelp} onChange={(event) => { setBusinessKey(event.currentTarget.value); }} />
        </label>
        <p id={businessKeyHelp}>{businessKeyHelpText}</p>
      </div>
      {preset === null ? (
        <div className={styles.inputs}>
          <h3>Start inputs</h3>
          <p>Add named String values when this definition requires initial data. Values are supplied exactly as entered.</p>
          {inputs.map((input, index) => (
            <Fragment key={input.id}>
              <fieldset className={styles.inputRow} disabled={starting}>
                <legend>Input {index + 1} · String</legend>
                <label>
                  Name
                  <input autoFocus type="text" value={input.name} onChange={(event) => {
                    const name = event.currentTarget.value;
                    setInputs((rows) => rows.map((row) => row.id === input.id ? { ...row, name } : row));
                  }} />
                </label>
                <label>
                  String value
                  <input type="text" value={input.value} onChange={(event) => {
                    const value = event.currentTarget.value;
                    setInputs((rows) => rows.map((row) => row.id === input.id ? { ...row, value } : row));
                  }} />
                </label>
                <Button variant={ButtonVariant.Secondary} isDisabled={starting} aria-label={`Remove input ${index + 1}`} onClick={(click) => {
                  if (!rowClicks.takes(click, String(input.id))) return;
                  setInputs((rows) => rows.filter((row) => row.id !== input.id));
                  addInputButton.current?.focus();
                }}>Remove input</Button>
              </fieldset>
              {rowClicks.told(String(input.id))}
            </Fragment>
          ))}
          <Button ref={addInputButton} variant={ButtonVariant.Secondary} isDisabled={starting} onPress={() => {
            const id = nextInputId.current++;
            setInputs((rows) => [...rows, { id, name: "", value: "" }]);
          }}>Add input</Button>
        </div>
      ) : null}
      {alphaStart === null ? null : (
        <div className={styles.previewInput} data-testid="mue-preview-alpha-start-input">
          <strong>Example input</strong>
          <span>{alphaStart.label}</span>
        </div>
      )}
      {showcase?.showcase === null || showcase === null ? null : (
        <div className={styles.previewInput}>
          <strong>{showcase.title}</strong>
          <p>{showcase.showcase.tryIt}</p>
          {showcase.showcase.mode === "guided" ? <div>
            <strong>Automatic demonstration</strong>
            <p>In the RC demo, simulated participants and services run this example automatically, often within seconds. After Start, we’ll open the instance so you can see its progress, result and History. On other hosts, tasks wait for their participants.</p>
          </div> : null}
          {showcase.showcase.start.initialVariables.length === 0 ? null : (
            <InlineDisclosure title="Showcase start data"><pre>{JSON.stringify(showcase.showcase.start.initialVariables, null, 2)}</pre></InlineDisclosure>
          )}
        </div>
      )}
      {error === null ? null : <p className={styles.error} role="alert">{error}</p>}
      <StartResult result={result} isRepeat={isRepeat} />
      {result?.status === ProcessInstanceStartStatus.Started ? (
        <div className={styles.nextSteps}>
          <h3>What happens next</h3>
          {showcase?.showcase?.mode === "human" ? (
            <p>Open the task inbox, find this process, then claim and complete its tasks. The inbox shows work available to you; a task may take a moment to appear. <a href="#/work">Open task inbox</a></p>
          ) : (
            <p>{showcase?.showcase?.mode === "guided" ? "The showcase host supplies simulated participants and services. " : ""}Open this instance to see its current state, diagram and History.</p>
          )}
          {onOpenInstance === undefined ? null : <Button onPress={() => onOpenInstance(result.instance, !result.contentCompared)}>View instance in Operations</Button>}
        </div>
      ) : null}
    </section>
  );
}

/** What became of the start; an instance whose own start data the platform does not know is told as such. */
export function StartResult({ result, isRepeat = false }: Readonly<{ result: ProcessInstanceStartResult | null; isRepeat?: boolean }>) {
  if (result === null) {
    return null;
  }
  switch (result.status) {
    case ProcessInstanceStartStatus.Started:
      return (
        <div className={`${styles.result} ${styles.accepted}`} aria-live="polite">
          <strong>{result.contentCompared ? "Process instance started" : "This instance already exists"}</strong>
          <span data-testid="started-instance-definition">
            {result.instance.definition.processId}, version {result.instance.definition.version}
          </span>
          <code data-testid="started-instance-id">{result.instance.processInstanceId}</code>
          {result.contentCompared ? null : <p>An earlier request of this start began it. The platform could not verify its original business key or starting values. Check the instance ID against your records before you go on.</p>}
        </div>
      );
    case ProcessInstanceStartStatus.Rejected:
      return (
        <div className={`${styles.result} ${styles.rejected}`} aria-live="polite">
          <strong>{isRepeat ? "This repeat started nothing" : "Process instance not started"}</strong>
          <span>{result.definition.processId}, version {result.definition.version}</span>
          <code>{result.failure.code}</code>
          <p>{result.failure.evidence}</p>
        </div>
      );
    case ProcessInstanceStartStatus.Refused:
      return (
        <div className={`${styles.result} ${styles.rejected}`} aria-live="polite">
          <strong>Process instance not started</strong>
          <span>{result.definition.processId}, version {result.definition.version}</span>
          {result.refusal?.code == null ? null : <code>{result.refusal.code}</code>}
          <p>{refusedStartMessage(result.refusal, "values")}</p>
        </div>
      );
    default:
      return assertNever(result);
  }
}

function assertNever(value: never): never {
  throw new Error(`unexpected process-instance start result: ${String(value)}`);
}
