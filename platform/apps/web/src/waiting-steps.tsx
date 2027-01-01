import { WaitingCause } from "@bpmn-lean/platform-contracts";
import type { PublicAwaitedStep, PublicProcessInstanceIdentity, PublicWaitingCause, PublicWaitingInstance, PublicWaitingSteps } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { Fragment } from "react";
import type { ReactElement, ReactNode } from "react";

import { EntryMark } from "./entry-mark.tsx";
import { CalledInstance } from "./listed-step.tsx";
import { zonedDate } from "./timer-start-texts.ts";
import styles from "./waiting-steps.module.css";

const heading = "Steps that are due and wait";
/** How many Timers and automatic steps the engine lets one instance have open (`host.capacity.pendingTimers`). */
const places = 64;

type Opening = Readonly<{ openInstance?: (processInstanceId: string) => void }>;

/**
 * The instances with due steps that wait: for steps of them that have not finished, after they have done very much, for a free place, for
 * dates due before theirs, or for the Signals they sent earlier. That is no failure and there is no operation on it. The words for `calls`
 * hold for every kind of step on both sides: a Script or a step that no Worker has taken may hold the others, and Timers, automatic
 * steps and repeats of failed steps wait alike.
 */
export function WaitingStepsSection({ waiting: { instances, moreInstances, notKnown, moreNotKnown }, openInstance }: Opening & Readonly<{ waiting: PublicWaitingSteps }>) {
  const opening = openInstance === undefined ? {} : { openInstance };
  return (
    <section className={styles.waiting} data-ui="waiting-steps" aria-label={heading}>
      <h3>{heading}</h3>
      <ul>
        {instances.map((entry) => <Waiting key={entry.hostingInstance.processInstanceId} entry={entry} {...opening} />)}
        {notKnown.map((instance) => (
          <li key={instance.processInstanceId}>
            <p>Which steps of this instance wait is not known.</p>
            <p><Instance instance={instance} {...opening} /></p>
          </li>
        ))}
      </ul>
      {moreInstances === 0 ? null : <p>{moreInstances === 1 ? "And 1 more instance has waiting steps and is not listed here." : `And ${moreInstances} more instances have waiting steps and are not listed here.`}</p>}
      {moreNotKnown === 0 ? null : <p>Of {moreNotKnown} more {moreNotKnown === 1 ? "instance" : "instances"} it is not known either which steps wait.</p>}
    </section>
  );
}

function Waiting({ entry, openInstance }: Opening & Readonly<{ entry: PublicWaitingInstance }>) {
  const { hostingInstance, occurrence, dueAt, moreSteps, mayBeOver } = entry;
  return (
    <li>
      <p>
        <StepName step={entry} /> was due on <time dateTime={dueAt}>{zonedDate(dueAt)}</time> and waits{moreSteps === 0 ? "" : moreSteps === 1 ? ", as does 1 other step of this instance" : `, as do ${moreSteps} other steps of this instance`}.
        {" "}<WhatItWaitsFor cause={entry} own={occurrence.processInstanceId} hosting={hostingInstance.processInstanceId} standstillPage="this page" />
      </p>
      <p>
        <Instance instance={hostingInstance} {...(openInstance === undefined ? {} : { openInstance })}><CalledInstance hosting={hostingInstance.processInstanceId} own={occurrence.processInstanceId} /></Instance>
        <EntryMark mayBeOver={mayBeOver}>{moreSteps === 0 ? "This step may no longer be waiting." : "These steps may no longer be waiting."}</EntryMark>
      </p>
    </li>
  );
}

/** The named steps as one reads them: `a`, `a and b`, or with further runs `a, b, c and 2 other runs of steps`. */
function Names({ steps, more }: Readonly<{ steps: readonly PublicAwaitedStep[]; more: number }>) {
  return steps.map((step, index) => (
    <Fragment key={JSON.stringify([step.occurrence.processInstanceId, step.occurrence.elementId])}>
      {index === 0 ? null : more === 0 && index === steps.length - 1 ? " and " : ", "}<StepName step={step} />
    </Fragment>
  )).concat(more === 0 ? [] : [<Fragment key="more">{more === 1 ? " and 1 other run of a step" : ` and ${more} other runs of steps`}</Fragment>]);
}

/**
 * What a step waits for and what can be done; `standstillPage` names the page that tells whether messages and new starts stand
 * still. Cancel Process is no way out while Signals are not delivered: the engine does not confirm it until they are.
 */
export function WhatItWaitsFor({ cause, own, hosting, standstillPage }: Readonly<{
  cause: PublicWaitingCause;
  /** The instance of the step that waits, and the one that it is part of or is itself. */
  own: string; hosting: string;
  standstillPage: "this page" | "the Incidents page";
}>): ReactElement {
  switch (cause.cause) {
    case WaitingCause.Calls: {
      const { awaitedSteps, moreAwaitedCalls } = cause;
      const several = awaitedSteps.length + moreAwaitedCalls > 1;
      return (
        <>
          This instance has done very much while <Names steps={awaitedSteps} more={moreAwaitedCalls} /> {several ? "have" : "has"} not finished.
          {" "}It goes on once {several ? "they have" : "that has"} finished.
          {" "}If it takes long, look whether {several ? "their Workers or services run" : "its Worker or service runs"}, or end the instance with <strong>Cancel Process</strong>.
        </>
      );
    }
    case WaitingCause.FreePlace:
      return (
        <>
          It waits for a free place, since this instance has nearly as many Timers and automatic steps open as it may have ({places}).
          {" "}It is looked at again when <StepName step={cause.follows} /><Elsewhere own={own} followed={cause.follows.occurrence.processInstanceId} hosting={hosting} />, due on <time dateTime={cause.followsDueAt}>{zonedDate(cause.followsDueAt)}</time>, has ended.
        </>
      );
    case WaitingCause.EarlierDates:
      return (
        <>
          It waits for earlier dates: it follows <StepName step={cause.follows} /><Elsewhere own={own} followed={cause.follows.occurrence.processInstanceId} hosting={hosting} />.
          {" "}If those dates never end, as in a loop that repeats a date already passed, end the instance with <strong>Cancel Process</strong>.
        </>
      );
    case WaitingCause.EarlierSignals:
      return (
        <>
          It goes on by itself once the Signals that this instance sent earlier are delivered.
          {" "}That usually takes a moment, but after a new start of the engine Workers it can take half an hour or more.
          {" "}If that takes long, look whether an engine Worker runs and whether {standstillPage} says “Messages and new starts stand still”.
        </>
      );
  }
}

/** Which instance a followed step is of, where it is not that of the step that waits. */
function Elsewhere({ own, followed, hosting }: Readonly<{ own: string; followed: string; hosting: string }>): ReactElement | null {
  if (followed === own) return null;
  return followed === hosting ? <> in instance <code>{followed}</code></> : <CalledInstance hosting={own} own={followed} />;
}

function Instance({ instance: { processInstanceId, definition: { processId, version } }, openInstance, children }: Opening & Readonly<{ instance: PublicProcessInstanceIdentity; children?: ReactNode }>) {
  return (
    <>
      Process <code>{processId}</code> version {version}, instance {openInstance === undefined ? <code>{processInstanceId}</code> : (
        <Button aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
          {processInstanceId}
        </Button>
      )}
      {children}
    </>
  );
}

function StepName({ step: { occurrence, stepName } }: Readonly<{ step: PublicAwaitedStep }>) {
  return stepName === undefined ? <code>{occurrence.elementId}</code> : <>“{stepName}”</>;
}
