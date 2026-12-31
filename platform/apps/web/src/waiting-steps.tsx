import type { PublicAwaitedStep, PublicProcessInstanceIdentity, PublicWaitingInstance, PublicWaitingSteps } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { Fragment } from "react";
import type { ReactNode } from "react";

import { EntryMark } from "./entry-mark.tsx";
import { CalledInstance } from "./listed-step.tsx";
import styles from "./waiting-steps.module.css";

const heading = "Steps that wait for other steps to finish";

type Opening = Readonly<{ openInstance?: (processInstanceId: string) => void }>;

/**
 * The instances whose due steps wait because they have done very much while a step of them has not finished. That is no failure
 * and there is no operation on it: the steps go on by themselves. The words hold for every kind of step on both sides: a Script or
 * a step that no Worker has taken may hold the others, and Timers, automatic steps and repeats of failed steps wait alike.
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
  const { hostingInstance, occurrence, dueAt, moreSteps, awaitedSteps, moreAwaitedCalls, mayBeOver } = entry;
  const several = awaitedSteps.length + moreAwaitedCalls > 1;
  return (
    <li>
      <p>
        <StepName step={entry} /> was due on <time dateTime={dueAt}>{dueText(dueAt)}</time> and waits{moreSteps === 0 ? "" : moreSteps === 1 ? ", as does 1 other step of this instance" : `, as do ${moreSteps} other steps of this instance`}.
        {" "}This instance has done very much while <Names steps={awaitedSteps} more={moreAwaitedCalls} /> {several ? "have" : "has"} not finished.
        {" "}It goes on once {several ? "they have" : "that has"} finished.
        {" "}If it takes long, look whether {several ? "their Workers or services run" : "its Worker or service runs"}, or end the instance with <strong>Cancel Process</strong>.
      </p>
      <p>
        <Instance instance={hostingInstance} {...(openInstance === undefined ? {} : { openInstance })}><CalledInstance hosting={hostingInstance.processInstanceId} own={occurrence.processInstanceId} /></Instance>
        <EntryMark mayBeOver={mayBeOver}>{moreSteps === 0 ? "This step may no longer be waiting." : "These steps may no longer be waiting."}</EntryMark>
      </p>
    </li>
  );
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

/** The named steps as one reads them: `a`, `a and b`, or with further runs `a, b, c and 2 other runs of steps`. */
function Names({ steps, more }: Readonly<{ steps: readonly PublicAwaitedStep[]; more: number }>) {
  return steps.map((step, index) => (
    <Fragment key={JSON.stringify([step.occurrence.processInstanceId, step.occurrence.elementId])}>
      {index === 0 ? null : more === 0 && index === steps.length - 1 ? " and " : ", "}<StepName step={step} />
    </Fragment>
  )).concat(more === 0 ? [] : [<Fragment key="more">{more === 1 ? " and 1 other run of a step" : ` and ${more} other runs of steps`}</Fragment>]);
}

/** Of a date of this year the year is left out, as it is where people tell a date. */
function dueText(dueAt: string): string {
  const due = new Date(dueAt);
  const year = due.getFullYear() === new Date().getFullYear() ? {} : { year: "numeric" } as const;
  return `${due.toLocaleDateString("en-GB", { day: "numeric", month: "long", ...year })} at ${due.toLocaleTimeString("en-GB", { hour: "2-digit", minute: "2-digit", hourCycle: "h23" })}`;
}
