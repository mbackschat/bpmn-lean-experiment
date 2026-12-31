import type { PublicAwaitedStep, PublicWaitingStep, PublicWaitingSteps } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { Fragment } from "react";

import { EntryMark } from "./entry-mark.tsx";
import { CalledInstance } from "./listed-step.tsx";
import styles from "./waiting-steps.module.css";

const heading = "Steps that wait for a call to end";

/**
 * The due steps that wait because their instance has done very much while a call has not ended. They are no failures and there is no
 * operation on one: they go on by themselves once the calls have ended. A Timer is not named as such, since automatic steps and
 * repeats of failed steps wait too.
 */
export function WaitingStepsSection({ waiting: { steps, moreSteps }, openInstance }: Readonly<{ waiting: PublicWaitingSteps; openInstance?: (processInstanceId: string) => void }>) {
  return (
    <section className={styles.waiting} data-ui="waiting-steps" aria-label={heading}>
      <h3>{heading}</h3>
      <ul>
        {steps.map((step) => <Entry key={entryKey(step)} step={step} {...(openInstance === undefined ? {} : { openInstance })} />)}
      </ul>
      {moreSteps === 0 ? null : <p>{moreSteps === 1 ? "And 1 more step waits that is not listed here." : `And ${moreSteps} more steps wait that are not listed here.`}</p>}
    </section>
  );
}

function Entry({ step, openInstance }: Readonly<{ step: PublicWaitingStep; openInstance?: (processInstanceId: string) => void }>) {
  const { hostingInstance: { processInstanceId, definition: { processId, version } }, occurrence, dueAt, awaitedSteps, moreAwaitedSteps, severalCalls, mayBeOver } = step;
  const several = awaitedSteps.length + moreAwaitedSteps > 1;
  return (
    <li>
      <p>
        <StepName step={step} /> was due on <time dateTime={dueAt}>{dueText(dueAt)}</time> and waits.
        {" "}This instance has done very much while the {several ? "services" : "service"} of <Names steps={awaitedSteps} more={moreAwaitedSteps} /> {several ? "have" : "has"} not answered.
        {" "}It goes on once {severalCalls === true || several ? "those calls have" : "that call has"} ended.
        {" "}If it takes long, ask whoever runs the {several ? "services" : "service"}, or end the instance with <strong>Cancel Process</strong>.
      </p>
      <p>
        Process <code>{processId}</code> version {version}, instance {openInstance === undefined ? <code>{processInstanceId}</code> : (
          <Button aria-label={`Open Process instance ${processInstanceId}`} variant={ButtonVariant.Secondary} onPress={() => { openInstance(processInstanceId); }}>
            {processInstanceId}
          </Button>
        )}
        <CalledInstance hosting={processInstanceId} own={occurrence.processInstanceId} />
        <EntryMark mayBeOver={mayBeOver}>This step may no longer be waiting.</EntryMark>
      </p>
    </li>
  );
}

function StepName({ step: { occurrence, stepName } }: Readonly<{ step: PublicAwaitedStep }>) {
  return stepName === undefined ? <code>{occurrence.elementId}</code> : <>“{stepName}”</>;
}

/** The named steps as one reads them: `a`, `a and b`, or with others left out `a, b, c and 2 more`. */
function Names({ steps, more }: Readonly<{ steps: readonly PublicAwaitedStep[]; more: number }>) {
  return steps.map((step, index) => (
    <Fragment key={JSON.stringify([step.occurrence.processInstanceId, step.occurrence.elementId])}>
      {index === 0 ? null : more === 0 && index === steps.length - 1 ? " and " : ", "}<StepName step={step} />
    </Fragment>
  )).concat(more === 0 ? [] : [<Fragment key="more"> and {more} more</Fragment>]);
}

/** Of a date of this year the year is left out, as it is where people tell a date. */
function dueText(dueAt: string): string {
  const due = new Date(dueAt);
  const year = due.getFullYear() === new Date().getFullYear() ? {} : { year: "numeric" } as const;
  return `${due.toLocaleDateString("en-GB", { day: "numeric", month: "long", ...year })} at ${due.toLocaleTimeString("en-GB", { hour: "2-digit", minute: "2-digit", hourCycle: "h23" })}`;
}

function entryKey({ hostingInstance, occurrence: { processInstanceId, elementId, activation, role } }: PublicWaitingStep): string {
  return JSON.stringify([hostingInstance.processInstanceId, processInstanceId, elementId, activation, role ?? null]);
}
