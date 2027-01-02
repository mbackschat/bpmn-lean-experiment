import { EngineStandCause, InstanceAsk } from "@bpmn-lean/platform-contracts";
import type { EnginePart, PublicEngineStand, PublicStandingEnginePart } from "@bpmn-lean/platform-contracts";
import { DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";
import type { ReactNode } from "react";

import styles from "./failing-instances.module.css";
import { putBackBoth } from "./engine-population.tsx";
import { failingReasonText, failingStepsHeading } from "./failing-instances.tsx";
import type { FailingInstancesView } from "./failing-instances.tsx";
import { NamedInstance } from "./named-instance.tsx";
import { ToldMessage } from "./unanswered-messages.tsx";

const heading = "Messages and new starts stand still";

const partText: Readonly<Record<EnginePart, string>> = {
  ingress: "The entrance for Messages, Signals, Timer starts and new deployments",
  registryShard: "The record of which instances wait for a Message or a Signal",
  keyShard: "The record of the deployed versions and what starts them",
  deployment: "The program of a deployed version",
  timerStart: "A Timer start that is due",
};

const effectText: Readonly<Record<EnginePart, string>> = {
  ingress: "Every Message, Signal, Timer start and new deployment. A start or a step, Cancel Process included, is not confirmed if it changes which Messages or Signals a Process waits for, or sends a Signal.",
  registryShard: "The next Message or Signal, and all others behind it. A start or a step, Cancel Process included, may not be confirmed if it changes which of them a Process waits for. Once ten of these wait, the engine takes nothing more.",
  keyShard: "The first new deployment that needs it, and then every other one, of any Process. Behind such a deployment, or if it needs the record itself, a Timer start waits too, and all Messages and Signals behind that. Some Processes cannot be started.",
  deployment: "The next Message, Signal or Timer start that has to ask it, and all others behind that one.",
  timerStart: "The Process it starts, which does not begin. Where it is the timer of a version, all its later starts wait behind this one.",
};

const activity = "The pending Activity of the Workflow runPopulationIngress in Temporal";
const mostlyWaits = `Mostly it waits for a Process instance or for a part of its own that the present release cannot continue. ${activity} names the Workflow that did not answer. Where it tells only that its time ran out, its input names the number of the record.`;

const standText: Readonly<Record<Exclude<EngineStandCause, typeof EngineStandCause.InstanceSilent>, Readonly<{ what: string; then: string }>>> = {
  gone: {
    what: "What takes them in the engine has ended, or was never set up.",
    then: `This environment takes no Message, Signal, Timer start or new deployment. A start or a step, Cancel Process included, is not confirmed if it changes which Messages or Signals a Process waits for, or sends a Signal. Check the address, the Namespace and the Task Queue first. If they are right, it matters whether the engine ever took a definition version of this environment: the section "The engine of this environment" on this page tells it. If it did, make no new engine, with which the platform cannot go on. ${putBackBoth} If it never did, nothing is lost: make an engine with the engine Worker's command create-population, and where one has ended, choose another Task Queue for the platform and its engine Worker before.`,
  },
  shardLost: {
    what: "Something the engine keeps its records in was ended or deleted in Temporal.",
    then: `${activity} names the Workflow. Reset that one alone, to its last Workflow Task and without leaving out Updates. This is possible only while Temporal retains it. Once it is gone, so is the way back.`,
  },
  actionFailed: {
    what: "Temporal refuses a call that the engine needs, or somebody failed it there.",
    then: `The engine makes it again, about once a minute. ${activity} tells the cause. Do not complete that Activity by hand.`,
  },
  stepWaits: { what: "What the engine does now has taken more than 15 minutes.", then: mostlyWaits },
  deploymentWaits: {
    what: "A new deployment has taken more than 15 minutes.",
    then: `Others may wait behind it, and then the next Timer start does too, with all Messages and Signals behind that. While its model is still checked, as the pending Activity judgeProgram shows, it waits alone. ${mostlyWaits}`,
  },
};

/** Whether the section itself tells how to change the release. Of an instance that confirms nothing the README does, behind what comes first. */
const mayNeedAnotherRelease = (stand: PublicEngineStand): boolean => stand.cause === EngineStandCause.InstanceSilent ? stand.asked === InstanceAsk.Look
  : stand.cause === EngineStandCause.StepWaits || stand.cause === EngineStandCause.DeploymentWaits;

/** Whether the view tells that the engine stands, so that the page is not empty. */
export function tellsStandingEngine(view: FailingInstancesView): boolean {
  return view !== null && view !== "unknown" && (view.engine.parts.length > 0 || view.engine.ingress.stands.length > 0);
}

/** What stands of the engine itself, which all instances share. No operation of the platform reaches it, so none is offered. */
export function StandingEngineSection({ view, openInstance }: Readonly<{ view: FailingInstancesView; openInstance?: OpenInstance }>) {
  // One sentence for both is enough, and the section of the instances says it.
  if (view === null || view === "unknown") return null;
  const { parts, more, ingress: { known, stands } } = view.engine;
  // An entrance that fails cannot answer, and its line says why.
  const unanswered = known || parts.some(({ part }) => part === "ingress") ? null : (
    <p role="status">
      Whether Messages and new starts go on is not known: the engine gave no answer, as when none of its Workers runs, or when the present
      release cannot continue what an earlier one began. The log of the engine Worker tells more. Reload the page to ask again.
    </p>
  );
  if (!tellsStandingEngine(view)) {
    return unanswered === null ? null : (
      <section className={styles.failing} data-ui="standing-engine" aria-label="Messages and new starts">
        <h3>Messages and new starts</h3>
        {unanswered}
      </section>
    );
  }
  return (
    <section className={styles.failing} data-ui="standing-engine" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        Wholly or in part: Messages, Signals and new starts of this environment depend on work that the engine does for all of them. It takes
        them one after the other, so one that waits holds up all behind it. Steps that need none of this go on.
      </p>
      <p>
        Completing a task may get no answer: where the Process then waits for other Messages or Signals or sends a Signal, and after that for
        every task of the same instance. The page of the task says after 24 seconds that the end is still open, says so again whenever
        somebody asks again, and leads back to the tasks only once an answer came. The list of tasks, opened in another window, is only a hint: a task that is
        still there may be the next one of a loop, and one that is gone may have ended in another way, as by a Timer or a cancellation.
      </p>
      <p>
        The page of the Process instance tells it. Operator history names the action ID of the completion. If a record in History has the same ID as
        its Command ID, the completion counts. If none has, it did not count up to the last step shown there, and it still may.
      </p>
      {stands.map((stand) => <Stand key={stand.cause} stand={stand} {...(openInstance === undefined ? {} : { openInstance })} />)}
      {parts.length === 0 ? null : (
        <p>
          The engine fails at its own steps below. The log of the engine Worker tells the cause. The engine tries again by itself, at the latest
          after ten minutes, so everything goes on once a release runs that can do the work.
        </p>
      )}
      {parts.length === 0 && !stands.some(mayNeedAnotherRelease) ? null : (
        <p>
          To change the release, first stop all engine Workers of the present one. Then start those of the release that fits: the one that this
          environment was running before, or a repaired one. Never run both at once. An instance that the present release has begun may then fail in its turn.
        </p>
      )}
      <p>
        {stands.some(({ cause }) => cause === "shardLost") ? "Beyond that, do" : "Do"} not end or reset any of this in Temporal. The engine does not
        begin it anew, and a Reset loses what was not taken yet and can lose what was.
      </p>
      {parts.length === 0 ? null : (
        <DataTable
          aria-label={heading}
          columns={columns}
          responsiveMode={DataTableResponsiveMode.Cards}
          rowId={({ part, reason }) => `${part} ${reason}`}
          rows={parts}
        />
      )}
      {more ? <p role="status">There are more than these.</p> : null}
      {unanswered}
    </section>
  );
}

type OpenInstance = (processInstanceId: string) => void;

function Stand({ stand, openInstance }: Readonly<{ stand: PublicEngineStand; openInstance?: OpenInstance }>) {
  const began = stand.since === null ? null : <> It began at <time dateTime={stand.since}>{new Date(stand.since).toLocaleString()}</time>.</>;
  if (stand.cause !== EngineStandCause.InstanceSilent) {
    const { what, then } = standText[stand.cause];
    return <p><strong>{what}</strong>{began} {then}</p>;
  }
  if (stand.asked !== InstanceAsk.Look) return <Unconfirmed stand={stand} began={began} {...(openInstance === undefined ? {} : { openInstance })} />;
  const { instance, others, message } = stand;
  return (
    <>
      <p>
        <strong>The engine waits for an instance that does not answer:</strong> <NamedInstance instance={instance} {...(openInstance === undefined ? {} : { openInstance })} />
        {others === 0 ? null : `, and at least ${others.toLocaleString("en")} more that ${others === 1 ? "does" : "do"} not answer`}.{began}{message === null ? null : <> <ToldMessage message={message} /> waits for this.</>}
      </p>
      <p>
        First wait: an instance also answers late after a new start of the engine Workers, or while they have much to do. The engine goes on by itself once the instance
        answers, and else gives it up, after at least ten minutes and later if there are many, or sooner if it gave another one up within the last hour. If a Signal
        asks an instance that only waits to be rebuilt after a restart of the engine Worker, this can take about an hour, and longer if very many wait. Until the instance answers, Cancel
        Process on its page gets no answer either.
      </p>
      <p>
        If a Message from outside asks the instance, it waits as well, ten minutes at most for each silent instance and so longer if there are many, and is refused once the engine gives one up: send it again as a new one once the instance answers.
        If it is a Signal that an instance sent, it then goes to all others, and this page names the last instance that may have missed it.
        The engine does not give up Signals that the instance sent itself and that nobody else can name. If this page still names the same
        instance alone after an hour, the platform’s backup and restore guide says what helps.
      </p>
      <p>
        If the present release cannot continue the instance, the log of the engine Worker says so. That happens where the release was changed and the engine kept with
        its instances, which is not supported. Only then go back to the release before, as told below. If the new one changed the database, the servers of the one before
        need the copy from before the change.
      </p>
    </>
  );
}

type SilentStand = Extract<PublicEngineStand, { cause: typeof EngineStandCause.InstanceSilent }>;

/**
 * An instance that did not confirm an input or its start. Nobody can tell whether it took it, so nothing here says to send or begin anything again.
 * One that is to confirm its start mostly has no name here: the platform records it once it began, and holds a record before only where
 * the engine lost what it knew since, as when Temporal was put back from a backup.
 */
function Unconfirmed({ stand: { asked, instance, message }, began, openInstance }: Readonly<{ stand: SilentStand; began: ReactNode; openInstance?: OpenInstance }>) {
  const named = <NamedInstance instance={instance} {...(openInstance === undefined ? {} : { openInstance })} />;
  if (asked === InstanceAsk.Start) {
    return (
      <>
        <p>
          <strong>The engine began an instance that does not confirm its start{instance === null ? "." : ":"}</strong>{instance === null ? null : <> {named}.</>}{began}{" "}
          {message === null ? "A Signal, a Timer or a Condition starts it." : <><ToldMessage message={message} /> starts it.</>}
          {instance === null ? " The platform has no record of it yet, so it cannot name it." : null}
        </p>
        <p>
          Look at once: everything behind it waits, and the engine does not give it up by itself.{" "}
          {instance === null
            ? <>In Temporal the pending Activity <code>startPopulation</code> of the Workflow <code>runPopulationIngress</code> tells which one it is: its last heartbeat holds the Workflow ID.</>
            : <>“{failingStepsHeading}” may name it with a reason.</>}{" "}
          Give its ID and the log of the engine Worker, which may tell the cause, to whoever maintains the engine. Wait only if the engine Workers were just started, or if their
          log says that others are being rebuilt. Nobody can tell yet whether the instance began, so do not start another in its place, and do not terminate it.
        </p>
      </>
    );
  }
  return (
    <>
      <p><strong>The engine handed something to an instance that does not confirm it:</strong> {named}.{began} It is {message === null ? "a Signal" : <ToldMessage message={message} />}.</p>
      <p>
        Look at once: everything behind it waits, and the engine does not give it up by itself. “{failingStepsHeading}” may name it with a reason.
        Wait only if the engine Workers were just started, or if their log says that others are being rebuilt: a healthy instance can then take an hour or longer.
        This line goes once it confirms. Nobody can tell yet whether it took
        the {message === null ? "Signal" : "Message"}, so do not send it again. Go on as the README of the server says under “An instance that does not answer”. Until
        it answers, Cancel Process on its page gets no answer either.
      </p>
    </>
  );
}

const columns: readonly DataTableColumn<PublicStandingEnginePart>[] = [{
  id: "part", header: "What stands", responsiveLabel: "What stands", cardWidth: DataTableCardWidth.Full,
  cell: ({ part, count }) => <>{partText[part]}{count === 1 ? null : `, ${String(count)} of its kind`}</>,
}, {
  id: "effect", header: "What waits for it", responsiveLabel: "What waits for it", cardWidth: DataTableCardWidth.Full,
  cell: ({ part }) => effectText[part],
}, {
  id: "reason", header: "Reason", responsiveLabel: "Reason", cardWidth: DataTableCardWidth.Full,
  cell: ({ reason }) => failingReasonText[reason],
}, {
  id: "since", header: "Since", responsiveLabel: "Since",
  cell: ({ since }) => since === null ? "Not known" : <time dateTime={since}>{new Date(since).toLocaleString()}</time>,
}];
