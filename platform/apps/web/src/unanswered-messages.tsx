import { unansweredMessagesShown } from "@bpmn-lean/platform-contracts";
import type { PublicToldMessage, PublicUnansweredMessage } from "@bpmn-lean/platform-contracts";

import styles from "./failing-instances.module.css";
import type { FailingInstancesView } from "./failing-instances.tsx";
import { Instant, NamedInstance, ProcessVersion, isSignalShown } from "./named-instance.tsx";

type OpenInstance = (processInstanceId: string) => void;

/** The lines to show: one that the engine is not past stays, however old, and any other as long as a Signal does. */
function shownIn(view: FailingInstancesView): readonly PublicUnansweredMessage[] {
  if (view === null || view === "unknown") return [];
  return view.engine.ingress.unansweredMessages.filter(({ last, answered }) => answered === null || isSignalShown(last));
}

/** Whether the view shows a Message that was refused for an instance that did not answer, so that the page is not empty. */
export function tellsUnansweredMessage(view: FailingInstancesView): boolean {
  return shownIn(view).length > 0;
}

/** Whether both were refused at one Message of one version, `null` where a line does not tell which: only a look for the same one asks the same instances. */
function atOneMessage(one: PublicUnansweredMessage, other: PublicUnansweredMessage): boolean | null {
  const same = (left: string | number | undefined | null, right: string | number | undefined | null) => left == null || right == null ? null : left === right;
  const parts = [same(one.messageId, other.messageId), same(one.process?.processId, other.process?.processId), same(one.process?.version, other.process?.version)];
  return parts.includes(false) ? false : parts.includes(null) ? null : true;
}

/** The Message by its ID in the model, or that it was one: how it was named otherwise is told to nobody. */
export function ToldMessage({ message: { process, messageId } }: Readonly<{ message: PublicToldMessage }>) {
  return <>{messageId === null ? "A Message" : <>Message <code>{messageId}</code></>}{process === null ? null : <> of <ProcessVersion process={process} /></>}</>;
}

/**
 * Which instance had which Messages refused, those for other instances included, whose senders learn only that one did not
 * answer. It may be a healthy one that a Worker had not rebuilt yet, so the text never calls it broken.
 */
export function UnansweredMessagesSection({ view, openInstance }: Readonly<{ view: FailingInstancesView; openInstance?: OpenInstance }>) {
  const shown = shownIn(view);
  if (shown.length === 0 || view === null || view === "unknown") return null;
  const { unansweredMessages, unansweredSince } = view.engine.ingress;
  const heading = "Messages refused because an instance did not answer";
  const open = shown.filter(({ answered }) => answered === null);
  return (
    <section className={styles.failing} data-ui="unanswered-messages" aria-label={heading}>
      <h3>{heading}</h3>
      <p>
        The engine asks every instance that may wait for a Message. If one does not answer, nobody can tell who waits, so the Message is refused and nothing
        changes. Each refusal names only the first such instance, and others may stand behind it.{unansweredSince === null ? null : <> The engine counts since <Instant at={unansweredSince} />; it forgets the lines when it starts a new count.</>}
      </p>
      <ul>
        {shown.map((line) => (
          <li key={shown.indexOf(line)}>
            <NamedInstance instance={line.instance} {...(openInstance === undefined ? {} : { openInstance })} /> did not answer. <ToldMessage message={line} /> was
            refused {line.refused === 1 ? "once" : `${line.refused.toLocaleString("en")} times`}, last at <Instant at={line.last} />.{" "}
            {line.answered === null ? "Further ones are refused too until it answers or is ended."
              : <>Since <Instant at={line.answered} /> it no longer holds this Message up{open.every((other) => atOneMessage(line, other) === false)
                ? ": whoever sent the Messages can send them again as new ones." : ", but another instance in this list still does not answer."}</>}
          </li>
        ))}
      </ul>
      {unansweredMessages.length < unansweredMessagesShown ? null : <p>The engine keeps only the newest {unansweredMessagesShown} lines, so there may be more instances.</p>}
      {!open.some((line) => shown.some((other) => other !== line && atOneMessage(line, other) === true)) ? null
        : <p>More than one instance did not answer for the same Message, as happens after a change of the release.</p>}
      {open.length === 0 ? null : <WhatToDo />}
    </section>
  );
}

/** In this order, since a healthy instance looks like a broken one for a while, and after a change of the release each broken one can be saved. */
function WhatToDo() {
  return (
    <ol>
      <li>
        First wait. After a new start of the engine Workers a healthy instance can take an hour or longer to answer. Once its page shows its status, it answers
        again. Its line here changes only when the engine asks it the next time, as with the next such Message.
      </li>
      <li>
        If its page still shows none, read the log of the engine Worker. A line with “Nondeterminism error” says that the present release cannot continue an
        instance. Search Temporal for the Run ID of that line: the memo of the Workflow there names the instance.
      </li>
      <li>
        If the release was changed, end no instance. Go back to the release before: stop all engine Workers of the present one, then start those of the one before.
        Never run both at once. If the new one changed the database, the servers of the one before need the copy from before the change. An instance that the
        present release has begun may then fail in its turn.
      </li>
      <li>
        Only if the release was not changed and such a line names this one instance alone, somebody who runs Temporal can end it there. Its work is then lost.
      </li>
    </ol>
  );
}

/** That the engine knows of no such refusal and since when, `null` where it knows of one or tells nothing. A line may have gone with the last count, so an empty list calms nobody who was told to look here. */
export function NoUnansweredMessages({ view }: Readonly<{ view: FailingInstancesView }>) {
  if (view === null || view === "unknown") return null;
  const { unansweredMessages, unansweredSince } = view.engine.ingress;
  if (unansweredSince === null || unansweredMessages.length > 0) return null;
  return (
    <p data-ui="no-unanswered-messages">
      The engine has refused no Message because of a silent instance since <Instant at={unansweredSince} />, and does not know what was before. If somebody was told of
      such a refusal, let them send the Message once more, then look here again.
    </p>
  );
}
