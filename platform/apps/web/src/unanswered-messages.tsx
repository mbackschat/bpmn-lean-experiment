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
            {line.answered === null ? "Further ones are refused too until it answers."
              : <>Since <Instant at={line.answered} /> the engine is past it: whoever sent the Messages can send them again as new ones.</>}
          </li>
        ))}
      </ul>
      {unansweredMessages.length < unansweredMessagesShown ? null : <p>The engine keeps only the newest {unansweredMessagesShown} lines, so there may be more instances.</p>}
      {shown.every(({ answered }) => answered !== null) ? null : (
        <p>
          Whether an instance answers again shows here only once the engine asks it, as with the next such Message. One that stays silent can be
          ended in Temporal, and its work is then lost. If the next refusal names another one, more are concerned, as after a change of the release: end none of
          them, and read the log of the engine Worker.
        </p>
      )}
    </section>
  );
}
