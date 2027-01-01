import { useEffect, useId, useRef, useSyncExternalStore } from "react";
import type { RefObject } from "react";

import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import styles from "./open-request-notice.module.css";
import { OpenRequestKind } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";
import { useListClicks, useSpentPress } from "./use-spent-press.ts";
import type { ListEntry } from "./use-spent-press.ts";

const told = {
  [OpenRequestKind.Start]: {
    one: "start",
    again: "Enter the same values and start again: that asks what became of it and gives no second instance. With other values it is a new start.",
    forget: "Forget it: a further start is a new one",
  },
  [OpenRequestKind.MessageStart]: {
    one: "publication",
    again: "Enter the same business key and publish again: that asks what became of it and starts no second instance. With another business key it is a new publication.",
    forget: "Forget it: a further publication is a new one",
  },
  [OpenRequestKind.CorrelatedMessage]: {
    one: "Message",
    again: "Choose the same Message, enter the same value and publish again: that asks what became of it and, as long as the engine keeps its answer to the command, does not deliver it twice. With another Message or value it is a new one.",
    forget: "Forget it: a further publication is a new one",
  },
} as const satisfies Record<OpenRequestKind, Readonly<{ one: string; again: string; forget: string }>>;

/**
 * What this tab sent for one version and knows no outcome of, also after a reload, so that the person decides whether to ask after it
 * or to send anew.
 *
 * A “Forget it” can come under the pointer between the two clicks of a double click: the next one where one was forgotten, and the
 * first where a button above it goes away. So it takes no second click of a pair, and after one the others wait until the person
 * says that another is to go, which holds also for a click that comes without a count.
 */
export function OpenRequestNotice({ requests, kind, definition, afterwards, onForgotten, hasStartAnotherAbove }: Readonly<{
  requests: OpenRequests;
  kind: OpenRequestKind;
  definition: DeployedDefinitionVersion;
  /** What the focus goes on to when no request is left: the first field of the panel's form. */
  afterwards: RefObject<HTMLElement | null>;
  /** Told which identity the person gave up, which a field may still hold. */
  onForgotten?: (id: string) => void;
  /** Whether “Start another” and its sentence stand above it, which can go without anything in it changing. */
  hasStartAnotherAbove?: boolean;
}>) {
  const open = useSyncExternalStore(requests.watch, () => requests.open(kind, definition), () => requests.open(kind, definition));
  const forgetting = useSpentPress();
  const waits = useId();
  const entries = useId();
  const notice = useRef<HTMLDivElement>(null);
  const hasForgotten = useRef(false);
  /* The one list that holds all its buttons back whenever anything in it changes: it is shown also while empty, since what comes into
     it can appear under a pointer that has just pressed a button that sends, and an entry that comes back after a lost answer moves
     also those that stood before it, as “Start another” above goes with it. That also goes where nothing here changes, as after a
     refusal, so the rule is told of it. */
  const listed = open.map(({ digest, id }): ListEntry => [JSON.stringify([digest, id])]);
  const clicks = useListClicks(JSON.stringify([hasStartAnotherAbove, listed]), listed);
  useEffect(() => {
    // A notice that comes back later answers its first press.
    if (open.length === 0) forgetting.again();
    if (!hasForgotten.current) return;
    hasForgotten.current = false;
    (open.length > 0 ? notice : afterwards).current?.focus();
  }, [open]);
  if (open.length === 0) return null;
  const { one, again, forget } = told[kind];
  return (
    <div ref={notice} className={styles.notice} role="status" tabIndex={-1}>
      {open.map(({ id, sentAt, digest }, index) => (
        <div key={`${digest}:${id}`}>
          <p id={`${entries}${index}`}>This page has no final answer for the {one} sent at <time dateTime={sentAt}>{new Date(sentAt).toLocaleString()}</time>. {again}</p>
          <Button variant={ButtonVariant.Secondary} aria-describedby={forgetting.isSpentOn(kind) ? `${entries}${index} ${waits}` : `${entries}${index}`} {...(forgetting.isSpentOn(kind) ? { "aria-disabled": true } : {})} onClick={(event) => {
            if (forgetting.refuses(kind) || !clicks.takes(event, JSON.stringify([digest, id]))) return;
            forgetting.spend(kind);
            hasForgotten.current = true;
            requests.drop(kind, definition, id, digest);
            onForgotten?.(id);
          }}>{forget}</Button>
          {clicks.told(JSON.stringify([digest, id]))}
        </div>
      ))}
      <p>{requests.isKept()
        ? "Only this tab remembers it, also over a reload. Once the tab is closed, and in another tab or browser, sending it again may do it a second time."
        : "The browser did not let the page store it, so this page remembers it only until it is reloaded or closed. After that, and in another tab or browser, sending it again may do it a second time."}</p>
      {forgetting.isSpentOn(kind) ? (
        <div>
          <p id={waits}>So that a double click forgets one only, the other “Forget it” buttons now wait: to forget a further one, select “Forget another” first.</p>
          <Button variant={ButtonVariant.Secondary} onPress={() => { forgetting.again(); notice.current?.focus(); }}>Forget another</Button>
        </div>
      ) : null}
    </div>
  );
}
