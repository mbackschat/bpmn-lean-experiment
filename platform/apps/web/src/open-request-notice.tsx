import { useEffect, useId, useRef, useSyncExternalStore } from "react";
import type { RefObject } from "react";

import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import styles from "./open-request-notice.module.css";
import { OpenRequestKind } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";
import { useSpentPress } from "./use-spent-press.ts";

const told = {
  [OpenRequestKind.Start]: {
    one: "start",
    again: "Enter the same values and start again: that asks what became of it and gives no second instance.",
    forget: "Forget it: a further start is a new one",
  },
  [OpenRequestKind.MessageStart]: {
    one: "publication",
    again: "Enter the same business key and publish again: that asks what became of it and starts no second instance.",
    forget: "Forget it: a further publication is a new one",
  },
  [OpenRequestKind.CorrelatedMessage]: {
    one: "Message",
    again: "Choose the same Message, enter the same value and publish again: that asks what became of it and does not deliver it twice.",
    forget: "Forget it: a further publication is a new one",
  },
} as const satisfies Record<OpenRequestKind, Readonly<{ one: string; again: string; forget: string }>>;

/**
 * What this tab sent for one version and knows no outcome of, also after a reload, so that the person decides whether to ask after it
 * or to send anew.
 *
 * Forgetting one takes its button away and puts the next one under the pointer, where the second click of a double click would forget
 * that one too. So after one the others wait until the person says that another is to go.
 */
export function OpenRequestNotice({ requests, kind, definition, afterwards }: Readonly<{
  requests: OpenRequests;
  kind: OpenRequestKind;
  definition: DeployedDefinitionVersion;
  /** What the focus goes on to when no request is left: the first field of the panel's form. */
  afterwards: RefObject<HTMLElement | null>;
}>) {
  const open = useSyncExternalStore(requests.watch, () => requests.open(kind, definition), () => requests.open(kind, definition));
  const forgetting = useSpentPress();
  const waits = useId();
  const notice = useRef<HTMLDivElement>(null);
  const hasForgotten = useRef(false);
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
      {open.map(({ id, sentAt }) => (
        <div key={id}>
          <p>A {one} sent at <time dateTime={sentAt}>{new Date(sentAt).toLocaleString()}</time> got no answer that says what became of it. {again}</p>
          <Button variant={ButtonVariant.Secondary} {...(forgetting.isSpentOn(kind) ? { "aria-disabled": true, "aria-describedby": waits } : {})} onPress={() => {
            if (forgetting.refuses(kind)) return;
            forgetting.spend(kind);
            hasForgotten.current = true;
            requests.drop(kind, definition, id);
          }}>{forget}</Button>
        </div>
      ))}
      <p>Only this tab remembers it, also over a reload. Once the tab is closed, and in another tab or browser, sending it again does it a second time.</p>
      {forgetting.isSpentOn(kind) ? (
        <div>
          <p id={waits}>So that a double click forgets one only, the other “Forget it” buttons now wait: to forget a further one, select “Forget another” first.</p>
          <Button variant={ButtonVariant.Secondary} onPress={() => { forgetting.again(); notice.current?.focus(); }}>Forget another</Button>
        </div>
      ) : null}
    </div>
  );
}
