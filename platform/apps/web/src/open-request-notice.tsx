import { useEffect, useId, useRef, useSyncExternalStore } from "react";
import type { RefObject } from "react";

import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import styles from "./open-request-notice.module.css";
import { OpenRequestKind } from "./open-requests.ts";
import type { OpenRequests, RequestedVersion } from "./open-requests.ts";

const told = {
  [OpenRequestKind.Start]: {
    one: "start",
    again: "Enter the same values and start again: that asks what became of it and gives no second instance. With other values it is a new start.",
    does: "starts",
    forget: "Forget it: a further start is a new one",
  },
  [OpenRequestKind.MessageStart]: {
    one: "publication",
    again: "Publish the same Message with the same business key again: that asks what became of it and starts no second instance. With another Message or business key it is a new publication.",
    does: "starts",
    forget: "Forget it: a further publication is a new one",
  },
  [OpenRequestKind.CorrelatedMessage]: {
    one: "Message",
    again: "Choose the same Message, enter the same value and publish again: that asks what became of it and, as long as the engine keeps its answer to the command, does not deliver it twice. With another Message or value it is a new one.",
    does: "delivers",
    forget: "Forget it: a further publication is a new one",
  },
  [OpenRequestKind.SentMessage]: {
    one: "Message",
    again: "Ask what became of it. If that is still not decided, enter the same and send it again, since the platform does not do that by itself: neither delivers it twice. With other entries it is a new Message.",
    does: "delivers",
    forget: "Forget it: a further sending is a new Message",
  },
  [OpenRequestKind.SentSignal]: {
    one: "Signal",
    again: "Ask what became of it. If that is still not decided, enter the same and send it again, since the platform does not do that by itself: neither delivers it twice. With other entries it is a new Signal, which reaches everybody anew.",
    does: "delivers",
    forget: "Forget it: a further sending is a new Signal",
  },
} as const satisfies Record<OpenRequestKind, Readonly<{ one: string; again: string; does: string; forget: string }>>;

/**
 * What this tab sent for one version and knows no outcome of, also after a reload, so that the person decides whether to ask after it
 * or to send anew.
 */
export function OpenRequestNotice({ requests, kind, definition, afterwards, whyNotAgain, onForgotten, onAsk }: Readonly<{
  requests: OpenRequests;
  kind: OpenRequestKind;
  definition: RequestedVersion;
  /** What the focus goes on to when no request is left: the first field of the panel's form. */
  afterwards: RefObject<HTMLElement | null>;
  /** Said in the place of how to send it again, to a person who may not do that now. */
  whyNotAgain?: string;
  /** Told which identity the person gave up, which a field may still hold. */
  onForgotten?: (id: string) => void;
  /** Asks what became of the request with this identity, where that needs none of its values. */
  onAsk?: (id: string) => void;
}>) {
  const open = useSyncExternalStore(requests.watch, () => requests.open(kind, definition), () => requests.open(kind, definition));
  const entries = useId();
  const notice = useRef<HTMLDivElement>(null);
  const hasForgotten = useRef(false);
  useEffect(() => {
    if (!hasForgotten.current) return;
    hasForgotten.current = false;
    (open.length > 0 ? notice : afterwards).current?.focus();
  }, [open]);
  if (open.length === 0) return null;
  const { one, again, does, forget } = told[kind];
  return (
    <div ref={notice} className={styles.notice} role="status" tabIndex={-1}>
      {open.map(({ id, sentAt, digest, taken }, index) => (
        <div key={`${digest}:${id}`}>
          <p id={`${entries}${index}`}>{taken === true
            ? <>The ID <code>{id}</code> of the {one} sent at <time dateTime={sentAt}>{new Date(sentAt).toLocaleString()}</time> is used up. Sending the same again brings the same answer and {does} nothing.</>
            : <>This page has no final answer for the {one} sent at <time dateTime={sentAt}>{new Date(sentAt).toLocaleString()}</time>. {whyNotAgain ?? again}</>}</p>
          {onAsk === undefined ? null : <Button everyPress variant={ButtonVariant.Secondary} aria-describedby={`${entries}${index}`} onPress={() => { onAsk(id); }}>Ask what became of it</Button>}
          <Button variant={ButtonVariant.Secondary} aria-describedby={`${entries}${index}`} onPress={() => {
            hasForgotten.current = true;
            requests.drop(kind, definition, id, digest);
            onForgotten?.(id);
          }}>{forget}</Button>
        </div>
      ))}
      <p>{requests.isKept()
        ? "Only this tab remembers it, also over a reload. Once the tab is closed, and in another tab or browser, sending it again may do it a second time."
        : "The browser did not let the page store it, so this page remembers it only until it is reloaded or closed. After that, and in another tab or browser, sending it again may do it a second time."}</p>
    </div>
  );
}
