import { useSyncExternalStore } from "react";

import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import styles from "./open-request-notice.module.css";
import { OpenRequestKind } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";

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
 */
export function OpenRequestNotice({ requests, kind, definition }: Readonly<{
  requests: OpenRequests;
  kind: OpenRequestKind;
  definition: DeployedDefinitionVersion;
}>) {
  const open = useSyncExternalStore(requests.watch, () => requests.open(kind, definition), () => requests.open(kind, definition));
  if (open.length === 0) return null;
  const { one, again, forget } = told[kind];
  return (
    <div className={styles.notice} role="status">
      {open.map(({ id, sentAt }) => (
        <div key={id}>
          <p>A {one} sent at <time dateTime={sentAt}>{new Date(sentAt).toLocaleString()}</time> got no answer that says what became of it. {again}</p>
          <Button variant={ButtonVariant.Secondary} onPress={() => { requests.drop(kind, definition, id); }}>{forget}</Button>
        </div>
      ))}
      <p>Only this tab remembers it, also over a reload. Once the tab is closed, and in another tab or browser, sending it again does it a second time.</p>
    </div>
  );
}
