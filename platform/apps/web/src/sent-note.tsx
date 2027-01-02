import type { MessageInstance } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import type { ReactNode } from "react";

import type { SendResultText } from "./send-result-texts.ts";
import styles from "./sending.module.css";

/** What became of one sending in full: `told` in words, then `children`, then what was sent, with `to` whom where the sender chose. */
export function SentNote({ noun, sent, told: { title, tone, text }, to, children }: Readonly<{
  noun: string;
  sent: Readonly<{ commandId: string; sentAt: string; name: string; result: Readonly<{ kind: string }> }>;
  told: SendResultText;
  to?: string;
  children?: ReactNode;
}>) {
  return (
    <div className={styles[tone]} data-result={sent.result.kind}>
      <strong>{title}</strong>
      <p>{text}</p>
      {children}
      <dl>
        <div><dt>{noun}</dt><dd>{sent.name}</dd></div>
        <div><dt>Sent</dt><dd><time dateTime={sent.sentAt}>{new Date(sent.sentAt).toLocaleString()}</time></dd></div>
        {to === undefined ? null : <div><dt>To</dt><dd>{to}</dd></div>}
        <div><dt>Identifier</dt><dd><code>{sent.commandId}</code></dd></div>
      </dl>
    </div>
  );
}

/** The way to an instance. One that another called has no page of its own, so the button leads to the one that no other called. `onOpenInstance` is absent where no page can be opened. */
export function WayToInstance({ instance: { processInstanceId, hostingProcessInstanceId }, onOpenInstance }: Readonly<{
  instance: MessageInstance; onOpenInstance?: ((processInstanceId: string) => void) | undefined;
}>) {
  if (hostingProcessInstanceId === null) return <p>This instance was called by another one, which the engine did not name in time. Its page is that of the other one: look for it in Process instances, for example by the business key.</p>;
  return (
    <>
      {hostingProcessInstanceId === processInstanceId ? null : <p>It was called by Process instance <code>{hostingProcessInstanceId}</code>, whose page shows it.</p>}
      {onOpenInstance === undefined ? null : <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { onOpenInstance(hostingProcessInstanceId); }}>View instance</Button>}
    </>
  );
}
