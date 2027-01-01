import type { SentMessage } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import { messageResultText } from "./message-result-texts.ts";
import styles from "./messages-panel.module.css";

const sentTo = { waitingOrStart: "An instance that waits, or else a new one", waiting: "Only an instance that waits", start: "Only a process that begins with it" } as const;

/** What became of a Message in full, with the way to its instance. `onOpenInstance` is absent where no page can be opened. */
export function MessageResultNote({ message, onOpenInstance }: Readonly<{ message: SentMessage; onOpenInstance?: ((processInstanceId: string) => void) | undefined }>) {
  const { title, tone, text } = messageResultText(message);
  return (
    <div className={styles[tone]} data-result={message.result.kind}>
      <strong>{title}</strong>
      <p>{text}</p>
      <InstanceOfMessage message={message} onOpenInstance={onOpenInstance} />
      <dl>
        <div><dt>Message</dt><dd>{message.name}</dd></div>
        <div><dt>Sent</dt><dd><time dateTime={message.sentAt}>{new Date(message.sentAt).toLocaleString()}</time></dd></div>
        <div><dt>To</dt><dd>{sentTo[message.receivers]}</dd></div>
        <div><dt>Identifier</dt><dd><code>{message.commandId}</code></dd></div>
      </dl>
    </div>
  );
}

/** An instance that another one called has no page of its own, so the button leads to the one that no other called. */
function InstanceOfMessage({ message: { result }, onOpenInstance }: Readonly<{ message: SentMessage; onOpenInstance?: ((processInstanceId: string) => void) | undefined }>) {
  if (!("instance" in result) || result.instance === null) return null;
  const { processInstanceId, hostingProcessInstanceId } = result.instance;
  if (hostingProcessInstanceId === null) return <p>This instance was called by another one, which the engine did not name in time. Its page is that of the other one: look for it in Process instances, for example by the business key.</p>;
  return (
    <>
      {hostingProcessInstanceId === processInstanceId ? null : <p>It was called by Process instance <code>{hostingProcessInstanceId}</code>, whose page shows it.</p>}
      {onOpenInstance === undefined ? null : <Button everyPress variant={ButtonVariant.Secondary} onPress={() => { onOpenInstance(hostingProcessInstanceId); }}>View instance</Button>}
    </>
  );
}
