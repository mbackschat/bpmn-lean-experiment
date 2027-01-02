import type { SentMessage } from "@bpmn-lean/platform-contracts";

import { messageResultText } from "./message-result-texts.ts";
import { SentNote, WayToInstance } from "./sent-note.tsx";

const sentTo = { waitingOrStart: "An instance that waits, or else a new one", waiting: "Only an instance that waits", start: "Only a process that begins with it" } as const;

/** What became of a Message in full, with the way to its instance. */
export function MessageResultNote({ message, onOpenInstance }: Readonly<{ message: SentMessage; onOpenInstance?: ((processInstanceId: string) => void) | undefined }>) {
  const { result, receivers } = message;
  return (
    <SentNote noun="Message" sent={message} told={messageResultText(message)} to={sentTo[receivers]}>
      {!("instance" in result) || result.instance === null ? null : <WayToInstance instance={result.instance} onOpenInstance={onOpenInstance} />}
    </SentNote>
  );
}
