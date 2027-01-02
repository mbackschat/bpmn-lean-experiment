import { ConfirmationDialog } from "@bpmn-lean/platform-ui-kit";

import { notByName } from "./signal-sending.ts";

/** Asks before every Signal, since nobody can take one back. How many it will reach is not told: the platform cannot know it, and a wrong number would be worse. */
export function SignalQuestion({ name, undecidedOf, onCancel, onConfirm }: Readonly<{
  name: string;
  /** Who sent the last Signal of this name that has no answer yet, `null` for nobody in the list. */
  undecidedOf: string | null;
  onCancel: () => void;
  onConfirm: () => void;
}>) {
  return (
    <ConfirmationDialog cancelLabel="Do not send" confirmLabel="Send to everybody" isOpen title="Send this Signal to everybody?" onCancel={onCancel} onConfirm={onConfirm}>
      <p style={{ overflowWrap: "anywhere" }}>Signal <code>{name}</code></p>
      <p>It reaches every instance that waits for it, in every version and whoever started it, and it begins every process whose newest version begins with it. You can send it because the operations group may send to all of them.</p>
      <p>It cannot be taken back.</p>
      {undecidedOf === null ? null : <p>{undecidedOf} sent a Signal with this name that has no answer yet. Only {undecidedOf} can send that one again. Yours is a new one: whoever waits by then receives it beside the other.</p>}
      <p>While it goes to many, all other Messages and Signals wait, and so does every process that a Message or a Timer begins: about 10 seconds for 100 receivers, and probably almost 2 minutes for 1,000. Tasks and running instances go on.</p>
      <p>The platform cannot say beforehand how many there are. If there are more than 1,000, nobody receives it. Afterwards the page shows the numbers.</p>
      <p>{notByName}</p>
    </ConfirmationDialog>
  );
}
