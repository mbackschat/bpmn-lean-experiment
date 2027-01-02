import { ConfirmationDialog } from "@bpmn-lean/platform-ui-kit";

import { notByName } from "./signal-sending.ts";

/** Asks before every Signal, since nobody can take one back. How many it will reach is not told: the platform cannot know it, and a wrong number would be worse. */
export function SignalQuestion({ name, onCancel, onConfirm }: Readonly<{ name: string; onCancel: () => void; onConfirm: () => void }>) {
  return (
    <ConfirmationDialog cancelLabel="Do not send" confirmLabel="Send to everybody" isOpen title="Send this Signal to everybody?" onCancel={onCancel} onConfirm={onConfirm}>
      <p style={{ overflowWrap: "anywhere" }}>Signal <code>{name}</code></p>
      <p>It reaches every instance that waits for it, in every version and whoever started it, and it begins every process whose newest version begins with it. You can send it because the operations group may send to all of them.</p>
      <p>It cannot be taken back.</p>
      <p>The platform cannot say beforehand how many there are. If there are more than 1,000, nobody receives it. Afterwards the page shows the numbers.</p>
      <p>{notByName}</p>
    </ConfirmationDialog>
  );
}
