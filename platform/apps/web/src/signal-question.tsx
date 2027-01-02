import { ConfirmationDialog } from "@bpmn-lean/platform-ui-kit";

import { notByName } from "./signal-sending.ts";

export type SignalQuestionProps = Readonly<{
  name: string;
  /** A Signal of this name in the list that has no answer yet, and whether this tab sent it and so sends the same values under its identifier. */
  undecided: Readonly<{ sentBy: string; isFromHere: boolean }> | null;
  onCancel: () => void;
  onConfirm: () => void;
}>;

/** Asks before every Signal, since nobody can take one back. How many it will reach is not told: the platform cannot know it, and a wrong number would be worse. */
export function SignalQuestion({ name, undecided, onCancel, onConfirm }: SignalQuestionProps) {
  return (
    <ConfirmationDialog cancelLabel="Do not send" confirmLabel="Send to everybody" isOpen title="Send this Signal to everybody?" onCancel={onCancel} onConfirm={onConfirm}>
      <p style={{ overflowWrap: "anywhere" }}>Signal <code>{name}</code></p>
      <p>It reaches every instance that waits for it, in every version and whoever started it, and it begins every process whose newest version begins with it. You can send it because the operations group may send to all of them.</p>
      <p>It cannot be taken back.</p>
      {undecided === null ? null : undecided.isFromHere
        ? <p>Your Signal with this name has no answer yet. With the same values this is the same Signal again, and nobody receives it twice. With other values it is a new one: whoever waits by then receives it beside the first.</p>
        : <p>{undecided.sentBy} sent a Signal with this name that has no answer yet. Only {undecided.sentBy} can send that one again, from the tab or the program that sent it. Yours is a new one: whoever waits by then receives it beside the other.</p>}
      <p>While it goes to many, all other Messages and Signals wait, and so does every process that a Message or a Timer begins. In our test that was about 10 seconds for 100 receivers and almost 2 minutes for 1,000, and it took longer until all that waited were through. Starts by hand, tasks and running instances go on as usual.</p>
      <p>The platform cannot say beforehand how many there are. If there are more than 1,000, nobody receives it. Afterwards the page shows the numbers.</p>
      <p>{notByName}</p>
    </ConfirmationDialog>
  );
}
