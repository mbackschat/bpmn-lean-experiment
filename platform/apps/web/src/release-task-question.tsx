import { ConfirmationDialog } from "@bpmn-lean/platform-ui-kit";
import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";

export type ReleaseTaskQuestionProps = Readonly<{
  task: PublicWorkTask;
  onCancel: () => void;
  onConfirm: () => void;
}>;

/** What is asked before a release that the person cannot undo by a claim. */
export function ReleaseTaskQuestion({ task: { task }, onCancel, onConfirm }: ReleaseTaskQuestionProps) {
  return (
    <ConfirmationDialog cancelLabel="Keep the task" confirmLabel="Release task" isOpen title={`Release ${task.name ?? task.id.elementId}?`} onCancel={onCancel} onConfirm={onConfirm}>
      <p>Releasing gives the task to its group, or to the operations group if the model names none. You can claim it again only if you belong to that group.</p>
    </ConfirmationDialog>
  );
}
