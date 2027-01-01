import { ConfirmationDialog } from "@bpmn-lean/platform-ui-kit";
import { takesClick } from "./takes-click.ts";

export type CancelProcessDialogProps = Readonly<{
  isOpen: boolean;
  /** The instance that ends, which the dialog names because it covers the page that does. */
  processInstanceId: string;
  onCancel: () => void;
  onConfirm: () => void;
}>;

/** Asks the same before every cancellation: whether it goes through an incident or not, the whole instance ends. */
export function CancelProcessDialog({ isOpen, onCancel, onConfirm, processInstanceId }: CancelProcessDialogProps) {
  return (
    <ConfirmationDialog
      cancelLabel="Keep Process running"
      confirmLabel="Cancel root Process"
      isOpen={isOpen}
      title="Cancel root Process?"
      onCancel={onCancel}
      onConfirm={(click) => { if (takesClick(click)) onConfirm(); }}
    >
      <p style={{ overflowWrap: "anywhere" }}>Instance <code>{processInstanceId}</code></p>
      <p>This ends the instance and every instance it called. It cannot be undone.</p>
      <p>Work already under way outside hears of this within about a minute and may still finish; its answer is dropped. Signals already thrown are still delivered.</p>
      <p>Nothing is compensated or rolled back. Data already stored stays.</p>
    </ConfirmationDialog>
  );
}
