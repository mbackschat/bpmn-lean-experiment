import { Button } from "@bpmn-lean/platform-ui-kit";

import styles from "./work-inbox.module.css";

/** Completes a task that asks for no entries. It is one press, so nothing is sent before it, as by an Enter key in a field. */
export function TaskWithoutEntries({ isDisabled, isPending, onComplete }: Readonly<{
  isDisabled: boolean;
  isPending: boolean;
  onComplete: () => void;
}>) {
  return (
    <div className={styles.form}>
      <p>This task asks for no entries.</p>
      {isDisabled && !isPending ? null : <Button isPending={isPending} onPress={onComplete}>Complete task</Button>}
    </div>
  );
}

/** Stands in place of a completion that the engine would refuse (`PublicTaskDetail.expectsEntries`). */
export function MissingForm() {
  return (
    <p role="status">
      The process model expects a value from this task and names no form for it, so nobody can complete it here. Tell whoever maintains the
      process model: a form in a new version helps the instances started after it. This instance waits here until somebody cancels it or a
      program completes the task.
    </p>
  );
}
