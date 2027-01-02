import type { PublicTaskDetail, PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import { workTaskRowId } from "./work-task-row.ts";
import styles from "./work-inbox.module.css";

export type LinkedWorkTaskProps = Readonly<{
  /** The task that the address names, as `workTaskRowId` writes it. */
  link: string;
  detail: PublicTaskDetail | undefined;
  isPending: boolean;
  error: Error | null;
  isClaiming: boolean;
  onClaim: (task: PublicWorkTask) => void;
  /** Reads the task once more, where the last reading failed. */
  onReadAgain: (() => void) | undefined;
}>;

/** What a link shows before its task can be edited: that it is being read, why it cannot be, or that nobody has claimed it. */
export function LinkedWorkTask({ link, detail, isPending, error, isClaiming, onClaim, onReadAgain }: LinkedWorkTaskProps) {
  const task = detail !== undefined && workTaskRowId(detail.workTask) === link ? detail.workTask : null;
  return (
    <>
      {error === null ? null : <p role="alert" className={styles.error}>{error.message}</p>}
      {onReadAgain === undefined || task !== null ? null : <div><Button everyPress variant={ButtonVariant.Secondary} onPress={onReadAgain}>Read again</Button></div>}
      {task !== null ? (
        <>
          <p role="status">{`Nobody has claimed ${task.task.name ?? task.task.id.elementId}. Claim it to open it.`}</p>
          <div><Button isPending={isClaiming} onPress={() => { onClaim(task); }}>Claim</Button></div>
        </>
      ) : <p role="status">{isPending ? "Loading this task…" : "This task is unavailable. Return to tasks to see current claimed work."}</p>}
    </>
  );
}
