import { Button } from "@bpmn-lean/platform-ui-kit";
import { useEffect, useRef } from "react";
import type { ReactNode } from "react";

import { RejectedCompletion } from "./rejected-completion.tsx";
import { isCompletionUnresolved, WorkCompletionViewKind } from "./work-completion-operation";
import type { WorkCompletionView } from "./work-completion-operation";
import styles from "./work-inbox.module.css";
import { WorkTaskFrame } from "./work-task-frame.tsx";

export type WorkTaskPageProps = Readonly<{
  children: ReactNode;
  completionView: WorkCompletionView;
  /** Whether a submission without an answer, whose place a new one may take, can still complete the task. */
  earlierMayComplete?: boolean;
  onBack: () => void;
  onRetry: () => void;
}>;

/**
 * What stands above one task on its page: the way back, and the state of its completion.
 *
 * While a completion is unresolved the way back is closed, so both stand here together, outside everything that depends
 * on the task's claim, its form or whether its details can be read at all.
 */
export function WorkTaskPage({ children, completionView, earlierMayComplete = false, onBack, onRetry }: WorkTaskPageProps) {
  const unresolved = isCompletionUnresolved(completionView);
  return (
    <WorkTaskFrame isHeld={unresolved} onBack={onBack}>
      {unresolved ? <p>Resolve the pending or uncertain completion before returning to tasks.</p> : null}
      <CompletionState view={completionView} onRetry={onRetry} />
      {earlierMayComplete ? (
        <p role="note">
          Your first submission got no answer. It had not completed the task when you sent it again, but it may still do so, as you sent it then. If the task turns out to be no longer open, that may be the reason.
        </p>
      ) : null}
      {children}
    </WorkTaskFrame>
  );
}

function CompletionState({
  view,
  onRetry,
}: Readonly<{ view: WorkCompletionView; onRetry: () => void }>) {
  const retryRef = useRef<HTMLButtonElement>(null);
  const statusRef = useRef<HTMLParagraphElement>(null);
  useEffect(() => {
    switch (view.kind) {
      case WorkCompletionViewKind.TransportFailed:
      case WorkCompletionViewKind.Indeterminate:
        retryRef.current?.focus();
        return;
      case WorkCompletionViewKind.NotAccepted:
        statusRef.current?.focus();
        return;
      case WorkCompletionViewKind.Rejected:
      case WorkCompletionViewKind.ValidationFailed:
      case WorkCompletionViewKind.Idle:
      case WorkCompletionViewKind.Submitting:
        return;
    }
  }, [view]);
  switch (view.kind) {
    case WorkCompletionViewKind.Idle:
      return null;
    case WorkCompletionViewKind.Submitting:
      return <p role="status">The completion is being submitted.</p>;
    case WorkCompletionViewKind.TransportFailed:
      return (
        <div className={styles.completionState} role="status">
          <p>Completion delivery is unknown. Retry the exact completion request.</p>
          <Button everyPress ref={retryRef} onPress={onRetry}>Retry completion</Button>
        </div>
      );
    case WorkCompletionViewKind.Indeterminate:
      return (
        <div className={styles.completionState} role="status">
          <p>The completion was sent, and it is not known yet whether the engine took it. The platform goes on by itself, at the latest after its next start at which the engine answers. Ask again how it stands: nothing is done twice.</p>
          <Button everyPress ref={retryRef} onPress={onRetry}>Ask again</Button>
        </div>
      );
    case WorkCompletionViewKind.Rejected:
      return <RejectedCompletion view={view} />;
    case WorkCompletionViewKind.NotAccepted:
      return (
        <p ref={statusRef} tabIndex={-1} className={styles.completionState} role="alert">
          {view.message}
        </p>
      );
    case WorkCompletionViewKind.ValidationFailed:
      return null;
  }
}
