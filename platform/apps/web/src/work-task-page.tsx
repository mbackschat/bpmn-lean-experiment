import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { lazy, useEffect, useRef } from "react";
import type { ReactNode } from "react";

import { LaterPart, partFile } from "./later-part.ts";
import { isCompletionUnresolved, WorkCompletionViewKind } from "./work-completion-operation";
import type { WorkCompletionView } from "./work-completion-operation";
import styles from "./work-inbox.module.css";

/** Comes with the form, in the same file, so whoever submitted one has the words for its refusal already. */
const RejectedCompletion = lazy(async () => ({ default: (await partFile(import("./work-task-detail-workspace"))).RejectedCompletion }));

export type WorkTaskPageProps = Readonly<{
  children: ReactNode;
  completionView: WorkCompletionView;
  /** Whether a submission without an answer, whose place a new one may take, can still complete the task. */
  earlierMayComplete?: boolean;
  onBack: () => void;
  onRetry: () => void;
}>;

/**
 * The frame of one task's page: the way back, and the state of its completion.
 *
 * While a completion is unresolved the way back is closed, so both stand here together, outside everything that depends
 * on the task's claim, its form or whether its details can be read at all.
 */
export function WorkTaskPage({ children, completionView, earlierMayComplete = false, onBack, onRetry }: WorkTaskPageProps) {
  const unresolved = isCompletionUnresolved(completionView);
  return (
    <section className={styles.panel} aria-label="Tasks">
      <Button className={styles.back!} variant={ButtonVariant.Plain} isDisabled={unresolved} onPress={onBack}>
        ← Back to tasks
      </Button>
      {unresolved ? <p>Resolve the pending or uncertain completion before returning to tasks.</p> : null}
      <CompletionState view={completionView} onRetry={onRetry} />
      {earlierMayComplete ? (
        <p role="note">
          Your first submission got no answer. It had not completed the task when you sent it again, but it may still do so, as you sent it then. If the task turns out to be no longer open, that may be the reason.
        </p>
      ) : null}
      {children}
    </section>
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
          <p>{`Completion delivery is unknown. ${view.reason === undefined ? "" : `${view.reason} `}Retry the exact completion request${view.reason === undefined ? "" : " once the platform can read the event"}.`}</p>
          <Button ref={retryRef} onPress={onRetry}>Retry completion</Button>
        </div>
      );
    case WorkCompletionViewKind.Indeterminate:
      return (
        <div className={styles.completionState} role="status">
          <p>Completion is indeterminate. Retry the exact completion request.</p>
          <Button ref={retryRef} onPress={onRetry}>Retry completion</Button>
        </div>
      );
    case WorkCompletionViewKind.Rejected:
      return <LaterPart loading={null}><RejectedCompletion view={view} /></LaterPart>;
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
