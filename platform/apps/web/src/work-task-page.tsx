import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { useEffect, useRef } from "react";
import type { ReactNode } from "react";

import type { WorkCompletionResult } from "@bpmn-lean/platform-contracts";

import { isCompletionUnresolved, WorkCompletionViewKind } from "./work-completion-operation";
import type { WorkCompletionView } from "./work-completion-operation";
import styles from "./work-inbox.module.css";

export type WorkTaskPageProps = Readonly<{
  children: ReactNode;
  completionView: WorkCompletionView;
  onBack: () => void;
  onRetry: () => void;
}>;

/**
 * The frame of one task's page: the way back, and the state of its completion.
 *
 * While a completion is unresolved the way back is closed, so both stand here together, outside everything that depends
 * on the task's claim, its form or whether its details can be read at all.
 */
export function WorkTaskPage({ children, completionView, onBack, onRetry }: WorkTaskPageProps) {
  const unresolved = isCompletionUnresolved(completionView);
  return (
    <section className={styles.panel} aria-label="Tasks">
      <Button className={styles.back!} variant={ButtonVariant.Plain} isDisabled={unresolved} onPress={onBack}>
        ← Back to tasks
      </Button>
      {unresolved ? <p>Resolve the pending or uncertain completion before returning to tasks.</p> : null}
      <CompletionState view={completionView} onRetry={onRetry} />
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
      case WorkCompletionViewKind.Rejected:
        statusRef.current?.focus();
        return;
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
      return (
        <p ref={statusRef} tabIndex={-1} className={styles.completionState} role="alert">
          {rejectedCompletionMessage(view.result)}
        </p>
      );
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

function rejectedCompletionMessage(
  result: Extract<WorkCompletionResult, { state: "rejected" }>,
): string {
  switch (result.engineResult.kind) {
    case "processClosed":
      return "Completion was rejected because the Process is closed.";
    case "notTaken":
      return "The Process instance is busy and did not take the completion. Nothing was changed; you can complete the task again.";
    case "semantic":
      return `Completion was rejected with semantic outcome ${result.engineResult.outcome}.`;
  }
}
