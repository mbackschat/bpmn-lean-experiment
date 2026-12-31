import { useEffect, useRef } from "react";

import type { WorkCompletionView, WorkCompletionViewKind } from "./work-completion-operation";
import { rejectedCompletionMessage } from "./work-completion-refusal.ts";
import styles from "./work-inbox.module.css";

/** Why the engine refused a completion. It takes the focus, since the form, which was in use, is shut meanwhile. */
export function RejectedCompletion({ view }: Readonly<{ view: Extract<WorkCompletionView, { kind: typeof WorkCompletionViewKind.Rejected }> }>) {
  const ref = useRef<HTMLParagraphElement>(null);
  useEffect(() => { ref.current?.focus(); }, [view]);
  return (
    <p ref={ref} tabIndex={-1} className={styles.completionState} role="alert">
      {rejectedCompletionMessage(view.result, view.withoutEntries)}
    </p>
  );
}
