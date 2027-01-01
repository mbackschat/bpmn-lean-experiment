import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import type { ReactNode } from "react";

import styles from "./work-inbox.module.css";

/** What every state of one task's page stands in, also while the page is loaded or could not be: the way back to the list. */
export function WorkTaskFrame({ children, isHeld = false, onBack }: Readonly<{ children: ReactNode; isHeld?: boolean; onBack: () => void }>) {
  return (
    <section className={styles.panel} aria-label="Tasks">
      <Button everyPress className={styles.back!} variant={ButtonVariant.Plain} isDisabled={isHeld} onPress={onBack}>
        ← Back to tasks
      </Button>
      {children}
    </section>
  );
}
