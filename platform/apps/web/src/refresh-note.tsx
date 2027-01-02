import type { ReactNode } from "react";

import styles from "./refresh-note.module.css";

/**
 * Tells that what a page shows is being read again. It takes no room, because a row that moves while it is pressed
 * swallows the press. Its owner is `position: relative`.
 */
export function RefreshNote({ children }: Readonly<{ children: ReactNode }>) {
  return <p className={styles.note} role="status">{children}</p>;
}
