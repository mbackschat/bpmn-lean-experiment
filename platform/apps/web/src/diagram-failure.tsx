import { PublicApiErrorCode } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import styles from "./definition-diagram.module.css";

/** Whether the version has no diagram at all, which its file decides and no later reading changes. */
export const hasNoDiagram = (error: unknown): boolean => error instanceof DefinitionApiError && error.code === PublicApiErrorCode.NoDiagram;

/** Why no diagram is shown: in the platform's words where there is none, and as an alert where showing it failed. */
export function DiagramFailure({ error }: Readonly<{ error: unknown }>) {
  const message = error instanceof Error ? error.message : "Unknown rendering failure";
  return hasNoDiagram(error)
    ? <p className={styles.status} role="status">{message}</p>
    : <p className={styles.error} role="alert">Diagram view is unavailable: {message}</p>;
}
