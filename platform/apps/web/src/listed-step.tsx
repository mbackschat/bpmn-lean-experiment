import type { PublicEntryBusinessKeys } from "@bpmn-lean/platform-contracts";

import { businessKeyLines } from "./business-key-lines.ts";
import styles from "./listed-step.module.css";

/** A step by its name, where it has one that is known, and always by its ID, which is what the model and the messages have. */
export function ListedStep({ elementId, stepName }: Readonly<{ elementId: string; stepName: string | undefined }>) {
  return <>{stepName === undefined ? null : <span className={styles.line}>{stepName}</span>}<code>{elementId}</code></>;
}

export function BusinessKeyLines({ keys }: Readonly<{ keys: PublicEntryBusinessKeys | undefined }>) {
  return businessKeyLines(keys).map((line) => <span className={styles.key} key={line}>{line}</span>);
}
