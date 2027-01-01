import type { PublicCalledProcess, PublicEntryBusinessKeys, PublicWorkTask } from "@bpmn-lean/platform-contracts";

import { businessKeyLines } from "./business-key-lines.ts";
import styles from "./listed-step.module.css";

/** A step by its name, where it has one that is known, and always by its ID, which is what the model and the messages have. */
export function ListedStep({ elementId, stepName }: Readonly<{ elementId: string; stepName: string | undefined }>) {
  return <>{stepName === undefined ? null : <span className={styles.line}>{stepName}</span>}<code>{elementId}</code></>;
}

/** Where a step stands that is not in the hosting instance itself. The version is the engine's number, as at a task. */
export function CalledInstance({ hosting, own, calledProcess }: Readonly<{ hosting: string; own: string; calledProcess?: PublicCalledProcess | undefined }>) {
  if (own === hosting) return null;
  return <> in called instance <code>{own}</code>{calledProcess === undefined ? null : <> of process <code>{calledProcess.processId}</code>, version {calledProcess.version}</>}</>;
}

/** Where a task is open, with the business keys by which a person knows its instances. */
export function TaskInstance({ entry: { hostingInstance: { processInstanceId }, task, businessKeys } }: Readonly<{ entry: PublicWorkTask }>) {
  return (
    <span>
      <code>{processInstanceId}</code>
      {task.id.processInstanceId === processInstanceId ? null : <> in called instance <code>{task.id.processInstanceId}</code>{task.calledProcess === undefined ? null : <> of process <code>{task.calledProcess.processId}</code></>}</>}
      <BusinessKeyLines keys={businessKeys} />
    </span>
  );
}

export function BusinessKeyLines({ keys }: Readonly<{ keys: PublicEntryBusinessKeys | undefined }>) {
  return businessKeyLines(keys).map((line) => <span className={styles.key} key={line}>{line}</span>);
}
