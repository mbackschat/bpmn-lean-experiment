import type { PublicEmptyCompletion, PublicFormValue, PublicTakenOverValue, PublicWorkTask, WorkClaimResult } from "@bpmn-lean/platform-contracts";
import { Button } from "@bpmn-lean/platform-ui-kit";

import styles from "./work-inbox.module.css";
import type { WorkApiClient } from "./work-tasks-api.ts";

/** Completes a task that has no form. It is one press, so nothing is sent before it, as by an Enter key in a field. */
export function TaskWithoutEntries({ meaning, isDisabled, isPending, onComplete }: Readonly<{
  meaning: Exclude<PublicEmptyCompletion, { kind: "refused" }> | undefined;
  isDisabled: boolean;
  isPending: boolean;
  onComplete: () => void;
}>) {
  return (
    <div className={styles.form}>
      <Meaning meaning={meaning} />
      {isDisabled && !isPending ? null : <Button isPending={isPending} onPress={onComplete}>Complete task</Button>}
    </div>
  );
}

function Meaning({ meaning }: Readonly<{ meaning: Exclude<PublicEmptyCompletion, { kind: "refused" }> | undefined }>) {
  switch (meaning?.kind) {
    case undefined:
      return <p>This task asks for no entries.</p>;
    case "takesOver":
      return (
        <>
          <p>This task asks for no entries. Completing it takes over what the Process instance holds already:</p>
          <ul>{meaning.values.map((value, index) => <li key={index}>{takenOverText(value)}</li>)}</ul>
          <p>If a value is not right, do not complete the task: release it and tell whoever maintains the process model.</p>
        </>
      );
    case "notKnown":
      return (
        <p>
          This page has no form for this task and cannot tell whether the process model expects a value from it, or whether completing it
          replaces a value of the Process instance. If a value is missing, the engine refuses the completion, nothing is changed and the task
          stays open. If you are not sure, ask whoever maintains the process model first.
        </p>
      );
  }
}

/** Stands in place of a completion that the engine would refuse. */
export function MissingForm({ isClaimed }: Readonly<{ isClaimed: boolean }>) {
  return <p role="status">{missingFormText}{isClaimed ? " Release the task, so that it does not wait under your name." : null}</p>;
}

const missingFormText = "The process model expects a value from this task and names no form for it, so nobody can complete it here. Tell whoever maintains the process model: a form in a new version helps the instances started after it. This instance waits here until an operator cancels it under Operations, Process instances, or a program completes the task.";

/** Whether the list knows that the task has a form; only for one without is there something to learn before the claim. */
function hasForm({ task: { metadata }, catalogPresentation }: PublicWorkTask): boolean {
  return catalogPresentation !== undefined || (metadata !== undefined && "form" in metadata);
}

/** Claims a task unless nobody can complete it here, which its detail tells and the list does not. A detail that cannot be read keeps nobody from the claim. */
export async function claimUnlessHopeless(api: Pick<WorkApiClient, "getTask" | "claim">, task: PublicWorkTask, actionId: string): Promise<WorkClaimResult> {
  const detail = hasForm(task) ? null : await api.getTask(task.task.id).catch(() => null);
  if (detail?.emptyCompletion?.kind === "refused") {
    throw new Error(`${task.task.name ?? task.task.id.elementId} was not claimed. ${missingFormText}`);
  }
  return await api.claim(task.task.id, { actionId, expectedGeneration: task.claimGeneration });
}

function takenOverText({ from, value, to, replaced }: PublicTakenOverValue): string {
  const taken = `${to} gets the value of ${from}, ${valueText(value)}.`;
  switch (replaced.kind) {
    case "absent":
      return taken;
    case "unsupported":
      return `${taken} Whatever ${to} holds now is replaced, and this page cannot show it.`;
    default:
      return JSON.stringify(replaced) === JSON.stringify(value) ? `${taken} That is what ${to} holds already.`
        : `${taken} This replaces what ${to} holds now, ${valueText(replaced)}.`;
  }
}

function valueText(value: PublicFormValue): string {
  switch (value.kind) {
    case "absent":
    case "null":
      return "which is empty";
    case "unsupported":
      return "which this page cannot show";
    case "boolean":
      return value.value ? "True" : "False";
    case "integer":
      return value.value.toLocaleString("en-US");
    case "string":
      return textOf(value.value);
    case "stringList":
      return value.value.length === 0 ? "an empty list" : new Intl.ListFormat("en").format(value.value.map(textOf));
  }
}

/** A long text by its beginning, and how long it is, since two of them may differ only behind the cut. */
function textOf(text: string): string {
  const characters = [...text];
  return characters.length <= 200 ? `“${text}”` : `“${characters.slice(0, 200).join("")}…” (${characters.length.toLocaleString("en-US")} characters)`;
}
