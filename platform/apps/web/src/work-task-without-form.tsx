import type { PublicCalledProcess, PublicEmptyCompletion, PublicFormValue, PublicTakenOverValue, PublicWorkTask, WorkClaimResult } from "@bpmn-lean/platform-contracts";
import { Button } from "@bpmn-lean/platform-ui-kit";

import { failureSentence } from "./failure-sentence.ts";
import { isLastingAnswer } from "./refused-reading.ts";
import { workTaskRowId } from "./work-task-row.ts";
import styles from "./work-inbox.module.css";
import type { WorkApiClient } from "./work-tasks-api.ts";

type CompletableMeaning = Exclude<PublicEmptyCompletion, { kind: "refused" | "missing" }>;

/** Completes a task that has no form. It is one press, so nothing is sent before it, as by an Enter key in a field. */
export function TaskWithoutEntries({ meaning, called, isDisabled, isPending, onComplete }: Readonly<{
  meaning: CompletableMeaning | undefined;
  called: PublicCalledProcess | undefined;
  isDisabled: boolean;
  isPending: boolean;
  onComplete: () => void;
}>) {
  return (
    <div className={styles.form}>
      <Meaning meaning={meaning} called={called} />
      {isDisabled && !isPending ? null : <Button isPending={isPending} onPress={() => { onComplete(); }}>Complete task</Button>}
    </div>
  );
}

function Meaning({ meaning, called }: Readonly<{ meaning: CompletableMeaning | undefined; called: PublicCalledProcess | undefined }>) {
  switch (meaning?.kind) {
    case undefined:
      return <p>This task asks for no entries.</p>;
    case "takesOver":
      return (
        <>
          <p>This task asks for no entries.{meaning.values.length === 0 ? null : " Completing it takes over what the Process instance holds already:"}</p>
          {meaning.values.length === 0 ? null : <ul>{meaning.values.map((value, index) => <li key={index}>{takenOverText(value)}</li>)}</ul>}
          {meaning.computed.length === 0 ? null : <p>{computedText(meaning.computed)}</p>}
          {meaning.copiedNowhere.length === 0 ? null : <p>{copiedNowhereText(meaning.copiedNowhere, meaning.values.length + meaning.computed.length > 0)}</p>}
          {meaning.values.length === 0 ? null : <p>If a value is not right, do not complete the task: release it and tell whoever maintains the process model.</p>}
        </>
      );
    case "calledVersionUnknown":
      return (
        <p>
          This task belongs to version {called?.version} of <code>{called?.processId}</code>, and this platform does not have the file of that version.
          The file may hold a form for the task, which this page cannot show. Before completing the task without its entries, have an operator add
          the file again under Definitions, where “Add BPMN definition” names the versions that the platform lost. A completed task cannot be opened again.
        </p>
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

const missingFormText = "The process model expects a value from this task and names no form for it, so nobody can complete it here. Tell whoever maintains the process model: a form in a new version helps the instances started after it, and where other files call the process, those of the callers that are deployed again after it. This instance waits here until an operator cancels it under Operations, Process instances, or a program completes the task.";

/** Stands in place of a completion that the engine refuses only until another step has stored the values of these `names`. */
export function MissingValues({ names, isClaimed }: Readonly<{ names: readonly string[]; isClaimed: boolean }>) {
  return (
    <p role="status">
      {missingValuesText(names)} This page offers the completion as soon as it is there. If no step stores it, the task waits here until an operator cancels the instance under Operations, Process instances, or a program completes the task; then tell whoever maintains the process model.
      {isClaimed ? " If you do not want to wait, release the task." : null}
    </p>
  );
}

function missingValuesText(names: readonly string[]): string {
  return `This task cannot be completed at the moment. The process model expects something from it that this page has no field for, and the Process instance does not hold it yet: ${new Intl.ListFormat("en").format(names)}. Another step of the instance may still store it.`;
}

/** Whether the list knows that the task has a form; only for one without is there something to learn before the claim. */
function hasForm({ task: { metadata }, catalogPresentation }: PublicWorkTask): boolean {
  return catalogPresentation !== undefined || (metadata !== undefined && "form" in metadata);
}

/**
 * Claims a task unless nobody can complete it here, which its detail tells and the list does not. Where that holds only for
 * the moment, or the detail cannot be read, the first press says so and the next one claims; `told` keeps the rows of which
 * it was said and that were not claimed since. A claim behind a failed reading would wait for the same silent engine once more before the person hears of it.
 */
export async function claimUnlessHopeless(api: Pick<WorkApiClient, "getTask" | "claim">, task: PublicWorkTask, actionId: string, told: Set<string>): Promise<WorkClaimResult> {
  const row = workTaskRowId(task);
  const name = task.task.name ?? task.task.id.elementId;
  const detail = hasForm(task) || told.has(row) ? null : await api.getTask(task.task.id).catch((error: unknown) => {
    const said = `${name} is not claimed yet. ${failureSentence(error)}`;
    if (isLastingAnswer(error)) throw new Error(said, { cause: error });
    told.add(row);
    throw new Error(`${said} To claim it without reading it, choose Claim again.`, { cause: error });
  });
  switch (detail?.emptyCompletion?.kind) {
    case "refused":
      throw new Error(`${name} was not claimed. ${missingFormText}`);
    case "missing":
      told.add(row);
      throw new Error(`${name} is not claimed yet. ${missingValuesText(detail.emptyCompletion.names)} If you want to wait for it under your name, choose Claim again.`);
    case undefined:
    case "takesOver":
    case "calledVersionUnknown":
    case "notKnown":
  }
  const claimed = await api.claim(task.task.id, { actionId, expectedGeneration: task.claimGeneration });
  told.delete(row);
  return claimed;
}

function computedText(names: readonly string[]): string {
  const [hold, they] = names.length === 1 ? ["holds", "it holds"] : ["hold", "they hold"];
  return `The process model computes what ${new Intl.ListFormat("en").format(names)} ${hold} once the task is completed, and that replaces whatever ${they} now.`;
}

function copiedNowhereText(names: readonly string[], isBesideOthers: boolean): string {
  const [value, it, its] = names.length === 1 ? ["a value", "it", "its"] : ["values", "them", "their"];
  return `The process model ${isBesideOthers ? "also " : ""}expects ${value} for ${new Intl.ListFormat("en").format(names)}, which the Process instance holds already. Completing the task copies ${it} nowhere, because the model writes something else in ${its} place. You need not do anything about it.`;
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
