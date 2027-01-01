import {
  BooleanChoice,
  Button,
  WorkspaceTabs,
} from "@bpmn-lean/platform-ui-kit";
import { useEffect, useMemo, useRef, useState } from "react";
import type { FormEvent } from "react";

import { FormValidationIssueCode } from "@bpmn-lean/platform-contracts";
import type {
  FormValidationIssue,
  PublicFormField,
  PublicFormValue,
  PublicTaskDetail,
  PublicTaskForm,
  PublicWorkTask,
} from "@bpmn-lean/platform-contracts";

import type { DefinitionApiClient } from "./definitions-api";
import type { WorkSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import { BpmnDiagramMarkerKind } from "./bpmn-viewer-contract.ts";
import { workTaskRowId } from "./work-task-row.ts";
import type { WorkCompletionView } from "./work-completion-operation";
import type { WorkCompletionSubmission } from "./work-completion-operation";
import { isCompletionUnresolved, WorkCompletionViewKind } from "./work-completion-operation";
import { LaterPart, laterPart } from "./later-part.ts";
import { TaskDetailCurrentness } from "./task-detail-reading.ts";
import { structuredFormStateKey } from "./structured-form-state-key.ts";
import {
  ChangedValueNote,
  changedValueMessage,
  changedValuesRule,
  isLeftAlone,
  MisfitNote,
  ReplacementChoice,
  useStoredValues,
} from "./stored-value.tsx";
import { MissingForm, MissingValues, TaskWithoutEntries } from "./work-task-without-form.tsx";
import { WorkTextField } from "./work-text-field.tsx";
import styles from "./work-inbox.module.css";

const StructuredWorkForm = laterPart(async () => (await import("./structured-work-form")).StructuredWorkForm);
const DefinitionDiagram = laterPart(async () => (await import("./definition-diagram")).DefinitionDiagram);

export type WorkTaskDetailWorkspaceProps = Readonly<{
  claimAgain?: ClaimAgain | undefined;
  completionView: WorkCompletionView;
  currentness: TaskDetailCurrentness;
  definitionApi?: Pick<DefinitionApiClient, "getPresentation">;
  detail: PublicTaskDetail;
  navigation?: WorkspaceNavigation<WorkSearch>;
  onComplete: WorkTaskFormProps["onComplete"];
  onReadAgain: () => void;
  task: PublicWorkTask;
}>;

export function WorkTaskDetailWorkspace({
  claimAgain,
  completionView,
  currentness,
  definitionApi,
  detail,
  navigation,
  onComplete,
  onReadAgain,
  task,
}: WorkTaskDetailWorkspaceProps) {
  const headingRef = useRef<HTMLHeadingElement>(null);
  useEffect(() => { headingRef.current?.focus(); }, []);
  const name = task.task.name ?? task.task.id.elementId;
  const tabs = useMemo(() => [{
    id: "form",
    label: "Form",
    keepMounted: true,
    content: (
      <WorkTaskForm
        detail={detail}
        completionView={completionView}
        currentness={currentness}
        onComplete={onComplete}
        onReadAgain={onReadAgain}
        claimAgain={claimAgain}
      />
    ),
  }, {
    id: "diagram",
    label: "Diagram",
    content: <WorkTaskDiagram definitionApi={definitionApi} task={task} />,
  }, {
    id: "details",
    label: "Details",
    content: <WorkTaskFacts task={task} />,
  }], [claimAgain, completionView, currentness, definitionApi, detail, onComplete, onReadAgain, task]);
  return (
    <div data-form-of-task={workTaskRowId(task)} className={styles.detail}>
      <div className={styles.detailHeading}>
        <div>
          <p className={styles.eyebrow}>Active User Task</p>
          <h2 id="human-work-heading" ref={headingRef} tabIndex={-1}>{name}</h2>
          <p>{task.hostingInstance.definition.processId}, version {task.hostingInstance.definition.version}</p>
        </div>
        <span className={styles.claimBadge}>
          {task.claim === null ? "Unclaimed" : `Claimed by ${task.claim.actorId}`}
        </span>
      </div>
      <WorkspaceTabs
        key={JSON.stringify([task.task.id.processInstanceId, task.task.id.elementId, task.task.id.activation])}
        aria-label="Task detail views"
        tabs={tabs}
        {...(navigation === undefined ? {} : {
          selectedKey: navigation.search.view ?? "form",
          onSelectionChange: (view: string) => {
            switch (view) {
              case "form":
              case "diagram":
              case "details":
                navigation.navigate({ ...navigation.search, view });
            }
          },
        })}
      />
    </div>
  );
}

function WorkTaskDiagram({
  definitionApi,
  task,
}: Readonly<{
  definitionApi: WorkTaskDetailWorkspaceProps["definitionApi"];
  task: PublicWorkTask;
}>) {
  if (definitionApi === undefined) {
    return <p role="status">Diagram viewing is unavailable in this host.</p>;
  }
  const hasExactDiagramBinding = task.task.id.processInstanceId ===
    task.hostingInstance.processInstanceId;
  if (!hasExactDiagramBinding) {
    return (
      <p role="status">
        Task diagram is unavailable because this task belongs to a called Process whose exact diagram binding is not published.
      </p>
    );
  }
  return (
    <LaterPart loading={<p role="status">Loading task diagram…</p>}>
      <DefinitionDiagram
        api={definitionApi}
        definition={task.hostingInstance.definition}
        highlight={{
          elementId: task.task.id.elementId,
          markerKind: BpmnDiagramMarkerKind.Selected,
        }}
      />
    </LaterPart>
  );
}

export function WorkTaskFacts({ task }: Readonly<{ task: PublicWorkTask }>) {
  return (
    <dl className={styles.facts}>
      <div><dt>Task element</dt><dd>{task.task.id.elementId}</dd></div>
      <div><dt>Activation</dt><dd>{task.task.id.activation}</dd></div>
      <div><dt>Candidate group</dt><dd>{task.task.metadata?.assignment.candidates[0].id ?? "Unavailable"}</dd></div>
      <div><dt>Worklist priority</dt><dd>{task.catalogPresentation?.worklistPriority ?? "Default"}</dd></div>
      <div><dt>Task Process instance</dt><dd>{task.task.id.processInstanceId}</dd></div>
      <div><dt>Hosting root Process instance</dt><dd>{task.hostingInstance.processInstanceId}</dd></div>
    </dl>
  );
}

/** Claims a task that the person held when they opened it, `error` being why the last attempt failed. */
export type ClaimAgain = Readonly<{ isPending: boolean; error: Error | null; onPress: () => void }>;

export type WorkTaskFormProps = Readonly<{
  detail: PublicTaskDetail;
  completionView: WorkCompletionView;
  /** Whether the shown details may still be submitted: an ended completion outdates them until they are read again. */
  currentness: TaskDetailCurrentness;
  onComplete: (submission: WorkCompletionSubmission) => void;
  onReadAgain: () => void;
  claimAgain?: ClaimAgain | undefined;
}>;

/** The form stays drawn, and with it what the person entered, also where they no longer hold the task, but then nothing can be sent. */
export function WorkTaskForm({
  detail,
  completionView,
  currentness,
  onComplete,
  onReadAgain,
  claimAgain,
}: WorkTaskFormProps) {
  const isClaimed = detail.workTask.claim !== null;
  if (detail.emptyCompletion?.kind === "refused") return <MissingForm isClaimed={isClaimed} />;
  if (detail.emptyCompletion?.kind === "missing") return <MissingValues names={detail.emptyCompletion.names} isClaimed={isClaimed} />;
  const outdated = currentness !== TaskDetailCurrentness.Current;
  const refused = refusedForGood(completionView);
  const blocked = isCompletionUnresolved(completionView) || refused || outdated || !isClaimed;
  const notice = !isClaimed ? <ClaimLostNotice claimAgain={claimAgain} />
    : refused ? null : <OutdatedNotice currentness={currentness} onReadAgain={onReadAgain} />;
  if (detail.form !== null && "schemaVersion" in detail.form) {
    return (
      <>
        {notice}
        <LaterPart loading={<p role="status">Loading structured form…</p>}>
          <StructuredWorkForm
            key={structuredFormStateKey(detail.form)}
            form={detail.form}
            isDisabled={blocked}
            issues={completionView.kind === WorkCompletionViewKind.ValidationFailed
              ? completionView.issues
              : noIssues}
            onSubmit={onComplete}
          />
        </LaterPart>
      </>
    );
  }
  if (detail.form === null) {
    return (
      <>
        {notice}
        <TaskWithoutEntries
          meaning={detail.emptyCompletion}
          called={detail.workTask.task.calledProcess}
          isDisabled={blocked}
          isPending={completionView.kind === WorkCompletionViewKind.Submitting}
          onComplete={() => { onComplete({ kind: "none" }); }}
        />
      </>
    );
  }
  const field = detail.form.fields[0];
  return (
    <>
      {notice}
      <GeneratedForm
        form={detail.form}
        field={field}
        isDisabled={blocked}
        isPending={completionView.kind === WorkCompletionViewKind.Submitting}
        issues={completionView.kind === WorkCompletionViewKind.ValidationFailed ? completionView.issues : noIssues}
        onComplete={onComplete}
      />
    </>
  );
}

const noIssues: readonly FormValidationIssue[] = [];

/** The generated form of one field, which follows the stored value until the person enters another one. */
function GeneratedForm({ form, field, isDisabled, isPending, issues, onComplete }: Readonly<{
  form: NonNullable<PublicTaskForm>;
  field: PublicFormField;
  isDisabled: boolean;
  isPending: boolean;
  issues: readonly FormValidationIssue[];
  onComplete: WorkTaskFormProps["onComplete"];
}>) {
  // `null` where the person chose to remove a stored value that the field cannot show.
  const [entry, setEntry] = useState<string | boolean | null>();
  const [isStopped, setStopped] = useState(false);
  const stored = useStoredValues(form, issues, isDisabled);
  const change = stored.changeOf(field.key);
  const initial = initialFormValue(field);
  const isMisfit = field.compatibility === "incompatible";
  const isRefused = isStopped || issues.some(({ code }) => code === FormValidationIssueCode.CurrentValueChanged);
  const enter = (value: unknown): void => {
    setEntry(typeof value === "string" || typeof value === "boolean" || value === null ? value : undefined);
    stored.decide(field.key);
  };
  function submit(event: FormEvent<HTMLFormElement>): void {
    event.preventDefault();
    const stopped = stored.stopForChanges([field.key]).length > 0;
    setStopped(stopped);
    if (stopped) return;
    if (isMisfit && (entry === null || isLeftAlone(entry))) {
      onComplete({ kind: entry === null ? "null" : "kept" });
      return;
    }
    const data = new FormData(event.currentTarget);
    switch (field.type) {
      case "string":
        onComplete({
          kind: "string",
          value: String(data.get(field.key) ?? ""),
        });
        return;
      case "boolean":
        onComplete({
          kind: "boolean",
          value: selectedBooleanFormValue(data.get(field.key)),
        });
        return;
    }
  }
  return (
    <form className={styles.form} onSubmit={submit}>
      {isRefused ? <p role="alert">{changedValueMessage(field.key, change, !isDisabled)}</p> : null}
      {field.type === "string" ? (
        <WorkTextField
          label={field.key}
          name={field.key}
          value={typeof entry === "string" ? entry : initial.kind === "string" ? initial.value : ""}
          onChange={enter}
          isDisabled={isDisabled}
        />
      ) : (
        <BooleanChoice
          label={field.key}
          name={field.key}
          value={typeof entry === "boolean" ? entry : initial.kind === "boolean" ? initial.value : null}
          onChange={enter}
          isDisabled={isDisabled}
          isRequired={!isMisfit}
        />
      )}
      {change === undefined ? null : (
        <ChangedValueNote change={change}>
          {change.kind === "undone" || isMisfit || entry === undefined ? null : (
            <ReplacementChoice entry={entry} isDisabled={isDisabled} onKeep={() => enter(undefined)} stored={field.currentValue} />
          )}
        </ChangedValueNote>
      )}
      {isMisfit ? (
        <MisfitNote
          change={change}
          entry={entry}
          isDisabled={isDisabled}
          isRequired={false}
          normalizedEntry={entry}
          onChange={enter}
          reason={field.currentValue.kind === "unsupported" ? "." : field.type === "string" ? ", which is not a text." : ", which is neither true nor false."}
          stored={field.currentValue}
        />
      ) : null}
      <p className={styles.helpText}>{changedValuesRule}</p>
      {isDisabled && !isPending ? null : (
        <Button type="submit" isPending={isPending}>Complete task</Button>
      )}
    </form>
  );
}

function ClaimLostNotice({ claimAgain }: Pick<WorkTaskFormProps, "claimAgain">) {
  return (
    <div className={styles.completionState} role="status">
      <p>Nobody holds this task now: it was given back, or an operator freed it. What you entered is still on this page, but only whoever claims the task can complete it.</p>
      {claimAgain === undefined ? null : (
        <>
          {claimAgain.error === null ? null : <p>{claimAgain.error.message}</p>}
          <Button isPending={claimAgain.isPending} onPress={claimAgain.onPress}>Claim again</Button>
        </>
      )}
    </div>
  );
}

function OutdatedNotice({
  currentness,
  onReadAgain,
}: Pick<WorkTaskFormProps, "currentness" | "onReadAgain">) {
  switch (currentness) {
    case TaskDetailCurrentness.Current:
      return null;
    case TaskDetailCurrentness.Checking:
      return <p role="status">The task is being read again. The form can be submitted once it is current.</p>;
    case TaskDetailCurrentness.Unconfirmed:
      return (
        <div className={styles.completionState} role="status">
          <p>The task could not be read again, so this form may be outdated.</p>
          <Button everyPress onPress={onReadAgain}>Read the task again</Button>
        </div>
      );
  }
}

function refusedForGood(view: WorkCompletionView): boolean {
  return view.kind === WorkCompletionViewKind.NotAccepted && !view.submitAgain;
}

export function initialFormValue(field: PublicFormField): PublicFormValue {
  return structuredClone(field.currentValue);
}

export function selectedBooleanFormValue(value: FormDataEntryValue | null): boolean {
  switch (value) {
    case "true":
      return true;
    case "false":
      return false;
    default:
      throw new Error("Choose true or false.");
  }
}
