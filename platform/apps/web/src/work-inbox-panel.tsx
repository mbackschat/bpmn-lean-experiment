import {
  skipToken,
  useMutation,
  useQuery,
  useQueryClient,
} from "@tanstack/react-query";
import {
  Button,
  ButtonVariant,
  DataTable,
  DataTableCardWidth,
  DataTableResponsiveMode,
} from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";
import { lazy, useEffect, useMemo, useRef, useState } from "react";

import type {
  PublicTaskDetail,
  PublicWorkTask,
  WorkTaskSnapshot,
} from "@bpmn-lean/platform-contracts";

import type { WorkApiClient } from "./work-tasks-api";
import type { DefinitionApiClient } from "./definitions-api";
import type { WorkSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import {
  createRetainedCompletionOperation,
  outdatesTaskDetail,
  resolveCompletionError,
  resolveCompletionResult,
  submitRetainedCompletionOperation,
  WorkCompletionViewKind,
} from "./work-completion-operation";
import type {
  RetainedCompletionOperation,
  WorkCompletionResolution,
  WorkCompletionView,
} from "./work-completion-operation";
import { LinkedWorkTask } from "./linked-work-task.tsx";
import { outdateTaskDetail, taskDetailCurrentness, taskDetailQuery, workTaskIdOfRow, workTaskRowId } from "./task-detail-reading.ts";
import { LaterPart, partFile } from "./later-part.ts";
import { WorkTaskPage } from "./work-task-page.tsx";
import { BusinessKeyLines } from "./listed-step.tsx";
import styles from "./work-inbox.module.css";
import { EntryMark } from "./entry-mark.tsx";
import { FindEntries } from "./find-entries.tsx";
import { taskSearchResult } from "./list-search.ts";
import { useOldSince } from "./answer-age.ts";
import { useListClicks } from "./use-spent-press.ts";
import type { ListEntry } from "./use-spent-press.ts";
import { readAgainAfterMs, useReadAgain } from "./read-again.ts";
import { AgedReadings, CheckedInstances, LostRecords, NewInstances, NotReadAgain, OldReading, OmittedEntries, UnreadInstances, UnrecordedInstances } from "./unread-instances.tsx";
import { UnsupportedTasks } from "./unsupported-entries.tsx";
import { WhyMissing } from "./why-missing.ts";

const tasksQueryKey = ["work", "tasks"] as const;
const WorkTaskDetailWorkspace = lazy(async () => {
  const module = await partFile(import("./work-task-detail-workspace"));
  return { default: module.WorkTaskDetailWorkspace };
});

export type WorkInboxPanelProps = Readonly<{
  api: Pick<
    WorkApiClient,
    "listTasks" | "getTask" | "claim" | "release" | "complete"
  >;
  createActionId?: () => string;
  definitionApi?: Pick<DefinitionApiClient, "getPresentation">;
  navigation?: WorkspaceNavigation<WorkSearch>;
}>;

export function WorkInboxPanel({
  api,
  createActionId = () => globalThis.crypto.randomUUID(),
  definitionApi,
  navigation,
}: WorkInboxPanelProps) {
  const queryClient = useQueryClient();
  const [localFind, setLocalFind] = useState<string>();
  const find = navigation === undefined ? localFind : navigation.search.find;
  const searched = useMemo<WorkSearch>(() => find === undefined ? {} : { find }, [find]);
  const listKey = find === undefined ? tasksQueryKey : [...tasksQueryKey, find] as const;
  const [localSelected, setSelected] = useState<PublicWorkTask | null>(null);
  const collectionHeadingRef = useRef<HTMLHeadingElement>(null);
  const taskButtonRefs = useRef(new Map<string, HTMLButtonElement>());
  const lastSelectedTaskIdRef = useRef<string | null>(null);
  const returnFocusRef = useRef<"collection" | "task" | null>(null);
  const [completionOperation, setCompletionOperation] =
    useState<RetainedCompletionOperation | null>(null);
  const completionOperationRef = useRef<RetainedCompletionOperation | null>(
    null,
  );
  const [completionView, setCompletionView] = useState<WorkCompletionView>({
    kind: WorkCompletionViewKind.Idle,
  });
  // The task that a released submission may still complete, for as long as this page can show it.
  const [uncertainTaskId, setUncertainTaskId] = useState<string | null>(null);
  const tasks = useQuery({
    queryKey: listKey,
    queryFn: () => api.listTasks(find),
    refetchOnWindowFocus: false,
    retry: false,
  });
  const { isFailing, isOld, isReadingOld, readNow } = useReadAgain({
    isReading: tasks.isFetching, isOn: true, afterMs: readAgainAfterMs.waiting, readAtMs: tasks.data === undefined ? null : tasks.dataUpdatedAt,
    read: async () => await tasks.refetch({ cancelRefetch: false, throwOnError: true }),
  });
  // The page's own first reading is not one of the clock, which so does not count its failure.
  const isTold = tasks.data !== undefined && (isFailing || (isOld && tasks.isError));
  const oldSinceEpochMs = useOldSince(tasks.data?.age);
  const routeTask = navigation?.search.task;
  const listed = navigation === undefined ? localSelected
    : routeTask === undefined ? null
    : localSelected !== null && workTaskRowId(localSelected) === routeTask ? localSelected
    : tasks.data?.tasks.find((task) => isClaimedAs(task, routeTask)) ?? null;
  // The list may be missing, or may not show the task: a link opens it by its own identity.
  const linkedId = routeTask === undefined || listed !== null ? null : workTaskIdOfRow(routeTask);
  const linkedQueryKey = ["work", "linked-task", routeTask ?? null] as const;
  const linked = useQuery({
    queryKey: linkedQueryKey,
    queryFn: linkedId === null ? skipToken : () => api.getTask(linkedId),
    retry: false,
  });
  const selected = listed ??
    (routeTask !== undefined && linked.data !== undefined && isClaimedAs(linked.data.workTask, routeTask) ? linked.data.workTask : null);
  useEffect(() => {
    if (selected === localSelected) return;
    if (selected === null) {
      returnFocusRef.current ??= "task";
    } else {
      lastSelectedTaskIdRef.current = workTaskRowId(selected);
    }
    setSelected(selected);
    if (completionOperationRef.current === null) setCompletionView({ kind: WorkCompletionViewKind.Idle });
  }, [selected, localSelected]);
  useEffect(() => {
    if (selected !== null) return;
    switch (returnFocusRef.current) {
      case "collection":
        collectionHeadingRef.current?.focus();
        break;
      case "task": {
        const taskId = lastSelectedTaskIdRef.current;
        const taskButton = taskId === null
          ? null
          : taskButtonRefs.current.get(taskId) ?? null;
        (taskButton ?? collectionHeadingRef.current)?.focus();
        break;
      }
      case null:
        return;
    }
    returnFocusRef.current = null;
  }, [selected]);
  const reading = useQuery(taskDetailQuery(api, selected));
  const detail = reading.data?.detail;
  const refresh = async (): Promise<void> => {
    await Promise.all([
      queryClient.invalidateQueries({ queryKey: tasksQueryKey }),
      queryClient.invalidateQueries({ queryKey: ["work", "linked-task"] }),
      selected === null ? undefined : queryClient.invalidateQueries({ queryKey: ["work", "task", workTaskRowId(selected)] }),
    ]);
  };
  const toldRef = useRef(new Set<string>());
  /** Shows what a claim or a release answered at once, also where the list cannot be read again, which stays as old as it was. */
  const showClaim = (task: PublicWorkTask, claim: PublicWorkTask["claim"], claimGeneration: number): void => {
    const rowId = workTaskRowId(task);
    const claimed = (shown: PublicWorkTask): PublicWorkTask => workTaskRowId(shown) === rowId ? { ...shown, claim, claimGeneration } : shown;
    queryClient.setQueryData<WorkTaskSnapshot>(listKey, (snapshot) => snapshot && { ...snapshot, tasks: snapshot.tasks.map(claimed) }, { updatedAt: tasks.dataUpdatedAt });
    queryClient.setQueryData<PublicTaskDetail>(["work", "linked-task", rowId], (detail) => detail && { ...detail, workTask: claimed(detail.workTask) });
  };
  const claim = useMutation({
    mutationFn: async (task: PublicWorkTask) => {
      const actionId = createActionId();
      // A page older than the server's files cannot load this one, which is no reason to keep anybody from the claim.
      const withoutForm = await import("./work-task-without-form.tsx").catch(() => null);
      return await (withoutForm?.claimUnlessHopeless(api, task, actionId, toldRef.current) ??
        api.claim(task.task.id, { actionId, expectedGeneration: task.claimGeneration }));
    },
    onMutate: () => { release.reset(); },
    onSuccess: async ({ claim: held }, task) => {
      showClaim(task, held, held.generation);
      await refresh();
    },
  });
  const release = useMutation({
    mutationFn: (task: PublicWorkTask) => api.release(task.task.id, {
      actionId: createActionId(),
      generation: task.claim?.generation ?? task.claimGeneration,
    }),
    onMutate: () => { claim.reset(); },
    onSuccess: async ({ claimGeneration }, task) => {
      showClaim(task, null, claimGeneration);
      await refresh();
    },
  });
  const applyResolution = (resolution: WorkCompletionResolution): void => {
    completionOperationRef.current = resolution.operation;
    if (resolution.operation === null) navigation?.retainSelection(null);
    setCompletionOperation(resolution.operation);
    setCompletionView(resolution.view);
    if (resolution.earlierMayComplete === true && selected !== null) setUncertainTaskId(workTaskRowId(selected));
    if (!outdatesTaskDetail(resolution)) return;
    if (selected !== null) outdateTaskDetail(queryClient, selected);
    void refresh();
  };
  const complete = useMutation({
    mutationFn: (operation: RetainedCompletionOperation) =>
      submitRetainedCompletionOperation(api, operation),
    onMutate: (operation) => {
      completionOperationRef.current = operation;
      setCompletionOperation(operation);
      setCompletionView({ kind: WorkCompletionViewKind.Submitting });
    },
    onError: (error, operation) => {
      applyResolution(resolveCompletionError(operation, error));
    },
    onSuccess: async (result, operation) => {
      const resolution = resolveCompletionResult(operation, result);
      applyResolution(resolution);
      if (resolution.closeDetail) {
        returnFocusRef.current = "collection";
        if (navigation === undefined) setSelected(null);
        else navigation.navigate(searched, true);
        await queryClient.invalidateQueries({ queryKey: tasksQueryKey });
      }
    },
  });
  /* “Claim” and “Release” act at once. A claimed task has other buttons, and a mark makes a row higher, as claiming it can. The list
     that comes back in place of a task's page counts as moved: a button of that page stood where its rows now are. */
  const clicks = useListClicks(
    tasks.data === undefined ? undefined : JSON.stringify([claim.error?.message ?? release.error?.message, routeTask === undefined && selected === null]),
    (tasks.data?.tasks ?? []).map((row): ListEntry => [workTaskRowId(row), JSON.stringify([row.claim === null, row.mayBeOver])]),
  );
  const columns = useMemo<readonly DataTableColumn<WorkTaskSnapshot["tasks"][number]>[]>(() => [{
    cardWidth: DataTableCardWidth.Full,
    id: "task",
    header: "Task",
    responsiveLabel: "Task",
    cell: (row) => <span>{row.task.name ?? row.task.id.elementId}<EntryMark mayBeOver={row.mayBeOver}>{`This task may no longer be open. The platform checks that when you select ${row.claim === null ? "Claim" : "Edit task"}.`}</EntryMark></span>,
  }, {
    cardWidth: DataTableCardWidth.Full,
    id: "process",
    header: "Process",
    responsiveLabel: "Process",
    cell: (row) => row.hostingInstance.definition.processId,
  }, {
    cardWidth: DataTableCardWidth.Full,
    id: "instance",
    header: "Process instance",
    responsiveLabel: "Process instance",
    cell: ({ hostingInstance: { processInstanceId }, task, businessKeys }) => <span>
      <code>{processInstanceId}</code>
      {task.id.processInstanceId === processInstanceId ? null : <> in called instance <code>{task.id.processInstanceId}</code>{task.calledProcess === undefined ? null : <> of process <code>{task.calledProcess.processId}</code></>}</>}
      <BusinessKeyLines keys={businessKeys} />
    </span>,
  }, {
    id: "priority",
    header: "Priority",
    responsiveLabel: "Priority",
    cell: (row) => row.catalogPresentation?.worklistPriority ?? 50,
  }, {
    id: "candidate",
    header: "Candidate group",
    responsiveLabel: "Candidate group",
    cell: (row) => row.task.metadata?.assignment.candidates[0].id ?? "Unavailable",
  }, {
    id: "claim",
    header: "Claim",
    responsiveLabel: "Claim",
    cell: (row) => row.claim === null ? "Unclaimed" : `Claimed by ${row.claim.actorId}`,
  }, {
    cardWidth: DataTableCardWidth.Full,
    id: "action",
    header: "Action",
    responsiveLabel: "Action",
    cell: (row) => row.claim === null ? (<>
      <Button
        isPending={claim.isPending}
        onClick={(click) => { if (clicks.takes(click, workTaskRowId(row))) claim.mutate(row); }}
      >
        Claim
      </Button>
      {clicks.told(workTaskRowId(row))}
    </>) : (<>
      <div className={styles.taskActions}>
        <Button
          ref={(element) => {
            const taskId = workTaskRowId(row);
            if (element === null) taskButtonRefs.current.delete(taskId);
            else taskButtonRefs.current.set(taskId, element);
          }}
          onPress={() => {
            if (completionOperation !== null) return;
            lastSelectedTaskIdRef.current = workTaskRowId(row);
            completionOperationRef.current = null;
            if (navigation === undefined) setSelected(row);
            else navigation.navigate({ ...searched, task: workTaskRowId(row), view: "form" });
            setCompletionView({ kind: WorkCompletionViewKind.Idle });
            complete.reset();
          }}
          aria-label={`Edit task: ${row.task.name ?? row.task.id.elementId}`}
        >
          Edit task
        </Button>
        <Button
          variant={ButtonVariant.Secondary}
          isPending={release.isPending}
          onClick={(click) => { if (clicks.takes(click, workTaskRowId(row))) release.mutate(row); }}
        >
          Release
        </Button>
      </div>
      {clicks.told(workTaskRowId(row))}
    </>),
  }], [claim, release, clicks, complete, completionOperation, navigation, searched]);
  // What the person did comes first. A task's own page does not rest on the list, so it says nothing of it. Of a list that is shown, the
  // line above it says since when it could not be read again.
  const error = selected === null ? claim.error ?? release.error ?? (tasks.data === undefined ? tasks.error : null) : reading.error;
  const detailMismatch = selected !== null && detail !== undefined &&
    workTaskRowId(detail.workTask) !== workTaskRowId(selected);
  const backToTasks = () => {
    if (completionOperationRef.current !== null) return;
    returnFocusRef.current = "task";
    if (navigation === undefined) setSelected(null);
    else navigation.navigate(searched);
    setCompletionView({ kind: WorkCompletionViewKind.Idle });
    complete.reset();
  };
  const retryCompletion = () => {
    const operation = completionOperationRef.current;
    if (operation === null) {
      throw new Error("No retained completion operation is available.");
    }
    complete.mutate(operation);
  };
  const shownTaskId = selected === null ? routeTask : workTaskRowId(selected);
  const earlierMayComplete = shownTaskId !== undefined && shownTaskId === uncertainTaskId;
  if (routeTask !== undefined && selected === null) {
    return (
      <WorkTaskPage completionView={completionView} earlierMayComplete={earlierMayComplete} onBack={backToTasks} onRetry={retryCompletion}>
        <LinkedWorkTask
          link={routeTask}
          detail={linked.data}
          isPending={linkedId !== null && linked.isPending}
          error={claim.variables !== undefined && workTaskRowId(claim.variables) === routeTask ? claim.error ?? linked.error : linked.error}
          isClaiming={claim.isPending}
          onClaim={(task) => { claim.mutate(task); }}
        />
      </WorkTaskPage>
    );
  }
  if (selected !== null) {
    return (
      <WorkTaskPage completionView={completionView} earlierMayComplete={earlierMayComplete} onBack={backToTasks} onRetry={retryCompletion}>
        {error === null ? null : <p role="alert" className={styles.error}>{errorMessage(error)}</p>}
        {reading.isPending ? <p role="status">Loading task detail…</p> : null}
        {detailMismatch ? <p role="status">This task detail is unavailable because its published identity changed.</p> : null}
        {reading.data === undefined || detail === undefined || detailMismatch ? null : (
          <LaterPart loading={<p role="status">Loading task detail…</p>}>
            <WorkTaskDetailWorkspace
              key={workTaskRowId(selected)}
              task={detail.workTask}
              detail={detail}
              completionView={completionView}
              currentness={taskDetailCurrentness(queryClient, selected, reading.data, reading.isFetching)}
              {...(definitionApi === undefined ? {} : { definitionApi })}
              {...(navigation === undefined ? {} : { navigation })}
              onComplete={(value) => {
                const operation = completionOperationRef.current ??
                  createRetainedCompletionOperation(
                    detail,
                    value,
                    createActionId,
                  );
                completionOperationRef.current = operation;
                navigation?.retainSelection(workTaskRowId(selected));
                complete.mutate(operation);
              }}
              onReadAgain={() => { void reading.refetch(); }}
            />
          </LaterPart>
        )}
      </WorkTaskPage>
    );
  }
  const result = find === undefined || tasks.data === undefined ? null : taskSearchResult(find, tasks.data);
  return (
    <section className={styles.panel} aria-labelledby="human-work-heading">
      <div className={styles.heading}>
        <div>
          <h2 id="human-work-heading" ref={collectionHeadingRef} tabIndex={-1}>Tasks</h2>
          <p>Claim a task, then choose Edit task to open it. Nothing is submitted until you complete the task.</p>
        </div>
        <Button onPress={readNow} isPending={tasks.isFetching}>
          Refresh
        </Button>
      </div>
      <FindEntries
        label="Find a task"
        help="Enter words from the task, its process, instance ID, group or business key. A part of a word is enough, and all words must match."
        find={find}
        onFind={(next) => {
          if (next === find) readNow();
          else if (navigation === undefined) setLocalFind(next);
          else navigation.navigate(next === undefined ? {} : { find: next });
        }}
      />
      {error === null ? null : <p role="alert" className={styles.error}>{errorMessage(error)}</p>}
      {find === undefined
        ? tasks.isPending ? <p role="status">Loading current tasks…</p> : null
        : <p role="status">{tasks.isPending ? "Searching…" : result?.sentence}</p>}
      {result === null ? null : <WhyMissing reasons={result.reasons} />}
      <OldReading sinceMs={isReadingOld && !isTold ? tasks.dataUpdatedAt : null} />
      <NotReadAgain sinceMs={isTold ? tasks.dataUpdatedAt : null} />
      <AgedReadings aged={tasks.data?.aged} oldSinceEpochMs={isTold || isReadingOld ? null : oldSinceEpochMs} />
      <OmittedEntries entries={[{ name: find === undefined ? "tasks" : "matching tasks", shown: tasks.data?.tasks.length, omitted: tasks.data?.omittedTasks }]}>
        Those you have claimed come first, then the highest priority, then the Process instances that the platform has known longest. {find === undefined
          ? "The others appear as those before them are done. The search above finds them too."
          : "Add a word to see fewer."}
      </OmittedEntries>
      {tasks.data?.unread === undefined ? null : <UnreadInstances unread={tasks.data.unread} entries="Tasks" />}
      {tasks.data?.unrecordedInstances === undefined ? null : <UnrecordedInstances />}
      <LostRecords count={tasks.data?.lostRecords} entries="tasks may be missing here">Operators find on the Incidents page what can be done.</LostRecords>
      {find === undefined && tasks.data?.tasks.length === 0 && tasks.data.unsupportedTasks === undefined && tasks.data.unread === undefined && tasks.data.unrecordedInstances === undefined && tasks.data.lostRecords === undefined
        ? <p>{tasks.data.aged === undefined && oldSinceEpochMs === null ? "No current tasks." : "There were no open tasks then."}</p>
        : null}
      {tasks.data === undefined || tasks.data.tasks.length === 0 ? null : (
        <div className={styles.taskTable}>
          <DataTable
            aria-label={find === undefined ? "Current tasks" : "Matching tasks"}
            columns={columns}
            rows={tasks.data.tasks}
            rowId={workTaskRowId}
            responsiveMode={DataTableResponsiveMode.Cards}
          />
        </div>
      )}
      <NewInstances unread={tasks.data?.unread} entries="new tasks" isEmpty={tasks.data?.tasks.length === 0 && tasks.data.unsupportedTasks === undefined} />
      {tasks.data?.unsupportedTasks === undefined ? null : <UnsupportedTasks entries={tasks.data.unsupportedTasks} />}
      <CheckedInstances sinceEpochMs={tasks.data?.everyInstanceAskedSinceEpochMs} />
    </section>
  );
}

function isClaimedAs(task: PublicWorkTask, rowId: string): boolean {
  return task.claim !== null && workTaskRowId(task) === rowId;
}

function errorMessage(value: unknown): string {
  return value instanceof Error ? value.message : "Human work request failed.";
}

export { workTaskRowId } from "./task-detail-reading.ts";
export {
  WorkCompletionViewKind,
} from "./work-completion-operation";
export type {
  RetainedCompletionOperation,
  WorkCompletionView,
} from "./work-completion-operation";
export {
  createRetainedCompletionOperation,
  resolveCompletionResult,
  submitRetainedCompletionOperation,
} from "./work-completion-operation";
