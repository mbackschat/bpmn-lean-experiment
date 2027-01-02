import {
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
import { useEffect, useMemo, useRef, useState } from "react";

import type {
  PublicTaskDetail,
  PublicWorkTask,
  WorkTaskSnapshot,
} from "@bpmn-lean/platform-contracts";

import type { WorkApiClient } from "./work-tasks-api";
import type { DefinitionApiClient } from "./definitions-api";
import type { WorkSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import { laterFile, LaterPart, laterPart } from "./later-part.ts";
import { WorkTaskFrame } from "./work-task-frame.tsx";
import { candidateGroupText, isClaimedAs, workTaskRowId } from "./work-task-row.ts";
import { TaskInstance } from "./listed-step.tsx";
import styles from "./work-inbox.module.css";
import { EntryMark } from "./entry-mark.tsx";
import { FindEntries } from "./find-entries.tsx";
import { EmptyPage, isPart, ListPages, ShownOfAll } from "./list-pages.tsx";
import { taskSearchResult } from "./list-search.ts";
import { useOldSince } from "./answer-age.ts";
import { beginReading, readAgainAfterMs, useReadAgain } from "./read-again.ts";
import { AgedReadings, CheckedInstances, LostRecords, NewInstances, NotReadAgain, OldReading, UnreadInstances, UnrecordedInstances } from "./unread-instances.tsx";
import { UnsupportedTasks } from "./unsupported-entries.tsx";
import { useFocusOnPage } from "./use-focus-on-page.ts";
import { WhyMissing } from "./why-missing.ts";

const tasksQueryKey = ["work", "tasks"] as const;
// Each brings the calls of `WorkApiClient` along that it makes, which so never wait for a file of their own.
const OpenWorkTask = laterPart(async () => (await Promise.all([import("./open-work-task.tsx"), import("./work-task-calls.ts")]))[0].OpenWorkTask);
// Few releases ask, and the dialog brings 40 kB along that the list would wait for (2 January 2027).
const ReleaseTaskQuestion = laterPart(async () => (await import("./release-task-question.tsx")).ReleaseTaskQuestion);
const claimOfTask = laterFile(async () => (await Promise.all([import("./work-task-without-form.tsx"), import("./work-task-calls.ts")]))[0]);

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
  const [localAfter, setLocalAfter] = useState<string>();
  const find = navigation === undefined ? localFind : navigation.search.find;
  const after = navigation === undefined ? localAfter : navigation.search.after;
  const isLaterPage = after !== undefined;
  const searched = useMemo<WorkSearch>(() => ({ ...(find === undefined ? {} : { find }), ...(after === undefined ? {} : { after }) }), [find, after]);
  const listKey = [...tasksQueryKey, ...(after !== undefined ? [find ?? null, after] : find === undefined ? [] : [find])];
  /** The task that is open where the page has no address. */
  const [localSelected, setSelected] = useState<PublicWorkTask | null>(null);
  const collectionHeadingRef = useFocusOnPage(after);
  const taskButtonRefs = useRef(new Map<string, HTMLButtonElement>());
  const lastSelectedTaskIdRef = useRef<string | null>(null);
  const returnFocusRef = useRef<"collection" | "task" | null>(null);
  // The task that a released submission may still complete, for as long as this page can show it.
  const [uncertainTaskId, setUncertainTaskId] = useState<string | null>(null);
  const repeats = useRef(false);
  const tasks = useQuery({
    queryKey: listKey,
    queryFn: () => api.listTasks(find, after, repeats.current),
    refetchOnWindowFocus: false,
  });
  const { isFailing, isOld, isReadingOld, readNow } = useReadAgain({
    isReading: tasks.isFetching, isOn: true, afterMs: readAgainAfterMs.waiting, readAtMs: tasks.data === undefined ? null : tasks.dataUpdatedAt,
    failuresBefore: tasks.data === undefined && tasks.isError ? 1 : 0,
    read: async (isRepeated) => await beginReading(repeats, isRepeated, () => tasks.refetch({ cancelRefetch: false, throwOnError: true })),
  });
  // The page's own first reading is not one of the clock, which so does not count its failure.
  const isTold = tasks.data !== undefined && (isFailing || (isOld && tasks.isError));
  const oldSinceEpochMs = useOldSince(tasks.data?.age);
  const routeTask = navigation?.search.task;
  const listed = navigation === undefined ? localSelected
    : routeTask === undefined ? null
    : tasks.data?.tasks.find((task) => isClaimedAs(task, routeTask)) ?? null;
  const openRow = routeTask ?? (localSelected === null ? undefined : workTaskRowId(localSelected));
  useEffect(() => {
    if (openRow !== undefined) {
      lastSelectedTaskIdRef.current = openRow;
      returnFocusRef.current = "task";
      return;
    }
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
  }, [openRow]);
  const refresh = (): Promise<void> => queryClient.invalidateQueries({ queryKey: ["work"] });
  const toldRef = useRef(new Set<string>());
  /** What the person claimed on a later page, which it leaves for the first one, where the claimed ones stand. */
  const [movedByClaim, setMovedByClaim] = useState<Readonly<{ task: PublicWorkTask; from: string }> | null>(null);
  const movedRef = useRef<HTMLParagraphElement>(null);
  const moved = movedByClaim !== null && movedByClaim.from === after ? movedByClaim.task : null;
  // The button that claimed it goes with its row.
  useEffect(() => { if (moved !== null) movedRef.current?.focus(); }, [moved]);
  const [askedRelease, setAskedRelease] = useState<PublicWorkTask | null>(null);
  /** Shows what a claim or a release answered at once, also where the list cannot be read again, which stays as old as it was. */
  const showClaim = (task: PublicWorkTask, claim: PublicWorkTask["claim"], claimGeneration: number): void => {
    const rowId = workTaskRowId(task);
    const isGone = claim === null ? task.lostByRelease === true : isLaterPage;
    const claimed = (shown: PublicWorkTask): PublicWorkTask => workTaskRowId(shown) === rowId ? { ...shown, claim, claimGeneration } : shown;
    queryClient.setQueryData<WorkTaskSnapshot>(listKey, (snapshot) => snapshot && { ...snapshot, tasks: isGone ? snapshot.tasks.filter((shown) => workTaskRowId(shown) !== rowId) : snapshot.tasks.map(claimed) }, { updatedAt: tasks.dataUpdatedAt });
    queryClient.setQueryData<PublicTaskDetail>(["work", "linked-task", rowId], (detail) => detail && { ...detail, workTask: claimed(detail.workTask) });
  };
  const claim = useMutation({
    mutationFn: async (task: PublicWorkTask) => {
      const actionId = createActionId();
      // A page older than the server's files cannot load this one, which is no reason to keep anybody from the claim.
      const withoutForm = await claimOfTask().catch(() => null);
      return await (withoutForm?.claimUnlessHopeless(api, task, actionId, toldRef.current) ??
        api.claim(task.task.id, { actionId, expectedGeneration: task.claimGeneration }));
    },
    onMutate: () => { release.reset(); setMovedByClaim(null); },
    onSuccess: async ({ claim: held }, task) => {
      if (after !== undefined) setMovedByClaim({ task, from: after });
      showClaim(task, held, held.generation);
      await refresh();
    },
  });
  const release = useMutation({
    mutationFn: (task: PublicWorkTask) => api.release(task.task.id, {
      actionId: createActionId(),
      generation: task.claim?.generation ?? task.claimGeneration,
    }),
    onMutate: () => { claim.reset(); setMovedByClaim(null); },
    onSuccess: async ({ claimGeneration }, task) => {
      showClaim(task, null, claimGeneration);
      await refresh();
    },
  });
  const edit = (row: PublicWorkTask): void => {
    if (navigation === undefined) setSelected(row);
    else navigation.navigate({ ...searched, task: workTaskRowId(row), view: "form" });
  };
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
    cell: (row) => <TaskInstance entry={row} />,
  }, {
    id: "priority",
    header: "Priority",
    responsiveLabel: "Priority",
    cell: (row) => row.catalogPresentation?.worklistPriority ?? 50,
  }, {
    id: "candidate",
    header: "Candidate group",
    responsiveLabel: "Candidate group",
    cell: candidateGroupText,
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
    cell: (row) => row.claim === null ? (
      <Button
        isPending={claim.isPending}
        onPress={() => { claim.mutate(row); }}
      >
        Claim
      </Button>
    ) : (
      <div className={styles.taskActions}>
        <Button
          ref={(element) => {
            const taskId = workTaskRowId(row);
            if (element === null) taskButtonRefs.current.delete(taskId);
            else taskButtonRefs.current.set(taskId, element);
          }}
          onPress={() => { edit(row); }}
          aria-label={`Edit task: ${row.task.name ?? row.task.id.elementId}`}
        >
          Edit task
        </Button>
        <Button
          variant={ButtonVariant.Secondary}
          isPending={release.isPending}
          onPress={() => {
            if (row.lostByRelease === true) setAskedRelease(row);
            else release.mutate(row);
          }}
        >
          Release
        </Button>
      </div>
    ),
  }], [claim, release, navigation, searched]);
  // What the person did comes first. Of a list that is shown, the line above it says since when it could not be read again.
  const error = claim.error ?? release.error ?? (tasks.data === undefined ? tasks.error : null);
  if (openRow !== undefined) {
    const leave = (): void => {
      if (navigation === undefined) setSelected(null);
      else navigation.navigate(searched);
    };
    return (
      <LaterPart key={openRow} loading={<p role="status">Loading this task…</p>} around={(state) => <WorkTaskFrame onBack={leave}>{state}</WorkTaskFrame>}>
        <OpenWorkTask
          api={api}
          createActionId={createActionId}
          {...(definitionApi === undefined ? {} : { definitionApi })}
          {...(navigation === undefined ? {} : { navigation })}
          rowId={openRow}
          listed={listed}
          claimError={claim.variables !== undefined && workTaskRowId(claim.variables) === openRow ? claim.error : null}
          isClaiming={claim.isPending}
          earlierMayComplete={openRow === uncertainTaskId}
          onEarlierMayComplete={() => { setUncertainTaskId(openRow); }}
          onClaim={(task) => { claim.mutate(task); }}
          onBack={leave}
          onCompleted={() => {
            returnFocusRef.current = "collection";
            if (navigation === undefined) setSelected(null);
            else navigation.navigate(searched, true);
            void queryClient.invalidateQueries({ queryKey: tasksQueryKey });
          }}
        />
      </LaterPart>
    );
  }
  const turnTo = (place: string | undefined): void => {
    setMovedByClaim(null);
    if (navigation === undefined) setLocalAfter(place);
    else navigation.navigate({ ...(find === undefined ? {} : { find }), ...(place === undefined ? {} : { after: place }) });
  };
  const result = find === undefined || tasks.data === undefined ? null : taskSearchResult(find, tasks.data);
  return (
    <section className={styles.panel} aria-labelledby="human-work-heading">
      <div className={styles.heading}>
        <div>
          <h2 id="human-work-heading" ref={collectionHeadingRef} tabIndex={-1}>Tasks</h2>
          <p>Claim a task, then choose Edit task to open it. Nothing is submitted until you complete the task.</p>
        </div>
        <Button everyPress onPress={readNow} isPending={tasks.isFetching}>
          Refresh
        </Button>
      </div>
      <FindEntries
        label="Find a task"
        help="Enter words from the task, its process, instance ID, group or business key. A part of a word is enough, and all words must match."
        find={find}
        onFind={(next) => {
          if (next === find && !isLaterPage) readNow();
          else if (navigation === undefined) { setLocalFind(next); setLocalAfter(undefined); }
          else navigation.navigate(next === undefined ? {} : { find: next });
        }}
      />
      {error === null ? null : <p role="alert" className={styles.error}>{errorMessage(error)}</p>}
      {moved === null ? null : (
        <div className={styles.taskActions}>
          <p ref={movedRef} tabIndex={-1} role="status">{`You claimed ${moved.task.name ?? moved.task.id.elementId}. It now stands with your tasks on the first page.`}</p>
          <Button onPress={() => { edit(moved); }} aria-label={`Edit task: ${moved.task.name ?? moved.task.id.elementId}`}>Edit task</Button>
        </div>
      )}
      {askedRelease === null ? null : (
        <LaterPart key={workTaskRowId(askedRelease)} loading={<p role="status">Loading the question about this release…</p>}>
          <ReleaseTaskQuestion
            task={askedRelease}
            onCancel={() => { setAskedRelease(null); }}
            onConfirm={() => {
              setAskedRelease(null);
              release.mutate(askedRelease);
            }}
          />
        </LaterPart>
      )}
      {find === undefined
        ? tasks.isPending ? <p role="status">Loading current tasks…</p> : null
        : <p role="status">{tasks.isPending ? "Searching…" : result?.sentence}</p>}
      {result === null ? null : <WhyMissing reasons={result.reasons} />}
      <OldReading sinceMs={isReadingOld && !isTold ? tasks.dataUpdatedAt : null} />
      <NotReadAgain sinceMs={isTold ? tasks.dataUpdatedAt : null} />
      <AgedReadings aged={tasks.data?.aged} oldSinceEpochMs={isTold || isReadingOld ? null : oldSinceEpochMs} />
      <ShownOfAll name={find === undefined ? "tasks" : "matching tasks"} list={tasks.data} isLaterPage={isLaterPage}>
        Those you have claimed come first, then the highest priority, then the Process instances that the platform has known longest. An instance with many tasks lets others go first after its first ones. {find === undefined
          ? "The search above finds the others too."
          : "Add a word to see fewer."}
      </ShownOfAll>
      {tasks.data?.unread === undefined ? null : <UnreadInstances unread={tasks.data.unread} entries="Tasks" />}
      {tasks.data?.unrecordedInstances === undefined ? null : <UnrecordedInstances />}
      <LostRecords count={tasks.data?.lostRecords} isNotCounted={tasks.data?.lostRecordsNotCounted === true} entries="tasks may be missing here">Operators find on the Incidents page what can be done.</LostRecords>
      {find === undefined && tasks.data?.tasks.length === 0 && tasks.data.unsupportedTasks === undefined && tasks.data.unread === undefined && tasks.data.unrecordedInstances === undefined && tasks.data.lostRecords === undefined && tasks.data.lostRecordsNotCounted === undefined && !isPart(tasks.data, isLaterPage)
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
      <EmptyPage list={tasks.data} isLaterPage={isLaterPage} />
      <ListPages nextPage={tasks.data?.nextPage} isLaterPage={isLaterPage} onPage={turnTo} />
      <NewInstances unread={tasks.data?.unread} entries="new tasks" isEmpty={tasks.data?.tasks.length === 0 && tasks.data.unsupportedTasks === undefined && !isPart(tasks.data, isLaterPage)} />
      {tasks.data?.unsupportedTasks === undefined ? null : <UnsupportedTasks entries={tasks.data.unsupportedTasks} />}
      <CheckedInstances sinceEpochMs={tasks.data?.everyInstanceAskedSinceEpochMs} />
    </section>
  );
}

function errorMessage(value: unknown): string {
  return value instanceof Error ? value.message : "Human work request failed.";
}
