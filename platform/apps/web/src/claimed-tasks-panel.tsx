import { Button, ButtonVariant, ConfirmationDialog, DataTable, DataTableCardWidth, DataTableResponsiveMode } from "@bpmn-lean/platform-ui-kit";
import type { DataTableColumn } from "@bpmn-lean/platform-ui-kit";
import { useMutation, useQuery, useQueryClient } from "@tanstack/react-query";
import { useEffect, useRef, useState } from "react";

import { readAgainWhileFresh, useOldSince } from "./answer-age.ts";
import { claimedTasksOf, freedText, freeQuestion, notFreedText, taskNameOf } from "./claimed-task-texts.ts";
import type { ClaimedTask } from "./claimed-task-texts.ts";
import { candidateGroupText } from "./work-task-row.ts";
import { EntryMark } from "./entry-mark.tsx";
import { FindEntries } from "./find-entries.tsx";
import { EmptyPage, isPart, ListPages, ShownOfAll } from "./list-pages.tsx";
import { claimedSearchResult } from "./operations-search.ts";
import { answerOf } from "./kept-reading.ts";
import { TaskInstance } from "./listed-step.tsx";
import { beginReading, readAgainAfterMs, useReadAgain } from "./read-again.ts";
import { AgedReadings, awaitsReadings, LostRecords, NotReadAgain, OldReading, UnreadInstances, UnrecordedInstances } from "./unread-instances.tsx";
import { useFocusOnPage } from "./use-focus-on-page.ts";
import { WhyMissing } from "./why-missing.ts";
import { workTaskRowId } from "./work-task-row.ts";
import type { WorkApiClient } from "./work-tasks-api.ts";
import styles from "./claimed-tasks-panel.module.css";

export type ClaimedTasksPanelProps = Readonly<{
  api: Pick<WorkApiClient, "listClaimedTasks" | "freeTask">;
  createActionId?: () => string;
  find: string | undefined;
  onFind: (find: string | undefined) => void;
  /** The place after which the page begins that is shown, `undefined` for the first one. */
  after: string | undefined;
  onPage: (after: string | undefined) => void;
}>;

/** Of the list, its pages and every search in it. */
const claimedTasksKey = ["work", "claimed-tasks"] as const;

/** Who holds which task, for the operators, who free one whose holder is ill or has left. Nobody else gets the list, nor keeps it from before. */
export function ClaimedTasksPanel({ api, createActionId = () => globalThis.crypto.randomUUID(), find, onFind, after, onPage }: ClaimedTasksPanelProps) {
  const queryClient = useQueryClient();
  const [asked, setAsked] = useState<ClaimedTask | null>(null);
  const told = useRef<HTMLParagraphElement>(null);
  const heading = useFocusOnPage(after);
  /** The action that frees each claim. A second try after a lost answer is the same one, or the platform would refuse what the first has done. */
  const actionIds = useRef(new Map<string, string>());
  const repeats = useRef(false);
  const tasks = useQuery({
    queryKey: [...claimedTasksKey, find ?? null, ...(after === undefined ? [] : [after])],
    queryFn: async () => await answerOf(() => api.listClaimedTasks(find, after, repeats.current)),
    refetchOnWindowFocus: false,
  });
  const list = tasks.data !== undefined && "answer" in tasks.data ? tasks.data.answer : undefined;
  const refusal = tasks.data !== undefined && "refusal" in tasks.data ? tasks.data.refusal : null;
  const isRefused = refusal !== null;
  const { isFailing, isOld, isReadingOld, readNow } = useReadAgain({
    isReading: tasks.isFetching, isOn: true, readAtMs: list === undefined ? null : tasks.dataUpdatedAt,
    failuresBefore: tasks.data === undefined && tasks.isError ? 1 : 0,
    // The server orders every claimed task for each look, so an open page looks seldom unless more is to come soon.
    afterMs: tasks.isError ? readAgainAfterMs.waiting : isRefused ? null
      : awaitsReadings(list?.unread) || list?.aged !== undefined ? readAgainAfterMs.waiting : readAgainWhileFresh(list?.age, readAgainAfterMs.quiet),
    read: async (isRepeated) => await beginReading(repeats, isRepeated, () => tasks.refetch({ cancelRefetch: false, throwOnError: true })),
  });
  const isTold = list !== undefined && (isFailing || (isOld && tasks.isError));
  const oldSinceEpochMs = useOldSince(list?.age);
  const free = useMutation({
    mutationFn: (task: ClaimedTask) => {
      const request = { taskId: task.task.id, heldBy: task.claim.actorId, generation: task.claim.generation };
      const claim = JSON.stringify([workTaskRowId(task), request.heldBy, request.generation]);
      const actionId = actionIds.current.get(claim) ?? createActionId();
      actionIds.current.set(claim, actionId);
      return api.freeTask(actionId, request);
    },
    // Whatever became of it, the list and the person's own tasks are read again before it is told, so that both agree.
    onSettled: async () => { await queryClient.invalidateQueries({ queryKey: ["work"] }); },
  });
  // The button that asked goes with its row, so the focus comes to what is told.
  useEffect(() => { if (free.isSuccess || free.isError) told.current?.focus(); }, [free.isSuccess, free.isError]);
  // Nobody is asked about a task that the page may no longer show, and no earlier search brings its names back.
  useEffect(() => {
    if (!isRefused) return;
    setAsked(null);
    queryClient.removeQueries({ queryKey: claimedTasksKey, type: "inactive" });
  }, [isRefused, queryClient]);
  const isLaterPage = after !== undefined;
  const rows = list === undefined ? [] : claimedTasksOf(list);
  const result = find === undefined || list === undefined ? null : claimedSearchResult(find, list);
  const question = asked === null ? null : freeQuestion(asked);
  const failure = refusal ?? tasks.error;
  const notFreed = free.isError ? notFreedText(free.variables, free.error) : null;
  const isWhole = list?.unread === undefined && list?.unrecordedInstances === undefined && list?.lostRecords === undefined && list?.lostRecordsNotCounted === undefined && !isPart(list, isLaterPage);
  return (
    <section className={styles.panel} data-ui="claimed-tasks" aria-labelledby="claimed-tasks-heading">
      <div className={styles.heading}>
        <h2 id="claimed-tasks-heading" ref={heading} tabIndex={-1}>Claimed tasks</h2>
        <Button everyPress variant={ButtonVariant.Secondary} isPending={tasks.isFetching} onPress={readNow}>Refresh claimed tasks</Button>
      </div>
      {isRefused ? null : (
        <>
          <p>Each of these tasks belongs to the person who claimed it, and nobody else can work on it. Free a task if its holder cannot go on with it.</p>
          <FindEntries
            label="Find a claimed task"
            help="Enter words from the name of the holder, the task, its process, instance ID, group or business key. A part of a word is enough, and all words must match."
            find={find}
            onFind={(next) => {
              if (next === find && !isLaterPage) readNow();
              else onFind(next);
            }}
          />
        </>
      )}
      {free.isSuccess ? <p ref={told} tabIndex={-1} role="status" className={styles.success}>{freedText(free.variables)}</p> : null}
      {notFreed === null ? null : <p ref={told} tabIndex={-1} role="alert" className={styles.error}>{notFreed}</p>}
      {list === undefined && failure !== null && failure.message !== notFreed ? <p role="alert" className={styles.error}>{failure.message}</p> : null}
      {isRefused ? null : find === undefined
        ? tasks.isPending ? <p role="status">Loading the claimed tasks…</p> : null
        : <p role="status">{tasks.isPending ? "Searching…" : result?.sentence}</p>}
      {result === null ? null : <WhyMissing reasons={result.reasons} />}
      <OldReading sinceMs={isReadingOld && !isTold ? tasks.dataUpdatedAt : null} />
      <NotReadAgain sinceMs={isTold ? tasks.dataUpdatedAt : null} />
      <AgedReadings aged={list?.aged} oldSinceEpochMs={isTold || isReadingOld ? null : oldSinceEpochMs} />
      <ShownOfAll name={find === undefined ? "claimed tasks" : "matching tasks"} list={list} isLaterPage={isLaterPage}>
        They stand in the order of their holders' names. {find === undefined ? "The search above finds the others too." : "Add a word to see fewer."}
      </ShownOfAll>
      {list?.unread === undefined ? null : <UnreadInstances unread={list.unread} entries="Tasks" />}
      {list?.unrecordedInstances === undefined ? null : <UnrecordedInstances />}
      <LostRecords count={list?.lostRecords} isNotCounted={list?.lostRecordsNotCounted === true} entries="tasks may be missing here">The Incidents page tells what can be done.</LostRecords>
      {find === undefined && list !== undefined && rows.length === 0 && isWhole
        ? <p>{list.aged === undefined && oldSinceEpochMs === null ? "Nobody has claimed a task." : "No task was claimed then."}</p>
        : null}
      {rows.length === 0 ? null : (
        <DataTable
          aria-label={find === undefined ? "Claimed tasks" : "Matching claimed tasks"}
          columns={claimedColumns(free.isPending, setAsked)}
          rows={rows}
          rowId={workTaskRowId}
          responsiveMode={DataTableResponsiveMode.Cards}
        />
      )}
      <EmptyPage list={list} isLaterPage={isLaterPage} />
      {isRefused ? null : <ListPages nextPage={list?.nextPage} isLaterPage={isLaterPage} onPage={onPage} />}
      <ConfirmationDialog
        cancelLabel="Keep the claim"
        confirmLabel="Free task"
        isOpen={asked !== null}
        title={question?.title ?? ""}
        onCancel={() => { setAsked(null); }}
        onConfirm={() => {
          setAsked(null);
          if (asked !== null) free.mutate(asked);
        }}
      >
        {question?.consequences.map((consequence) => <p key={consequence}>{consequence}</p>)}
      </ConfirmationDialog>
    </section>
  );
}

function claimedColumns(isBusy: boolean, ask: (task: ClaimedTask) => void): readonly DataTableColumn<ClaimedTask>[] {
  return [{
    id: "task", header: "Task", responsiveLabel: "Task", cardWidth: DataTableCardWidth.Full,
    cell: (row) => <span>{taskNameOf(row)}<EntryMark mayBeOver={row.mayBeOver}>This task may no longer be open. The platform checks that when you free it.</EntryMark></span>,
  }, {
    id: "holder", header: "Held by", responsiveLabel: "Held by",
    cell: (row) => row.claim.actorId,
  }, {
    id: "process", header: "Process", responsiveLabel: "Process", cardWidth: DataTableCardWidth.Full,
    cell: (row) => row.hostingInstance.definition.processId,
  }, {
    id: "instance", header: "Process instance", responsiveLabel: "Process instance", cardWidth: DataTableCardWidth.Full,
    cell: (row) => <TaskInstance entry={row} />,
  }, {
    id: "candidate", header: "Candidate group", responsiveLabel: "Candidate group",
    cell: candidateGroupText,
  }, {
    id: "action", header: "Action", responsiveLabel: "Action",
    cell: (row) => (
      <Button aria-label={`Free task: ${taskNameOf(row)}, held by ${row.claim.actorId}`} variant={ButtonVariant.Secondary} isDisabled={isBusy} onPress={() => { ask(row); }}>
        Free task…
      </Button>
    ),
  }];
}
