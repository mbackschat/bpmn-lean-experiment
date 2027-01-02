import { skipToken, useMutation, useQuery, useQueryClient } from "@tanstack/react-query";
import { useEffect, useRef, useState } from "react";

import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";

import type { DefinitionApiClient } from "./definitions-api";
import { LinkedWorkTask } from "./linked-work-task.tsx";
import type { WorkSearch, WorkspaceNavigation } from "./navigation/route-search.ts";
import { isLastingAnswer, isRefusedReading } from "./refused-reading.ts";
import { outdateTaskDetail, taskDetailCurrentness, taskDetailQuery } from "./task-detail-reading.ts";
import {
  createRetainedCompletionOperation,
  isCompletionUnresolved,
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
import styles from "./work-inbox.module.css";
import { WorkTaskDetailWorkspace } from "./work-task-detail-workspace";
import { WorkTaskPage } from "./work-task-page.tsx";
import { isClaimedAs, workTaskIdOfRow, workTaskRowId } from "./work-task-row.ts";
import type { WorkApiClient } from "./work-tasks-api";

export type OpenWorkTaskProps = Readonly<{
  api: Pick<WorkApiClient, "getTask" | "complete">;
  createActionId: () => string;
  definitionApi?: Pick<DefinitionApiClient, "getPresentation">;
  navigation?: WorkspaceNavigation<WorkSearch>;
  /** The task that the address or the person names. Another one is another page, and so takes another `key`. */
  rowId: string;
  /** The task as the list has it where it is claimed, `null` where the list does not show it so. */
  listed: PublicWorkTask | null;
  /** Why this task could not be claimed. */
  claimError: Error | null;
  isClaiming: boolean;
  /** Whether a submission without an answer, whose place a new one may take, can still complete the task. */
  earlierMayComplete: boolean;
  onEarlierMayComplete: () => void;
  onClaim: (task: PublicWorkTask) => void;
  onBack: () => void;
  onCompleted: () => void;
}>;

/** The page of one task: what it asks for, its completion, and while nobody has claimed it the claim. */
export function OpenWorkTask({
  api, claimError, createActionId, definitionApi, earlierMayComplete, isClaiming, listed, navigation, onBack, onClaim, onCompleted, onEarlierMayComplete, rowId,
}: OpenWorkTaskProps) {
  const queryClient = useQueryClient();
  // A task that was open once stays so, whatever later lists say: its own reading tells what became of it.
  const [held, setHeld] = useState(listed);
  const own = held ?? listed;
  const completionOperationRef = useRef<RetainedCompletionOperation | null>(null);
  const [completionView, setCompletionView] = useState<WorkCompletionView>({ kind: WorkCompletionViewKind.Idle });
  // The list may be missing, or may not show the task: a link opens it by its own identity.
  const linkedId = own === null ? workTaskIdOfRow(rowId) : null;
  const linked = useQuery({
    queryKey: ["work", "linked-task", rowId],
    queryFn: linkedId === null ? skipToken : () => api.getTask(linkedId),
  });
  const selected = own ?? (linked.data !== undefined && isClaimedAs(linked.data.workTask, rowId) ? linked.data.workTask : null);
  useEffect(() => { setHeld(selected); }, [selected]);
  const reading = useQuery(taskDetailQuery(api, selected));
  const detail = reading.data?.detail;
  const applyResolution = (resolution: WorkCompletionResolution): void => {
    completionOperationRef.current = resolution.operation;
    if (resolution.operation === null) navigation?.retainSelection(null);
    setCompletionView(resolution.view);
    if (resolution.earlierMayComplete === true) onEarlierMayComplete();
    if (!outdatesTaskDetail(resolution)) return;
    if (selected !== null) outdateTaskDetail(queryClient, selected);
    void queryClient.invalidateQueries({ queryKey: ["work"] });
  };
  const complete = useMutation({
    mutationFn: (operation: RetainedCompletionOperation) =>
      submitRetainedCompletionOperation(api, operation),
    onMutate: (operation) => {
      completionOperationRef.current = operation;
      setCompletionView({ kind: WorkCompletionViewKind.Submitting });
    },
    onError: (error, operation) => {
      applyResolution(resolveCompletionError(operation, error));
    },
    onSuccess: (result, operation) => {
      const resolution = resolveCompletionResult(operation, result);
      applyResolution(resolution);
      if (resolution.closeDetail) onCompleted();
    },
  });
  const retryCompletion = () => {
    const operation = completionOperationRef.current;
    if (operation === null) {
      throw new Error("No retained completion operation is available.");
    }
    complete.mutate(operation);
  };
  const detailMismatch = detail !== undefined && workTaskRowId(detail.workTask) !== rowId;
  return (
    <WorkTaskPage completionView={completionView} earlierMayComplete={earlierMayComplete} onRetry={retryCompletion}
      onBack={() => { if (completionOperationRef.current === null) onBack(); }}>
      {selected === null ? (
        <LinkedWorkTask
          link={rowId}
          detail={isRefusedReading(linked.error) ? undefined : linked.data}
          isPending={linkedId !== null && linked.isPending}
          error={claimError ?? linked.error}
          isClaiming={isClaiming}
          onClaim={onClaim}
          onReadAgain={linked.error === null || isLastingAnswer(linked.error) ? undefined : () => { void linked.refetch(); }}
        />
      ) : (
        <>
          {reading.error === null ? null : <p role="alert" className={styles.error}>{reading.error.message}</p>}
          {reading.error === null || reading.data !== undefined || isLastingAnswer(reading.error) ? null
            : <div><Button everyPress variant={ButtonVariant.Secondary} isPending={reading.isFetching} onPress={() => { void reading.refetch(); }}>Read again</Button></div>}
          {reading.isPending ? <p role="status">Loading task detail…</p> : null}
          {detailMismatch ? <p role="status">This task detail is unavailable because its published identity changed.</p> : null}
          {reading.data === undefined || detail === undefined || detailMismatch ? null : (
            <WorkTaskDetailWorkspace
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
                navigation?.retainSelection(rowId);
                complete.mutate(operation);
              }}
              onReadAgain={() => { void reading.refetch(); }}
              // While a completion is open, only its answer says what becomes of the task.
              claimAgain={isCompletionUnresolved(completionView) ? undefined : {
                isPending: isClaiming,
                error: claimError,
                // What was refused is that of the claim before, and would keep the form closed under the new one.
                onPress: () => {
                  setCompletionView({ kind: WorkCompletionViewKind.Idle });
                  onClaim(detail.workTask);
                },
              }}
            />
          )}
        </>
      )}
    </WorkTaskPage>
  );
}
