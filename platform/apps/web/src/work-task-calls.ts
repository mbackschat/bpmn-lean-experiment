import { decodePublicTaskDetail, decodeWorkCompletionRequest, decodeWorkCompletionResult, publicTaskDetailSignedPositions, workTaskCompletionPath, workTaskPath } from "@bpmn-lean/platform-contracts";
import type { PublicTaskDetail, PublicWorkTaskId, WorkCompletionRequest, WorkCompletionResult } from "@bpmn-lean/platform-contracts";

import { decodeJson, requireTaskIdentity, WorkProtocolError } from "./work-tasks-api.ts";
import type { WorkApiWay } from "./work-tasks-api.ts";

/** What only the page of one task asks the platform for. It comes with that page, so the start page does without it. */
export async function readWorkTask(way: WorkApiWay, taskId: PublicWorkTaskId): Promise<PublicTaskDetail> {
  const expected = structuredClone(taskId);
  const response = await way.read(workTaskPath(expected));
  if (response.status !== 200) return await way.fail(response);
  const detail = await decodeJson(response, decodePublicTaskDetail, "Work task detail", publicTaskDetailSignedPositions);
  requireTaskIdentity(detail.workTask.task.id, expected);
  return detail;
}

export async function completeWorkTask(way: WorkApiWay, actionId: string, request: WorkCompletionRequest): Promise<WorkCompletionResult> {
  const exact = decodeWorkCompletionRequest(structuredClone(request));
  const response = await way.put(workTaskCompletionPath(actionId), exact);
  if (response.status !== 200 && response.status !== 202) return await way.fail(response);
  const result = await decodeJson(response, decodeWorkCompletionResult, "Work completion result");
  if (result.actionId !== actionId) {
    throw new WorkProtocolError("Work completion response action identity drifted");
  }
  requireTaskIdentity(result.taskId, exact.taskId);
  if ((response.status === 202) !== (result.state === "indeterminate")) {
    throw new WorkProtocolError("Work completion HTTP status disagrees with its result state");
  }
  return result;
}
