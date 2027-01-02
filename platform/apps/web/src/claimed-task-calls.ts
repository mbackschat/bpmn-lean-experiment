import { claimedTasksPath, decodeWorkReleaseResult, decodeWorkTaskSnapshot, freedClaimPath } from "@bpmn-lean/platform-contracts";
import type { WorkFreeRequest, WorkReleaseResult, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

import { thisInstant, withAge } from "./answer-age.ts";
import type { Aging } from "./answer-age.ts";
import { decodeJson, requireTaskIdentity, WorkProtocolError } from "./work-tasks-api.ts";
import type { WorkApiWay } from "./work-tasks-api.ts";

/** What only the operators' page of claimed tasks asks the platform for. */
export async function readClaimedTasks(way: WorkApiWay, find?: string, after?: string, isRepeated?: boolean): Promise<Aging<WorkTaskSnapshot>> {
  const response = await way.read(claimedTasksPath(find, after, isRepeated));
  const cameAt = thisInstant();
  if (response.status !== 200) return await way.fail(response);
  return await decodeJson(response, (value) => withAge(decodeWorkTaskSnapshot(value), response.headers, cameAt), "Claimed task snapshot");
}

export async function freeClaimedTask(way: WorkApiWay, actionId: string, request: WorkFreeRequest): Promise<WorkReleaseResult> {
  const response = await way.put(freedClaimPath(actionId), request);
  if (response.status !== 200) return await way.fail(response);
  const result = await decodeJson(response, decodeWorkReleaseResult, "Freed task result");
  requireTaskIdentity(result.taskId, request.taskId);
  if (result.heldBy !== request.heldBy) throw new WorkProtocolError("Freed task holder drifted");
  return result;
}
