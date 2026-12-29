import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/** Optional exact-match filters and the opaque position for one search page. */
export type ProcessInstanceSearchRequest = Readonly<{
  processInstanceId?: string;
  processId?: string;
  version?: number;
  sourceSha256?: string;
  cursor?: string;
  limit?: number;
}>;

/** When an instance was released, and when its history was last read whole, `null` where that is not known. */
export type ReleasedProcessInstance = Readonly<{ processInstanceId: string; releasedAt: string; lastReadAt: string | null }>;

/** One newest-first page of exact public Process-instance identities. */
export type ProcessInstanceSearchPage = Readonly<{
  instances: ReadonlyArray<PublicProcessInstanceIdentity>;
  /**
   * Which of `instances` the platform found in the engine, as after its database was restored from a backup. It has no record of who
   * started one of them and when, and its history may lack steps, which the execution's `gaps` name.
   */
  takenUp: ReadonlyArray<string>;
  /** Which of `instances` an operator released, because the engine did not know them. How such an instance ended is not known. */
  released: ReadonlyArray<ReleasedProcessInstance>;
  nextCursor: string | null;
}>;
