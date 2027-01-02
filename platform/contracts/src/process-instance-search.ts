import type { PublicInstanceBusinessKey } from "./instance-business-keys.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";

/**
 * Optional exact-match filters and the opaque position for one search page. `businessKey` finds the instances that have this key or
 * hold a called instance that has it, and is for the operations group only.
 */
export type ProcessInstanceSearchRequest = Readonly<{
  processInstanceId?: string;
  processId?: string;
  version?: number;
  sourceSha256?: string;
  businessKey?: string;
  cursor?: string;
  limit?: number;
}>;

/** When an instance was released, and when its history was last read whole, `null` where that is not known. */
export type ReleasedProcessInstance = Readonly<{ processInstanceId: string; releasedAt: string; lastReadAt: string | null }>;

/**
 * The business keys of one listed instance: its own, and with a filter for a key that one called instance in it has, that one, the
 * first of several. A page names no instance without either.
 */
export type ListedInstanceBusinessKeys = Readonly<{ processInstanceId: string; businessKey?: string; called?: PublicInstanceBusinessKey }>;

/**
 * Who started one listed instance: the name of the person or program, or `null` where nobody asked for this start, as where a planned
 * date, a Timer, a Signal or a Message began it.
 */
export type ListedInstanceStarter = Readonly<{ processInstanceId: string; person: string | null }>;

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
  /** Present only for the operations group, with or without a key in it, so that its lack tells nobody else that there is one. */
  businessKeys?: ReadonlyArray<ListedInstanceBusinessKeys>;
  /**
   * Present only for the operations group, since nobody else sees the names of other people. Of an instance of the page that is not
   * named here it is not known who started it: it is from before the platform kept that, was found in the engine, or its record cannot be read.
   */
  startedBy?: ReadonlyArray<ListedInstanceStarter>;
  /**
   * How many instances belong here, or may belong here under a filter, whose own record cannot be read, so that nobody can say which they are; present exactly when there are
   * any. Each stands on one page only and takes the place of an instance there, so a page can hold fewer, or none, and not be the last.
   */
  unnamed?: number;
  nextCursor: string | null;
}>;
