import { isDeepStrictEqual } from "node:util";

import {
  candidateGroupOf,
  decodeCatalogIdentity,
  decodeHumanTaskCatalogV1,
  decodePublicWorkTask,
  decodeUnsupportedEntries,
  decodeUnsupportedTask,
  isFormOfTask,
  isWorkMetadataIdentity,
  parseStrictJson,
  publicUnreadInstances,
  publicUnsupportedEntries,
  UndecodableValueError,
} from "@bpmn-lean/platform-contracts";
import type {
  PublicWorkTask,
  UnsupportedTask,
  WorkTaskSnapshot,
} from "@bpmn-lean/platform-contracts";
import type {
  ActorContext,
  ActorResolver,
  OperationsAuthorizationPolicy,
  TaskAuthorizationDecision,
  TaskAuthorizationFacts,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";
import {
  isTaskClaimable,
  isTaskVisible,
  OperationsAuthorizationDecision,
  OperationsAuthorizationSurface,
} from "@bpmn-lean/platform-identity-policy";

import type { EntrySearch } from "./instance-business-keys.js";
import { searchedTask } from "./task-business-keys.js";
import type { WorkClaimSnapshot } from "./work-contracts.js";
import { claimInForce } from "./work-transition-values.js";
import type {
  ActorVisibleSystemWorkTask,
  SystemWorkSnapshot,
  SystemWorkTask,
} from "./work-service.js";

export type WorkTaskPolicies = Readonly<{
  actors: ActorResolver;
  authorization: TaskAuthorizationPolicy;
  operationsAuthorization: Pick<OperationsAuthorizationPolicy, "decide">;
}>;

/** Which tasks a list is of. */
export const WorkTaskList = {
  /** Those that the actor may see, to work on. */
  Inbox: "inbox",
  /** All that anybody has claimed, for whoever may free them. */
  Claimed: "claimed",
} as const;
export type WorkTaskList = typeof WorkTaskList[keyof typeof WorkTaskList];

/** The actor may not see who has claimed what, nor free a task from somebody else. */
export class ClaimsForbiddenError extends Error {
  constructor() {
    super("the claims of others are for the operations group alone");
    this.name = "ClaimsForbiddenError";
  }
}

/** The one place that decides who sees the tasks that others have claimed, and frees them. */
export function requireClaimOverseer({ actors, operationsAuthorization }: Pick<WorkTaskPolicies, "actors" | "operationsAuthorization">): void {
  if (operationsAuthorization.decide(actors.resolveActor(), OperationsAuthorizationSurface.ClaimedTasks) !== OperationsAuthorizationDecision.Permitted) {
    throw new ClaimsForbiddenError();
  }
}

/** Who holds the task, by a claim or because its model names them. */
export const holdingOf = ({ task, storedClaim }: Pick<SystemWorkTask, "task" | "storedClaim">): WorkClaimSnapshot => claimInForce(storedClaim, task.namedPerson);

/** What a search looks at of the list, `tasks` in its order and before the cut. */
type ListedEntries = Readonly<{ tasks: readonly SystemWorkTask[]; unsupportedTasks: SystemWorkSnapshot["unsupportedTasks"] }>;

/**
 * The `list` of those entries that `search` finds, or of all without one. It gets the entries that the actor may see and no other, so
 * that nothing in the answer comes from a hidden one, and all of these, however many the list shows.
 */
export async function findWorkTasks(
  system: SystemWorkSnapshot, policies: WorkTaskPolicies, shownTasks: number, search?: EntrySearch, list: WorkTaskList = WorkTaskList.Inbox,
): Promise<WorkTaskSnapshot> {
  const visible = list === WorkTaskList.Claimed ? claimedEntries(system, policies) : visibleEntries(system, policies);
  if (search === undefined) return listOf(system, visible, policies, shownTasks);
  const { matches, hasAllKeys } = await search([
    ...visible.tasks.map((item) => searchedTask(item.task, item.registration.instance, list === WorkTaskList.Claimed ? holdingOf(item).claim?.actorId : undefined)),
    ...visible.unsupportedTasks.map(({ hostingInstance, entry }) => ({
      hostingProcessInstanceId: hostingInstance.processInstanceId, processInstanceId: entry.processInstanceId,
      texts: [entry.elementId, hostingInstance.definition.processId, entry.calledProcess?.processId, hostingInstance.processInstanceId, entry.processInstanceId],
    })),
  ]);
  return {
    ...listOf(system, {
      tasks: visible.tasks.filter((_, index) => matches[index]),
      unsupportedTasks: visible.unsupportedTasks.filter((_, index) => matches[visible.tasks.length + index]),
    }, policies, shownTasks),
    ...(hasAllKeys ? {} : { unsearchedBusinessKeys: true }),
  };
}

/**
 * What the current actor may see of one system image. A notice names a task the actor's groups may not hold, so only the
 * operations group gets it. That instances are missing concerns everybody who relies on the list; which ones, only that group.
 * Of more tasks than `shownTasks` the rest is counted. The actor's own ones come before any other, so that whoever claimed a
 * task finds it again. The others follow by priority and then by the place of their instance in `system`, which has the
 * instances as they were registered. A new instance's task therefore takes the place of none that waits with the same
 * priority; by an identity, which is random, it would push shown tasks out of the list that nobody has worked on.
 */
function visibleEntries(system: SystemWorkSnapshot, policies: WorkTaskPolicies): ListedEntries {
  const { actors, authorization } = policies;
  const { id: actorId } = actors.resolveActor();
  const isOwn = (item: SystemWorkTask) => holdingOf(item).claim?.actorId === actorId;
  const visible = system.tasks.filter((item) => isTaskVisible(decideTask(item, actors, authorization)));
  const byUrgency = compareUrgency(visible);
  const tasks = visible.toSorted((left, right) => Number(isOwn(right)) - Number(isOwn(left)) || byUrgency(left, right));
  return { tasks, unsupportedTasks: isOperator(policies) ? system.unsupportedTasks : [] };
}

/**
 * Every claimed task, by who holds it, also one that its model gives to a person. The actor's own are among them: whoever left a group no longer finds in Work what they claimed
 * as its member, and can free it here.
 */
function claimedEntries(system: SystemWorkSnapshot, policies: WorkTaskPolicies): ListedEntries {
  requireClaimOverseer(policies);
  // Each name is compared with other names, not each task with other tasks: a few people can hold very many, and the server has one thread.
  const claimed: SystemWorkTask[] = [];
  const heldBy = new Map<string, SystemWorkTask[]>();
  for (const item of system.tasks) {
    const holder = holdingOf(item).claim?.actorId;
    if (holder === undefined) continue;
    claimed.push(item);
    const held = heldBy.get(holder);
    if (held === undefined) heldBy.set(holder, [item]);
    else held.push(item);
  }
  const byUrgency = compareUrgency(claimed);
  const tasks = [...heldBy].toSorted(([left], [right]) => compareUnicodeScalarStrings(left, right)).flatMap(([, held]) => held.toSorted(byUrgency));
  return { tasks, unsupportedTasks: [] };
}

/** By priority, then by the place of the instance among `tasks`, which stand as their instances were registered, then within one instance. */
function compareUrgency(tasks: readonly SystemWorkTask[]): (left: SystemWorkTask, right: SystemWorkTask) => number {
  const places = new Map<string, number>();
  for (const { registration: { instance } } of tasks) {
    if (!places.has(instance.processInstanceId)) places.set(instance.processInstanceId, places.size);
  }
  const placeOf = ({ registration: { instance } }: SystemWorkTask) => places.get(instance.processInstanceId) ?? places.size;
  return (left, right) => priorityOf(right) - priorityOf(left) || placeOf(left) - placeOf(right) || compareWithinInstance(left, right);
}

function isOperator({ actors, operationsAuthorization }: WorkTaskPolicies): boolean {
  return operationsAuthorization.decide(actors.resolveActor(), OperationsAuthorizationSurface.UnsupportedTasks) === OperationsAuthorizationDecision.Permitted;
}

function listOf(system: SystemWorkSnapshot, { tasks, unsupportedTasks: entries }: ListedEntries, policies: WorkTaskPolicies, shownTasks: number): WorkTaskSnapshot {
  const { actors, authorization } = policies;
  const unsupportedTasks = publicUnsupportedEntries(entries);
  const unread = publicUnreadInstances(system.unread, system.unnamedSinceEpochMs);
  return {
    tasks: tasks.slice(0, shownTasks).map((item) => ({
      ...publicWorkTask(item, actors, authorization), ...(item.mayBeOver === undefined ? {} : { mayBeOver: item.mayBeOver }),
    })),
    ...(tasks.length > shownTasks ? { omittedTasks: tasks.length - shownTasks } : {}),
    ...(system.lostRecords === undefined ? {} : { lostRecords: system.lostRecords }),
    ...(system.aged === undefined ? {} : { aged: system.aged }),
    ...(system.everyInstanceAskedSinceEpochMs === undefined ? {} : { everyInstanceAskedSinceEpochMs: system.everyInstanceAskedSinceEpochMs }),
    ...(unsupportedTasks === null ? {} : { unsupportedTasks }),
    ...(unread === null ? {} : { unread: isOperator(policies) ? unread : { causes: unread.causes } }),
  };
}

/** Applies actor policy only after one complete system task image has been obtained. */
export function projectVisibleSystemWorkTask(
  item: SystemWorkTask,
  actors: ActorResolver,
  authorization: TaskAuthorizationPolicy,
): ActorVisibleSystemWorkTask | null {
  return isTaskVisible(decideTask(item, actors, authorization)) ? { ...item, publicTask: publicWorkTask(item, actors, authorization) } : null;
}

/** What a task tells to whoever may see it: all but the claim and what follows from who looks. It has nothing that is private of its instance. */
export function shownWorkTask(
  { task: { namedPerson: _private, ...task }, registration, structuredTask }: Pick<SystemWorkTask, "registration" | "structuredTask" | "task">,
): Pick<PublicWorkTask, "catalogPresentation" | "hostingInstance" | "task"> {
  return {
    task, hostingInstance: registration.instance,
    ...(structuredTask === null ? {} : { catalogPresentation: { worklistPriority: structuredTask.taskDefinition.worklistPriority } }),
  };
}

/** What a task tells of its claim to who looks, by whom its model names and who has claimed it. */
export function claimShownTo(
  actor: ActorContext, authorization: TaskAuthorizationPolicy, { candidateGroupId, namedPersonId }: Pick<TaskAuthorizationFacts, "candidateGroupId" | "namedPersonId">, storedClaim: WorkClaimSnapshot,
): Pick<PublicWorkTask, "claim" | "claimableByCurrentActor" | "claimGeneration" | "lostByRelease"> {
  const { claimGeneration, claim } = claimInForce(storedClaim, namedPersonId);
  const decide = (claimActorId: string | null) => authorization.decideTask(actor, { candidateGroupId, namedPersonId, claimActorId });
  return {
    claimGeneration, claim: claim === null ? null : { actorId: claim.actorId, generation: claim.generation },
    claimableByCurrentActor: isTaskClaimable(decide(claim?.actorId ?? null)),
    ...(claim?.actorId === actor.id && !isTaskClaimable(decide(null)) ? { lostByRelease: true } : {}),
  };
}

/** The task for who looks, as a copy, since many persons share what `item` is of. */
function publicWorkTask(item: SystemWorkTask, actors: ActorResolver, authorization: TaskAuthorizationPolicy): PublicWorkTask {
  return {
    ...structuredClone(shownWorkTask(item)),
    ...claimShownTo(actors.resolveActor(), authorization, { candidateGroupId: candidateGroupOf(item.task), namedPersonId: item.task.namedPerson }, item.storedClaim),
  };
}

function decideTask(item: SystemWorkTask, actors: ActorResolver, authorization: TaskAuthorizationPolicy): TaskAuthorizationDecision {
  return authorization.decideTask(actors.resolveActor(), {
    candidateGroupId: candidateGroupOf(item.task),
    claimActorId: holdingOf(item).claim?.actorId ?? null,
    namedPersonId: item.task.namedPerson,
  });
}

/** In the order of the characters' code points. It copies neither text, since a sort asks it very often. */
function compareUnicodeScalarStrings(left: string, right: string): number {
  const length = Math.min(left.length, right.length);
  for (let index = 0; index < length; index += 1) {
    const [leftUnit, rightUnit] = [left.charCodeAt(index), right.charCodeAt(index)];
    if (leftUnit === rightUnit) continue;
    // Half of a pair stands for a character above every one that takes a single unit.
    return Number(isHalfOfPair(leftUnit)) - Number(isHalfOfPair(rightUnit)) || leftUnit - rightUnit;
  }
  return left.length - right.length;
}

const isHalfOfPair = (unit: number): boolean => unit >= 0xd800 && unit <= 0xdfff;

/** The Product 1 open-task fields the Work contract owns and republishes, and `namedPerson`, which stays here. */
const ownedEngineTaskKeys = ["id", "name", "state", "metadata", "calledProcess", "namedPerson"] as const;

/**
 * Narrows one engine-observed open task to the fields the Work contract owns.
 *
 * Product 1's published task grows with each semantic family, while the Work contract is a
 * deliberate subset that Product 2 serializes and re-decodes strictly. Passing the engine value
 * through therefore turned every engine field addition into a Work wire break rather than a value
 * Work ignores: the Activity data-input family's `inputs` collection is the current example, and
 * `metadata` was the previous one. Selecting the owned fields here keeps the strict decoder strict
 * without teaching Work about semantics it does not present.
 *
 * A non-object reaches the decoder unchanged so that refusal stays owned by one place.
 */
export function projectEngineOpenWorkTask(
  value: unknown,
  hostingInstance: SystemWorkTask["registration"]["instance"],
): SystemWorkTask["task"] {
  return snapshotOpenWorkTask(
    typeof value === "object" && value !== null
      ? Object.fromEntries(
        ownedEngineTaskKeys
          .filter((key) => Object.hasOwn(value, key))
          .map((key) => [key, Reflect.get(value, key)]),
      )
      : value,
    hostingInstance,
  );
}

/** Whether both tell the same of a task. The engine and the decoder name its parts in orders of their own. */
export function isSameTask(left: SystemWorkTask["task"], right: SystemWorkTask["task"]): boolean {
  return isDeepStrictEqual(left, right);
}

/** Normalizes an untrusted Product 1 task into the exact public task contract, and the name that it can have besides. */
export function snapshotOpenWorkTask(
  value: unknown,
  hostingInstance: SystemWorkTask["registration"]["instance"],
): SystemWorkTask["task"] {
  const namesPerson = typeof value === "object" && value !== null && Object.hasOwn(value, "namedPerson");
  const { namedPerson, ...published } = namesPerson ? value as Readonly<{ namedPerson: unknown }> : { namedPerson: undefined };
  const { task } = decodePublicWorkTask({
    task: structuredClone(namesPerson ? published : value),
    hostingInstance: structuredClone(hostingInstance),
    claimGeneration: 0,
    claim: null,
    claimableByCurrentActor: false,
  });
  if (!namesPerson) return task;
  if (typeof namedPerson !== "string" || !isWorkMetadataIdentity(namedPerson)) throw new UndecodableValueError("the person that a task names cannot be anybody's name");
  return { ...task, namedPerson };
}

export function decodeStoredOpenWorkTask(
  encoded: unknown,
  hostingInstance: SystemWorkTask["registration"]["instance"],
): SystemWorkTask["task"] {
  const text = requireStoredJsonText(encoded, "stored Work snapshot task");
  const decoded = snapshotOpenWorkTask(
    parseStrictJson(new TextEncoder().encode(text)),
    hostingInstance,
  );
  if (JSON.stringify(decoded) !== text) {
    throw new UndecodableValueError("stored Work snapshot task is not exact canonical JSON");
  }
  return decoded;
}

export function decodeStoredUnsupportedTasks(encoded: unknown): readonly UnsupportedTask[] {
  const text = requireStoredJsonText(encoded, "stored Work snapshot notices");
  const decoded = decodeUnsupportedEntries(
    parseStrictJson(new TextEncoder().encode(text)),
    "stored Work snapshot notices",
    decodeUnsupportedTask,
  );
  if (JSON.stringify(decoded) !== text) {
    throw new UndecodableValueError("stored Work snapshot notices are not exact canonical JSON");
  }
  return decoded;
}

/** The stored text of a form. That of a called task names its version, which the hosting instance does not tell. */
export function encodeStructuredTask({ task, structuredTask }: Pick<SystemWorkTask, "task" | "structuredTask">): string | null {
  if (structuredTask === null) return null;
  const { catalogIdentity: { processId, version, sourceSha256, semanticProfile }, taskDefinition } = structuredTask;
  return JSON.stringify(task.calledProcess === undefined ? taskDefinition
    : { catalogIdentity: { processId, version, sourceSha256, semanticProfile }, taskDefinition });
}

export function decodeStoredStructuredTask(
  encoded: unknown,
  item: Pick<SystemWorkTask, "registration" | "task">,
): SystemWorkTask["structuredTask"] {
  if (encoded === null) return null;
  const text = requireStoredJsonText(encoded, "stored Work structured task");
  const stored = parseStrictJson(new TextEncoder().encode(text));
  const { definition } = item.registration.instance;
  const catalogIdentity = item.task.calledProcess === undefined
    ? { processId: definition.processId, version: definition.version, sourceSha256: definition.source.sha256, semanticProfile: definition.semanticProfile }
    : decodeCatalogIdentity(ownValue(stored, "catalogIdentity"));
  const catalog = decodeHumanTaskCatalogV1({
    schemaVersion: "bpmn-lean-human-task-catalog/v1",
    processId: catalogIdentity.processId,
    semanticProfile: catalogIdentity.semanticProfile,
    sourceSha256: catalogIdentity.sourceSha256,
    tasks: [item.task.calledProcess === undefined ? stored : ownValue(stored, "taskDefinition")],
  });
  const taskDefinition = catalog.tasks[0];
  if (taskDefinition === undefined || !isFormOfTask(item.task, definition, { catalogIdentity, elementId: taskDefinition.elementId })) {
    throw new UndecodableValueError("stored Work structured task disagrees with its task element");
  }
  const structuredTask = { catalogIdentity, taskDefinition };
  if (encodeStructuredTask({ task: item.task, structuredTask }) !== text) {
    throw new UndecodableValueError("stored Work structured task is not exact canonical JSON");
  }
  return structuredTask;
}

function ownValue(value: unknown, name: string): unknown {
  if (typeof value !== "object" || value === null || !Object.hasOwn(value, name)) throw new UndecodableValueError(`stored Work structured task has no ${name}`);
  return Reflect.get(value, name);
}

/** A task without a form stands in the middle. */
export function priorityOf({ structuredTask }: Pick<SystemWorkTask, "structuredTask">): number {
  return structuredTask?.taskDefinition.worklistPriority ?? 50;
}

/** The later of two tasks of one element comes behind the earlier one. */
export function compareWithinInstance(left: Pick<SystemWorkTask, "task">, right: Pick<SystemWorkTask, "task">): number {
  return compareUnicodeScalarStrings(left.task.id.processInstanceId, right.task.id.processInstanceId) ||
    compareUnicodeScalarStrings(left.task.id.elementId, right.task.id.elementId) ||
    left.task.id.activation - right.task.id.activation;
}

function requireStoredJsonText(value: unknown, label: string): string {
  if (typeof value !== "string" || value.length === 0) {
    throw new UndecodableValueError(`${label} must be nonempty text`);
  }
  return value;
}
