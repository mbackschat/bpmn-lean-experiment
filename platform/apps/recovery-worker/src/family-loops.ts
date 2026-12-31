import {
  PostgresqlDefinitionsRecoveryIntermediateResult,
  PostgresqlDefinitionsRecoveryStepKind,
} from "@bpmn-lean/platform-definitions";
import type {
  EnginePopulationService,
  InstanceSearchService,
  IncidentActionReconciliationService,
  PostgresqlOperateRecoveryStepResult,
} from "@bpmn-lean/platform-operate";
import {
  countStoredSteps,
  decodeOperateRecoveryCandidateKey,
  FlowNodeOccurrenceStoredValueError,
  PostgresqlOperateRecoveryFailureCode,
  PostgresqlOperateRecoveryFailureEvidence,
  PostgresqlOperateRecoveryStepKind,
} from "@bpmn-lean/platform-operate";
import {
  deleteReplacedSnapshots,
  LeaseMutationResult,
  longestFamilyPauseMs,
  RecoveryHandlerOutcomeKind,
  RecoveryLoop,
} from "@bpmn-lean/platform-recovery-runtime";
import type {
  RecoveryCause,
  RecoveryHandlerContext,
  RecoveryHandlerOutcome,
  RecoveryLease,
  RecoveryLeaseStore,
  RecoveryLoopObserver,
  RecoveryLoopOptions,
  SnapshotTables,
} from "@bpmn-lean/platform-recovery-runtime";
import type {
  PostgresqlDefinitionsRecoveryStepResult,
} from "@bpmn-lean/platform-definitions";
import type {
  PostgresqlWorkSnapshotStepResult,
} from "@bpmn-lean/platform-work";
import {
  PostgresqlWorkSnapshotStepKind,
} from "@bpmn-lean/platform-work";

export const RecoveryWorkerFamily = Object.freeze({
  DefinitionsEngineRegistration: "definitions.engine-registration",
  DefinitionsConfirmedRegistration: "definitions.confirmed-registration",
  DefinitionsDirectStart: "definitions.direct-start",
  DefinitionsSchedule: "definitions.schedule",
  DefinitionsMessageStart: "definitions.message-start",
  DefinitionsTimerStart: "definitions.timer-start",
  OperateIncidentAction: "operate.incident-action",
  OperateIncidentAudit: "operate.incident-audit",
  OperateCommittedExecution: "operate.committed-execution",
  OperateFlowNodeOccurrence: "operate.flow-node-occurrence",
  OperateIncidentSnapshot: "operate.incident-snapshot",
  OperateReplacedSnapshots: "operate.replaced-snapshots",
  OperateStepStatistics: "operate.step-statistics",
  OperateEnginePopulation: "operate.engine-population",
  OperateInstanceSearch: "operate.instance-search",
  WorkAudit: "work.audit",
  WorkCompletion: "work.completion",
  WorkSnapshot: "work.snapshot",
  WorkReplacedSnapshots: "work.replaced-snapshots",
} as const);

export type RecoveryWorkerFamily = typeof RecoveryWorkerFamily[
  keyof typeof RecoveryWorkerFamily
];

export const recoveryWorkerFamilies: readonly RecoveryWorkerFamily[] = Object.freeze([
  RecoveryWorkerFamily.DefinitionsEngineRegistration,
  RecoveryWorkerFamily.DefinitionsConfirmedRegistration,
  RecoveryWorkerFamily.DefinitionsDirectStart,
  RecoveryWorkerFamily.DefinitionsSchedule,
  RecoveryWorkerFamily.DefinitionsMessageStart,
  RecoveryWorkerFamily.DefinitionsTimerStart,
  RecoveryWorkerFamily.OperateIncidentAction,
  RecoveryWorkerFamily.OperateIncidentAudit,
  RecoveryWorkerFamily.OperateCommittedExecution,
  RecoveryWorkerFamily.OperateFlowNodeOccurrence,
  RecoveryWorkerFamily.OperateIncidentSnapshot,
  RecoveryWorkerFamily.OperateReplacedSnapshots,
  RecoveryWorkerFamily.OperateStepStatistics,
  RecoveryWorkerFamily.OperateEnginePopulation,
  RecoveryWorkerFamily.OperateInstanceSearch,
  RecoveryWorkerFamily.WorkAudit,
  RecoveryWorkerFamily.WorkCompletion,
  RecoveryWorkerFamily.WorkSnapshot,
  RecoveryWorkerFamily.WorkReplacedSnapshots,
]);

/**
 * The families that build a list by asking the engine about every open instance. Nobody sees a round of theirs before it is
 * whole, so its length is what makes the list old.
 */
const listFamilies: ReadonlySet<RecoveryWorkerFamily> = new Set([
  RecoveryWorkerFamily.OperateIncidentSnapshot,
  RecoveryWorkerFamily.WorkSnapshot,
]);

/**
 * How many instances each list asks about at once in one recovery Worker, where the setting for all families is lower. It is
 * meant for one recovery Worker beside one Worker of the engine: the Workflows of that one run in one thread, which eight
 * questions at once fill, and that is four for each of the two lists. More would let every command wait longer and make no round
 * shorter (hosted measurement, 2026-12-29). Nothing limits the questions of several recovery Workers together.
 */
const listQuestionsAtOnce = 4;

/**
 * A list takes its whole round as one batch, up to the candidate limit. The loop rests after each batch and waits there for an instance that does not
 * answer; with several batches in a round both would come several times.
 */
function pace(
  family: RecoveryWorkerFamily,
  { batchSize, candidateLimit, concurrency }: Pick<CreateRecoveryLoopsOptions, "batchSize" | "candidateLimit" | "concurrency">,
): Pick<RecoveryLoopOptions, "batchSize" | "concurrency"> {
  return listFamilies.has(family)
    ? { batchSize: candidateLimit, concurrency: Math.max(concurrency, listQuestionsAtOnce) }
    : { batchSize, concurrency };
}

/**
 * The longest pause of an item in the families where more than the item waits for it. The five minutes of the others would let the
 * action history fall behind, hide the instances that the engine began, or make a list old for its one instance that is not read.
 */
const longestItemPauseMs: Partial<Record<RecoveryWorkerFamily, number>> = {
  // One item is all that the family has.
  [RecoveryWorkerFamily.OperateIncidentAudit]: longestFamilyPauseMs,
  [RecoveryWorkerFamily.WorkAudit]: longestFamilyPauseMs,
  [RecoveryWorkerFamily.OperateEnginePopulation]: longestFamilyPauseMs,
  [RecoveryWorkerFamily.OperateInstanceSearch]: longestFamilyPauseMs,
  // A list is as old as the reading of its instance that waits longest.
  [RecoveryWorkerFamily.OperateIncidentSnapshot]: 30_000,
  [RecoveryWorkerFamily.WorkSnapshot]: 30_000,
};

export type RecoveryFamilyBinding = Readonly<{
  family: string;
  listCandidateKeys: RecoveryLoopOptions["listCandidateKeys"];
  listNeverRead?: NonNullable<RecoveryLoopOptions["listNeverRead"]>;
  listWished?: NonNullable<RecoveryLoopOptions["listWished"]>;
  handle: (
    lease: RecoveryLease,
    context: RecoveryHandlerContext,
  ) => Promise<RecoveryHandlerOutcome>;
}>;

export type SupervisedRecoveryLoop = Readonly<{
  family: RecoveryWorkerFamily;
  runUntilAborted(
    signal: AbortSignal,
    observeRun: RecoveryLoopObserver,
  ): Promise<void>;
}>;

export type CreateRecoveryLoopsOptions = Readonly<{
  store: RecoveryLeaseStore;
  bindings: readonly RecoveryFamilyBinding[];
  /**
   * Runs work that sends the engine nothing from `epochMs` on. Every attempt runs in it until its own deadline: the item is
   * then free for another attempt, which may settle it, and what the ended one still has under way must not go on beside it.
   */
  sendingBefore: <T>(epochMs: number, work: () => Promise<T>) => Promise<T>;
  confirmStore: NonNullable<RecoveryLoopOptions["confirmStore"]>;
  workerId: Uint8Array;
  /** The most keys that a binding lists, and so the largest batch there can be. */
  candidateLimit: number;
  batchSize: number;
  leaseDurationMs: number;
  itemDeadlineMs: number;
  retryDelayMs: number;
  concurrency: number;
  pollingDelayMs: number;
  createLeaseToken: () => string;
  reportFailure: (family: RecoveryWorkerFamily, error: unknown) => void;
}>;

/** Validates the closed topology before constructing any independently supervised loop. */
export function createRecoveryLoops(
  options: CreateRecoveryLoopsOptions,
): readonly SupervisedRecoveryLoop[] {
  const bindings = exactBindings(options.bindings);
  return recoveryWorkerFamilies.map((family) => {
    const binding = bindings.get(family)!;
    const { [family]: longestPauseMs } = longestItemPauseMs;
    const loop = new RecoveryLoop(options.store, {
      family,
      workerId: Uint8Array.from(options.workerId),
      ...pace(family, options),
      leaseDurationMs: options.leaseDurationMs,
      itemDeadlineMs: options.itemDeadlineMs,
      retryDelayMs: options.retryDelayMs,
      ...(longestPauseMs === undefined ? {} : { longestItemPauseMs: longestPauseMs }),
      pollingDelayMs: options.pollingDelayMs,
      createLeaseToken: options.createLeaseToken,
      listCandidateKeys: binding.listCandidateKeys,
      ...(binding.listNeverRead === undefined ? {} : { listNeverRead: binding.listNeverRead }),
      ...(binding.listWished === undefined ? {} : { listWished: binding.listWished }),
      handle: (lease, context) => options.sendingBefore(context.deadlineEpochMs, () => binding.handle(lease, context)),
      confirmStore: options.confirmStore,
      reportFailure: (error) => { options.reportFailure(family, error); },
    });
    return {
      family,
      runUntilAborted: async (signal, observeRun) =>
        await loop.runUntilAborted(signal, observeRun),
    };
  });
}

/** Runs every Definitions intermediate behind both the generic and module-specific fences. */
export async function handleDefinitionsRecoveryStep(
  prepare: (itemKey: Uint8Array) => Promise<PostgresqlDefinitionsRecoveryStepResult>,
  itemKey: Uint8Array,
  context: RecoveryHandlerContext,
): Promise<RecoveryHandlerOutcome> {
  let result = await prepare(Uint8Array.from(itemKey));
  while (result.kind === PostgresqlDefinitionsRecoveryStepKind.Intermediate) {
    const intermediate = result;
    const moduleMutation: {
      value: typeof PostgresqlDefinitionsRecoveryIntermediateResult[
        keyof typeof PostgresqlDefinitionsRecoveryIntermediateResult
      ];
    } = { value: PostgresqlDefinitionsRecoveryIntermediateResult.LeaseLost };
    const genericMutation = await context.applyWhileOwned(async (session) => {
      moduleMutation.value = await intermediate.applyWhileOwned(session);
    });
    if (
      genericMutation !== LeaseMutationResult.Applied ||
      moduleMutation.value !== PostgresqlDefinitionsRecoveryIntermediateResult.Applied
    ) {
      return completeWithoutChange();
    }
    result = await intermediate.continue();
  }
  return mapDefinitionsResult(result);
}

/** Decodes only the Operate-owned candidate and takes that one action a submission further under its lease. */
export async function handleIncidentActionRecovery(
  service: Pick<IncidentActionReconciliationService, "reconcileAction">,
  itemKey: Uint8Array,
  context: RecoveryHandlerContext,
): Promise<RecoveryHandlerOutcome> {
  let result = await service.reconcileAction(
    decodeOperateRecoveryCandidateKey(itemKey),
    context,
  );
  while (result.kind === "submission") {
    if (await context.applyWhileOwned(result.apply) !== LeaseMutationResult.Applied) {
      return completeWithoutChange();
    }
    result = await result.continue();
  }
  switch (result.kind) {
    case "complete":
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
    case "undecided":
      return { kind: RecoveryHandlerOutcomeKind.Undecided, apply: result.apply, cause: result.cause };
    case "retry":
      return { kind: RecoveryHandlerOutcomeKind.Retry, cause: result.cause };
  }
}

/**
 * Deletes one portion of a list's replaced snapshots; the family's next poll goes on. It is done within the attempt, whose
 * deadline then holds for it, as it does not for the write of an outcome.
 */
export async function handleReplacedSnapshots(tables: SnapshotTables, context: RecoveryHandlerContext): Promise<RecoveryHandlerOutcome> {
  await context.applyWhileOwned(async (session) => { await deleteReplacedSnapshots(session, tables); });
  return completeWithoutChange();
}

/**
 * Counts the steps of one instance that nobody has counted, within the attempt as `handleReplacedSnapshots` does.
 * Damage in what is stored of it fails this instance alone.
 */
export async function handleStepStatistics(
  itemKey: Uint8Array, context: RecoveryHandlerContext,
): Promise<RecoveryHandlerOutcome> {
  const processInstanceId = decodeOperateRecoveryCandidateKey(itemKey);
  try {
    await context.applyWhileOwned(async (session) => { await countStoredSteps(session, processInstanceId); });
  } catch (error: unknown) {
    if (!(error instanceof FlowNodeOccurrenceStoredValueError)) throw error;
    return failure({
      code: PostgresqlOperateRecoveryFailureCode.StoredCorruption,
      evidence: PostgresqlOperateRecoveryFailureEvidence.RegistrationAndProjection,
      cause: { error },
    });
  }
  return completeWithoutChange();
}

/** Looks whether Temporal shows the engine the store belongs to. Any answer rests until the next look is due. Without one the
 * item waits longer each time, up to the family's longest pause, since a connection that lacks the right to read may never get one. */
export async function handleEnginePopulation(population: Pick<EnginePopulationService, "look">): Promise<RecoveryHandlerOutcome> {
  const { failure: unanswered } = await population.look();
  return unanswered === null ? completeWithoutChange() : { kind: RecoveryHandlerOutcomeKind.Undecided, cause: unanswered };
}

/**
 * Takes the search for instances without a record one step further. The family's next poll goes on while more of it is due, also after a
 * failure, which else would hold up what has nothing to do with it.
 */
export async function handleInstanceSearch(search: Pick<InstanceSearchService, "step">, context: RecoveryHandlerContext): Promise<RecoveryHandlerOutcome> {
  const { again, failure: cause } = await search.step(context.deadlineEpochMs);
  return cause === null || again ? { ...completeWithoutChange(), cause } : { kind: RecoveryHandlerOutcomeKind.Undecided, cause };
}

export function mapOperateRecoveryStep(
  result: PostgresqlOperateRecoveryStepResult,
): RecoveryHandlerOutcome {
  switch (result.kind) {
    case PostgresqlOperateRecoveryStepKind.Complete:
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
    case PostgresqlOperateRecoveryStepKind.Undecided:
      return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: result.cause, ...(result.apply === undefined ? {} : { apply: result.apply }) };
    case PostgresqlOperateRecoveryStepKind.Retry:
      return { kind: RecoveryHandlerOutcomeKind.Retry, cause: result.cause };
    case PostgresqlOperateRecoveryStepKind.Fail:
      return failure(result);
  }
}

export function mapWorkSnapshotRecoveryStep(
  result: PostgresqlWorkSnapshotStepResult,
): RecoveryHandlerOutcome {
  switch (result.kind) {
    case PostgresqlWorkSnapshotStepKind.Complete:
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
    case PostgresqlWorkSnapshotStepKind.Undecided:
      return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: result.cause, ...(result.apply === undefined ? {} : { apply: result.apply }) };
  }
}

function mapDefinitionsResult(
  result: Exclude<PostgresqlDefinitionsRecoveryStepResult, { kind: "intermediate" }>,
): RecoveryHandlerOutcome {
  switch (result.kind) {
    case PostgresqlDefinitionsRecoveryStepKind.Complete:
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
    case PostgresqlDefinitionsRecoveryStepKind.Undecided:
      return { kind: RecoveryHandlerOutcomeKind.Undecided, apply: result.apply, cause: result.cause };
    case PostgresqlDefinitionsRecoveryStepKind.Retry:
      return { kind: RecoveryHandlerOutcomeKind.Retry, cause: result.cause };
    case PostgresqlDefinitionsRecoveryStepKind.Fail:
      return failure(result);
  }
}

function failure({ code, evidence, cause }: Readonly<{ code: string; evidence: string; cause: RecoveryCause }>): RecoveryHandlerOutcome {
  return {
    kind: RecoveryHandlerOutcomeKind.Fail,
    cause,
    failureCode: code,
    failureEvidence: new TextEncoder().encode(JSON.stringify([code, evidence])),
  };
}

function completeWithoutChange(): RecoveryHandlerOutcome {
  return {
    kind: RecoveryHandlerOutcomeKind.Complete,
    apply: async () => undefined,
    cause: null,
  };
}

function exactBindings(
  values: readonly RecoveryFamilyBinding[],
): ReadonlyMap<RecoveryWorkerFamily, RecoveryFamilyBinding> {
  if (values.length !== recoveryWorkerFamilies.length) {
    throw new TypeError(`recovery-worker requires exactly ${recoveryWorkerFamilies.length} family bindings`);
  }
  const allowed = new Set<string>(recoveryWorkerFamilies);
  const result = new Map<RecoveryWorkerFamily, RecoveryFamilyBinding>();
  for (const binding of values) {
    if (!allowed.has(binding.family)) {
      throw new TypeError("recovery-worker binding is not a closed recovery family");
    }
    const family = binding.family as RecoveryWorkerFamily;
    if (result.has(family)) {
      throw new TypeError("recovery-worker has a duplicate family binding");
    }
    result.set(family, binding);
  }
  if (result.size !== recoveryWorkerFamilies.length) {
    throw new TypeError("recovery-worker requires every closed recovery family");
  }
  return result;
}
