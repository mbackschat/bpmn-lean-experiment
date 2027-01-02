import {
  PostgresqlDefinitionsRecoveryIntermediateResult,
  PostgresqlDefinitionsRecoveryStepKind,
  unreadHistoryDaysRestMs,
} from "@bpmn-lean/platform-definitions";
import type { ActionHistoryCheck } from "@bpmn-lean/platform-audit";
import type {
  EnginePopulationService,
  InstanceSearchService,
  SentMessageRecovery,
  IncidentActionReconciliationService,
} from "@bpmn-lean/platform-operate";
import {
  countStoredSteps,
  decodeOperateRecoveryCandidateKey,
  FlowNodeOccurrenceStoredValueError,
  PostgresqlOperateRecoveryFailureCode,
  PostgresqlOperateRecoveryFailureEvidence,
} from "@bpmn-lean/platform-operate";
import {
  LeaseMutationResult,
  longestFamilyPauseMs,
  RecoveryHandlerOutcomeKind,
  RecoveryLoop,
} from "@bpmn-lean/platform-recovery-runtime";
import type {
  InstanceLookService,
  RecoveryCandidateSource,
  RecoveryCause,
  RecoveryHandlerContext,
  RecoveryHandlerOutcome,
  RecoveryLease,
  RecoveryLeaseStore,
  RecoveryLoopObserver,
  RecoveryLoopOptions,
} from "@bpmn-lean/platform-recovery-runtime";
import type {
  PostgresqlDefinitionsRecoveryStepResult,
} from "@bpmn-lean/platform-definitions";

export const RecoveryWorkerFamily = Object.freeze({
  DefinitionsEngineRegistration: "definitions.engine-registration",
  DefinitionsConfirmedRegistration: "definitions.confirmed-registration",
  DefinitionsDirectStart: "definitions.direct-start",
  DefinitionsSchedule: "definitions.schedule",
  DefinitionsMessageStart: "definitions.message-start",
  DefinitionsTimerStart: "definitions.timer-start",
  DefinitionsHistoryDays: "definitions.history-days",
  OperateIncidentAction: "operate.incident-action",
  OperateIncidentAudit: "operate.incident-audit",
  OperateStepStatistics: "operate.step-statistics",
  OperateEnginePopulation: "operate.engine-population",
  OperateInstanceSearch: "operate.instance-search",
  OperateSentMessages: "operate.sent-messages",
  OperateHistoryDeletion: "operate.history-deletion",
  OperateInstanceDeletion: "operate.instance-deletion",
  WorkAudit: "work.audit",
  WorkCompletion: "work.completion",
  InstancesLook: "instances.look",
  InstancesReading: "instances.reading",
  ActionsHistoryCheck: "actions.history-check",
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
  RecoveryWorkerFamily.DefinitionsHistoryDays,
  RecoveryWorkerFamily.OperateIncidentAction,
  RecoveryWorkerFamily.OperateIncidentAudit,
  RecoveryWorkerFamily.OperateStepStatistics,
  RecoveryWorkerFamily.OperateEnginePopulation,
  RecoveryWorkerFamily.OperateInstanceSearch,
  RecoveryWorkerFamily.OperateSentMessages,
  RecoveryWorkerFamily.OperateHistoryDeletion,
  RecoveryWorkerFamily.OperateInstanceDeletion,
  RecoveryWorkerFamily.WorkAudit,
  RecoveryWorkerFamily.WorkCompletion,
  RecoveryWorkerFamily.InstancesLook,
  RecoveryWorkerFamily.InstancesReading,
  RecoveryWorkerFamily.ActionsHistoryCheck,
]);

/**
 * The longest pause of an item in the families for which the five minutes of the others are wrong. Where more than the item waits for it,
 * they would let the action history fall behind, hide the instances that the engine began, make both lists old, or hold back the repairs of an
 * instance that answers again.
 */
const longestItemPauseMs: Partial<Record<RecoveryWorkerFamily, number>> = {
  // One item is all that the family has.
  [RecoveryWorkerFamily.OperateIncidentAudit]: longestFamilyPauseMs,
  [RecoveryWorkerFamily.WorkAudit]: longestFamilyPauseMs,
  [RecoveryWorkerFamily.OperateEnginePopulation]: longestFamilyPauseMs,
  [RecoveryWorkerFamily.OperateInstanceSearch]: longestFamilyPauseMs,
  [RecoveryWorkerFamily.OperateSentMessages]: longestFamilyPauseMs,
  [RecoveryWorkerFamily.InstancesLook]: longestFamilyPauseMs,
  // While three Retries or Releases of an instance are without an answer, its others are not sent, and they learn only from those three that it answers again.
  [RecoveryWorkerFamily.OperateIncidentAction]: 60_000,
  // Nobody waits for it, since the instances of a version that nobody has read stay. A file on which the reader fails each time would otherwise be read every five minutes for good.
  [RecoveryWorkerFamily.DefinitionsHistoryDays]: unreadHistoryDaysRestMs,
};

export type RecoveryFamilyBinding = RecoveryCandidateSource & Readonly<{
  family: string;
  /** `null` for a family whose items have no such moment that the platform knows, so that each new family decides it. */
  neededBy: NonNullable<RecoveryLoopOptions["neededBy"]> | null;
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
  batchSize: number;
  leaseDurationMs: number;
  itemDeadlineMs: number;
  retryDelayMs: number;
  concurrency: number;
  /** The same for the readings of instances, which share their places. */
  readingsAtOnce: number;
  /** The same for the actions of operators and for the completions, which share their places too. */
  sendingsAtOnce: number;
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
      batchSize: options.batchSize,
      concurrency: placesOf(family, options),
      leaseDurationMs: options.leaseDurationMs,
      itemDeadlineMs: options.itemDeadlineMs,
      retryDelayMs: options.retryDelayMs,
      ...(longestPauseMs === undefined ? {} : { longestItemPauseMs: longestPauseMs }),
      pollingDelayMs: options.pollingDelayMs,
      createLeaseToken: options.createLeaseToken,
      ...(binding.shares === undefined ? { listCandidateKeys: binding.listCandidateKeys } : { shares: binding.shares }),
      ...(binding.neededBy === null ? {} : { neededBy: binding.neededBy }),
      // Its reading of the instance says that nothing was settled, and how often in a row.
      handlesLeftBehind: family === RecoveryWorkerFamily.InstancesReading,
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

function placesOf(family: RecoveryWorkerFamily, { concurrency, readingsAtOnce, sendingsAtOnce }: CreateRecoveryLoopsOptions): number {
  switch (family) {
    case RecoveryWorkerFamily.InstancesReading:
      return readingsAtOnce;
    case RecoveryWorkerFamily.OperateIncidentAction:
    case RecoveryWorkerFamily.WorkCompletion:
      return sendingsAtOnce;
    default:
      return concurrency;
  }
}

/** Runs every Definitions intermediate behind both the generic and module-specific fences. */
export async function handleDefinitionsRecoveryStep(
  prepare: (itemKey: Uint8Array, attempt: RecoveryHandlerContext) => Promise<PostgresqlDefinitionsRecoveryStepResult>,
  itemKey: Uint8Array,
  context: RecoveryHandlerContext,
): Promise<RecoveryHandlerOutcome> {
  let result = await prepare(Uint8Array.from(itemKey), context);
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
  }
}

/**
 * Counts the steps of one instance that nobody has counted, within the attempt, whose deadline then holds for it, as it does not for the write of an outcome.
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
 * Takes the search for instances without a record, or the questions for Messages and Signals without an answer, one step further. The family's next poll
 * goes on while more of it is due, also after a failure that the step tells does not hold up the rest.
 */
export async function handleStepOfMany(work: Pick<InstanceSearchService | SentMessageRecovery, "step">, context: RecoveryHandlerContext): Promise<RecoveryHandlerOutcome> {
  const { again, failure: cause } = await work.step(context.deadlineEpochMs);
  return cause === null || again ? { ...completeWithoutChange(), cause } : { kind: RecoveryHandlerOutcomeKind.Undecided, cause };
}

/** Goes on with the look at the engine's list. A page that failed is asked for again soon, since every instance of both lists waits for the look. */
export async function handleInstanceLook(look: Pick<InstanceLookService, "step">, context: Pick<RecoveryHandlerContext, "deadlineEpochMs">): Promise<RecoveryHandlerOutcome> {
  const cause = await look.step(context.deadlineEpochMs);
  return cause === null ? completeWithoutChange() : { kind: RecoveryHandlerOutcomeKind.Undecided, cause };
}

/** Takes the daily check of an action history further. The next poll goes on with it until it has come to its end, where it tells the damage. */
export async function handleActionHistoryCheck(
  check: Pick<ActionHistoryCheck, "step">, itemKey: Uint8Array, context: Pick<RecoveryHandlerContext, "deadlineEpochMs" | "signal">,
): Promise<RecoveryHandlerOutcome> {
  const { apply, damage } = await check.step(itemKey, context);
  return { kind: RecoveryHandlerOutcomeKind.Complete, apply, cause: damage === null ? null : { error: damage } };
}

function mapDefinitionsResult(
  result: Exclude<PostgresqlDefinitionsRecoveryStepResult, { kind: "intermediate" }>,
): RecoveryHandlerOutcome {
  switch (result.kind) {
    case PostgresqlDefinitionsRecoveryStepKind.Complete:
      return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
    case PostgresqlDefinitionsRecoveryStepKind.Undecided:
      return { kind: RecoveryHandlerOutcomeKind.Undecided, apply: result.apply, cause: result.cause };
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
