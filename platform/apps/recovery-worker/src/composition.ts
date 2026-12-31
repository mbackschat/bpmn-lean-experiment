import { randomUUID } from "node:crypto";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import {
  AuditEventFactory,
  IncidentAuditEventFactory,
  PostgresqlAuditRepository,
  PostgresqlIncidentAuditRepository,
} from "@bpmn-lean/platform-audit";
import {
  announcingRegistrations,
  ConfirmedProcessInstancePublicationService,
  DefinitionStartService,
  DefinitionTimerStartService,
  DefinitionsRecoveryFamily,
  PostgresqlConfirmedRegistrationRecoveryStep,
  PostgresqlEngineRegistrationRecoveryStep,
  PostgresqlConfirmedProcessInstanceRepository,
  PostgresqlDefinitionRepository,
  PostgresqlDefinitionScheduleRecoveryStep,
  PostgresqlDefinitionsRecoveryCandidateSource,
  PostgresqlDefinitionTimerStartRepository,
  PostgresqlDirectStartRecoveryStep,
  PostgresqlMessageStartRecoveryStep,
  PostgresqlTimerStartRecoveryStep,
  EngineDeploymentVersions,
  readCalledDefinitionToKeep,
  storedVersionRegistration,
} from "@bpmn-lean/platform-definitions";
import {
  createBpmnEngineGatewayRuntime,
  engineDeploymentRuntimeOptions,
  messageStartPublicationCommandId,
  definitionStartProcessInstanceId,
  messageStartPublicationProcessInstanceId,
  messageStartPublicationWorkflowId,
  sendingBefore,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  BpmnEngineGatewayRuntime,
} from "@bpmn-lean/platform-engine-gateway";
import {
  IncidentActionAuditOutboxService,
  IncidentActionReconciliationService,
  IncidentMutationService,
  OperatePostgresqlRecoveryFamily,
  EnginePopulationService,
  InstanceReleaseService,
  InstanceSearchService,
  takingUp,
  enginePopulationLines,
  PostgresqlEnginePopulationRepository,
  PostgresqlInstanceReleaseRepository,
  PostgresqlInstanceSearchRepository,
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlIncidentActionRepository,
  PostgresqlIncidentAuditRecoveryStep,
  PostgresqlOpenIncidents,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import { TimerStartWish } from "@bpmn-lean/platform-contracts";
import { writeFactLine } from "@bpmn-lean/platform-failure-log";
import type { FailureReporter } from "@bpmn-lean/platform-failure-log";
import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  instanceLookDueSql,
  InstanceLookService,
  PostgresqlInstanceLookRepository,
  PostgresqlRecoveryLeaseStore,
  RecoveryCandidatePager,
  RecoveryHandlerOutcomeKind,
} from "@bpmn-lean/platform-recovery-runtime";
import type {
  RecoveryHandlerContext,
  RecoveryLeaseStore,
} from "@bpmn-lean/platform-recovery-runtime";
import {
  PostgresqlWorkAuditRecoveryStep,
  PostgresqlWorkCompletionRecoveryStep,
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  PostgresqlOpenTasks,
  WorkPostgresqlRecoveryFamily,
} from "@bpmn-lean/platform-work";

import {
  snapshotRecoveryWorkerConfig,
} from "./config.js";
import type {
  RecoveryWorkerConfig,
} from "./config.js";
import {
  createRecoveryLoops,
  handleDefinitionsRecoveryStep,
  handleEnginePopulation,
  handleInstanceLook,
  handleInstanceSearch,
  handleIncidentActionRecovery,
  handleStepStatistics,
  mapOperateRecoveryStep,
  RecoveryWorkerFamily,
} from "./family-loops.js";
import type {
  RecoveryFamilyBinding,
  SupervisedRecoveryLoop,
} from "./family-loops.js";
import { InstanceReading } from "./instance-reading.js";
import {
  checkRecoveryWorkerReadiness,
  confirmRecoveryWorkerStore,
} from "./readiness.js";
import type {
  RecoveryWorkerReadinessOptions,
} from "./readiness.js";
import { FailingFamilies } from "./failing-families.js";
import { createRecoveryFailureReporter } from "./recovery-failure-reporter.js";
import type { RecoveryFailureFamily } from "./recovery-failure-reporter.js";
import {
  RecoveryWorkerRuntime,
} from "./runtime.js";
import type {
  RecoveryRunReporter,
} from "./runtime.js";

const instanceLookKey = new TextEncoder().encode("look");

export type RecoveryWorkerCompositionOverrides = Readonly<{
  createPostgresqlRuntime?: (config: RecoveryWorkerConfig) => PostgresqlRuntime;
  createEngineRuntime?: (config: RecoveryWorkerConfig, reportFailure: FailureReporter<RecoveryFailureFamily>) => BpmnEngineGatewayRuntime;
  checkReadiness?: (options: RecoveryWorkerReadinessOptions) => Promise<void>;
  createLoops?: (
    runtime: PostgresqlRuntime,
    engineRuntime: BpmnEngineGatewayRuntime,
    config: RecoveryWorkerConfig,
    store: RecoveryLeaseStore,
    reportFailure: FailureReporter<RecoveryWorkerFamily>,
  ) => readonly SupervisedRecoveryLoop[];
  report?: RecoveryRunReporter;
  /** Told each failure that is answered with an outcome; JSON lines on stderr when absent (`createRecoveryFailureReporter`). */
  reportFailure?: FailureReporter<RecoveryFailureFamily>;
}>;

/** Creates both caller-owned runtimes, proves bounded readiness, then wires the closed loop set. */
export async function createRecoveryWorker(
  configValue: RecoveryWorkerConfig,
  overrides: RecoveryWorkerCompositionOverrides = {},
): Promise<RecoveryWorkerRuntime> {
  const config = snapshotRecoveryWorkerConfig(configValue);
  const failing = config.healthFile === null ? null : new FailingFamilies(config.healthFile);
  const createDatabase = overrides.createPostgresqlRuntime ?? createDatabaseRuntime;
  const database = createDatabase(config);
  const reportFailure = overrides.reportFailure ?? createRecoveryFailureReporter();
  let engine: BpmnEngineGatewayRuntime | null = null;
  try {
    const createEngine = overrides.createEngineRuntime ?? createEngineGatewayRuntime;
    engine = createEngine(config, reportFailure);
    const store = new PostgresqlRecoveryLeaseStore(database);
    await (overrides.checkReadiness ?? checkRecoveryWorkerReadiness)({ ...storeCheck(database, config, store), engineRuntime: engine });
    const loops = (overrides.createLoops ?? createDomainRecoveryLoops)(
      database,
      engine,
      config,
      store,
      reportFailure,
    );
    failing?.started();
    return new RecoveryWorkerRuntime(
      loops,
      engine,
      database,
      overrides.report,
      (family, isFailing) => failing?.note(family, isFailing),
    );
  } catch (error: unknown) {
    await closeOwners(engine === null ? [database] : [engine, database]);
    throw error;
  }
}

function storeCheck(
  database: PostgresqlRuntime, config: RecoveryWorkerConfig, store: RecoveryLeaseStore,
): Omit<RecoveryWorkerReadinessOptions, "engineRuntime"> {
  return {
    runtime: database,
    leaseStore: store,
    workerId: new TextEncoder().encode(config.workerId),
    leaseDurationMs: config.leaseDurationMs,
    createLeaseToken: randomUUID,
    createReadinessItemKey: () => new TextEncoder().encode(randomUUID()),
  };
}

function createDatabaseRuntime(config: RecoveryWorkerConfig): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString: config.postgresqlRuntimeUrl,
    applicationName: `bpmn-platform-recovery-worker:${config.workerId}`,
    maxConnections: config.postgresqlMaxConnections,
    connectionTimeoutMs: config.postgresqlConnectionTimeoutMs,
    idleTimeoutMs: config.postgresqlIdleTimeoutMs,
    queryTimeoutMs: config.postgresqlQueryTimeoutMs,
    statementTimeoutMs: config.postgresqlStatementTimeoutMs,
    lockTimeoutMs: config.postgresqlLockTimeoutMs,
    idleInTransactionSessionTimeoutMs:
      config.postgresqlIdleInTransactionTimeoutMs,
  });
}

function createEngineGatewayRuntime(
  config: RecoveryWorkerConfig,
  reportFailure: FailureReporter<RecoveryFailureFamily>,
): BpmnEngineGatewayRuntime {
  return createBpmnEngineGatewayRuntime({
    maxSourceBytes: config.maxSourceBytes,
    parserDeadlineMs: config.parserDeadlineMs,
    temporalAddress: config.temporalAddress,
    temporalTls: config.temporalTls,
    temporalNamespace: config.temporalNamespace,
    temporalTaskQueue: config.temporalTaskQueue,
    temporalConnectTimeoutMs: config.temporalConnectTimeoutMs,
    ...engineDeploymentRuntimeOptions(config.engineDeployment),
    reportFailure: (error) => reportFailure("engine", error),
    reportRefusedCompletion: (refused) => { writeFactLine({ event: "completionRefused", ...refused }); },
  });
}

function createDomainRecoveryLoops(
  database: PostgresqlRuntime,
  engine: BpmnEngineGatewayRuntime,
  config: RecoveryWorkerConfig,
  store: RecoveryLeaseStore,
  reportFailure: FailureReporter<RecoveryWorkerFamily>,
): readonly SupervisedRecoveryLoop[] {
  return createRecoveryLoops({
    store,
    bindings: createDomainRecoveryBindings(database, engine, config, reportFailure),
    sendingBefore,
    workerId: new TextEncoder().encode(config.workerId),
    candidateLimit: config.candidateLimit,
    batchSize: config.batchSize,
    leaseDurationMs: config.leaseDurationMs,
    itemDeadlineMs: config.itemDeadlineMs,
    retryDelayMs: config.retryDelayMs,
    concurrency: config.concurrencyPerFamily,
    pollingDelayMs: config.pollingDelayMs,
    createLeaseToken: randomUUID,
    confirmStore: async () => { await confirmRecoveryWorkerStore(storeCheck(database, config, store)); },
    reportFailure,
  });
}

function createDomainRecoveryBindings(
  database: PostgresqlRuntime,
  engine: BpmnEngineGatewayRuntime,
  config: RecoveryWorkerConfig,
  reportFailure: FailureReporter<RecoveryWorkerFamily>,
): readonly RecoveryFamilyBinding[] {
  const definitionsCandidates = new PostgresqlDefinitionsRecoveryCandidateSource(database);
  const operateCandidates = new PostgresqlOperateRecoveryCandidateSource(database);
  const workCandidates = new PostgresqlWorkRecoveryCandidateSource(database);
  const artifacts = new PostgresqlExactArtifactStore(database);
  const definitions = new PostgresqlDefinitionRepository(database);
  const confirmedRepository = new PostgresqlConfirmedProcessInstanceRepository(database);
  const operate = new PostgresqlProcessInstanceRepository(database);
  const work = new PostgresqlWorkRepository(database);
  const confirmedPublications = new ConfirmedProcessInstancePublicationService({
    reportFailure: (error) => reportFailure(RecoveryWorkerFamily.DefinitionsDirectStart, error),
    repository: confirmedRepository,
    operate: {
      recordConfirmedProcessInstance: async (publication) => {
        await operate.recordConfirmed(publication);
      },
    },
    work,
  });
  const directStartHost = new DefinitionStartService(
    engine.gateway,
    artifacts,
    definitions,
    definitionStartProcessInstanceId,
    confirmedPublications,
  ).directStartRecoveryHost();
  const incidentActions = new PostgresqlIncidentActionRepository(database);
  const incidentAudit = new PostgresqlIncidentAuditRepository(database);
  const incidentOutbox = new IncidentActionAuditOutboxService(
    incidentActions,
    incidentAudit,
  );
  const recoveryOnlyAggregation = {
    publishedSubject: async () => {
      throw new Error("interactive incident aggregation is unavailable in recovery-worker");
    },
    registration: async () => {
      throw new Error("interactive incident aggregation is unavailable in recovery-worker");
    },
  };
  const releases = new PostgresqlInstanceReleaseRepository(database);
  const isReleased = async (processInstanceId: string) => await releases.audit(processInstanceId) !== null;
  const incidentMutations = new IncidentMutationService({
    isReleased,
    reportFailure: (error) => reportFailure(RecoveryWorkerFamily.OperateIncidentAction, error),
    aggregation: recoveryOnlyAggregation,
    repository: incidentActions,
    recovery: incidentActions,
    gateway: engine.processOperations,
    outbox: incidentOutbox,
    auditEvents: new IncidentAuditEventFactory({
      generateId: randomUUID,
      now: () => new Date(),
    }),
  });
  const incidentReconciliation = new IncidentActionReconciliationService(
    incidentActions,
    incidentMutations,
    incidentOutbox,
  );

  const enginePopulation = new EnginePopulationService({
    repository: new PostgresqlEnginePopulationRepository(database),
    engine: engine.processOperations,
    hasRegisteredVersion: async () => await definitions.hasRegisteredVersion(),
    ...enginePopulationLines(config, (line) => { process.stdout.write(line); }),
  });
  const instanceReleases = new InstanceReleaseService({ repository: releases, population: enginePopulation, engine: engine.processOperations });
  const instanceSearch = new InstanceSearchService({
    askSetAside: async (sendBeforeEpochMs) => await instanceReleases.askSetAside(sendBeforeEpochMs),
    repository: new PostgresqlInstanceSearchRepository(database),
    engine: engine.processOperations,
    population: enginePopulation,
    recordedInstances: async (ids) => await confirmedRepository.recordedInstances(ids),
    version: async (processId, version) => await storedVersionRegistration(definitions, processId, version),
    deployments: new EngineDeploymentVersions({ repository: definitions, engine: engine.processOperations }),
    takeUp: takingUp({ operate, work, starts: confirmedPublications, locators: engine.processWork }),
  });
  const instanceLook = new InstanceLookService({
    repository: new PostgresqlInstanceLookRepository(database),
    listRunning: async (page, sendBeforeEpochMs) => await engine.processOperations.instancesSince(null, page, sendBeforeEpochMs, true),
    everyMs: config.projectionRefreshAfterMs,
  });
  const lookCandidates = new RecoveryCandidatePager();
  const engineRegistration = new PostgresqlEngineRegistrationRecoveryStep({
    runtime: database,
    artifacts,
    // A look without an answer is told by the family that looks for the engine, which is due at once then.
    registrar: announcingRegistrations(engine.gateway, async () => { await enginePopulation.follow(); }),
  });
  const confirmed = new PostgresqlConfirmedRegistrationRecoveryStep({
    runtime: database,
    operate: {
      recordConfirmedProcessInstance: async (session, publication) => {
        await operate.recordConfirmed(session, publication);
      },
    },
    work,
  });
  const timerStarts = new PostgresqlTimerStartRecoveryStep(new DefinitionTimerStartService({
    repository: new PostgresqlDefinitionTimerStartRepository(database),
    definitions,
    host: engine.timerStarts,
    now: Date.now,
    // The setting decides for a version when it is stored, which a Worker never does.
    defaultWish: TimerStartWish.Held,
    reportFailure: (error) => reportFailure(RecoveryWorkerFamily.DefinitionsTimerStart, error),
  }));
  const directStart = new PostgresqlDirectStartRecoveryStep({
    runtime: database,
    host: directStartHost,
  });
  // No locator factory: hiding schedule execution identity removed the Schedule step's locator
  // option, unlike the Message Start step below, which still resolves a canonical locator.
  const schedules = new PostgresqlDefinitionScheduleRecoveryStep({
    runtime: database,
    artifacts,
    host: engine.scheduleHost,
  });
  const messageStart = new PostgresqlMessageStartRecoveryStep({
    runtime: database,
    artifacts,
    definitions,
    identities: {
      processInstanceId: messageStartPublicationProcessInstanceId,
      commandId: messageStartPublicationCommandId,
      workflowId: (processInstanceId) => messageStartPublicationWorkflowId(engine.population, processInstanceId),
    },
    host: engine.messageStartHost,
    locators: engine.processWork,
  });
  const incidentAuditStep = new PostgresqlIncidentAuditRecoveryStep({
    source: incidentActions,
    sink: incidentAudit,
  });
  const execution = new PostgresqlExecutionRecoveryStep({
    runtime: database,
    gateway: engine.processExecution,
  });
  const occurrences = new PostgresqlFlowNodeOccurrenceRecoveryStep({
    runtime: database,
    gateway: engine.processFlowNodeOccurrences,
    population: enginePopulation,
  });
  const workAudit = new PostgresqlWorkAuditRecoveryStep({
    source: work,
    sink: new PostgresqlAuditRepository(database),
  });
  const workCompletion = new PostgresqlWorkCompletionRecoveryStep({
    runtime: database,
    gateway: engine.processWork,
    isReleased,
    auditEvents: new AuditEventFactory({
      generateId: randomUUID,
      now: () => new Date(),
    }),
  });
  const instanceReading = new InstanceReading({
    database,
    family: RecoveryWorkerFamily.InstancesReading,
    engine: engine.processReading,
    incidents: new PostgresqlOpenIncidents({ maxIncidentsPerProcess: config.maxIncidentsPerProcess }),
    tasks: new PostgresqlOpenTasks({
      catalogs: {
        readHumanTaskCatalog: async (reference) =>
          await definitions.getHumanTaskCatalog(reference),
        readCalledDefinition: async (hosting, called) => await readCalledDefinitionToKeep(definitions, hosting, called),
      },
      maxTasks: config.maxWorkTasksPerProcess,
    }),
    candidateLimit: config.candidateLimit,
    reportFailure: (error) => reportFailure(RecoveryWorkerFamily.InstancesReading, error),
  });

  return [
    definitionsBinding(
      RecoveryWorkerFamily.DefinitionsEngineRegistration,
      DefinitionsRecoveryFamily.EngineRegistration,
      definitionsCandidates,
      engineRegistration.prepare.bind(engineRegistration),
      config.candidateLimit,
    ),
    definitionsBinding(
      RecoveryWorkerFamily.DefinitionsConfirmedRegistration,
      DefinitionsRecoveryFamily.ConfirmedRegistration,
      definitionsCandidates,
      confirmed.prepare.bind(confirmed),
      config.candidateLimit,
    ),
    definitionsBinding(
      RecoveryWorkerFamily.DefinitionsDirectStart,
      DefinitionsRecoveryFamily.DirectStart,
      definitionsCandidates,
      directStart.prepare.bind(directStart),
      config.candidateLimit,
    ),
    definitionsBinding(
      RecoveryWorkerFamily.DefinitionsSchedule,
      DefinitionsRecoveryFamily.Schedule,
      definitionsCandidates,
      schedules.prepare.bind(schedules),
      config.candidateLimit,
    ),
    definitionsBinding(
      RecoveryWorkerFamily.DefinitionsMessageStart,
      DefinitionsRecoveryFamily.MessageStart,
      definitionsCandidates,
      messageStart.prepare.bind(messageStart),
      config.candidateLimit,
    ),
    definitionsBinding(
      RecoveryWorkerFamily.DefinitionsTimerStart,
      DefinitionsRecoveryFamily.TimerStart,
      definitionsCandidates,
      timerStarts.prepare.bind(timerStarts),
      config.candidateLimit,
    ),
    {
      family: RecoveryWorkerFamily.OperateIncidentAction,
      listCandidateKeys: async () => await operateCandidates.listCandidateKeys(
        OperatePostgresqlRecoveryFamily.IncidentAction,
        config.candidateLimit,
      ),
      handle: async (lease, context) => await handleIncidentActionRecovery(
        incidentReconciliation,
        lease.itemKey,
        context,
      ),
    },
    {
      family: RecoveryWorkerFamily.OperateIncidentAudit,
      listCandidateKeys: async () => await operateCandidates.listCandidateKeys(
        OperatePostgresqlRecoveryFamily.IncidentAudit,
        config.candidateLimit,
      ),
      handle: async (lease) => {
        const result = await incidentAuditStep.prepare(
          lease.itemKey,
          config.auditBatchSize,
        );
        return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: null };
      },
    },
    operateBinding(
      RecoveryWorkerFamily.OperateCommittedExecution,
      OperatePostgresqlRecoveryFamily.CommittedExecution,
      operateCandidates,
      execution.prepare.bind(execution),
      config,
    ),
    operateBinding(
      RecoveryWorkerFamily.OperateFlowNodeOccurrence,
      OperatePostgresqlRecoveryFamily.FlowNodeOccurrence,
      operateCandidates,
      occurrences.prepare.bind(occurrences),
      config,
    ),
    {
      family: RecoveryWorkerFamily.OperateEnginePopulation,
      listCandidateKeys: async () => await operateCandidates.listCandidateKeys(
        OperatePostgresqlRecoveryFamily.EnginePopulation,
        config.candidateLimit,
      ),
      handle: async () => await handleEnginePopulation(enginePopulation),
    },
    {
      family: RecoveryWorkerFamily.OperateInstanceSearch,
      listCandidateKeys: async () => await operateCandidates.listCandidateKeys(
        OperatePostgresqlRecoveryFamily.InstanceSearch,
        config.candidateLimit,
      ),
      handle: async (_lease, context) => await handleInstanceSearch(instanceSearch, context),
    },
    {
      family: RecoveryWorkerFamily.OperateStepStatistics,
      listCandidateKeys: async () => await operateCandidates.listCandidateKeys(
        OperatePostgresqlRecoveryFamily.StepStatistics,
        config.candidateLimit,
      ),
      handle: async (lease, context) => await handleStepStatistics(lease.itemKey, context),
    },
    {
      family: RecoveryWorkerFamily.WorkAudit,
      listCandidateKeys: async () => await workCandidates.listCandidateKeys(
        WorkPostgresqlRecoveryFamily.WorkAudit,
        config.candidateLimit,
      ),
      handle: async (lease) => {
        const result = await workAudit.prepare(lease.itemKey, config.auditBatchSize);
        return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: null };
      },
    },
    {
      family: RecoveryWorkerFamily.WorkCompletion,
      listCandidateKeys: async () => await workCandidates.listCandidateKeys(
        WorkPostgresqlRecoveryFamily.WorkCompletion,
        config.candidateLimit,
      ),
      handle: workCompletion.handle.bind(workCompletion),
    },
    {
      family: RecoveryWorkerFamily.InstancesLook,
      listCandidateKeys: async () => await lookCandidates.singleton(database, instanceLookKey, instanceLookDueSql),
      handle: async (_lease, context) => await handleInstanceLook(instanceLook, context),
    },
    {
      family: RecoveryWorkerFamily.InstancesReading,
      listCandidateKeys: async () => await instanceReading.listDue(),
      listWished: async () => await instanceReading.listOverdueTurn(),
      listAtRest: async () => await instanceReading.listTurn(),
      handle: async (lease, context) => await instanceReading.handle(lease, context),
    },
  ];
}

function definitionsBinding(
  family: RecoveryWorkerFamily,
  sourceFamily: DefinitionsRecoveryFamily,
  source: PostgresqlDefinitionsRecoveryCandidateSource,
  prepare: Parameters<typeof handleDefinitionsRecoveryStep>[0],
  limit: number,
): RecoveryFamilyBinding {
  return {
    family,
    listCandidateKeys: async () => await source.listCandidateKeys(sourceFamily, limit),
    handle: async (lease, context) => await handleDefinitionsRecoveryStep(
      prepare,
      lease.itemKey,
      context,
    ),
  };
}

function operateBinding(
  family: RecoveryWorkerFamily,
  sourceFamily: OperatePostgresqlRecoveryFamily,
  source: PostgresqlOperateRecoveryCandidateSource,
  prepare: (itemKey: Uint8Array, attempt: RecoveryHandlerContext) => ReturnType<PostgresqlExecutionRecoveryStep["prepare"]>,
  config: RecoveryWorkerConfig,
): RecoveryFamilyBinding {
  return {
    family,
    listCandidateKeys: async () => await source.listCandidateKeys(
      sourceFamily,
      config.candidateLimit,
    ),
    // The step metrics leave an instance out until both of these have read it, and the page of an instance needs both.
    ...(sourceFamily === OperatePostgresqlRecoveryFamily.CommittedExecution || sourceFamily === OperatePostgresqlRecoveryFamily.FlowNodeOccurrence
      ? { listNeverRead: async () => await source.listNeverRead(sourceFamily), listWished: async () => await source.listWished(sourceFamily) }
      : {}),
    handle: async (lease, context) => mapOperateRecoveryStep(await prepare(lease.itemKey, context)),
  };
}

async function closeOwners(
  owners: readonly Readonly<{ close(): void | Promise<void> }>[],
): Promise<void> {
  let firstFailure: unknown;
  for (const owner of owners) {
    try {
      await owner.close();
    } catch (error: unknown) {
      firstFailure ??= error;
    }
  }
  if (firstFailure !== undefined) throw firstFailure;
}
