import { randomUUID } from "node:crypto";
import { mkdir } from "node:fs/promises";
import { join } from "node:path";

import { FileArtifactStore } from "@bpmn-lean/platform-artifact-store";
import { currentListSizes, incidentsPath, isUnreadableAuditEvent, LocalStoreFile, workTasksPath } from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import {
  BpmnAutoLayoutPresentationAdapter,
  projectHumanTaskCatalog,
} from "@bpmn-lean/platform-bpmn-definition-projection";
import {
  AuditEventFactory,
  AuditSearchService,
  IncidentAuditEventFactory,
  IncidentAuditSearchService,
  SqliteAuditRepository,
  SqliteIncidentAuditRepository,
  incidentAuditSqliteStore,
  historyFailure,
  workAuditSqliteStore,
} from "@bpmn-lean/platform-audit";
import type { HistoryDamageReport } from "@bpmn-lean/platform-audit";
import {
  OperationsAuthorizationDecision,
  OperationsAuthorizationPolicy,
  OperationsAuthorizationSurface,
  RequestActors,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";
import {
  announcingRegistrations,
  ConfirmedProcessInstanceOperateBootstrap,
  ConfirmedProcessInstancePublicationService,
  ConfirmedProcessInstanceState,
  DefinitionCorrelatedMessageHttpRoutes,
  unansweredDefinitionRequest,
  DefinitionCorrelatedMessageService,
  DefinitionDeploymentService,
  DefinitionHttpRoutes,
  DefinitionScheduleHttpRoutes,
  DefinitionScheduleService,
  DefinitionStartService,
  DefinitionStepNameService,
  DefinitionTimerStartHttpRoutes,
  DefinitionTimerStartService,
  DefinitionUserTaskService,
  MessageStartPublicationHttpRoutes,
  MessageStartPublicationService,
  UnsentStarts,
  DefinitionPresentationService,
  SqliteDefinitionRepository,
  SqliteDefinitionScheduleRepository,
  SqliteDefinitionTimerStartRepository,
  SqliteConfirmedProcessInstanceRepository,
  SqliteDefinitionPresentationRepository,
  SqliteMessageStartPublicationRepository,
  definitionSqliteStore,
  EngineDeploymentVersions,
  readCalledDefinition,
  storedVersionRegistration,
} from "@bpmn-lean/platform-definitions";
import {
  createBpmnEngineGatewayRuntime,
  engineDeploymentRuntimeOptions,
  definitionScheduleHostId,
  messageStartPublicationCommandId,
  definitionStartProcessInstanceId,
  instanceCallersWithin,
  messageStartPublicationProcessInstanceId,
  messageStartPublicationWorkflowId,
} from "@bpmn-lean/platform-engine-gateway";
import type { BpmnEngineGatewayRuntimeOptions } from "@bpmn-lean/platform-engine-gateway";
import { writeFactLine, writeToStderr } from "@bpmn-lean/platform-failure-log";
import {
  IncidentActionAuditOutboxService,
  IncidentActionReconciliationService,
  IncidentAggregationService,
  EnginePopulationHttpRoutes,
  EnginePopulationService,
  InstanceSearchHttpRoutes,
  InstanceReleaseHttpRoutes,
  InstanceReleaseService,
  InstanceSearchService,
  takingUp,
  enginePopulationLines,
  BusinessKeyCollector,
  businessKeyRoundEveryMs,
  FailingInstancesHttpRoutes,
  HistoryDeletionHttpRoutes,
  HistoryLossesHttpRoutes,
  InstanceWaitingStepsHttpRoutes,
  StoppedInstancesHttpRoutes,
  IncidentHttpRoutes,
  IncidentTexts,
  IncidentMutationService,
  OperatorAuditExportHttpRoutes,
  OperatorAuditExportService,
  ExecutionPublicationHttpRoutes,
  ExecutionPublicationReconciliationService,
  FlowNodeMetricsAggregationService,
  FlowNodeMetricsHttpRoutes,
  FlowNodeOccurrenceReconciliationService,
  ProcessInstanceHttpRoutes,
  ProcessInstanceSearchService,
  SqliteEnginePopulationRepository,
  SqliteInstanceReleaseRepository,
  SqliteSentMessageRepository,
  SqliteSentSignalRepository,
  EngineRetention,
  openAskedAfterMs,
  SentMessageRecovery,
  SentSignalRecovery,
  SqliteInstanceSearchRepository,
  SqliteExecutionPublicationRepository,
  SqliteFlowNodeOccurrenceRepository,
  SqliteStepStatisticsRepository,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
  operateSqliteStore,
} from "@bpmn-lean/platform-operate";
import {
  SqliteWorkRepository,
  WorkAuditOutboxService,
  InstanceBusinessKeys,
  TaskBusinessKeys,
  WorkAuditService,
  WorkCompletionReconciliationService,
  WorkHttpRoutes,
  WorkMutationService,
  WorkTaskList,
  WorkService,
  WorkTaskDetailService,
  emptyCompletion,
  workSqliteStore,
} from "@bpmn-lean/platform-work";

import {
  snapshotPlatformServerConfig,
  PlatformStorageMode,
} from "./config.js";
import type {
  PlatformServerConfig,
  ValidatedPlatformServerConfig,
} from "./config.js";
import {
  defaultAnswerLimitMs,
  createPlatformHttpServerFromValidatedOrigin,
} from "./http-adapter.js";
import {
  createStderrInternalFailureReporter,
} from "./internal-failure-stderr-reporter.js";
import {
  ServiceFailureFamily,
  createStderrServiceFailureReporter,
} from "./service-failure-reporter.js";
import type { ServiceFailureReporter } from "./service-failure-reporter.js";
import { startRounds } from "./local-rounds.js";
import { startInstanceSearch } from "./local-instance-search.js";
import { engineRoundEveryMs, startRegistrationRounds } from "./local-registrations.js";
import { startTimerRounds } from "./local-timer-starts.js";
import { localStore } from "./local-store-damage.js";
import { requireSoundLocalStores } from "./local-store-epochs.js";
import { createMeRoute } from "./me-route.js";
import { createReadinessRoute } from "./readiness-route.js";
import { createSentCommandRoutes } from "./sent-commands.js";
import { RequestTime } from "./request-time.js";
import { createSingleUserSignIn } from "./sign-in.js";
import {
  NodePlatformServerRuntime,
  closeAfterFailure,
  closeResources,
} from "./runtime.js";
import type {
  CloseableResource,
  PlatformServerRuntime,
} from "./runtime.js";
import {
  createSharedPlatformServer,
} from "./shared-composition.js";
import {
  createStaticAssets,
} from "./static-assets.js";

const presentationGenerationDeadlineMs = 1_000;
/** How long one step for the Messages or the Signals without an answer may take; it begins no question in the second half. */
const messageStepMs = 20_000;
/**
 * The shares of a request's time in which local mode reads on in a history, 20 of 30 seconds, and in which the engine may
 * read one earlier part of it back, 5, which takes 3 to 4. So a history that is merely long is answered as not available
 * yet, which a page asks for again by itself, and never as a request without an answer; what was read is kept.
 */
const historyShare = 2 / 3;
const earlierPartShare = 1 / 6;

type LocalEngine = NonNullable<BpmnEngineGatewayRuntimeOptions["engineHostRuntime"]>;

export type PlatformServerCompositionOverrides = Readonly<{
  createLocalServer?: (
    config: ValidatedPlatformServerConfig,
  ) => Promise<PlatformServerRuntime>;
  createSharedServer?: (
    config: ValidatedPlatformServerConfig,
  ) => Promise<PlatformServerRuntime>;
  /** The engine host the local composition runs against instead of the configured Temporal connection. */
  engineHostRuntime?: LocalEngine;
  /** Where every HTTP boundary reports an unexpected failure; one JSON line on stderr when absent. */
  reportInternalFailure?: InternalFailureReporter;
  /** Told what a service answered for although the engine failed it; a bounded number of JSON lines on stderr when absent. */
  reportServiceFailure?: ServiceFailureReporter;
  /** Takes the line that names an engine the store came to belong to; stderr when absent. */
  writeEngineLine?: (line: string) => void;
  /** How long a request may wait for its answer (`defaultAnswerLimitMs`). */
  answerLimitMs?: number;
  /** By which local mode measures how long one request has read on in a history; the system's clock when absent. */
  now?: () => number;
  /** How often local mode asks the engine for the business keys of called instances; `businessKeyRoundEveryMs` when absent. */
  businessKeyRoundEveryMs?: number;
  /** How often local mode asks the engine for what it has not taken; `engineRoundEveryMs` when absent. */
  engineRoundEveryMs?: number;
  /** How often local mode asks for the Messages and the Signals without an answer whose turn has come; `openAskedAfterMs` when absent. */
  messageRoundEveryMs?: number;
}>;

/** Selects exactly one complete local or shared storage composition. */
export async function createPlatformServer(
  config: PlatformServerConfig,
  overrides: PlatformServerCompositionOverrides = {},
): Promise<PlatformServerRuntime> {
  const snapshot = snapshotPlatformServerConfig(config);
  const reportInternalFailure = overrides.reportInternalFailure ?? createStderrInternalFailureReporter();
  const reportServiceFailure = overrides.reportServiceFailure ?? createStderrServiceFailureReporter();
  const writeEngineLine = overrides.writeEngineLine ?? writeToStderr;
  const answerLimitMs = overrides.answerLimitMs ?? defaultAnswerLimitMs;
  switch (snapshot.storageMode) {
    case PlatformStorageMode.Local:
      return await (overrides.createLocalServer ?? ((local) => createLocalPlatformServer(local, overrides.engineHostRuntime, reportInternalFailure, reportServiceFailure, answerLimitMs, overrides.now ?? Date.now, writeEngineLine, overrides.businessKeyRoundEveryMs ?? businessKeyRoundEveryMs, overrides.engineRoundEveryMs ?? engineRoundEveryMs, overrides.messageRoundEveryMs ?? openAskedAfterMs)))(snapshot);
    case PlatformStorageMode.Shared:
      return await (overrides.createSharedServer ?? ((shared) => createSharedPlatformServer(shared, { reportInternalFailure, reportServiceFailure, answerLimitMs, writeEngineLine })))(snapshot);
  }
}

/** Creates the single-node development composition with filesystem and SQLite owners. */
async function createLocalPlatformServer(
  snapshot: ValidatedPlatformServerConfig,
  engineHostRuntime: LocalEngine | undefined,
  reportInternalFailure: InternalFailureReporter,
  reportServiceFailure: ServiceFailureReporter,
  answerLimitMs: number,
  now: () => number,
  writeEngineLine: (line: string) => void,
  keyRoundEveryMs: number,
  engineRoundPauseMs: number,
  messageRoundEveryMs: number,
): Promise<PlatformServerRuntime> {
  const web = snapshot.webAssetDirectory === null ? null : await createStaticAssets(snapshot.webAssetDirectory);
  await mkdir(snapshot.dataDirectory, { recursive: true });

  const requestTime = new RequestTime();
  const { inPersonsTime } = requestTime;
  const engineRuntime = createBpmnEngineGatewayRuntime({
    inPersonsTime,
    maxSourceBytes: snapshot.maxSourceBytes,
    temporalAddress: snapshot.temporalAddress,
    temporalTls: snapshot.temporalTls,
    temporalNamespace: snapshot.temporalNamespace,
    temporalTaskQueue: snapshot.temporalTaskQueue,
    temporalConnectTimeoutMs: snapshot.temporalConnectTimeoutMs,
    earlierPublicationWaitMs: answerLimitMs * earlierPartShare,
    ...engineDeploymentRuntimeOptions(snapshot.engineDeployment),
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.Engine, error),
    reportRefusedCompletion: (refused) => { writeFactLine({ event: "completionRefused", ...refused }); },
    ...(engineHostRuntime === undefined ? {} : { engineHostRuntime }),
  });
  const artifacts = new FileArtifactStore(
    join(snapshot.dataDirectory, "artifacts"),
  );
  const resources: CloseableResource[] = [engineRuntime];
  try {
    requireSoundLocalStores(snapshot.dataDirectory, [
      [LocalStoreFile.Definitions, definitionSqliteStore],
      [LocalStoreFile.ProcessInstances, operateSqliteStore],
      [LocalStoreFile.Work, workSqliteStore],
      [LocalStoreFile.Audit, workAuditSqliteStore],
      [LocalStoreFile.IncidentAudit, incidentAuditSqliteStore],
    ]);
    const open = <Store extends CloseableResource>(file: LocalStoreFile, make: (path: string) => Store): Store => {
      const store = localStore(file, () => make(join(snapshot.dataDirectory, file)));
      resources.push(store);
      return store;
    };
    const repository = open(LocalStoreFile.Definitions, (file) => new SqliteDefinitionRepository(file));
    const presentationRepository = open(LocalStoreFile.Definitions, (file) => new SqliteDefinitionPresentationRepository(file));
    const scheduleRepository = open(LocalStoreFile.Definitions, (file) => new SqliteDefinitionScheduleRepository(file));
    const timerStartRepository = open(LocalStoreFile.Definitions, (file) => new SqliteDefinitionTimerStartRepository(file));
    const publicationRepository = open(LocalStoreFile.Definitions, (file) => new SqliteMessageStartPublicationRepository(file));
    const confirmedRepository = open(LocalStoreFile.Definitions, (file) => new SqliteConfirmedProcessInstanceRepository(file));
    const processInstanceRepository = open(LocalStoreFile.ProcessInstances, (file) => new SqliteProcessInstanceRepository(file));
    const executionPublicationRepository = open(LocalStoreFile.ProcessInstances, (file) => new SqliteExecutionPublicationRepository(file, undefined, now));
    const flowNodeOccurrenceRepository = open(LocalStoreFile.ProcessInstances, (file) => new SqliteFlowNodeOccurrenceRepository(file, executionPublicationRepository, undefined, now, processInstanceRepository));
    const stepStatisticsRepository = open(LocalStoreFile.ProcessInstances, (file) => new SqliteStepStatisticsRepository(file, undefined, processInstanceRepository));
    const enginePopulationRepository = open(LocalStoreFile.ProcessInstances, (file) => new SqliteEnginePopulationRepository(file, now));
    const enginePopulation = new EnginePopulationService({
      repository: enginePopulationRepository,
      engine: engineRuntime.processOperations,
      hasRegisteredVersion: async () => await repository.hasRegisteredVersion(),
      ...enginePopulationLines(snapshot, writeEngineLine),
    });
    const instanceSearchRepository = open(LocalStoreFile.ProcessInstances, (file) => new SqliteInstanceSearchRepository(file, now));
    const instanceReleases = open(LocalStoreFile.ProcessInstances, (file) => new SqliteInstanceReleaseRepository(file, now, undefined, processInstanceRepository));
    const instanceReleaseService = new InstanceReleaseService({ repository: instanceReleases, population: enginePopulation, engine: engineRuntime.processOperations });
    const processInstances = new ProcessInstanceSearchService(
      processInstanceRepository,
      (error) => reportServiceFailure(ServiceFailureFamily.InstanceList, error),
      confirmedRepository,
    );
    const incidents = new IncidentAggregationService({
      repository: processInstanceRepository,
      gateway: engineRuntime.processOperations,
      hasUnrecordedInstances: async () => await instanceSearch.hasUnrecorded(),
      reportUnread: (error) => reportInternalFailure({ route: "incidentList", method: "GET", path: incidentsPath(), error }),
    });
    const incidentActions = open(LocalStoreFile.ProcessInstances, (file) => new SqliteIncidentActionRepository(file));
    const work = open(LocalStoreFile.Work, (file) => new SqliteWorkRepository(file));
    const reportHistoryDamage: HistoryDamageReport = (completeness) => { reportServiceFailure(ServiceFailureFamily.ActionHistory, historyFailure(completeness)); };
    const auditRepository = open(LocalStoreFile.Audit, (file) => new SqliteAuditRepository(file, undefined, reportHistoryDamage));
    const auditSearch = new AuditSearchService(auditRepository);
    const incidentAuditRepository = open(LocalStoreFile.IncidentAudit, (file) => new SqliteIncidentAuditRepository(file, undefined, reportHistoryDamage));
    const incidentAuditSearch = new IncidentAuditSearchService(
      incidentAuditRepository,
    );
    const actors = new RequestActors();
    const authorization = new TaskAuthorizationPolicy(snapshot.operationsGroupId);
    const operationsAuthorization = new OperationsAuthorizationPolicy(
      snapshot.operationsGroupId,
    );
    const executionPublicationReconciliation =
      new ExecutionPublicationReconciliationService({
        registrations: processInstanceRepository,
        publications: executionPublicationRepository,
        gateway: engineRuntime.processExecution,
        reconciliationMs: answerLimitMs * historyShare,
        now,
      });
    const flowNodeOccurrenceReconciliation =
      new FlowNodeOccurrenceReconciliationService({
        publications: flowNodeOccurrenceRepository,
        gateway: engineRuntime.processFlowNodeOccurrences,
        population: enginePopulation,
        reconciliationMs: answerLimitMs * historyShare,
        now,
      });
    const flowNodeMetrics = new FlowNodeMetricsAggregationService({
      definitions: repository,
      statistics: stepStatisticsRepository,
      executions: executionPublicationReconciliation,
      occurrences: flowNodeOccurrenceReconciliation,
      now,
    });
    const workDelivery = new WorkAuditOutboxService(work, auditRepository);
    const auditOutbox = toldDelivery(workDelivery, (error) => reportServiceFailure(ServiceFailureFamily.WorkCompletion, error));
    const incidentDelivery = new IncidentActionAuditOutboxService(incidentActions, incidentAuditRepository);
    const incidentAuditOutbox = toldDelivery(incidentDelivery, (error) => reportServiceFailure(ServiceFailureFamily.IncidentAction, error));
    const isReleased = async (processInstanceId: string) => await instanceReleases.audit(processInstanceId) !== null;
    const incidentMutations = new IncidentMutationService({
      inPersonsTime,
      isReleased,
      reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.IncidentAction, error),
      aggregation: incidents,
      repository: incidentActions,
      gateway: engineRuntime.processOperations,
      outbox: incidentDelivery,
      auditEvents: new IncidentAuditEventFactory({
        generateId: randomUUID,
        now: () => new Date(),
      }),
    });
    const incidentReconciliation = new IncidentActionReconciliationService(
      incidentActions,
      incidentMutations,
    );
    await new ConfirmedProcessInstanceOperateBootstrap({
      repository: confirmedRepository,
      stores: [processInstanceRepository, work],
    }).bootstrap({
      reportFailure: (error) => reportInternalFailure({
        route: "confirmedInstanceBootstrap",
        method: "START",
        path: "/api/v1/process-instances",
        error,
      }),
    });
    await incidentReconciliation.reconcileAll({
      reportFailure: (error) => reportInternalFailure({
        route: "incidentActionRecovery",
        method: "START",
        path: "/api/v1/incident-actions",
        error,
      }),
    });
    const [unsentDirect, unsentMessage] = [new UnsentStarts(), new UnsentStarts()];
    const confirmedInstances = new ConfirmedProcessInstancePublicationService({
      reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.DirectStart, error),
      unsent: unsentDirect,
      repository: confirmedRepository,
      operate: processInstances,
      work,
    });
    const instanceSearch = new InstanceSearchService({
      askSetAside: async (sendBeforeEpochMs) => await instanceReleaseService.askSetAside(sendBeforeEpochMs),
      repository: instanceSearchRepository,
      engine: engineRuntime.processOperations,
      population: enginePopulation,
      recordedInstances: async (ids) => await confirmedRepository.recordedInstances(ids),
      version: async (processId, version) => await storedVersionRegistration(repository, processId, version),
      deployments: new EngineDeploymentVersions({ repository, engine: engineRuntime.processOperations }),
      reportDamaged: (failure) => reportServiceFailure(ServiceFailureFamily.Engine, failure),
      takeUp: takingUp({ operate: processInstanceRepository, work, starts: confirmedInstances, locators: engineRuntime.processWork }),
    });
    const timerStarts = new DefinitionTimerStartService({
      repository: timerStartRepository,
      definitions: repository,
      host: engineRuntime.timerStarts,
      now: Date.now,
      defaultWish: snapshot.timerStartDefault,
      inPersonsTime,
      reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.TimerStart, error),
    });
    const service = new DefinitionDeploymentService(
      announcingRegistrations(engineRuntime.gateway, async () => {
        const found = await enginePopulation.follow();
        if (found !== null && found.failure !== null) reportServiceFailure(ServiceFailureFamily.Engine, found.failure.error);
      }),
      artifacts,
      repository,
      { project: projectHumanTaskCatalog },
      undefined,
      timerStarts,
      (error) => reportServiceFailure(ServiceFailureFamily.Engine, error),
    );
    const reportRegistration = (error: unknown): void => { reportInternalFailure({ route: "definitionRegistrationRecovery", method: "START", path: "/api/v1/definitions", error }); };
    // The search for instances looks for the engine too, but only once the server is composed.
    const { failure: unseen } = await enginePopulation.look();
    if (unseen !== null) reportServiceFailure(ServiceFailureFamily.Engine, unseen.error);
    // Every start, Schedule and publication reconciled below needs its version registered with the engine; one whose
    // version is still pending when this wait ends stays as it is stored.
    await service.reconcileAll({ reportFailure: reportRegistration });
    const startService = new DefinitionStartService(
      engineRuntime.gateway,
      artifacts,
      repository,
      definitionStartProcessInstanceId,
      confirmedInstances,
      timerStarts,
    );
    const presentationService = new DefinitionPresentationService({
      definitions: repository,
      artifacts,
      presentations: presentationRepository,
      adapter: new BpmnAutoLayoutPresentationAdapter(),
      maxSourceBytes: snapshot.maxSourceBytes,
      generationDeadlineMs: presentationGenerationDeadlineMs,
    });
    await startService.reconcileAll({
      reportFailure: (error) => reportInternalFailure({
        route: "directStartRecovery",
        method: "START",
        path: "/api/v1/definitions",
        error,
      }),
    });
    const scheduleService = new DefinitionScheduleService({
      reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.DefinitionSchedule, error),
      artifacts,
      definitions: repository,
      schedules: scheduleRepository,
      host: engineRuntime.scheduleHost,
      identities: {
        hostScheduleId: definitionScheduleHostId,
      },
      now: Date.now,
      confirmedInstances,
      locators: engineRuntime.processWork,
      inPersonsTime,
    });
    await scheduleService.reconcileAll({
      reportFailure: (error) => reportInternalFailure({
        route: "definitionScheduleRecovery",
        method: "START",
        path: "/api/v1/definitions",
        error,
      }),
    });
    const publicationService = new MessageStartPublicationService({
      reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.MessageStart, error),
      artifacts,
      definitions: repository,
      publications: publicationRepository,
      host: engineRuntime.messageStartHost,
      unsent: unsentMessage,
      identities: {
        processInstanceId: messageStartPublicationProcessInstanceId,
        commandId: messageStartPublicationCommandId,
        workflowId: (processInstanceId) => messageStartPublicationWorkflowId(engineRuntime.population, processInstanceId),
      },
      confirmedInstances,
      locators: engineRuntime.processWork,
    });
    await publicationService.reconcileAll({
      reportFailure: (error) => reportInternalFailure({
        route: "messageStartPublicationRecovery",
        method: "START",
        path: "/api/v1/message-start-publications",
        error,
      }),
    });
    const correlatedMessageService = new DefinitionCorrelatedMessageService({
      repository,
      artifacts,
      host: engineRuntime.correlatedMessageHost,
    });
    const operatorFor = (surface: OperationsAuthorizationSurface) => () => {
      const actor = actors.resolveActor();
      return operationsAuthorization.decide(actor, surface) === OperationsAuthorizationDecision.Permitted ? { actorId: actor.id } : null;
    };
    const definitionRoutes = new DefinitionHttpRoutes(
      service,
      startService,
      { maxSourceBytes: snapshot.maxSourceBytes, reportInternalFailure, operator: operatorFor(OperationsAuthorizationSurface.DefinitionDeployment), actorId: () => actors.resolveActor().id },
      presentationService,
    );
    const scheduleRoutes = new DefinitionScheduleHttpRoutes(
      scheduleService,
      service,
      reportInternalFailure,
      operatorFor(OperationsAuthorizationSurface.PlannedStarts),
    );
    const timerStartRoutes = new DefinitionTimerStartHttpRoutes({
      timers: timerStarts,
      operator: operatorFor(OperationsAuthorizationSurface.Timers),
      reportInternalFailure,
    });
    const publicationRoutes = new MessageStartPublicationHttpRoutes(
      publicationService,
      reportInternalFailure,
      () => actors.resolveActor().id,
    );
    const correlatedMessageRoutes = new DefinitionCorrelatedMessageHttpRoutes(
      correlatedMessageService,
      reportInternalFailure,
      operatorFor(OperationsAuthorizationSurface.WaitingInstanceMessages),
    );
    const processInstanceRoutes = new ProcessInstanceHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      search: processInstances,
      reportInternalFailure,
    });
    const executionPublicationRoutes = new ExecutionPublicationHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      reconciliation: executionPublicationReconciliation,
      publications: executionPublicationRepository,
      reportInternalFailure,
    });
    const instanceWaitingStepsRoutes = new InstanceWaitingStepsHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      // The engine is asked about the one instance that somebody looks at.
      read: async (processInstanceId) => await incidents.waitingStepsOf(processInstanceId),
      reportInternalFailure,
    });
    const flowNodeMetricsRoutes = new FlowNodeMetricsHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      aggregation: flowNodeMetrics,
      reportInternalFailure,
    });
    const enginePopulationRoutes = new EnginePopulationHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      population: enginePopulation,
      reportInternalFailure,
    });
    const instanceSearchRoutes = new InstanceSearchHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      search: instanceSearch,
      reportInternalFailure,
    });
    const instanceReleaseRoutes = new InstanceReleaseHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      releases: instanceReleaseService,
      reportDamaged: (failure) => reportServiceFailure(ServiceFailureFamily.InstanceList, failure),
      reportInternalFailure,
    });
    const sentMessageRepository = open(LocalStoreFile.ProcessInstances, (file) => new SqliteSentMessageRepository(file, now));
    const sentSignalRepository = open(LocalStoreFile.ProcessInstances, (file) => new SqliteSentSignalRepository(file, now));
    const sentCommandRoutes = createSentCommandRoutes({
      messages: sentMessageRepository, signals: sentSignalRepository, engine: engineRuntime, actors, authorization: operationsAuthorization, answerLimitMs, reportServiceFailure, reportInternalFailure,
    });
    const historyLossRoutes = new HistoryLossesHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      engine: engineRuntime.processOperations,
      // Without recovery Workers a history is read when somebody opens the instance, so nobody waits for one.
      read: async () => ({ withGap: await flowNodeOccurrenceRepository.listWithGap(), recovery: null }),
      reportDamaged: (failure) => reportServiceFailure(ServiceFailureFamily.InstanceList, failure),
      reportInternalFailure,
    });
    const historyDeletionRoutes = new HistoryDeletionHttpRoutes({ actors, authorization: operationsAuthorization, deletion: null, reportInternalFailure });
    const stoppedInstanceRoutes = new StoppedInstancesHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      read: async (after) => await stepStatisticsRepository.stoppedInstances(after),
      everyInstance: false,
      reportDamaged: (failure) => reportServiceFailure(ServiceFailureFamily.InstanceList, failure),
      reportInternalFailure,
    });
    const failingInstanceRoutes = new FailingInstancesHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      engine: engineRuntime.processOperations,
      find: async (processInstanceId) => {
        const record = await confirmedRepository.get(processInstanceId);
        return record === null ? null : { instance: record.instance, confirmed: record.state === ConfirmedProcessInstanceState.Confirmed };
      },
      reportInternalFailure,
    });
    const reportIncidentTexts = (error: unknown): void => { reportInternalFailure({ route: "incidentList", method: "GET", path: incidentsPath(), error }); };
    const incidentTexts = new IncidentTexts({
      names: new DefinitionStepNameService({ repository, artifacts, reportFailure: reportIncidentTexts }),
      keys: new InstanceBusinessKeys({ reader: processInstanceRepository, callersWithin: instanceCallersWithin, reportFailure: reportIncidentTexts }),
    });
    const incidentRoutes = new IncidentHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      aggregation: {
        currentSnapshot: async (find) => {
          const texts = incidentTexts.forAnswer(find);
          return { value: await texts.addTo(await incidents.currentSnapshot(texts.search)), freshness: null };
        },
        findIncident: async (incidentId) => {
          const value = await incidents.findIncident(incidentId);
          return value === null ? null : { value, freshness: null };
        },
      },
      mutations: incidentMutations,
      audit: incidentAuditSearch,
      outbox: incidentAuditOutbox,
      reportInternalFailure,
    });
    const workService = new WorkService({
      repository: work,
      gateway: engineRuntime.processWork,
      ends: {
        // Operate closes a registration only when the engine told the end, when the end is retained or when an operator released the instance.
        hasKnownEnd: async (processInstanceId) =>
          (await processInstanceRepository.getRegistration(processInstanceId))?.observation === "closed",
      },
      actors,
      authorization,
      operationsAuthorization,
      limits: {
        maxProcesses: snapshot.maxWorkProcesses,
        shownTasks: snapshot.maxWorkTasks,
        countedTasks: currentListSizes.countedTasks,
      },
      catalogs: {
        readHumanTaskCatalog: ({ processId, version }) =>
          repository.getHumanTaskCatalog({ processId, version }),
        readCalledDefinition: async (hosting, called) => await readCalledDefinition(repository, hosting, called),
      },
      hasUnrecordedInstances: async () => await instanceSearch.hasUnrecorded(),
      reportUnread: (error) => reportInternalFailure({ route: "workTaskList", method: "GET", path: workTasksPath(), error }),
    });
    const definitionTasks = new DefinitionUserTaskService({
      repository, artifacts, host: engineRuntime.userTasks,
      reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.WorkCompletion, error),
    });
    const workDetails = new WorkTaskDetailService({
      work: workService,
      gateway: engineRuntime.processWork,
      emptyCompletion: emptyCompletion({
        userTask: async (definition, elementId) => await definitionTasks.userTask(definition, elementId),
        gateway: engineRuntime.processWork,
        catalogs: { readCalledDefinition: async (hosting, called) => await readCalledDefinition(repository, hosting, called) },
      }),
    });
    const workMutations = new WorkMutationService({
      inPersonsTime,
      work: workService,
      details: workDetails,
      actors,
      operationsAuthorization,
      repository: work,
      isReleased,
      gateway: engineRuntime.processWork,
      outbox: workDelivery,
      auditEvents: new AuditEventFactory({
        generateId: randomUUID,
        now: () => new Date(),
      }),
      reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.WorkCompletion, error),
    });
    await new WorkCompletionReconciliationService({
      repository: work,
      mutations: workMutations,
      reportFailure: (error) => reportInternalFailure({
        route: "workCompletionRecovery",
        method: "START",
        path: "/api/v1/work-task-completions",
        error,
      }),
    }).reconcileAll();
    const workAudit = new WorkAuditService({
      actors,
      authorization,
      outbox: auditOutbox,
      audit: auditSearch,
    });
    const operatorAuditRoutes = new OperatorAuditExportHttpRoutes({
      actors,
      authorization: operationsAuthorization,
      registrations: {
        getConfirmed: async (processInstanceId) => {
          const record = await confirmedRepository.get(processInstanceId);
          return record?.state === ConfirmedProcessInstanceState.Confirmed
            ? record.instance
            : null;
        },
      },
      exports: new OperatorAuditExportService({
        workOutbox: auditOutbox,
        incidentOutbox: incidentAuditOutbox,
        workAudit: auditRepository,
        incidentAudit: incidentAuditRepository,
        releases: instanceReleases,
      }),
      reportInternalFailure,
    });
    const taskKeys = new TaskBusinessKeys({
      reader: processInstanceRepository,
      callersWithin: instanceCallersWithin,
      reportFailure: (error) => reportInternalFailure({ route: "workTaskList", method: "GET", path: workTasksPath(), error }),
    });
    const workRoutes = new WorkHttpRoutes({
      tasks: {
        listTasks: async (page) => ({
          value: await taskKeys.addTo(await workService.listTasks(taskKeys.questionOf(page, WorkTaskList.Inbox)), page.find),
          freshness: null,
        }),
        listClaimedTasks: async (page) => ({
          value: await taskKeys.addTo(await workService.listTasks(taskKeys.questionOf(page, WorkTaskList.Claimed)), page.find, true),
          freshness: null,
        }),
        getTaskDetail: (taskId) => workDetails.getTaskDetail(taskId),
        claimTask: (taskId, request) =>
          workMutations.claimTask(taskId, request),
        releaseTask: (taskId, request) =>
          workMutations.releaseTask(taskId, request),
        freeTask: (actionId, request) =>
          workMutations.freeTask(actionId, request),
        completeTask: (actionId, request) =>
          workMutations.completeTask(actionId, request),
      },
      audit: workAudit,
      hasUnrecordedInstances: async () => await instanceSearch.hasUnrecorded(),
      reportInternalFailure,
    });
    const signIn = createSingleUserSignIn({ id: snapshot.fakeActorId, groups: [...snapshot.fakeActorGroups] });
    const server = createPlatformHttpServerFromValidatedOrigin({
      publicOrigin: snapshot.publicOrigin,
      reportInternalFailure,
      reportUnreadable: (error) => reportServiceFailure(ServiceFailureFamily.UnreadableRequest, error),
      answerLimitMs,
      requestTime,
      unanswered: unansweredDefinitionRequest,
      webBuild: web?.webBuild ?? null,
      openRoutes: [
        createReadinessRoute(async () => await repository.hasRegisteredVersion(), (error) => reportServiceFailure(ServiceFailureFamily.Readiness, error)),
        ...(web === null ? [] : [web.route]),
      ],
      personal: { signIn, actors, routes: [
        createMeRoute({ actors, authorization: operationsAuthorization, signIn: signIn.told }),
        (request) => operatorAuditRoutes.handle(request),
        (request) => incidentRoutes.handle(request),
        (request) => failingInstanceRoutes.handle(request),
        (request) => historyLossRoutes.handle(request),
        (request) => historyDeletionRoutes.handle(request),
        (request) => stoppedInstanceRoutes.handle(request),
        (request) => enginePopulationRoutes.handle(request),
        (request) => instanceSearchRoutes.handle(request),
        (request) => instanceReleaseRoutes.handle(request),
        (request) => workRoutes.handle(request),
        (request) => executionPublicationRoutes.handle(request),
        (request) => instanceWaitingStepsRoutes.handle(request),
        (request) => flowNodeMetricsRoutes.handle(request),
        (request) => processInstanceRoutes.handle(request),
        (request) => publicationRoutes.handle(request),
        (request) => correlatedMessageRoutes.handle(request),
        (request) => sentCommandRoutes.handle(request),
        (request) => scheduleRoutes.handle(request),
        (request) => timerStartRoutes.handle(request),
        (request) => definitionRoutes.handle(request),
      ] },
    });
    resources.push(startInstanceSearch(instanceSearch, (error) => reportServiceFailure(ServiceFailureFamily.Engine, error)));
    resources.push(startRegistrationRounds({
      service, direct: { unsent: unsentDirect, service: startService }, message: { unsent: unsentMessage, service: publicationService },
      reportFailure: reportRegistration, pauseMs: engineRoundPauseMs,
    }));
    const businessKeys = new BusinessKeyCollector({
      repository: processInstanceRepository,
      gateway: engineRuntime.processFlowNodeOccurrences,
      source: async (sha256) => await artifacts.get(sha256),
      reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.Engine, error),
    });
    resources.push(startRounds(async (closing) => { await businessKeys.round(closing); }, keyRoundEveryMs, (error) => reportServiceFailure(ServiceFailureFamily.Engine, error)));
    const retention = new EngineRetention(engineRuntime.processOperations);
    // Each in rounds of its own, so that neither kind waits for the other.
    for (const [recovery, family] of [
      [new SentMessageRecovery({ repository: sentMessageRepository, sender: engineRuntime.messages, retention }), ServiceFailureFamily.SentMessage],
      [new SentSignalRecovery({ repository: sentSignalRepository, sender: engineRuntime.signals, retention }), ServiceFailureFamily.SentSignal],
    ] as const) {
      resources.push(startRounds(async (closing) => {
        for (let again = true; again && !closing();) {
          const step = await recovery.step(Date.now() + messageStepMs);
          if (step.failure !== null) reportServiceFailure(family, step.failure.error);
          again = step.again;
        }
      }, messageRoundEveryMs, (error) => reportServiceFailure(family, error)));
    }
    resources.push(startTimerRounds({
      timers: timerStarts,
      due: timerStartRepository,
      reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.TimerStart, error),
    }));
    return new NodePlatformServerRuntime(
      server,
      resources,
      snapshot,
    );
  } catch (error: unknown) {
    return await closeAfterFailure(error, () => closeResources(resources));
  }
}

/** The delivery of `outbox` ahead of a look at the history, which tells `report` of an event that cannot be read: the look answers it in words of its own. */
function toldDelivery(outbox: Readonly<{ reconcileAll(): Promise<void> }>, report: (failure: unknown) => void): Readonly<{ reconcileAll(): Promise<void> }> {
  return {
    reconcileAll: async () => {
      try {
        await outbox.reconcileAll();
      } catch (error: unknown) {
        if (isUnreadableAuditEvent(error)) report(error);
        throw error;
      }
    },
  };
}
