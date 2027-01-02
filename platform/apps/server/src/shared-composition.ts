import { randomUUID } from "node:crypto";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import {
  AuditEventFactory,
  AuditSearchService,
  IncidentAuditEventFactory,
  IncidentAuditSearchService,
  PostgresqlAuditRepository,
  PostgresqlIncidentAuditRepository,
  readActionHistoryCheck,
  historyFailure,
} from "@bpmn-lean/platform-audit";
import type { HistoryDamageReport } from "@bpmn-lean/platform-audit";
import {
  BpmnAutoLayoutPresentationAdapter,
  projectHumanTaskCatalog,
} from "@bpmn-lean/platform-bpmn-definition-projection";
import { InstanceDeletedError, currentListSizes, incidentsPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import type { InPersonsTime, InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import {
  announcingRegistrations,
  ConfirmedProcessInstancePublicationService,
  ConfirmedProcessInstanceState,
  DefinitionCorrelatedMessageHttpRoutes,
  unansweredDefinitionRequest,
  DefinitionCorrelatedMessageService,
  DefinitionDeploymentService,
  DefinitionHttpRoutes,
  DefinitionPresentationService,
  DefinitionScheduleHttpRoutes,
  DefinitionScheduleService,
  DefinitionStartService,
  DefinitionStepNameService,
  DefinitionTimerStartHttpRoutes,
  DefinitionTimerStartService,
  DefinitionUserTaskService,
  MessageStartPublicationHttpRoutes,
  MessageStartPublicationService,
  PostgresqlConfirmedProcessInstanceRepository,
  PostgresqlDefinitionPresentationRepository,
  PostgresqlDefinitionRepository,
  PostgresqlDefinitionScheduleRepository,
  PostgresqlDefinitionTimerStartRepository,
  PostgresqlMessageStartPublicationRepository,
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
  instanceCallersOf,
  instanceCallersWithin,
  messageStartPublicationProcessInstanceId,
  messageStartPublicationWorkflowId,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  BpmnEngineGatewayRuntime,
} from "@bpmn-lean/platform-engine-gateway";
import { writeFactLine, writeToStderr } from "@bpmn-lean/platform-failure-log";
import {
  OperationsAuthorizationDecision,
  OperationsAuthorizationPolicy,
  OperationsAuthorizationSurface,
  RequestActors,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver } from "@bpmn-lean/platform-identity-policy";
import {
  ExecutionPublicationHttpRoutes,
  FlowNodeMetricsHttpRoutes,
  IncidentActionAuditOutboxService,
  EnginePopulationHttpRoutes,
  EnginePopulationService,
  InstanceSearchHttpRoutes,
  InstanceReleaseHttpRoutes,
  InstanceReleaseService,
  InstanceSearchService,
  InstanceWithoutRecord,
  enginePopulationLines,
  FailingInstancesHttpRoutes,
  HistoryDeletionHttpRoutes,
  HistoryDeletionService,
  HistoryLossesHttpRoutes,
  InstanceWaitingStepsHttpRoutes,
  StoppedInstancesHttpRoutes,
  IncidentHttpRoutes,
  IncidentTexts,
  IncidentMutationDeliveryMode,
  IncidentMutationService,
  OperatorAuditExportHttpRoutes,
  OperatorAuditExportService,
  PostgresqlEnginePopulationRepository,
  PostgresqlHistoryDeletionRepository,
  PostgresqlInstanceReleaseRepository,
  PostgresqlSentMessageRepository,
  PostgresqlSentSignalRepository,
  PostgresqlInstanceSearchRepository,
  PostgresqlExecutionProjectionReader,
  flowNodeMetricsAnswer,
  readPostgresqlHistoryLosses,
  readPostgresqlStoppedInstances,
  PostgresqlFlowNodeMetricsReader,
  PostgresqlIncidentActionRepository,
  PostgresqlIncidentLookup,
  PostgresqlIncidentMutationAggregation,
  PostgresqlIncidentSnapshotReader,
  PostgresqlIncidentSnapshotService,
  PostgresqlProcessInstanceRepository,
  PostgresqlReadingWishes,
  ProcessInstanceHttpRoutes,
  ProcessInstanceSearchService,
} from "@bpmn-lean/platform-operate";
import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  ExactCurrentWorkTaskReader,
  PostgresqlWorkRepository,
  PostgresqlWorkTaskCandidates,
  PostgresqlWorkTaskList,
  PostgresqlWorkTaskLookup,
  InstanceBusinessKeys,
  WorkAuditService,
  WorkHttpRoutes,
  WorkMutationService,
  WorkTaskList,
  WorkTaskDetailService,
  emptyCompletion,
} from "@bpmn-lean/platform-work";
import type { WorkTaskPageRequest } from "@bpmn-lean/platform-work";

import type {
  ValidatedPlatformServerConfig,
} from "./config.js";
import {
  defaultAnswerLimitMs,
  createPlatformHttpServerFromValidatedOrigin,
} from "./http-adapter.js";
import { PlatformConfigurationError } from "./configuration-error.js";
import {
  createStderrInternalFailureReporter,
} from "./internal-failure-stderr-reporter.js";
import {
  ServiceFailureFamily,
  createStderrServiceFailureReporter,
} from "./service-failure-reporter.js";
import type { ServiceFailureReporter } from "./service-failure-reporter.js";
import { createMeRoute } from "./me-route.js";
import { createReadinessRoute } from "./readiness-route.js";
import { createSentCommandRoutes } from "./sent-commands.js";
import { RequestTime } from "./request-time.js";
import { createGatewaySignIn, createSingleUserSignIn } from "./sign-in.js";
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
  checkSharedPlatformServerReadiness,
} from "./shared-readiness.js";
import type {
  SharedPlatformServerReadinessOptions,
} from "./shared-readiness.js";
import {
  createStaticAssets,
} from "./static-assets.js";
import type { StaticAssets } from "./static-assets.js";

const presentationGenerationDeadlineMs = 1_000;
const maximumIncidentsPerProcess = 1_000;

const backgroundAuditDelivery = Object.freeze({
  reconcileAll: async (): Promise<void> => undefined,
});

export type SharedPlatformServerCompositionOverrides = Readonly<{
  createPostgresqlRuntime?: (
    config: ValidatedPlatformServerConfig,
  ) => PostgresqlRuntime;
  createEngineRuntime?: (
    config: ValidatedPlatformServerConfig,
    reportServiceFailure: ServiceFailureReporter,
    inPersonsTime: InPersonsTime,
  ) => BpmnEngineGatewayRuntime;
  checkReadiness?: (
    options: SharedPlatformServerReadinessOptions,
  ) => Promise<void>;
  /** Where every HTTP boundary reports an unexpected failure; one JSON line on stderr when absent. */
  reportInternalFailure?: InternalFailureReporter;
  /** Told what a service answered for although the engine failed it; a bounded number of JSON lines on stderr when absent. */
  reportServiceFailure?: ServiceFailureReporter;
  /** Takes the line that names an engine the store came to belong to; stderr when absent. */
  writeEngineLine?: (line: string) => void;
  /** How long a request may wait for its answer (`defaultAnswerLimitMs`). */
  answerLimitMs?: number;
}>;

/**
 * How long one reading of the open incidents serves all who look. A page looks every 5 seconds, and checking 10,000 stored
 * ones takes the one thread about 0.6 s (measured on 2026-12-29), so without it nine open pages would keep it busy for good. A page that
 * gets an earlier reading learns what is new only when it looks again, up to 30 seconds later, so a quick reading is shared for ten times
 * as long as it took only: readings fill a tenth of the time at most until they take 0.2 s.
 */
const incidentsSharedForMs = (tookMs: number): number => Math.min(2_000, 10 * tookMs);

/**
 * How long one reading of what the list of tasks tells beside its tasks serves all who look: how old it is and which instances it lacks. The tasks
 * themselves, and what was done since they were read, are of each look's own moment.
 */
const besideTasksSharedForMs = 5_000;

/** So long a server waits at most for what the list of tasks tells beside its tasks before it accepts people. Without an answer by then it accepts them, and the first ones wait for it. */
const preparedForMs = 3_000;

/**
 * How many connections to the database one server has. Open pages ask again and again by themselves, so where the database gets slow they would soon have all of them, and
 * a claim would be refused for want of one. So six looks are read at the same time, beside them two readings that one look makes for everybody, and eight
 * always stay with what people do. A look waits five seconds for a connection, as anything else does. The six are calculated and not measured.
 */
export const databaseConnections = { maxConnections: 16, readingPlaces: { looks: 6, sharedReadings: 2 } } as const;

/** How long one answer of Temporal's list about the instances without a record serves all who ask. */
const listedInstancesSharedForMs = 2_000;

/**
 * How long one answer of the engine about what fails again and again serves all who ask. It takes three questions to Temporal's list, and each
 * open page of the incidents or of an instance asks every 30 seconds, while a frontend takes 10 such questions a second for a Namespace.
 */
const failingInstancesSharedForMs = 10_000;

/** Creates one PostgreSQL-only API replica with no startup reconciliation or fleet query. */
export async function createSharedPlatformServer(
  config: ValidatedPlatformServerConfig,
  overrides: SharedPlatformServerCompositionOverrides = {},
): Promise<PlatformServerRuntime> {
  if (config.postgresqlRuntimeUrl === null || config.projectionMaxAgeMs === null) {
    throw new PlatformConfigurationError("shared platform server requires PostgreSQL and freshness configuration");
  }
  const web = config.webAssetDirectory === null ? null : await createStaticAssets(config.webAssetDirectory);
  const createDatabase = overrides.createPostgresqlRuntime ?? createDatabaseRuntime;
  const database = createDatabase(config);
  const reportServiceFailure = overrides.reportServiceFailure ?? createStderrServiceFailureReporter();
  const requestTime = new RequestTime();
  let engine: BpmnEngineGatewayRuntime | null = null;
  try {
    engine = (overrides.createEngineRuntime ?? createEngineGatewayRuntime)(config, reportServiceFailure, requestTime.inPersonsTime);
    await (overrides.checkReadiness ?? checkSharedPlatformServerReadiness)({
      runtime: database,
      engineRuntime: engine,
    });
    return composeSharedPlatformServer(
      config,
      web,
      database,
      engine,
      config.projectionMaxAgeMs,
      overrides.reportInternalFailure ?? createStderrInternalFailureReporter(),
      reportServiceFailure,
      overrides.answerLimitMs ?? defaultAnswerLimitMs,
      requestTime,
      overrides.writeEngineLine ?? writeToStderr,
    );
  } catch (error: unknown) {
    return await closeAfterFailure(error, () => closeResources(engine === null ? [database] : [database, engine]));
  }
}

function composeSharedPlatformServer(
  config: ValidatedPlatformServerConfig,
  web: StaticAssets | null,
  database: PostgresqlRuntime,
  engine: BpmnEngineGatewayRuntime,
  projectionMaxAgeMs: number,
  reportInternalFailure: InternalFailureReporter,
  reportServiceFailure: ServiceFailureReporter,
  answerLimitMs: number,
  requestTime: RequestTime,
  writeEngineLine: (line: string) => void,
): PlatformServerRuntime {
  const artifacts = new PostgresqlExactArtifactStore(database);
  const definitions = new PostgresqlDefinitionRepository(database);
  const presentations = new PostgresqlDefinitionPresentationRepository(database);
  const schedules = new PostgresqlDefinitionScheduleRepository(database);
  const messageStarts = new PostgresqlMessageStartPublicationRepository(database);
  const confirmed = new PostgresqlConfirmedProcessInstanceRepository(database);
  const processRepository = new PostgresqlProcessInstanceRepository(database);
  const processInstances = new ProcessInstanceSearchService(
    processRepository, (error) => reportServiceFailure(ServiceFailureFamily.InstanceList, error), confirmed,
  );
  const incidentActions = new PostgresqlIncidentActionRepository(database);
  const workRepository = new PostgresqlWorkRepository(database);
  const reportHistoryDamage: HistoryDamageReport = (completeness) => { reportServiceFailure(ServiceFailureFamily.ActionHistory, historyFailure(completeness)); };
  const workAuditRepository = new PostgresqlAuditRepository(database, undefined, reportHistoryDamage);
  const incidentAuditRepository = new PostgresqlIncidentAuditRepository(database, undefined, reportHistoryDamage);
  const readingWishes = new PostgresqlReadingWishes({
    runtime: database,
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.ReadingWish, error),
  });
  const actors = new RequestActors();
  const taskAuthorization = new TaskAuthorizationPolicy(config.operationsGroupId);
  const operationsAuthorization = new OperationsAuthorizationPolicy(
    config.operationsGroupId,
  );
  const confirmedInstances = new ConfirmedProcessInstancePublicationService({
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.DirectStart, error),
    repository: confirmed,
    operate: processInstances,
    work: workRepository,
  });

  const enginePopulation = new EnginePopulationService({
    repository: new PostgresqlEnginePopulationRepository(database),
    engine: engine.processOperations,
    hasRegisteredVersion: async () => await definitions.hasRegisteredVersion(),
    ...enginePopulationLines(config, writeEngineLine),
  });
  const timerStarts = new DefinitionTimerStartService({
    repository: new PostgresqlDefinitionTimerStartRepository(database),
    definitions,
    host: engine.timerStarts,
    now: Date.now,
    defaultWish: config.timerStartDefault,
    inPersonsTime: requestTime.inPersonsTime,
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.TimerStart, error),
  });
  const definitionService = new DefinitionDeploymentService(
    announcingRegistrations(engine.gateway, async () => {
      const found = await enginePopulation.follow();
      if (found !== null && found.failure !== null) reportServiceFailure(ServiceFailureFamily.Engine, found.failure.error);
    }),
    artifacts,
    definitions,
    { project: projectHumanTaskCatalog },
    undefined,
    timerStarts,
    (error) => reportServiceFailure(ServiceFailureFamily.Engine, error),
  );
  const startService = new DefinitionStartService(
    engine.gateway,
    artifacts,
    definitions,
    definitionStartProcessInstanceId,
    confirmedInstances,
    timerStarts,
  );
  const presentationService = new DefinitionPresentationService({
    definitions,
    artifacts,
    presentations,
    adapter: new BpmnAutoLayoutPresentationAdapter(),
    maxSourceBytes: config.maxSourceBytes,
    generationDeadlineMs: presentationGenerationDeadlineMs,
  });
  const scheduleService = new DefinitionScheduleService({
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.DefinitionSchedule, error),
    artifacts,
    definitions,
    schedules,
    host: engine.scheduleHost,
    identities: {
      hostScheduleId: definitionScheduleHostId,
    },
    now: Date.now,
    confirmedInstances,
    locators: engine.processWork,
    inPersonsTime: requestTime.inPersonsTime,
  });
  const messageStartService = new MessageStartPublicationService({
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.MessageStart, error),
    artifacts,
    definitions,
    publications: messageStarts,
    host: engine.messageStartHost,
    identities: {
      processInstanceId: messageStartPublicationProcessInstanceId,
      commandId: messageStartPublicationCommandId,
      workflowId: (processInstanceId) => messageStartPublicationWorkflowId(engine.population, processInstanceId),
    },
    confirmedInstances,
    locators: engine.processWork,
  });
  const correlatedMessageService = new DefinitionCorrelatedMessageService({
    repository: definitions,
    artifacts,
    host: engine.correlatedMessageHost,
  });

  // The recovery Workers search and take up; a server only tells.
  const instanceSearch = new InstanceSearchService({
    repository: new PostgresqlInstanceSearchRepository(database),
    engine: engine.processOperations,
    population: enginePopulation,
    recordedInstances: async (ids) => await confirmed.recordedInstances(ids),
    version: async (processId, version) => await storedVersionRegistration(definitions, processId, version),
    deployments: new EngineDeploymentVersions({ repository: definitions, engine: engine.processOperations }),
    reportDamaged: (failure) => reportServiceFailure(ServiceFailureFamily.Engine, failure),
    takeUp: async () => { throw new TypeError("a server takes up no instance"); },
  });

  const incidentReader = new PostgresqlIncidentSnapshotReader({
    runtime: database,
    maxAgeMs: projectionMaxAgeMs,
    maxIncidentsPerProcess: maximumIncidentsPerProcess,
    shownEntries: currentListSizes.shownEntries,
    sharedForMs: incidentsSharedForMs,
    reportUnread: (error) => reportInternalFailure({ route: "incidentList", method: "GET", path: incidentsPath(), error }),
  });
  const incidentSnapshot = new PostgresqlIncidentSnapshotService(incidentReader);
  const incidentOutbox = new IncidentActionAuditOutboxService(
    incidentActions,
    incidentAuditRepository,
  );
  const refuseDeleted = async (processInstanceId: string): Promise<void> => {
    const deletion = (await confirmed.get(processInstanceId))?.deletion;
    if (deletion !== undefined) throw new InstanceDeletedError(processInstanceId, deletion);
  };
  const withoutRecord = new InstanceWithoutRecord({ engine: engine.processOperations, population: enginePopulation, refuseDeleted, sharedForMs: listedInstancesSharedForMs });
  const releases = new PostgresqlInstanceReleaseRepository(database);
  const isReleased = async (processInstanceId: string) => await releases.audit(processInstanceId) !== null;
  const incidentAggregation = new PostgresqlIncidentMutationAggregation({
    lookup: new PostgresqlIncidentLookup({ runtime: database, maxAgeMs: projectionMaxAgeMs }),
    repository: processRepository,
    gateway: engine.processOperations,
    maxAgeMs: projectionMaxAgeMs,
    callersOf: instanceCallersOf,
    withoutRecord: async (processInstanceId) => await withoutRecord.ask(processInstanceId),
  });
  const incidentMutations = new IncidentMutationService({
    isReleased, refuseDeleted,
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.IncidentAction, error),
    aggregation: incidentAggregation,
    repository: incidentActions,
    recovery: incidentActions,
    gateway: engine.processOperations,
    outbox: incidentOutbox,
    auditEvents: new IncidentAuditEventFactory({
      generateId: randomUUID,
      now: () => new Date(),
    }),
    deliveryMode: IncidentMutationDeliveryMode.BackgroundRecovery,
  });

  const reportTaskList = (error: unknown): void => { reportInternalFailure({ route: "workTaskList", method: "GET", path: workTasksPath(), error }); };
  const workTasks = new PostgresqlWorkTaskList({
    runtime: database,
    maxAgeMs: projectionMaxAgeMs,
    sharedForMs: besideTasksSharedForMs,
    shownTasks: config.maxWorkTasks,
    countedTasks: currentListSizes.countedTasks,
    businessKeys: new InstanceBusinessKeys({ reader: processRepository, callersWithin: instanceCallersWithin, reportFailure: reportTaskList }),
    reportUnread: reportTaskList,
    actors,
    authorization: taskAuthorization,
    operationsAuthorization,
  });
  const exactWork = new ExactCurrentWorkTaskReader({
    candidates: new PostgresqlWorkTaskCandidates({
      lookup: new PostgresqlWorkTaskLookup(database),
      registrations: workRepository,
      callersOf: instanceCallersOf,
      withoutRecord: async (processInstanceId) => await withoutRecord.ask(processInstanceId),
    }),
    gateway: engine.processWork,
    actors,
    authorization: taskAuthorization,
    catalogs: {
      readHumanTaskCatalog: async (reference) =>
        await definitions.getHumanTaskCatalog(reference),
      readCalledDefinition: async (hosting, called) => await readCalledDefinition(definitions, hosting, called),
    },
  });
  const definitionTasks = new DefinitionUserTaskService({
    repository: definitions, artifacts, host: engine.userTasks,
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.WorkCompletion, error),
  });
  const workDetails = new WorkTaskDetailService({
    work: exactWork,
    gateway: engine.processWork,
    emptyCompletion: emptyCompletion({
      userTask: async (definition, elementId) => await definitionTasks.userTask(definition, elementId),
      gateway: engine.processWork,
      catalogs: { readCalledDefinition: async (hosting, called) => await readCalledDefinition(definitions, hosting, called) },
    }),
  });
  const workMutations = new WorkMutationService({
    inPersonsTime: requestTime.inPersonsTime,
    work: exactWork,
    details: workDetails,
    actors,
    operationsAuthorization,
    repository: workRepository,
    isReleased, refuseDeleted,
    gateway: engine.processWork,
    outbox: backgroundAuditDelivery,
    auditEvents: new AuditEventFactory({
      generateId: randomUUID,
      now: () => new Date(),
    }),
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.WorkCompletion, error),
  });

  const reportIncidentTexts = (error: unknown): void => { reportInternalFailure({ route: "incidentList", method: "GET", path: incidentsPath(), error }); };
  const routes = createSharedRoutes({
    config,
    projectionMaxAgeMs,
    database,
    actors,
    taskAuthorization,
    operationsAuthorization,
    definitions,
    confirmed,
    workRepository,
    workAuditRepository,
    incidentAuditRepository,
    definitionService,
    timerStarts,
    enginePopulation,
    startService,
    presentationService,
    scheduleService,
    messageStartService,
    correlatedMessageService,
    sentCommandRoutes: createSentCommandRoutes({
      messages: new PostgresqlSentMessageRepository(database), signals: new PostgresqlSentSignalRepository(database), engine, actors, authorization: operationsAuthorization, answerLimitMs, reportServiceFailure, reportInternalFailure,
    }),
    processInstances,
    processRepository,
    incidentReader,
    incidentSnapshot,
    incidentAggregation,
    incidentMutations,
    instanceSearch,
    processOperations: engine.processOperations,
    workTasks,
    workDetails,
    workMutations,
    readingWishes,
    refuseDeleted,
    stepNames: new DefinitionStepNameService({ repository: definitions, artifacts, reportFailure: reportIncidentTexts }),
    reportIncidentTexts,
    reportServiceFailure,
    reportInternalFailure,
  });
  const signIn = config.gateway === null
    ? createSingleUserSignIn({ id: config.fakeActorId, groups: [...config.fakeActorGroups] })
    : createGatewaySignIn({
      settings: config.gateway, publicOrigin: config.publicOrigin,
      reportRefused: (error) => reportServiceFailure(ServiceFailureFamily.SignIn, error),
    });
  const server = createPlatformHttpServerFromValidatedOrigin({
    publicOrigin: config.publicOrigin,
    openRoutes: [
      createReadinessRoute(async () => await definitions.hasRegisteredVersion(), (error) => reportServiceFailure(ServiceFailureFamily.Readiness, error)),
      ...(web === null ? [] : [web.route]),
    ],
    personal: { signIn, actors, routes: [createMeRoute({ actors, authorization: operationsAuthorization, signIn: signIn.told }), ...routes] },
    reportInternalFailure,
    reportUnreadable: (error) => reportServiceFailure(ServiceFailureFamily.UnreadableRequest, error),
    answerLimitMs,
    requestTime,
    unanswered: unansweredDefinitionRequest,
    webBuild: web?.webBuild ?? null,
  });
  // What is still counted beside the looks ends before its connections do.
  const resources: CloseableResource[] = [database, engine, readingWishes, { close: async () => { await workTasks.settled(); } }];
  return new NodePlatformServerRuntime(server, resources, config, async () => { await workTasks.prepare(preparedForMs); });
}

type SharedRouteDependencies = Readonly<Record<string, unknown>> & Readonly<{
  config: ValidatedPlatformServerConfig;
  projectionMaxAgeMs: number;
  database: PostgresqlRuntime;
  actors: ActorResolver;
  taskAuthorization: TaskAuthorizationPolicy;
  operationsAuthorization: OperationsAuthorizationPolicy;
  definitions: PostgresqlDefinitionRepository;
  confirmed: PostgresqlConfirmedProcessInstanceRepository;
  workRepository: PostgresqlWorkRepository;
  workAuditRepository: PostgresqlAuditRepository;
  incidentAuditRepository: PostgresqlIncidentAuditRepository;
  definitionService: DefinitionDeploymentService;
  timerStarts: DefinitionTimerStartService;
  enginePopulation: EnginePopulationService;
  startService: DefinitionStartService;
  presentationService: DefinitionPresentationService;
  scheduleService: DefinitionScheduleService;
  messageStartService: MessageStartPublicationService;
  correlatedMessageService: DefinitionCorrelatedMessageService;
  sentCommandRoutes: ReturnType<typeof createSentCommandRoutes>;
  processInstances: ProcessInstanceSearchService;
  processRepository: PostgresqlProcessInstanceRepository;
  stepNames: DefinitionStepNameService;
  reportIncidentTexts(error: unknown): void;
  incidentReader: PostgresqlIncidentSnapshotReader;
  incidentSnapshot: PostgresqlIncidentSnapshotService;
  incidentAggregation: PostgresqlIncidentMutationAggregation;
  incidentMutations: IncidentMutationService;
  instanceSearch: InstanceSearchService;
  processOperations: BpmnEngineGatewayRuntime["processOperations"];
  workTasks: PostgresqlWorkTaskList;
  workDetails: WorkTaskDetailService;
  workMutations: WorkMutationService;
  readingWishes: PostgresqlReadingWishes;
  refuseDeleted(processInstanceId: string): Promise<void>;
  reportServiceFailure: ServiceFailureReporter;
  reportInternalFailure: InternalFailureReporter;
}>;

function createSharedRoutes(dependencies: SharedRouteDependencies) {
  const {
    config,
    projectionMaxAgeMs,
    database,
    actors,
    taskAuthorization,
    operationsAuthorization,
    definitions,
    confirmed,
    workRepository,
    workAuditRepository,
    incidentAuditRepository,
    reportInternalFailure,
  } = dependencies;
  const operatorFor = (surface: OperationsAuthorizationSurface) => () => {
    const actor = actors.resolveActor();
    return operationsAuthorization.decide(actor, surface) === OperationsAuthorizationDecision.Permitted ? { actorId: actor.id } : null;
  };
  const definitionRoutes = new DefinitionHttpRoutes(
    dependencies.definitionService,
    dependencies.startService,
    { maxSourceBytes: config.maxSourceBytes, reportInternalFailure, operator: operatorFor(OperationsAuthorizationSurface.DefinitionDeployment), actorId: () => dependencies.actors.resolveActor().id },
    dependencies.presentationService,
  );
  const scheduleRoutes = new DefinitionScheduleHttpRoutes(
    dependencies.scheduleService,
    dependencies.definitionService,
    reportInternalFailure,
    operatorFor(OperationsAuthorizationSurface.PlannedStarts),
  );
  const timerStartRoutes = new DefinitionTimerStartHttpRoutes({
    timers: dependencies.timerStarts,
    operator: operatorFor(OperationsAuthorizationSurface.Timers),
    reportInternalFailure,
  });
  const messageStartRoutes = new MessageStartPublicationHttpRoutes(
    dependencies.messageStartService,
    reportInternalFailure,
    () => dependencies.actors.resolveActor().id,
  );
  const correlatedMessageRoutes = new DefinitionCorrelatedMessageHttpRoutes(
    dependencies.correlatedMessageService,
    reportInternalFailure,
    operatorFor(OperationsAuthorizationSurface.WaitingInstanceMessages),
  );
  const processRoutes = new ProcessInstanceHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    search: dependencies.processInstances,
    reportInternalFailure,
  });
  const executionRoutes = new ExecutionPublicationHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    projectedReads: new PostgresqlExecutionProjectionReader({
      runtime: database,
      maxAgeMs: projectionMaxAgeMs,
      wishes: dependencies.readingWishes,
      refuseDeleted: dependencies.refuseDeleted,
    }),
    reportInternalFailure,
  });
  const instanceWaitingStepsRoutes = new InstanceWaitingStepsHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    read: async (processInstanceId) => {
      const told = await dependencies.incidentReader.waitingStepsOf(processInstanceId);
      if (told === null) await dependencies.refuseDeleted(processInstanceId);
      return told;
    },
    reportInternalFailure,
  });
  const metricsReader = new PostgresqlFlowNodeMetricsReader({
    runtime: database,
    maxAgeMs: projectionMaxAgeMs,
  });
  const metricsRoutes = new FlowNodeMetricsHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    aggregation: {
      get: async (reference) => {
        const definition = await definitions.get(reference);
        if (definition === null) return null;
        return flowNodeMetricsAnswer(await metricsReader.read(definition));
      },
    },
    reportInternalFailure,
  });
  const enginePopulationRoutes = new EnginePopulationHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    population: dependencies.enginePopulation,
    reportInternalFailure,
  });
  const instanceReleases = new PostgresqlInstanceReleaseRepository(database);
  const instanceReleaseRoutes = new InstanceReleaseHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    releases: new InstanceReleaseService({ repository: instanceReleases, population: dependencies.enginePopulation, engine: dependencies.processOperations }),
    reportDamaged: (failure) => dependencies.reportServiceFailure(ServiceFailureFamily.InstanceList, failure),
    reportInternalFailure,
  });
  const instanceSearchRoutes = new InstanceSearchHttpRoutes({
    actors, authorization: operationsAuthorization, search: dependencies.instanceSearch, reportInternalFailure,
  });
  const historyLossRoutes = new HistoryLossesHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    engine: dependencies.processOperations,
    read: async (atRiskAfterMs) => {
      const { withGap, recovery } = await readPostgresqlHistoryLosses(database, atRiskAfterMs);
      return { withGap, recovery: { ...recovery, actionHistory: await readActionHistoryCheck(database) } };
    },
    reportDamaged: (failure) => dependencies.reportServiceFailure(ServiceFailureFamily.InstanceList, failure),
    reportInternalFailure,
  });
  const historyDeletionRoutes = new HistoryDeletionHttpRoutes({
    actors, authorization: operationsAuthorization, reportInternalFailure,
    // Nothing in this release deletes an instance, so nobody can be told that it will. The table refuses a setting that is on as well.
    deletion: new HistoryDeletionService({ repository: new PostgresqlHistoryDeletionRepository(database), canBeTurnedOn: false }),
  });
  const stoppedInstanceRoutes = new StoppedInstancesHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    read: async (after) => await readPostgresqlStoppedInstances(database, after),
    everyInstance: true,
    reportDamaged: (failure) => dependencies.reportServiceFailure(ServiceFailureFamily.InstanceList, failure),
    reportInternalFailure,
  });
  const failingInstanceRoutes = new FailingInstancesHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    engine: dependencies.processOperations,
    sharedForMs: failingInstancesSharedForMs,
    find: async (processInstanceId) => {
      const record = await confirmed.get(processInstanceId);
      return record === null ? null : { instance: record.instance, confirmed: record.state === ConfirmedProcessInstanceState.Confirmed };
    },
    reportInternalFailure,
  });
  const incidentTexts = new IncidentTexts({
    names: dependencies.stepNames,
    keys: new InstanceBusinessKeys({ reader: dependencies.processRepository, callersWithin: instanceCallersWithin, reportFailure: dependencies.reportIncidentTexts }),
  });
  const incidentRoutes = new IncidentHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    aggregation: {
      currentSnapshot: async (find) => {
        const texts = incidentTexts.forAnswer(find);
        const { value, freshness } = await dependencies.incidentSnapshot.currentSnapshot(texts.search);
        return { value: await texts.addTo(value), freshness };
      },
      findIncident: async (incidentId) => await dependencies.incidentAggregation.findIncident(incidentId),
    },
    mutations: dependencies.incidentMutations,
    audit: new IncidentAuditSearchService(incidentAuditRepository),
    outbox: backgroundAuditDelivery,
    reportInternalFailure,
  });
  const workAudit = new WorkAuditService({
    actors,
    authorization: taskAuthorization,
    outbox: backgroundAuditDelivery,
    audit: new AuditSearchService(workAuditRepository),
  });
  const readPage = async (list: WorkTaskList, { find, after, isRepeated }: WorkTaskPageRequest) =>
    await dependencies.workTasks.read(list, after, find === undefined ? undefined : { find, ...(isRepeated === undefined ? {} : { isRepeated }) });
  const workRoutes = new WorkHttpRoutes({
    tasks: {
      listTasks: async (page) => await readPage(WorkTaskList.Inbox, page),
      listClaimedTasks: async (page) => await readPage(WorkTaskList.Claimed, page),
      getTaskDetail: (taskId) => dependencies.workDetails.getTaskDetail(taskId),
      claimTask: (taskId, request) =>
        dependencies.workMutations.claimTask(taskId, request),
      releaseTask: (taskId, request) =>
        dependencies.workMutations.releaseTask(taskId, request),
      freeTask: (actionId, request) =>
        dependencies.workMutations.freeTask(actionId, request),
      completeTask: (actionId, request) =>
        dependencies.workMutations.completeTask(actionId, request),
    },
    audit: workAudit,
    hasUnrecordedInstances: async () => await dependencies.instanceSearch.hasUnrecorded(),
    reportInternalFailure,
  });
  const operatorAuditRoutes = new OperatorAuditExportHttpRoutes({
    actors,
    authorization: operationsAuthorization,
    registrations: {
      getConfirmed: async (processInstanceId) => {
        const record = await confirmed.get(processInstanceId);
        return record?.state === ConfirmedProcessInstanceState.Confirmed
          ? record.instance
          : null;
      },
    },
    exports: new OperatorAuditExportService({
      workOutbox: backgroundAuditDelivery,
      incidentOutbox: backgroundAuditDelivery,
      workAudit: workAuditRepository,
      incidentAudit: incidentAuditRepository,
      releases: instanceReleases,
    }),
    reportInternalFailure,
  });
  return [
    (request: Request) => operatorAuditRoutes.handle(request),
    (request: Request) => incidentRoutes.handle(request),
    (request: Request) => failingInstanceRoutes.handle(request),
    (request: Request) => historyLossRoutes.handle(request),
    (request: Request) => historyDeletionRoutes.handle(request),
    (request: Request) => stoppedInstanceRoutes.handle(request),
    (request: Request) => enginePopulationRoutes.handle(request),
    (request: Request) => instanceSearchRoutes.handle(request),
    (request: Request) => instanceReleaseRoutes.handle(request),
    (request: Request) => workRoutes.handle(request),
    (request: Request) => executionRoutes.handle(request),
    (request: Request) => instanceWaitingStepsRoutes.handle(request),
    (request: Request) => metricsRoutes.handle(request),
    (request: Request) => processRoutes.handle(request),
    (request: Request) => messageStartRoutes.handle(request),
    (request: Request) => correlatedMessageRoutes.handle(request),
    (request: Request) => dependencies.sentCommandRoutes.handle(request),
    (request: Request) => scheduleRoutes.handle(request),
    (request: Request) => timerStartRoutes.handle(request),
    (request: Request) => definitionRoutes.handle(request),
  ];
}

function createDatabaseRuntime(
  config: ValidatedPlatformServerConfig,
): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString: config.postgresqlRuntimeUrl!,
    applicationName: "bpmn-platform-api",
    ...databaseConnections,
    connectionTimeoutMs: 5_000,
    idleTimeoutMs: 30_000,
    queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 5_000,
  });
}

function createEngineGatewayRuntime(
  config: ValidatedPlatformServerConfig,
  reportServiceFailure: ServiceFailureReporter,
  inPersonsTime: InPersonsTime,
): BpmnEngineGatewayRuntime {
  return createBpmnEngineGatewayRuntime({
    inPersonsTime,
    maxSourceBytes: config.maxSourceBytes,
    temporalAddress: config.temporalAddress,
    temporalTls: config.temporalTls,
    temporalNamespace: config.temporalNamespace,
    temporalTaskQueue: config.temporalTaskQueue,
    temporalConnectTimeoutMs: config.temporalConnectTimeoutMs,
    ...engineDeploymentRuntimeOptions(config.engineDeployment),
    reportFailure: (error) => reportServiceFailure(ServiceFailureFamily.Engine, error),
    reportRefusedCompletion: (refused) => { writeFactLine({ event: "completionRefused", ...refused }); },
  });
}
