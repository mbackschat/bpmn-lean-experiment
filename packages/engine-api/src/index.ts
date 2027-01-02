/**
 * Product 1's narrow entry point for Product 2: compilation through the kernel reader and admission, starts, Timer
 * start Schedules, Message publication, Signal broadcasts, Conditional start evaluations, population results, human work,
 * incident operations and committed publication, over the generic Temporal host. No kernel program, kernel state or
 * Temporal identity crosses it; Product 2 holds opaque locators and intents.
 */
export {
  type EngineBinding,
  type EngineDefinitionIdentity,
  type EngineDefinitionRef,
  type EngineFailure,
  type EngineIntegerCarrier,
  type EngineIntent,
  type EngineLimits,
  type EngineOccurrenceId,
  type EngineOccurrenceRole,
  type EngineProfile,
  type EngineResourceIdentity,
  type EngineResourceSelection,
  type EngineSourceIdentity,
  type EngineSourceOverlayIdentity,
  type EngineSourceOverlaySelection,
  type EngineValue,
  type JsonValue,
} from "./common.js";
export {
  EngineDefinitionCompilationStatus,
  compileBpmnDefinition,
  engineAdmissionNoVerdictCode,
  engineHostRefusal,
  engineHostRefusalCodes,
  engineRequestLoopCode,
  readDefinitionNotices,
  type EngineAcceptedDefinitionCompilation,
  type EngineDecisionFile,
  type EngineDefinitionCompilationRequest,
  type EngineDefinitionCompilationResult,
  type EngineDefinitionNotice,
  type EngineDefinitionReading,
  type EngineDiagnostic,
  type EngineHostCapability,
  type EngineHostRequirements,
  type EngineRejectedDefinitionCompilation,
  type EngineServedRequirements,
} from "./definition.js";
export type { HistoryTimeToLive as EngineHistoryTimeToLive } from "@bpmn-lean/bpmn-source";
export type { EngineComputedOutput, EngineDefinitionUserTask, EngineEntryReader, EngineEntryTaker, EngineExpectedEntries, EngineLostEntry, EngineOutputCopy } from "./definition-user-tasks.js";
export type {
  EngineCorrelatedChannel,
  EngineCorrelationCriterion,
  EngineDefinitionCapabilities,
  EngineJobDefinition,
  EngineMessageChannel,
  EngineStartCapability,
  EngineStartTrigger,
  EngineTimerSchedule,
} from "./definition-capabilities.js";
/** The refusal of every sending to a population that another version of the project made: within one version all name the same settings. */
export { configurationConflictCode as engineConfigurationConflictCode, messageStartSubscribersBoundCode as engineMessageStartersFullCode } from "@bpmn-lean/temporal-host/host";
/** The refusal of every further registration once the engine took `engineDeploymentCapacity` deployments. */
export { deploymentCapacityCode as engineDeploymentCapacityCode } from "@bpmn-lean/temporal-host/host";
export {
  createEngineHostRuntime,
  engineDefinitionScheduleId,
  engineDeploymentRequestId,
  type EngineHost,
  type EngineHostRuntime,
  type EngineHostRuntimeOptions,
  engineProcessWorkflowId,
  type EngineScheduleReference,
} from "./host.js";
export {
  engineProcessLocatorForCanonicalProcess,
  engineProcessLocatorForWorkflowId,
  parseEngineProcessLocator,
  serializeEngineProcessLocator,
  type EngineProcessLocator,
} from "./process-locator.js";
/** How a deployment's engine host reaches its Temporal server by TLS, and the reader of the settings that say so. */
export { TemporalSettingsError, readTemporalTls, type TemporalTls } from "@bpmn-lean/temporal-host/host";
/**
 * What a call throws while the deployment's population is not there or stands, and the code of a request it did not take
 * then; only an operator ends either.
 */
export { NotTakenError, PopulationGoneError, PopulationStandsError, actionFailedCode as enginePopulationStandsCode, receiverUnansweredCode as engineReceiverUnansweredCode, shardLostCode as engineShardLostCode } from "@bpmn-lean/temporal-host/host";
/** Bounds what everything an engine operation asks may still send, for a caller that gives up at a known time. */
export { ListRefusedError as EngineListRefusedError, gaveNoAnswer as engineGaveNoAnswer, sendingBefore } from "@bpmn-lean/temporal-host/host";
export {
  EngineStartDescriptionStatus, EngineStartReadinessStatus, engineInstanceIdentityReservedCode, engineStartAddressHolder, engineStartAddressTakenCode, engineStartVerdict,
  type EngineStartReadiness, type EngineStartVerdict,
} from "./start-dispatch.js";
export { engineStarterValueCode } from "./starter.js";
export {
  EngineDefinitionStartIntegrityCode,
  EngineDefinitionStartSelectionCode,
  EngineDefinitionStartStatus,
  describeBpmnDefinitionVersionStart,
  engineDirectStartProtocol,
  prepareBpmnDefinitionVersionStart,
  readyBpmnDefinitionVersionStart,
  startBpmnDefinitionVersion,
  startPreparedBpmnDefinitionVersion,
  type EngineDefinitionStartDescriptionRequest,
  type EngineDefinitionStartPreparationRequest,
  type EngineDefinitionStartPreparationResult,
  type EngineDefinitionStartReadinessRequest,
  type EngineDefinitionStartRefusal,
  type EngineDefinitionStartRequest,
  type EngineDefinitionStartResult,
  type EnginePreparedDefinitionStart,
  type EnginePreparedDefinitionStartRequest,
  type EngineStartedDefinition,
} from "./definition-start.js";
export {
  EngineDefinitionMessageStartFailureCode,
  EngineDefinitionMessageStartStatus,
  describeBpmnDefinitionMessageStart,
  engineDefinitionMessageStartWorkflowId,
  engineMessageStartProtocol,
  prepareBpmnDefinitionMessageStart,
  readyBpmnDefinitionMessageStart,
  startBpmnDefinitionMessageStart,
  type EngineDefinitionMessageStartDescriptionRequest,
  type EngineDefinitionMessageStartPreparationRequest,
  type EngineDefinitionMessageStartPreparationResult,
  type EngineDefinitionMessageStartReadinessRequest,
  type EngineDefinitionMessageStartRequest,
  type EngineDefinitionMessageStartResult,
  type EngineMessageStartSelection,
} from "./definition-message-start.js";
export { EngineCallRefusalCode, type EngineBoundCall, type EngineProcessVersion, type EngineUnboundCall } from "./caller-program.js";
export {
  EngineDeploymentIntegrityCode,
  EngineDeploymentStatus,
  compileDefinitionForDeployment,
  compileStoredBpmnDefinition,
  engineCalledOvertakenCode,
  engineDeploymentCapacity,
  engineDefinitionNotDeployedCode,
  engineDeployedVersion,
  engineRecordedVersion,
  engineDeploymentIds,
  engineDeploymentScope,
  engineProgramChangedCode,
  registerEngineDeployment,
  registeredCorrelatedChannels,
  registeredOtherwise,
  type EngineDeployableCompilation,
  type EngineDeploymentRequest,
  type EngineDeploymentResult,
  type EngineDeploymentScope,
  type EngineDeployedVersion,
  type EngineProcessCorrelatedChannels,
} from "./definition-deployment.js";
export {
  EnginePopulationCommandStatus,
  type EngineDefinitionSelector,
  type EnginePopulationCommandAnswer,
} from "./population-command.js";
export {
  EngineMessagePublicationMode,
  engineMessageContentSha256,
  publishEngineMessage,
  publishedEngineStart,
  type EngineCorrelationMatch,
  type EngineCriterionTarget,
  type EngineMessageAddress,
  type EngineMessagePublicationRequest,
} from "./message-publication.js";
export {
  broadcastEngineSignal,
  engineSignalContentSha256,
  type EngineSignalAddress,
  type EngineSignalBroadcastRequest,
} from "./signal-broadcast.js";
export { evaluateEngineStartConditions, type EngineConditionEvaluationRequest } from "./condition-evaluation.js";
export {
  EnginePopulationResolutionKind,
  EnginePopulationResultStatus,
  observeEnginePopulationResult,
  type EngineFanOutEntry,
  type EngineLostDeployments,
  type EnginePopulationCommandResult,
  type EnginePopulationReceiver,
  type EnginePopulationResolution,
  type EnginePopulationResultObservation,
  type EnginePopulationResultRequest,
} from "./population-result.js";
export {
  EngineDefinitionScheduleStatus,
  createBpmnDefinitionSchedule,
  deleteBpmnDefinitionSchedule,
  engineTimerStartProtocol,
  holdBpmnDefinitionSchedule,
  inspectBpmnDefinitionSchedule,
  pauseBpmnDefinitionSchedule,
  recoverBpmnDefinitionSchedule,
  type EngineDefinitionScheduleAddressRequest,
  type EngineDefinitionScheduleBindingRequest,
  type EngineDefinitionScheduleResult,
  type EngineReservedDefinitionScheduleRequest,
} from "./definition-schedule.js";
export {
  EngineDefinitionScheduleIntegrityCode,
  EngineTimerStartOccurrencesStatus,
  engineTimerOccurrenceListLimit,
  engineTimerOccurrenceUnknownCode,
  listEngineTimerStartOccurrences,
  type EngineTimerStartDefinitionRequest,
  type EngineTimerStartOccurrence,
  type EngineTimerStartOccurrencesRequest,
  type EngineTimerStartOccurrencesResult,
  type EngineTimerStartSelection,
} from "./definition-timer-occurrences.js";
export {
  EngineTimerNotMadeReason,
  EngineTimerState,
  EngineTimerStatus,
  changeEngineTimer,
  readEngineTimer,
  type EngineTimer,
  type EngineTimerChangeRequest,
  type EngineTimerChangeResult,
  type EngineTimerNotMade,
  type EngineTimerRequest,
  type EngineTimerResult,
} from "./definition-timer-driver.js";
export {
  EngineObservationIntegrityError,
  type EngineIncidentDetail,
  type EngineIncidentWait,
  type EngineUserTaskDetail,
  type EngineUserTaskWait,
} from "./open-waits.js";
export {
  type EngineCommandResult,
  type EngineHeldStep,
  type EngineHoldId,
  type EngineOpenWait,
  type EngineStateObservation,
} from "./process-observation.js";
export { FailingReason as EngineFailingReason, PopulationPart as EnginePart, PopulationSightingKind as EngineSightingKind, PopulationStandCause as EngineStandCause, type PopulationSighting as EngineSighting } from "@bpmn-lean/temporal-host/host";
export { UntakenReason as EngineUntakenReason, type UntakenElement as EngineUntakenElement, type UntakenReading as EngineUntakenReading, type UntakenSteps as EngineUntakenSteps } from "@bpmn-lean/temporal-host/host";
export { endWhenHung, type WatchedProgram } from "@bpmn-lean/temporal-host/host";
export { WaitingCause as EngineWaitingCause, type WaitingStep as EngineWaitingStep, type WaitingSteps as EngineWaitingSteps } from "@bpmn-lean/temporal-host/host";
export {
  engineComputedValueCodes, engineEndsWithOutputsCode, engineEntriesExpectedCode, engineFanOutCutCodes, engineInstanceFullCodes, engineKeyEmptyCode, engineKeyMissingCode, engineKeyNotTextCode, engineKeyUnreadableCodes, engineNoLongerWaitingCodes, engineOwnStateCodes, engineTaskNotOpenCode, engineTooManyReceiversCode, engineTooManyStepsCodes, engineTooManyTimersCode, engineTooMuchDataCodes, engineTooMuchForScriptCode, engineValueTooLargeCodes,
} from "./completion-refusal.js";
export { engineCommandIdentifierTooLongCode } from "./command-identifier.js";
export {
  EngineOpenWorkStatus,
  EngineWorkDetailStatus,
  completeWork,
  observeOpenWork,
  readWorkDetail,
  type EngineCompleteWorkRequest,
  type EngineCompletionResult,
  type EngineCompletionValue,
  type EngineOpenWorkRequest,
  type EngineOpenWorkResult,
  type EngineWorkCompletion,
  type EngineWorkDetail,
  type EngineWorkDetailRequest,
  type EngineWorkDetailResult,
} from "./process-work.js";
export { engineCallersOf, engineCallersWithin, engineCallsWithin } from "./instance-callers.js";
export { EngineSignalFailureReason, type EngineFailedSignal } from "./failed-signals.js";
export {
  EngineIncidentObservationStatus,
  EngineIncidentOperationKind,
  cancelEngineProcess,
  engineInstanceTooLargeCode,
  engineHistoryRetentionMs,
  engineSighting,
  failingEngineInstances,
  observeEngineProcessIncidents,
  releaseEngineHold,
  engineIncidentOfScript,
  engineScriptFailure,
  submitEngineIncidentOperation,
  type EngineFailing,
  type EngineFailingInstance,
  type EngineCutSignal,
  type EngineFailingPart,
  type EngineIngressReading,
  type EngineHoldReleaseRequest,
  type EngineHoldReleaseResult,
  type EngineIncidentId,
  type EngineIncidentObservationRequest,
  type EngineIncidentObservationResult,
  type EngineIncidentOperation,
  type EngineIncidentOperationRequest,
  type EngineProcessCancellationRequest,
  type EngineScriptFailure,
} from "./process-operations.js";
export {
  EngineInstanceStart, type EngineInstanceStartAnswer,
  engineInstanceStart,
  engineInstanceIdAt,
  engineInstancesSince,
  engineRunningInstances,
  type EngineListedInstance,
  type EngineListedInstances,
} from "./instance-search.js";
export {
  removeEngineProcessVariables,
  setEngineProcessVariables,
  type EngineRemoveVariablesRequest,
  type EngineSetVariablesRequest,
  type EngineVariableCommandRequest,
  type EngineVariableSubject,
} from "./process-variables.js";
export { readEngineProcess, type EngineProcessReading } from "./process-reading.js";
export {
  EnginePublicationStatus,
  EngineStop,
  EngineStopReason,
  observeEngineProcessExecution,
  observeEngineProcessFlowNodeOccurrences,
  type EngineCommittedState,
  type EngineExecutionBatch,
  type EngineExecutionPublicationResult,
  type EngineOccurrenceBatch,
  type EnginePublicationRequest,
  type EnginePublicationResult,
} from "./process-publication.js";
