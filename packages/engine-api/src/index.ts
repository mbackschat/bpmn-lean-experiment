/**
 * Product 1's narrow entry point for Product 2: compilation through the kernel reader and admission, starts, Timer
 * start Schedules, Message publication, population results, human work, incident operations and committed publication,
 * over the generic Temporal host. No kernel program, kernel state or Temporal identity crosses it; Product 2 holds
 * opaque locators and intents.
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
  type EngineSourceIdentity,
  type EngineSourceOverlayIdentity,
  type EngineSourceOverlaySelection,
  type EngineValue,
  type JsonValue,
} from "./common.js";
export {
  EngineDefinitionCompilationStatus,
  compileBpmnDefinition,
  engineHostRefusal,
  engineHostRefusalCodes,
  engineRequestLoopCode,
  type EngineAcceptedDefinitionCompilation,
  type EngineDefinitionCompilationRequest,
  type EngineDefinitionCompilationResult,
  type EngineDefinitionNotice,
  type EngineDiagnostic,
  type EngineHostCapability,
  type EngineHostRequirements,
  type EngineRejectedDefinitionCompilation,
  type EngineServedRequirements,
} from "./definition.js";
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
export {
  createEngineHostRuntime,
  engineDefinitionScheduleId,
  engineDeploymentRequestId,
  type EngineHost,
  type EngineHostRuntime,
  type EngineHostRuntimeOptions,
  type EngineScheduleReference,
} from "./host.js";
export {
  engineProcessLocatorForCanonicalProcess,
  engineProcessLocatorForWorkflowId,
  parseEngineProcessLocator,
  serializeEngineProcessLocator,
  type EngineProcessLocator,
} from "./process-locator.js";
/** The refusal of a sending whose settings are not those its population runs with (`EngineHostRuntimeOptions.effectStartToCloseMs`). */
export { configurationConflictCode as engineConfigurationConflictCode } from "@bpmn-lean/temporal-host/host";
export { EngineStartDescriptionStatus } from "./start-dispatch.js";
export {
  EngineDefinitionStartIntegrityCode,
  EngineDefinitionStartStatus,
  describeBpmnDefinitionVersionStart,
  engineDirectStartProtocol,
  prepareBpmnDefinitionVersionStart,
  startBpmnDefinitionVersion,
  startPreparedBpmnDefinitionVersion,
  type EngineDefinitionStartDescriptionRequest,
  type EngineDefinitionStartPreparationRequest,
  type EngineDefinitionStartPreparationResult,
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
  startBpmnDefinitionMessageStart,
  type EngineDefinitionMessageStartDescriptionRequest,
  type EngineDefinitionMessageStartPreparationRequest,
  type EngineDefinitionMessageStartPreparationResult,
  type EngineDefinitionMessageStartRequest,
  type EngineDefinitionMessageStartResult,
  type EngineMessageStartSelection,
} from "./definition-message-start.js";
export {
  EngineDeploymentIntegrityCode,
  EngineDeploymentStatus,
  compileDefinitionForDeployment,
  engineCrossDeploymentCallCode,
  engineDefinitionNotDeployedCode,
  engineDeploymentScope,
  engineProgramChangedCode,
  engineStartDeployment,
  registerEngineDeployment,
  type EngineDeploymentRequest,
  type EngineDeploymentResult,
  type EngineDeploymentScope,
} from "./definition-deployment.js";
export {
  EngineMessagePublicationMode,
  EngineMessagePublicationStatus,
  publishEngineMessage,
  type EngineCorrelationMatch,
  type EngineCriterionTarget,
  type EngineDefinitionSelector,
  type EngineMessageAddress,
  type EngineMessagePublicationRequest,
  type EngineMessagePublicationResult,
} from "./message-publication.js";
export {
  EnginePopulationResolutionKind,
  EnginePopulationResultStatus,
  observeEnginePopulationResult,
  type EngineFanOutEntry,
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
  type EngineCommandResult,
  type EngineOpenWait,
  type EngineStateObservation,
} from "./process-observation.js";
export {
  EngineOpenWorkStatus,
  EngineWorkDetailStatus,
  completeWork,
  observeOpenWork,
  readWorkDetail,
  type EngineCompleteWorkRequest,
  type EngineOpenWorkRequest,
  type EngineOpenWorkResult,
  type EngineWorkCompletion,
  type EngineWorkDetail,
  type EngineWorkDetailRequest,
  type EngineWorkDetailResult,
} from "./process-work.js";
export {
  EngineIncidentObservationStatus,
  EngineIncidentOperationKind,
  observeEngineProcessIncidents,
  submitEngineIncidentOperation,
  type EngineIncidentId,
  type EngineIncidentObservationRequest,
  type EngineIncidentObservationResult,
  type EngineIncidentOperation,
  type EngineIncidentOperationRequest,
} from "./process-operations.js";
export {
  EnginePublicationStatus,
  observeEngineProcessExecution,
  observeEngineProcessFlowNodeOccurrences,
  type EngineCommittedState,
  type EngineExecutionBatch,
  type EngineExecutionPublicationResult,
  type EngineOccurrenceBatch,
  type EnginePublicationRequest,
  type EnginePublicationResult,
} from "./process-publication.js";
