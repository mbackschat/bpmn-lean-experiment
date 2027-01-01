/**
 * The kernel's public entry points: the scenario, host-view, population and kernel-fixture runners, the IL codec and the
 * host interface. Admission is an entry of its own, `@bpmn-lean/kernel/admission` (`admission-registry.ts`), since nothing
 * bounds what it costs and no Workflow may reach it (guard 4's admission clause).
 */
export {
  capabilitiesJson,
  hostViewJson,
  observationJson,
  runFixture,
  runHostView,
  runConditionalStartVerdict,
  runProcessEventStarts,
  runMessageReceivers,
  runPopulation,
  runReachOccurrence,
  runScenario,
  runSignalStartReceivers,
  runStep,
  taskValuesJson,
  unsupportedDeploymentResult,
  type WaitEnds,
} from "./run.js";
export {
  CodecRefusalCode,
  bindingsFromJson,
  decodeProgram,
  encodeProgram,
  nestsTooDeep,
  parseStrict,
  type Decoded,
  type JsonValue,
} from "./il/codec.js";
export {
  channelFromJson,
  channelToJson,
  failureCode,
  failureName,
  firingStimulusFromJson,
  hostRequestToJson,
  occurrenceFromJson,
  signalAddressToJson,
  stimulusFromJson,
  type TimerFiring,
} from "./il/codec/stimulus.js";
export { endConditions } from "./il/footprint.js";
export { hooks } from "./registry.js";
export { integerBound } from "./hooks.js";
export { defaultBounds, multiInstanceCounterNames, MultiInstanceCounters, MultiInstanceOutputs, OutputContext, type Bounds } from "./il/types/options.js";
export { step } from "./step.js";
export {
  definitionCapabilities, hostRequirements, hostView, instanceText, nameWithinBound, publishedNameCharacters, publishedNames, publishedReferences, recorded, refusesSignalVariables, rootStarts,
} from "./host.js";
export {
  ElementTag, EventRoleTag, GatewayKindTag, MappingDialect, MultiInstanceMode, Placement, ScopeKindTag, ThrowTag,
  TimerScheduleTag, TriggerTag, UnlistedThrow, UnlistedTrigger, VariableEvent, WorkTag, allVariables, assertNever, candidateSplit, compareStrings, copiedMappings, elementActivity, elementEnvelope, elementHeader, elementScope, elementStart, programBoundary,
  keptDouble, programElement, programFramesElement, programInitiatorOf, programItemScope, programProcessOf, programPublishesOccurrences, programTarget, scriptProtocol, triggerCondition, utf8ByteSize,
  valueSourceLiteral,
} from "./il/types.js";
export type {
  Element, Envelope, EventPayload, GatewayKind, Header, Mapping, MultiInstance, Program, ScopeKind, Subscription, Throw,
  Value, Work,
} from "./il/types.js";
export { workReader, workUser } from "./il/types/work.js";
export { DecisionLogicTag, type Decision, type DecisionResource, type DecisionRule, type DecisionTable } from "./il/types/decision.js";
export {
  DeliveryTriggerTag, EffectOutcomeTag, FailureCauseTag, FailureTag, HaltTag, HostAnswerTag, HostRequestTag, InputTag, LeaveTag, SignalAddressTag, SignalReach, StartTriggerTag,
  itemKeyText, leaveFlows, insertOccurrence, occurrenceList, orderedFilter, orderedFind, orderedValues, parkedList,
  heldList, multiInstanceList, iterationList, runIndexes, recordsOfSorted, runningOfSorted, orderedEntries,
  insertScope, scopeList, insertItem, itemList, openItemAttachedTo, OpenKindTag, ResumeTag, RunEndTag, variablesList, orderedInsert, jobPhaseView,
} from "./state.js";
export type { Compensable, CompensationRun, Compensations, FeatureSlots, Issue, MultiInstanceRun, Occurrence, Variables } from "./state.js";
export { ActivationRole, compareScopeOccurrenceId, rootScope, scopeParent } from "./state/key.js";
export type { OccurrenceId } from "./state/key.js";
export { recountBusy, restoreIndexes } from "./state/rename.js";
export { decodeState, encodeState, type WireState } from "./state/codec.js";
export type {
  Answers, Binding, BroadcastIntent, ConditionChoice, CorrelationMatch, EffectOutcome, Failure, HostAnswer, HostRequest, Input, Issuer, Leave,
  MessageChannel, OccurrenceRef, Outcome, RecordedFailure, ScopeOccurrenceId, ScriptRequest, SignalAddress, StartInput, StartTrigger, State,
} from "./state.js";
export {
  leastScanRefusal, messageReceivers, messageStartCandidates, publicationCriteriaRefusal, publicationFormRefusal, startCriteriaRefusal,
} from "./population/messages.js";
export {
  FanOutNextTag,
  PendingTag,
  cascadeBound,
  cascadeStopCode,
  emissionStartedId,
  inOrder,
  fanOutBegin,
  fanOutNext,
  fanOutPass,
  fanOutRecord,
  broadcastFormRefusal,
  fanOutSnapshot,
  linearizeReceivers,
  reachOccurrence,
  signalReceiversOf,
  signalStartReceivers,
  type Emission,
  type FanOutMachine,
  type FanOutNext,
  type OccurrenceReach,
  type Pending,
} from "./population/signals.js";
export { conditionalStartVerdict, evaluationFormRefusal, type ConditionalStartVerdict } from "./population/conditions.js";
export {
  compactRegistryCount, compactRegistryCurrent, compactRegistryOf, compactRegistryProject, compactRegistryWith, deploy, deploymentSummary,
  emptyCompactRegistry, registerSummary, type CompactRegistry, type CurrentEntry, type DeploymentSummary,
} from "./population/deploy.js";
export { timerInstanceId, timerOccurrences, timerStartCheck } from "./population/timers.js";
export { populationIdentityForms } from "./population.js";
export {
  definitionRefFromJson, deploymentSourceFromJson, fanOutEntryJson, populationCommandFromJson, resolutionJson, stimuliOfPopulation, type Declared,
} from "./run/population.js";
export { referenceJson } from "./run/wire.js";
export {
  CommandTag,
  DefinitionSelectorTag,
  DeploymentOutcomeTag,
  StimulusTag,
  FanOutEntryTag,
  MessageAddressTag,
  PublicationCardinality,
  PublishMode,
  ReceiverTag,
  ResolutionTag,
  TenantSelectorTag,
  cascadeInstanceId,
  jobPriorityOverrideCode,
  startedInstanceId,
} from "./population/contract.js";
export type {
  Command, DefinitionSelector, Deployment, DeploymentRef, FanOutEntry, Instance, JobPriorityOverrideCommand, MessageAddress,
  Publication, Receiver, Resolution, Stimulus, TenantSelector,
} from "./population/contract.js";
