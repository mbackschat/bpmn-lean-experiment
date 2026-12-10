/**
 * The kernel's public entry points: the scenario, host-view, population and kernel-fixture runners, the IL codec and the
 * host interface.
 */
export {
  capabilitiesJson,
  hostViewJson,
  observationJson,
  runFixture,
  runHostView,
  runPopulation,
  runScenario,
  runStep,
  unsupportedDeploymentResult,
} from "./run.js";
export {
  CodecRefusalCode,
  bindingsFromJson,
  decodeProgram,
  encodeProgram,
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
export {
  admit, admitAll, admitLocated, Check, checkSequence, closureChecked, closureReach, publishedNames, publishedReferences, type AdmissionRefusal,
  type AdmissionReport,
} from "./admission-registry.js";
export { VisitTag, conditionalCatches, type Closure, type Taken, type Visit } from "./admission/flow/closure.js";
export { hooks } from "./registry.js";
export { integerBound, nameWithinBound, publishedNameCharacters } from "./hooks.js";
export { defaultBounds, type Bounds } from "./il/types/options.js";
export { isJavascriptFormat } from "./admission/work.js";
export { step } from "./step.js";
export { definitionCapabilities, hostRequirements, hostView, refusesSignalVariables, rootStarts } from "./host.js";
export {
  ElementTag, EventRoleTag, GatewayKindTag, MappingDialect, MultiInstanceMode, Placement, ScopeKindTag, ThrowTag,
  TimerScheduleTag, TriggerTag, UnlistedThrow, UnlistedTrigger, WorkTag, allVariables, assertNever, compareStrings, copiedMappings, elementActivity, elementEnvelope, elementHeader, elementScope, programBoundary,
  programElement, programTarget, utf8ByteSize,
} from "./il/types.js";
export type {
  Element, Envelope, EventPayload, GatewayKind, Header, Mapping, MultiInstance, Program, ScopeKind, Subscription, Throw,
  Value, Work,
} from "./il/types.js";
export {
  DeliveryTriggerTag, EffectOutcomeTag, FailureTag, HaltTag, HostAnswerTag, HostRequestTag, InputTag, IterationTag, LeaveTag, SignalAddressTag, SignalReach, StartTriggerTag,
  itemKeyText, leaveFlows, insertOccurrence, occurrenceList, occurrenceMapOf, orderedFilter, orderedFind, orderedValues, parkedList, parkedMapOf, recorded,
  heldList, heldMapOf, multiInstanceList, multiInstanceMapOf, iterationList, runIndexes, runList, runMapOf, recordsOfSorted, joinsList, joinsOfList, runningOfSorted, instancesList, instancesOfList, itemOrdinalsOf, slotOrdinalsOf, orderedEntries,
  insertScope, scopeList, scopeMapOf, insertItem, itemList, openItemsOf, variablesList, variablesMapOf, orderedInsert, variableList, variableSetOf,
} from "./state.js";
export type { Compensable, CompensableChild, CompensationRun, Compensations, FeatureSlots, Held, InstanceData, Issue, Iteration, MultiInstanceRun, Occurrence, OpenItem, Parked, ScopeOccurrence, Variables } from "./state.js";
export { ActivationRole, compareScopeOccurrenceId, instanceText, occurrenceIdScope, rootScope, scopeParent } from "./state/key.js";
export type { OccurrenceId, ScopeSlot } from "./state/key.js";
export { activationsOf, type ActivationSlot } from "./state/issue.js";
export { criteriaRefusal, startCriteriaRefusal } from "./state/criteria.js";
export { recountBusy, restoreIndexes } from "./state/rename.js";
export type {
  Answers, Binding, BroadcastIntent, ConditionChoice, CorrelationMatch, EffectOutcome, Failure, HostAnswer, HostRequest, Input, Issuer, Leave,
  MessageChannel, OccurrenceRef, Outcome, RecordedFailure, ScopeOccurrenceId, ScriptRequest, SignalAddress, StartInput, StartTrigger, State,
} from "./state.js";
export { leastRefusal, messageReceivers, messageStartCandidates, publicationFormRefusal } from "./population/messages.js";
export {
  FanOutNextTag,
  PendingTag,
  cascadeBound,
  emissionStartedId,
  inOrder,
  fanOutBegin,
  fanOutNext,
  fanOutPass,
  fanOutRecord,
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
export { conditionalStartVerdict, type ConditionalStartVerdict } from "./population/conditions.js";
export {
  compactRegistryCount, compactRegistryCurrent, compactRegistryOf, compactRegistryProject, compactRegistryWith, deploy, deploymentSummary,
  emptyCompactRegistry, registerSummary, type CompactRegistry, type CurrentEntry, type DeploymentSummary,
} from "./population/deploy.js";
export { timerInstanceId, timerOccurrences, timerStartCheck } from "./population/timers.js";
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
  cascadeInstanceId,
  jobPriorityOverrideCode,
  startedInstanceId,
} from "./population/contract.js";
export type {
  Command, DefinitionSelector, Deployment, DeploymentRef, FanOutEntry, Instance, JobPriorityOverrideCommand, MessageAddress,
  Publication, Receiver, Resolution, Stimulus,
} from "./population/contract.js";
