/**
 * Population: Message publications, transcribed from `Kernel/Population/Messages.lean`: routing a Message publication
 * across the population with exact cardinality, to a waiting subscription, else to a root Message start
 * ([specification](../../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md)).
 */
import { MessageNames, assertNever, compareStrings, programPublicId, valueSourceLiteral, type ElementId, type Program } from "../il/types.js";
import { ctxPositionLe, messageTriggerChannel, type Hooks } from "../hooks.js";
import {
  compareScopeOccurrenceId,
  orderedGet,
  ActivationRole,
  DeliveryTriggerTag,
  InputTag,
  StartTriggerTag,
  instanceOf, instanceText,
  instanceRoot,
  messageChannelEquals,
  occurrenceOf,
  openKindView,
  recorded,
  type CorrelationMatch,
  FailureTag,
  haltCode,
  type Failure,
  type Input,
  type MessageChannel,
  type OccurrenceRef,
  type OpenItem,
  type Result,
  type StartInput,
  type State,
  committed,
  failedWith,
  itemsInOrder,
  issueNumber,
  roleMember,
} from "../state.js";
import { criteriaRefusal, startCriteriaRefusal } from "../state/criteria.js";
import { step } from "../step.js";
import { issuerContext } from "../step/context.js";
import {
  DefinitionSelectorTag,
  FanOutEntryTag,
  MessageAddressTag,
  PublicationCardinality,
  PublishMode,
  ReceiverTag,
  ResolutionTag,
  current,
  messageStarts,
  startedInstanceId,
  versionOf,
  type DefinitionSelector,
  type Deployment,
  type FanOutEntry,
  type Instance,
  type MessageAddress,
  type Publication,
  type Refusable,
  type Resolution,
} from "./deploy.js";

// `Kernel/Population/Messages.lean` imports `State.Criteria` publicly: a publication's refusals are the population's.
export { criteriaRefusal, startCriteriaRefusal } from "../state/criteria.js";

// `Kernel/Population/Messages.lean` imports `Deploy` publicly, so `Signals` and `Timers` read it through Messages.
export {
  cascadeInstanceId,
  current,
  compactRegistryCurrent,
  compactRegistryOf,
  currentDeployments,
  deploymentSummaryOf,
  dueInstants,
  occurs,
  FanOutEntryTag,
  ReceiverTag,
  ResolutionTag,
  startedInstanceId,
  timerStarts,
  type Broadcast,
  type DeploymentSummary,
  type CompactRegistry,
  type ConditionEvaluation,
  type Deployment,
  type FanOutEntry,
  type Instance,
  type Receiver,
  type Refusable,
  type Resolution,
  type Resolved,
  type TimerOccurrence,
  type TimerStart,
} from "./deploy.js";

export function occurrence(program: Program, state: State, item: OpenItem): OccurrenceRef {
  return {
    processInstanceId: instanceText(instanceOf(state, item.scope)),
    element: programPublicId(program, item.element),
    activation: issueNumber(occurrenceOf(state, item.id.occurrence)?.activation ?? 0),
    ...roleMember(occurrenceOf(state, item.id.occurrence)?.role ?? ActivationRole.Element),
  };
}

/** The code a refusal carries (Lean's `refusalCode`); a request is no refusal and carries none. */
export function refusalCode(failure: Failure): string | null {
  return haltCode(failure);
}

/**
 * The first refusal without a code (a request a scan reached), before any other, so a publication that asks the host
 * is left to `refused`'s harness failure whatever else it refuses; otherwise the refusal with the least code (`code`)
 * in the codes' string order (`compareStrings`, Lean's `String` order), so the code a publication reports never depends
 * on the order its candidates are scanned in. Of two refusals with one code the first is kept, which only a scan's
 * refusal kinds could tell apart, and a scan refuses only as `unsupported` (Lean's `leastRefusal`). Generic over the
 * refusal's form, so the hosted driver orders its chains' refusals by this one rule.
 */
export function leastRefusal<R>(refusals: readonly R[], code: (refusal: R) => string | null): R | null {
  const request = refusals.find((refusal) => code(refusal) === null);
  if (request !== undefined) return request;
  let least: R | null = null;
  let leastCode: string | null = null;
  for (const refusal of refusals) {
    const refusalCode = code(refusal);
    if (refusalCode === null) continue;
    if (leastCode === null || compareStrings(refusalCode, leastCode) < 0) {
      least = refusal;
      leastCode = refusalCode;
    }
  }
  return least;
}

/**
 * The open Message subscriptions of one instance of `program` a publication reaches, each with the channel its delivery
 * names: those on the publication's channel, or, for a name, those that resolved that name when they opened (only under
 * `MessageNames.addresses`, CIB-LIM-0022), that belong, when the publication carries a business key, to an instance with
 * that key, a called instance's own (CIB `processInstanceBusinessKey`), and that accept the criteria
 * (`Hooks.correlates`). A reached subscription whose acceptance is refused, a modeled key outside the key domain,
 * refuses the publication with the least such refusal (`leastRefusal`): the refusal is the command's, never read as no
 * match. Criteria `criteriaRefusal` refuses are the command's refusal too, which the caller decides before this scan.
 */
export function messageReceivers(
  hooks: Hooks,
  program: Program,
  state: State,
  publication: Publication,
): Result<readonly (readonly [OccurrenceRef, MessageChannel])[]> {
  // A publication carries no answers: a population-level script needs the host's request loop over publications first
  // (SCRIPT-SEMANTICS-SPEC "Host-evaluated values inside a transition", item 9), so a scan's request is unanswerable.
  const ctx = issuerContext(hooks, program, publication.issuer, []);
  const receivers: (readonly [OccurrenceRef, MessageChannel])[] = [];
  const refusals: Failure[] = [];
  for (const item of itemsInOrder(ctxPositionLe(ctx, state), state.openItems)) {
    const view = openKindView(item.kind);
    const message = publication.message;
    const channel = message.tag === MessageAddressTag.Channel ? message.channel : view.name === message.name ? view.channel : null;
    const businessKey = publication.businessKey;
    const keyed = businessKey === null ||
      orderedGet(state.slots.instances, instanceRoot(state, item.scope), compareScopeOccurrenceId)?.businessKey === businessKey;
    // A wait the business key excludes is not reached, so its key is never evaluated.
    if (channel === null || !keyed) continue;
    const accepts = hooks.correlates(ctx, item, channel, publication.criteria, state);
    if (!accepts.ok) refusals.push(accepts.failure);
    else if (accepts.value) receivers.push([occurrence(program, state, item), channel]);
  }
  const refusal = leastRefusal(refusals, refusalCode);
  return refusal === null ? committed(receivers) : failedWith(refusal);
}

/**
 * The root Message starts of `program` a publication of `message` reaches, in document order, each with its channel:
 * those on the channel, or, for a name, those whose literal name it is under the program's `MessageNames.addresses`
 * (CIB-LIM-0022).
 */
export function messageStartCandidates(
  program: Program,
  message: MessageAddress,
): readonly (readonly [ElementId, MessageChannel])[] {
  return messageStarts(program).flatMap(([header, trigger]) => {
    const channel = messageTriggerChannel(trigger);
    const reached = message.tag === MessageAddressTag.Channel
      ? messageChannelEquals(channel, message.channel)
      : program.options.messageNames === MessageNames.Addresses &&
        (trigger.name === null ? null : valueSourceLiteral(trigger.name)) === message.name;
    return reached ? [[header.id, channel] as const] : [];
  });
}

/**
 * The root Message starts a publication reaches in `scope`, or, without one, in the current deployment of every key
 * (CIB-INT-0031), each with its deployment and channel: those on the publication's channel, or, for a name, those whose
 * literal name it is under the deployment's `MessageNames.addresses` (CIB-LIM-0022).
 */
export function startCandidates(
  registry: readonly Deployment[],
  scope: Deployment | null,
  message: MessageAddress,
): readonly (readonly [Deployment, ElementId, MessageChannel])[] {
  const deployments = scope !== null ? [scope] : [...new Set(registry.map((deployment) => deployment.key))].flatMap((key) => {
    const found = current(registry, key);
    return found === null ? [] : [found];
  });
  return deployments.flatMap((deployment) => messageStartCandidates(deployment.program, message)
    .map(([startEvent, channel]) => [deployment, startEvent, channel] as const));
}

/**
 * The deployment a selector names: the current deployment of a key, or one registered deployment; `null` for no
 * selector, `undefined` for a selector naming no registered deployment.
 */
export function selected(registry: readonly Deployment[], selector: DefinitionSelector | null): Deployment | null | undefined {
  if (selector === null) return null;
  if (selector.tag === DefinitionSelectorTag.ProcessKey) return current(registry, selector.key) ?? undefined;
  return registry.find((deployment) => deployment.deploymentId === selector.deploymentId);
}

/**
 * Start an instance of `deployment` with `input`, which names its start Event `publicStart` by its public identifier and
 * carries the instance's derived identity: the started instance and its `started` entry; or, when the start step
 * refuses it, no instance and the `failed` entry.
 */
export function startInstance(
  hooks: Hooks,
  deployment: Deployment,
  publicStart: string,
  input: StartInput,
): Refusable<readonly [Instance | null, FanOutEntry]> {
  const version = versionOf(deployment, deployment.key);
  if (version === null) return { ok: false, error: "deployment-without-version" };
  const stepped = step(hooks, deployment.program, null, { tag: InputTag.Start, payload: input });
  if (!stepped.ok) {
    const target = { tag: ReceiverTag.Start, deploymentId: deployment.deploymentId, startEvent: publicStart } as const;
    const record = recorded(stepped.failure);
    if (!record.ok) return record;
    return { ok: true, value: [null, { tag: FanOutEntryTag.Failed, target, failure: record.value }] };
  }
  const entry = {
    tag: FanOutEntryTag.Started, instanceId: input.instanceId, deploymentId: deployment.deploymentId, version, startEvent: publicStart,
  } as const;
  return { ok: true, value: [{ deployment, state: stepped.value }, entry] };
}

/**
 * Start `deployment`'s instance at `startEvent` for a publication at `atMs`: the start input names the start, so the start
 * step rechecks its channel, and carries the payload, variables and business key.
 */
function startFor(
  hooks: Hooks,
  instances: readonly Instance[],
  publication: Publication,
  atMs: number,
  deployment: Deployment,
  startEvent: ElementId,
  channel: MessageChannel,
): Refusable<readonly [readonly Instance[], Resolution]> {
  const publicStart = programPublicId(deployment.program, startEvent);
  const started = startInstance(hooks, deployment, publicStart, {
    instanceId: startedInstanceId(publication.commandId, deployment.deploymentId, publicStart), startEvent,
    variables: publication.variables, trigger: { tag: StartTriggerTag.Message, channel, payload: publication.payload },
    businessKey: publication.businessKey, atMs, conditionChoices: [], issuer: publication.issuer, answers: [],
  });
  if (!started.ok) return started;
  const [instance, entry] = started.value;
  const resolution: Resolution = { tag: ResolutionTag.FanOut, entries: [entry] };
  return { ok: true, value: [instance === null ? instances : [...instances, instance], resolution] };
}

/**
 * A publication's form that CIB's correlation builder offers and no stage admits yet: correlating every receiver it
 * reaches (`correlateAll`), or variables set locally, on the triggered scope or for the transaction alone. Refused before anything else, since the
 * form decides what the rest of the publication means.
 */
export function publicationFormRefusal(publication: Publication): Failure | null {
  if ((publication.transients ?? []).length > 0) return { tag: FailureTag.Rejected, code: "transient-variables-not-admitted" };
  // dynamic-only(mechanism PLAN:H3): a command, which no admission sees; correlating every receiver needs a reviewed contract
  if (publication.cardinality === PublicationCardinality.All) return { tag: FailureTag.Unsupported, code: "publication-correlate-all" };
  if (publication.localVariables.length > 0) {
    // dynamic-only(mechanism PLAN:H3): a command, which no admission sees; a publication's local variables are H3's
    return { tag: FailureTag.Unsupported, code: "publication-variables-local" };
  }
  if (publication.triggeredScopeVariables.length > 0) {
    // dynamic-only(mechanism PLAN:H3): a command, which no admission sees; a triggered scope's variables are H3's
    return { tag: FailureTag.Unsupported, code: "publication-variables-triggered-scope" };
  }
  // dynamic-only(extension CIB-LIM-0033): a command, which no admission sees; the population has one tenant
  if (publication.tenant !== undefined) return { tag: FailureTag.Unsupported, code: "command-tenant-selector" };
  return null;
}

/**
 * Lean's `refusalOf`: a command-level refusal as its resolution, a publication's criteria's (`criteriaRefusal`,
 * `startCriteriaRefusal`), a reached subscription's (`messageReceivers`) or a command's form's. Each only rejects or
 * refuses as unsupported, so another failure is a harness defect.
 */
export function refusalOf(failure: Failure): Refusable<Resolution> {
  const record = recorded(failure);
  if (!record.ok) return { ok: false, error: "publication-request-unanswered" };
  const refusal = record.value;
  switch (refusal.tag) {
    case FailureTag.Rejected:
      return { ok: true, value: { tag: ResolutionTag.Rejected, code: refusal.code } };
    case FailureTag.Unsupported:
      return { ok: true, value: { tag: ResolutionTag.Unsupported, code: refusal.code } };
    case FailureTag.RolledBack:
    case FailureTag.SemanticFailure:
      return { ok: false, error: "publication-refusal-not-command-level" };
  }
  return assertNever(refusal.tag);
}

/** A publication's refusal (`refusalOf`) with its instances unchanged and no delivered instance. */
function refused(instances: readonly Instance[], failure: Failure): Refusable<readonly [readonly Instance[], Resolution, string | null]> {
  const resolution = refusalOf(failure);
  return resolution.ok ? { ok: true, value: [instances, resolution.value, null] } : resolution;
}

/**
 * Route one publication at `atMs` (PC-MESSAGE-02, PC-MESSAGE-08): unless start-only, deliver to its sole receiver among
 * the instances of its selected deployment, or of every deployment without a selector; when there is none and it is not
 * executions-only, start its sole start candidate. The delivery or start takes the command's logical time, so the step it
 * causes evaluates `now` and arms Timers from it. Zero is `noMatch` and several are `ambiguous`, either leaving every
 * instance unchanged; candidate order never picks a winner. A form `publicationFormRefusal` refuses refuses the command
 * first. Criteria `criteriaRefusal` refuses under the reading of any
 * registered deployment refuse the command before any receiver or start is sought (`rejected criteria-duplicate` or
 * `criteria-start-only`, or `unsupported`, which CIB answers by rolling the correlation back), a selector naming no
 * registered deployment `rejected definition-not-deployed`, and a reached subscription whose modeled key lies outside the
 * key domain `unsupported` with the least code any instance's scan refuses with (`messageReceivers`, `leastRefusal`),
 * whatever the instances' order; the sole start candidate it falls through to starts only if
 * `startCriteriaRefusal` admits the criteria under that deployment's reading. A delivery also answers its receiver's root instance, whose committed step's
 * intents cascade next.
 */
export function publish(
  hooks: Hooks,
  registry: readonly Deployment[],
  instances: readonly Instance[],
  atMs: number,
  publication: Publication,
): Refusable<readonly [readonly Instance[], Resolution, string | null]> {
  const answer = (resolution: Resolution): Refusable<readonly [readonly Instance[], Resolution, string | null]> =>
    ({ ok: true, value: [instances, resolution, null] });
  const formRefusal = publicationFormRefusal(publication);
  if (formRefusal !== null) return refused(instances, formRefusal);
  const readings = registry.map((deployment) => deployment.program.options.messageCorrelation);
  const refusal = criteriaRefusal(readings, publication.mode === PublishMode.StartOnly, publication.criteria);
  if (refusal !== null) return refused(instances, refusal);
  const scope = selected(registry, publication.definition);
  if (scope === undefined) return answer({ tag: ResolutionTag.Rejected, code: "definition-not-deployed" });
  const reached: (readonly [number, OccurrenceRef, MessageChannel])[] = [];
  const refusals: Failure[] = [];
  if (publication.mode !== PublishMode.StartOnly) {
    for (const [index, member] of instances.entries()) {
      if (scope !== null && scope.deploymentId !== member.deployment.deploymentId) continue;
      const receivers = messageReceivers(hooks, member.deployment.program, member.state, publication);
      if (!receivers.ok) refusals.push(receivers.failure);
      else reached.push(...receivers.value.map(([target, channel]) => [index, target, channel] as const));
    }
  }
  const scanRefusal = leastRefusal(refusals, refusalCode);
  if (scanRefusal !== null) return refused(instances, scanRefusal);
  const sole = reached[0];
  if (reached.length > 1) return answer({ tag: ResolutionTag.Ambiguous });
  if (sole !== undefined) {
    const [index, target, channel] = sole;
    const delivery: Input = {
      tag: InputTag.Deliver,
      payload: {
        occurrence: target, trigger: { tag: DeliveryTriggerTag.Message, channel }, correlation: publication.criteria,
        payload: publication.payload, variables: publication.variables, localVariables: publication.localVariables,
        triggeredScopeVariables: publication.triggeredScopeVariables, atMs, conditionChoices: [], issuer: publication.issuer,
        answers: [],
      },
    };
    const member = instances[index];
    if (member === undefined) return { ok: false, error: "candidate-without-instance" };
    const stepped = step(hooks, member.deployment.program, member.state, delivery);
    if (!stepped.ok) {
      const record = recorded(stepped.failure);
      return record.ok ? answer({ tag: ResolutionTag.Failed, target, failure: record.value }) : record;
    }
    const updated = instances.map((candidate, position) => (position === index ? { ...member, state: stepped.value } : candidate));
    return { ok: true, value: [updated, { tag: ResolutionTag.Committed, target, cascade: [] }, stepped.value.instanceId] };
  }
  if (publication.mode === PublishMode.ExecutionsOnly) return answer({ tag: ResolutionTag.NoMatch });
  const starts = startCandidates(registry, scope, publication.message);
  const only = starts[0];
  if (only === undefined) return answer({ tag: ResolutionTag.NoMatch });
  if (starts.length > 1) return answer({ tag: ResolutionTag.Ambiguous });
  const startRefusal = startCriteriaRefusal(only[0].program.options.messageCorrelation, publication.criteria);
  if (startRefusal !== null) return refused(instances, startRefusal);
  const started = startFor(hooks, instances, publication, atMs, ...only);
  if (!started.ok) return started;
  return { ok: true, value: [...started.value, null] };
}
