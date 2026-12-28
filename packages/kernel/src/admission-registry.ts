/**
 * Admission registry, transcribed from `Kernel/AdmissionRegistry.lean`: the first refusal of any element, in program
 * order. Within the kernel only `run.ts` imports it; the package index publishes it to the host and the engine API
 * (guard 4's host clause, `scripts/kernel-guards-host.ts`).
 */
// guard-exception(10): guard 8 pairs this module with `Kernel/AdmissionRegistry.lean` (769 nonblank lines on 2026-12-28, under
// the ceiling and so not split), so a split-off TypeScript module would stand without a Lean pair. 1,237 nonblank lines.
import {
  DeploymentErrors,
  DeploymentFactKind,
  ElementTag,
  EventRoleTag,
  Placement,
  assertNever,
  elementActivity,
  elementEnvelope,
  elementEvent,
  elementExecutionListeners,
  elementGateway,
  elementHeader,
  elementScope,
  elementStart,
  eventPayloadCatch,
  eventPayloadLinkCatch,
  eventPayloadLinkThrow,
  eventPayloadThrow,
  firstOf,
  programChildren,
  programElement,
  programArmedBy,
  programBoundary,
  programInCalledProcess,
  programItemScope,
  programKeepsScope,
  programProcessOf,
  programRootStart,
  programSiblings,
  programSource,
  programStandingStart,
  throwView,
  triggerMessage,
  triggerView,
  workCall,
  workIsUser,
  workReceive,
  ErrorExitCompensation,
  type ActivityPayload,
  type Boundary,
  type CalledProcess,
  type Element,
  type ElementId,
  type Envelope,
  type EventEnvelope, type Expression,
  type ExecutionListener,
  type ScopePayload,
  type EventPayload,
  type Flow,
  type Header,
  type ItemDecl,
  type Mapping,
  type MessageTrigger,
  type ProfileOptions,
  ErrorPathOutputs,
  type Program,
  type QName,
  type RetainedExtension,
  type SignalTrigger,
  valueSourceLiteral,
  noPriorities,
  type Subscription,
  type ThrowView,
  type Priorities,
  copiedMappings,
} from "./il/types.js";
import * as Data from "./admission/data.js";
import * as FlowAdmission from "./admission/flow.js";
import * as FlowCheck from "./admission/flow/check.js";
import * as FlowClosure from "./admission/flow/closure.js";
import * as Concurrency from "./admission/flow/concurrency.js";
import * as Level from "./admission/flow/level.js";
import * as Order from "./admission/flow/order.js";
import * as Decision from "./admission/work/decision.js";
import * as Listeners from "./admission/listeners.js";
import * as Profile from "./admission/profile.js";
import * as Work from "./admission/work.js";
import * as MultiInstance from "./admission/multi-instance.js";
import * as Propagation from "./admission/propagation.js";
import * as Scopes from "./admission/scopes.js";
import * as Subscriptions from "./admission/subscriptions.js";
import * as Starts from "./admission/subscriptions/starts.js";
import { catchWrites, namedAround, namedCalled, namedHere, receivedNames, writes, type NameSet } from "./il/footprint.js";

// The Script Task formats admission accepts, which the host's evaluator must match; `Kernel/AdmissionRegistry.lean`
// imports `Admission.Work` publicly.
export { isJavascriptFormat } from "./admission/work.js";
// The accounts admission compares branches by, which the runner answers for (`run.ts#readsAnswer`).
export { footprint, heldReads, type NameSet } from "./il/footprint.js";

/** Whether an element is some Activity's or Scope's compensation handler. */
function associated(program: Program, id: ElementId): boolean {
  return program.elements.some((element) => elementEnvelope(element)?.compensationHandlers.includes(id) ?? false);
}

/**
 * Refusals an Activity owes because of how it begins. A compensation handler begins as a token would
 * (`feature/work.ts#behaveActivity`), so it may have inputs and do any admitted work.
 */
function activityOrigin(program: Program, header: Header, payload: ActivityPayload): string | null {
  if (Scopes.implicitChild(program, header) && !Work.beginsWithoutToken(payload.work)) return "scope.implicitStart";
  return null;
}

/**
 * Where a compensation handler sits. BPMN 2.0.2 §10.7.1 puts a Compensation Activity "outside the normal flow" and marks
 * it `isForCompensation` (Table 10.3), the one reading of a handler (`elementIsCompensationActivity`), so an associated
 * element without the mark and a marked one with a Sequence Flow, whether an Association names it or not, are refused;
 * CIB refuses both at deployment (`BpmnParse.java:905-910`, `:4327-4337`). A marked one with a boundary Event is refused
 * under every profile (`compensation.handlerBoundary`, CIB-LIM-0096): a handler runs in a compensation context, which its
 * run leaves once the handler completes, so a boundary's path there would have no place to run (`compensation.ts`
 * `handlerCompleted`); BPMN 2.0.2 does not forbid the boundary, and CIB refuses it at deployment, as it parses boundaries
 * before handlers (`BpmnParse.java:729-743`, `:3283-3286`). A marked one with a Multi-Instance loop is refused under
 * every profile (`compensation.handlerMultiInstance`, CIB-DEV-0021): BPMN 2.0.2 lets the two markers stand together
 * (§10.3.3, §10.3.5), while CIB runs the handler once, whatever its loop says. An Event Sub-Process, whose start is
 * `eventSubProcess`, is a handler by that start, not by a mark: it may carry the mark, or a handler list name it, only
 * when the start is a Compensation start, the one Event Sub-Process §10.7.1 and §13.5.5 make a handler
 * (`compensation.handlerEventSubProcessStart`, under every profile). `compensation.ts` `beginHandler` would otherwise
 * begin a listed one as a handler whatever its trigger, and every reader of the mark would take a marked one, which its
 * own trigger starts, for a handler: the closure walk would miss that its end completes its parent (`handler` in
 * `admission/flow/closure.ts`), `deferredPosition` its asynchronous marks. Table 10.3 activates a marked Activity by
 * compensation alone; CIB starts such a one by its trigger (CIB-DEV-0019), makes an Event Sub-Process its scope's
 * handler only from a Compensation start (`BpmnParse.java:1182-1195`) and refuses an Association to one not marked
 * (`:905-910`). `processEventSubProcess` places it, `handlerReference` in `admission/flow.ts` a handler by its subject.
 */
function handlerPlacement(
  program: Program, header: Header, envelope: Envelope, eventSubProcess: Subscription | null,
): string | null {
  if (eventSubProcess !== null) {
    return (envelope.forCompensation || associated(program, header.id)) && !Subscriptions.compensates(eventSubProcess)
      ? "compensation.handlerEventSubProcessStart" : null;
  }
  if (associated(program, header.id) && !envelope.forCompensation) return "compensation.handlerNotForCompensation";
  if (envelope.forCompensation && (envelope.incoming.length > 0 || envelope.outgoing.length > 0)) return "compensation.handlerFlow";
  if (envelope.forCompensation && envelope.boundaries.length > 0) return "compensation.handlerBoundary";
  if (envelope.forCompensation && envelope.multiInstance !== null) return "compensation.handlerMultiInstance";
  return null;
}

/**
 * A compensation handler that is neither an Activity nor a Scope: an Event, a Gateway or a start Event carries no
 * `isForCompensation` mark, which BPMN 2.0.2 gives an Activity alone (§10.7.1, Table 10.3), so an Association naming one
 * is refused as an unmarked handler, under every profile; CIB parses it as an activity without the mark and refuses the
 * Association at deployment (`BpmnParse.java:905-910`). `handlerPlacement` reads the mark of Activities and Scopes, and
 * `compensation.ts` `beginHandler` begins only those.
 */
function handlerKind(program: Program, entry: Element): string | null {
  return elementActivity(entry) === null && elementScope(entry) === null && associated(program, entry.header.id)
    ? "compensation.handlerNotForCompensation" : null;
}

/**
 * BPMN 2.0.2 §13.5.5 contains a Compensation Event Sub-Process "within a Process or a Sub-Process"; CIB refuses one at
 * Process level (`BpmnParse.java:1187-1190`, CIB-LIM-0044), whose records would come from the calling hierarchy.
 */
function processEventSubProcess(header: Header, payload: ScopePayload): string | null {
  const start = Scopes.eventSubProcessOf(payload);
  return header.parent === null && start !== null && Subscriptions.compensates(start[0]) ? "compensation.processEventSubProcess" : null;
}

/**
 * Whether `element` runs as a compensation handler: an Activity or Scope marked for compensation, or a Compensation
 * Event Sub-Process, either of which may run after the occurrences enclosing it ended.
 */
function compensationHandler(element: Element): boolean {
  const scope = elementScope(element);
  const start = scope === null ? null : Scopes.eventSubProcessOf(scope[1]);
  return (elementEnvelope(element)?.forCompensation ?? false) || (start !== null && Subscriptions.compensates(start[0]));
}

/**
 * The items the Scopes enclosing `id` declare, `id` itself included, and those among them no compensation handler
 * stands between: the items `id` may name, and the framed ones (`Data.ItemAccess`).
 */
function enclosingItems(program: Program, id: ElementId | null): readonly [string[], string[]] {
  const accessible: string[] = [];
  const framed: string[] = [];
  let handled = false;
  let current = id;
  for (let fuel = program.elements.length + 1; fuel > 0 && current !== null; fuel -= 1) {
    const element = programElement(program, current);
    if (element === null) break;
    const own = elementScope(element)?.[1].items ?? [];
    accessible.push(...own);
    if (!handled) framed.push(...own);
    handled ||= compensationHandler(element);
    current = elementHeader(element).parent;
  }
  return [accessible, framed];
}

/**
 * The first name of a Scope's item the model names at `element` from outside that Scope, in whatever place names a variable.
 * BPMN 2.0.2 §10.4.1 lets only a Scope's contents access its items, and a frame shows an item only in its Scope (`state.ts`
 * `shows`), so a value such an element wrote or meant to read under this name would be hidden from it. The whole program
 * counts, since `programItemScope` tells an item by its identifier alone.
 */
function itemNamedOutside(program: Program, element: Element): string | null {
  if (Data.scopedItems(program).length === 0) return null;
  const names = ({ names: listed, texts }: NameSet): string[] => [...listed, ...(texts ?? []).flatMap(Data.juelNames)];
  const outside = (scope: ElementId | null, named: readonly string[]): string | null =>
    named.find((name) => programItemScope(program, name) !== null && !enclosingItems(program, scope)[0].includes(name)) ?? null;
  const { id, parent } = elementHeader(element);
  const { reads, writes: written } = namedHere(program, element);
  const received = receivedNames(element);
  return outside(id, [...names(reads).filter((name) => !received.includes(name)), ...names(written)]) ??
    (elementScope(element) === null ? null : outside(parent, names(namedAround(program, element)))) ?? outside(null, names(namedCalled(element)));
}

/** The site of an expression in `id`'s scope: its Data Associations name the items of the Scopes enclosing it. */
function site(program: Program, id: ElementId | null): Data.Site {
  const [accessible, framed] = enclosingItems(program, id);
  return {
    counters: MultiInstance.countersAt(program, id),
    hidden: [],
    items: { declared: Data.scopedItems(program), sources: accessible, targets: accessible, framed },
  };
}

/** How a subscription in the scope of `id` reads an expression of its trigger: the Core JUEL table at that site. */
function subscriptionReading(program: Program, id: ElementId | null): Subscriptions.Reading {
  return {
    juel: (nodes) => Data.juelNodes(nodes, site(program, id)),
    dates: (nodes) => Data.juelNodes(nodes, { ...site(program, id), dates: true }),
    name: (name) => Data.juelName(site(program, id), name),
  };
}

/** How a throw Event in `header`'s place reads its trigger's expressions and its mappings. */
/**
 * Where the element `target` a Compensation throw in `header`'s place names lies: at the throw's level, else, when the
 * throw sits directly in an Event Sub-Process, at that Event Sub-Process's level, which a Compensation one makes visible
 * (BPMN 2.0.2 Tables 10.88 and 10.89). A Sub-Process of any kind is an Activity.
 */
function compensationTarget(program: Program, header: Header, target: ElementId): Propagation.Reference {
  const element = programElement(program, target);
  const activity = element !== null && (elementActivity(element) !== null || elementScope(element) !== null);
  const lies = (place: Header): boolean => programSiblings(program, place).some((entry) => elementHeader(entry).id === target);
  if (lies(header)) return { level: Propagation.ReferenceLevel.Visible, activity };
  const parent = header.parent === null ? null : programElement(program, header.parent);
  const scope = parent === null ? null : elementScope(parent);
  const start = scope === null ? null : Scopes.eventSubProcessOf(scope[1]);
  if (scope === null || start === null || !lies(scope[0])) return { level: Propagation.ReferenceLevel.Elsewhere, activity };
  return {
    level: Subscriptions.compensates(start[0]) ? Propagation.ReferenceLevel.Visible : Propagation.ReferenceLevel.EventSubProcessParent,
    activity,
  };
}

function throwSite(program: Program, header: Header, envelope: EventEnvelope): Propagation.ThrowSite {
  const reading = subscriptionReading(program, header.id);
  return {
    signalAddress: (signalRef, name) => Subscriptions.signalAddress(program.options, reading, false, signalRef, name),
    eventsExpression: (refusal, expression) => Subscriptions.eventsExpression(program.options, reading, refusal, expression),
    mappings: (list) => Data.mappings(program.options, [[typed(program, header, [], site(program, header.id)), list]]) ??
      Data.copies(program.options.deploymentErrors, list),
    delegateRoot: (token) => Work.delegateRoot(program, token),
    literal: (value) => Data.literal(program.options.bounds, value),
    reference: (target) => compensationTarget(program, header, target),
    envelope,
  };
}

function targets(mappings: readonly Mapping[]): string[] {
  return mappings.map((entry) => entry.target);
}

/** The ItemAwareElements of the process `header`'s element belongs to (`Program.declarations`). */
function declarations(program: Program, header: Header): readonly ItemDecl[] {
  return programProcessOf(program, header)?.declarations ?? program.declarations;
}

/**
 * `site` with the ItemAwareElements of `header`'s process and the Data Outputs its record carries, keyed as its Data
 * Associations read them (`Data.Site`).
 */
function typed(program: Program, header: Header, outputs: readonly ItemDecl[], here: Data.Site): Data.Site {
  return { ...here, typing: declarations(program, header), outputs };
}

/**
 * A subscription's outputs read and write in the scope of `id`; `owner` is the element that carries it, whose catch Data
 * Outputs its outputs read by their names (`feature/work.ts` `triggerActivity`).
 */
function subscriptionData(program: Program, owner: Header, id: ElementId | null, subscription: Subscription): string | null {
  const outputs = subscription.dataOutputs.map((output) => ({ ...output, id: output.name ?? output.id }));
  return Subscriptions.carried(subscription) ?? firstOf(subscription.dataOutputs, Data.declaration) ??
    Data.mappings(program.options, [[typed(program, owner, outputs, site(program, id)), subscription.outputs]]) ??
    MultiInstance.counterTarget(MultiInstance.countersAt(program, id), targets(subscription.outputs));
}

/**
 * A boundary belongs to its host's body, so its outputs are in the scope enclosing the host; its envelope
 * and its outflow (`FlowAdmission.continues`) follow its data.
 */
function boundaryData(program: Program, host: Header, boundaries: readonly Boundary[]): string | null {
  for (const boundary of boundaries) {
    const refused = subscriptionData(program, host, host.parent, boundary.subscription) ??
      // A boundary's marks are its host's `deferredPosition`'s (`boundaryPosition` in `admission/work.ts`).
      Work.eventEnvelope(Subscriptions.retryCycleAdmitted, null, false, boundary.envelope) ??
      (Subscriptions.compensates(boundary.subscription) ? null : FlowAdmission.continues(program.options, boundary.outgoing));
    if (refused !== null) return refused;
  }
  return null;
}

/**
 * An element's own data: its envelope's mappings, each at its site, and the outputs it writes in its scope, which
 * `counterTarget` checks after `activityLoop` has refused a looping element's own outputs. A looping element's own
 * inputs may not read its instance (`ownInputNames`). Its inputs read the enclosing context into its own Data Inputs,
 * its outputs read inside it and write the enclosing context, and its loop reads and writes the enclosing context, so a
 * Scope's own items are visible only to its output sources; the items framed are `header`'s own. `dataOutputs` are the
 * Data Outputs its work record carries (`ReceiveWork.dataOutputs`).
 */
function envelopeData(program: Program, header: Header, envelope: Envelope, dataOutputs: readonly ItemDecl[]): string | null {
  const here = typed(program, header, dataOutputs, site(program, header.id));
  const outside = site(program, header.parent).items;
  const hidden = envelope.multiInstance === null ? [] : MultiInstance.ownInputNames(program.options, envelope.multiInstance);
  const inputs = { ...here, hidden, items: { ...here.items, sources: outside.sources, targets: [] } };
  const outputs = { ...here, items: { ...here.items, targets: outside.targets } };
  const loop = { ...here, items: { ...here.items, sources: outside.sources, targets: outside.targets } };
  return firstOf(dataOutputs, Data.declaration) ?? Data.envelope(program.options, inputs, outputs, loop, envelope);
}

function outputTargets(program: Program, header: Header, outputs: readonly Mapping[]): string | null {
  return MultiInstance.counterTarget(MultiInstance.countersAt(program, header.id), targets(outputs));
}

/** The first refusal among `checks`, evaluated lazily in order. */
function first(...checks: readonly (() => string | null)[]): string | null {
  for (const check of checks) {
    const refused = check();
    if (refused !== null) return refused;
  }
  return null;
}

/** Where an element sits for a Cancel End: directly in a Transaction with or without a Cancel boundary, or not. */
function cancelSite(program: Program, header: Header): Propagation.CancelSite {
  const parent = header.parent === null ? null : programElement(program, header.parent);
  const scope = parent === null ? null : elementScope(parent);
  if (scope === null || !Scopes.isTransaction(scope[1])) return Propagation.CancelSite.Outside;
  return scope[1].envelope.boundaries.some(Subscriptions.cancels) ? Propagation.CancelSite.Caught : Propagation.CancelSite.Uncaught;
}

/** What an element throws, if it is a throw Event. */
function thrown(entry: Element): readonly [Header, ThrowView] | null {
  const event = elementEvent(entry);
  const record = event === null ? null : eventPayloadThrow(event[1]);
  return event === null || record === null ? null : [event[0], throwView(record)];
}

function eventRole(program: Program, header: Header, payload: EventPayload): string | null {
  const refs = Subscriptions.definitionRefs(payload.definitionRefs);
  if (refs !== null) return refs;
  const role = payload.role;
  switch (role.tag) {
    case EventRoleTag.Catch:
      return Subscriptions.catchEvent(program.options, subscriptionReading(program, header.id), role.subscription) ?? subscriptionData(program, header, header.id, role.subscription);
    case EventRoleTag.Throw:
      return Propagation.throwRecord(program.options, throwSite(program, header, payload.envelope), cancelSite(program, header), payload.placement, role.record,
        payload.alternativeThrows);
    case EventRoleTag.LinkCatch:
    case EventRoleTag.LinkThrow:
      return FlowAdmission.link(program, header, payload);
  }
  return assertNever(role);
}

/**
 * An Event Sub-Process's start and whether it interrupts its parent (`Subscriptions.startInterrupts`), `null` for any other
 * Scope: admission's one reading of an Event Sub-Process's interruption.
 */
function eventSubProcessReading(payload: ScopePayload): readonly [Subscription, boolean] | null {
  const read = Scopes.eventSubProcessOf(payload);
  return read === null ? null : [read[0], Subscriptions.startInterrupts(read[0], read[1])];
}

/** Whether a Scope is an interrupting Event Sub-Process. */
function interruptingEventSubProcess(payload: ScopePayload): boolean {
  return eventSubProcessReading(payload)?.[1] === true;
}

/**
 * Lean's `carriesRaise`: whether an element is an Event Sub-Process whose start catches a raise (`Subscriptions.catchView`),
 * whose begin a search hands the raise's unoffered writes (`feature/propagation.ts`, `carryUnoffered`).
 */
function carriesRaise(entry: Element): boolean {
  const scope = elementScope(entry);
  const reading = scope === null ? null : eventSubProcessReading(scope[1]);
  return reading !== null && Subscriptions.catchView(reading[0]).raised;
}

/** The starts of the Event Sub-Processes among `elements`, in document order. */
function eventSubProcessStarts(elements: readonly Element[]): readonly (readonly [Subscription, boolean])[] {
  return elements.flatMap((entry) => {
    const scope = elementScope(entry);
    const start = scope === null ? null : eventSubProcessReading(scope[1]);
    return start === null ? [] : [start];
  });
}

/**
 * A process level, the root's or a called process's, holds a start Event. BPMN 2.0.2 §10.5.2 lets a process
 * without an End Event start implicitly but requires a start Event beside an End Event; the kernel implements no
 * implicit start of a process level, and pinned CIB refuses deploying any process without a start Event
 * (`BpmnParse.java:966-968`), so admission refuses it under every profile (CIB-LIM-0056). An instantiating Event-Based
 * Gateway or Receive Task, which BPMN lets start a process without one (§10.6.6, §10.3.3), is refused first as itself.
 */
function processStart(elements: readonly Element[]): string | null {
  return elements.some((entry) => elementStart(entry) !== null) ? null : "process.withoutStart";
}

/**
 * The Event Sub-Processes declared together at one process level, the root's or a called process's; a Scope's are
 * taken with the Scope (`element`).
 */
function processEventSubProcesses(elements: readonly Element[]): string | null {
  return Subscriptions.eventSubProcessDeclarations(eventSubProcessStarts(elements));
}

/** The process level holding the parentless element `id`: the root (`null`) or a called process's definition. */
function processLevel(program: Program, id: ElementId): Subscriptions.EventScope {
  const process = program.processes.find((candidate) => candidate.children.includes(id));
  return { tag: Subscriptions.EventScopeTag.Process, definition: process === undefined ? null : process.definition };
}

/**
 * Lean's `eventSite`: what `Work.deferredPosition` reads of an element's site (`Work.EventSite`), each part from its
 * owner: of an Event, whether an Event-Based Gateway arms it (`programArmedBy`) and what its throw does
 * (`Propagation.throwReading`); of an Activity or Scope, which of its boundaries catch compensation
 * (`Subscriptions.compensates`); of a Scope, whether a child is an Event Sub-Process (`eventSubProcessStarts`);
 * `noEventSite` for every other element.
 */
function eventSite(program: Program, entry: Element): Work.EventSite {
  const compensationBoundaries = (elementEnvelope(entry)?.boundaries ?? [])
    .filter((boundary) => Subscriptions.compensates(boundary.subscription)).map((boundary) => boundary.id);
  const scope = elementScope(entry);
  const eventSubProcesses = scope !== null && eventSubProcessStarts(
    scope[1].children.flatMap((child) => { const found = programElement(program, child); return found === null ? [] : [found]; }),
  ).length > 0;
  const event = elementEvent(entry);
  if (event === null) return { ...Work.noEventSite, keepsScope: programKeepsScope(program, entry), compensationBoundaries, eventSubProcesses };
  const record = eventPayloadThrow(event[1]);
  const thrown = record === null
    ? null
    : Propagation.throwReading(program.options, neutralSite, Propagation.CancelSite.Caught, record);
  return {
    eventBasedTarget: programArmedBy(program, event[1]) !== null,
    endOnly: thrown !== null && thrown.endOnly !== null,
    keepsScope: programKeepsScope(program, entry),
    compensationBoundaries,
    eventSubProcesses: false,
  };
}

/**
 * What `sites` reads of each subscription an element declares, if it is of the compared kind: a boundary's, a Receive
 * Task's own Message, an Event Sub-Process start's, a catch Event's and a root start's trigger.
 */
interface Picks<T> {
  readonly attached: (boundary: Boundary) => T | null;
  readonly received: (work: ActivityPayload["work"]) => T | null;
  readonly handled: (start: Subscription) => T | null;
  readonly caught: (subscription: Subscription) => T | null;
  readonly started: (start: Subscription) => T | null;
}

/**
 * An element's subscriptions of one kind in CIB's event scopes, each also declared with its start mark:
 * - a boundary in its host, or in the host's Multi-Instance body when the host loops (`BpmnParse.java:3290-3301`,
 *   `getMultiInstanceScope` `:3388-3393`, declared at `:3439`, `:3455`);
 * - a Receive Task's own Message in the Receive Task, which its boundaries share unless it loops (`:2753-2760`);
 * - an Event Sub-Process start in the scope holding the Event Sub-Process (`:1112`), unmarked
 *   (`parseEventDefinitionForSubprocess`, `:3499-3503`), so a boundary of that Sub-Process shares it;
 * - an Event-Based Gateway arm in the gateway (`:1526-1527`, parsed from the gateway at `:2132`), any other catch in
 *   itself (`:1529-1530`), declared at `:1596`, `:3520`;
 * - a root start in its process, marked (Message `:1026-1032`, Signal `:1033-1037`, `:3518`), apart from that level's
 *   Event Sub-Process starts.
 * A start nested in a Scope is taken with its Event Sub-Process.
 */
function sites<T>(program: Program, picks: Picks<T>, entry: Element): Subscriptions.Site<T>[] {
  const id = elementHeader(entry).id;
  const own: Subscriptions.EventScope = { tag: Subscriptions.EventScopeTag.Element, id };
  const declared = (scope: Subscriptions.EventScope, start: boolean, trigger: T | null): Subscriptions.Site<T>[] =>
    trigger === null ? [] : [{ scope, start, trigger }];
  const envelope = elementEnvelope(entry);
  const attached = envelope === null ? [] : envelope.boundaries.flatMap((attachedBoundary) => declared(
    envelope.multiInstance === null ? own : { tag: Subscriptions.EventScopeTag.Body, host: id }, false, picks.attached(attachedBoundary)));
  const activityEntry = elementActivity(entry);
  const received = activityEntry === null ? [] : declared(own, false, picks.received(activityEntry[1].work));
  const scopeEntry = elementScope(entry);
  const handler = scopeEntry === null ? null : Scopes.eventSubProcessOf(scopeEntry[1]);
  const handled = scopeEntry === null || handler === null ? [] : declared(scopeEntry[0].parent === null
    ? processLevel(program, id)
    : { tag: Subscriptions.EventScopeTag.Element, id: scopeEntry[0].parent }, false, picks.handled(handler[0]));
  const eventEntry = elementEvent(entry);
  const caughtSubscription = eventEntry === null ? null : eventPayloadCatch(eventEntry[1]);
  const gateway = eventEntry === null ? null : programArmedBy(program, eventEntry[1]);
  const caught = caughtSubscription === null ? [] : declared(
    gateway === null ? own : { tag: Subscriptions.EventScopeTag.Element, id: gateway }, false, picks.caught(caughtSubscription));
  const startEntry = elementStart(entry);
  const started = startEntry === null || startEntry[0].parent !== null || startEntry[1].subscription === null
    ? [] : declared(processLevel(program, id), true, picks.started(startEntry[1].subscription));
  return [...attached, ...received, ...handled, ...caught, ...started];
}

const messages: Picks<MessageTrigger> = {
  attached: (boundary) => triggerMessage(boundary.subscription.trigger),
  received: (work) => workReceive(work)?.message ?? null,
  handled: (start) => triggerMessage(start.trigger),
  caught: (subscription) => triggerMessage(subscription.trigger),
  started: (start) => triggerMessage(start.trigger),
};

const signalTriggers: Picks<SignalTrigger> = {
  attached: (boundary) => triggerView(boundary.subscription.trigger).signal,
  received: () => null,
  handled: (start) => triggerView(start.trigger).signal,
  caught: (subscription) => triggerView(subscription.trigger).signal,
  started: (start) => triggerView(start.trigger).signal,
};

/**
 * Lean's `publishedReferences`: the Message, Interface, Operation and Signal identifiers the program's subscriptions and
 * Signal throws reference, with repeats: what a host publishes of them beside an occurrence or start waiting on them and
 * in a throw's broadcast. A Message throw's references reach no runtime output, so they are not listed. A pure query: the
 * host applies its own bound.
 */
export function publishedReferences(program: Program): readonly string[] {
  const subscribed = program.elements.flatMap((entry) => [
    ...sites(program, messages, entry).flatMap(({ trigger }) => [trigger.messageRef, trigger.interfaceRef, trigger.operationRef]),
    ...sites(program, signalTriggers, entry).map(({ trigger }) => trigger.signalRef?.localName ?? null),
    thrown(entry)?.[1].signal?.signalRef?.localName ?? null,
  ]);
  return subscribed.filter((id): id is string => id !== null);
}

/**
 * Lean's `publishedNames`: the literal Message names, and what the profile publishes of each Signal beside its identifier
 * (`Subscriptions.publishedSignalNames`), of the program's subscriptions and Signal throws, with repeats; the host bounds
 * each by `nameWithinBound`. A name an expression gives is bounded where it is evaluated. A Message throw's name reaches
 * no runtime output, so it is not listed.
 */
export function publishedNames(program: Program): readonly string[] {
  const signalNames = (trigger: SignalTrigger): readonly string[] =>
    Subscriptions.publishedSignalNames(program.options, trigger.signalRef, trigger.name);
  return program.elements.flatMap((entry) => {
    const thrownSignal = thrown(entry)?.[1].signal ?? null;
    return [
      ...sites(program, messages, entry).flatMap(({ trigger }) => {
        const name = trigger.name === null ? null : valueSourceLiteral(trigger.name);
        return name === null ? [] : [name];
      }),
      ...sites(program, signalTriggers, entry).flatMap(({ trigger }) => signalNames(trigger)),
      ...(thrownSignal === null ? [] : signalNames(thrownSignal)),
    ];
  });
}

/**
 * The Signals admission reads where it admits them: a boundary's and a catch Event's (`caught`), an Event Sub-Process
 * start's and a root start's (`triggered`).
 */
function signals(options: ProfileOptions): Picks<SignalTrigger> {
  return {
    attached: (boundary) => Subscriptions.caught(options, Subscriptions.unread, boundary.subscription).signal,
    received: () => null,
    handled: (start) => Starts.triggered(options, Subscriptions.unread, true, start.trigger).signal,
    caught: (subscription) => Subscriptions.caught(options, Subscriptions.unread, subscription).signal,
    started: (start) => Starts.triggered(options, Subscriptions.unread, false, start.trigger).signal,
  };
}

/** The Signal names of the whole program: of every Signal it references, then of the subscriptions of each event scope. */
function signalDeclarations(program: Program): string | null {
  const subscribed = program.elements.flatMap((entry) => sites(program, signals(program.options), entry));
  const throws = program.elements.flatMap((entry) => {
    const signal = thrown(entry)?.[1].signal ?? null;
    return signal === null ? [] : [signal];
  });
  return Subscriptions.signalDefinitionNames(program.options, [...subscribed.map((site) => site.trigger), ...throws]) ??
    Subscriptions.signalNames(program.options, subscribed);
}

/**
 * An element's own check: its origin's (`Data.origin`), which every kind shares, then whether it may be a compensation
 * handler (`handlerKind`), then its kind's (`kindChecks`), then its asynchronous continuations' run order (`Work.deferredContinuation`), then whether a framed or
 * raise-carrying occurrence of it may hold (`Concurrency.heldFrame`, `carriesRaise`). `throws` is `kindChecks`'s.
 */
function element(program: Program, throws: readonly Element[], entry: Element): string | null {
  return Data.origin(program, entry.header) ?? handlerKind(program, entry) ?? kindChecks(program, throws, entry) ??
    Work.deferredContinuation(program.options.branchSchedule, eventSite(program, entry), entry) ??
    Concurrency.heldFrame(program, entry, carriesRaise(entry));
}

/**
 * The checks an element's kind runs, after its origin's (`element`). `throws` lists the program's throws that begin
 * compensation handlers: its Compensation throws and Cancel Ends.
 */
function kindChecks(program: Program, throws: readonly Element[], entry: Element): string | null {
  const header = entry.header;
  const loopExpression = (counters: boolean, expression: Expression): string | null =>
    Data.loopExpression(program.options.bounds, counters, expression);
  const loopCardinality = (count: Expression): string | null => Data.loopCardinality(program.options.bounds, count);
  switch (entry.tag) {
    case ElementTag.Activity: {
      const payload = entry.payload;
      const call = workCall(payload.work);
      const loop = payload.envelope.multiInstance;
      return first(
        () => envelopeData(program, header, payload.envelope, workReceive(payload.work)?.dataOutputs ?? []),
        () => Work.handlerCount(payload.envelope),
        () => Work.jobs(Subscriptions.retryCycleAdmitted, payload.envelope),
        () => (call === null
          ? null
          : Data.mappings(program.options, [[site(program, header.id), copiedMappings(call.inputs)],
            [site(program, header.id), copiedMappings(call.outputs)]]) ??
            firstOf(call.businessKeys, (key) => Data.valueSource(program.options, site(program, header.id), true, key)) ??
            Data.copies(program.options.deploymentErrors, copiedMappings([...call.inputs, ...call.outputs]))),
        () => Work.activity(program, header, payload,
          (dates, expression) => Data.loopAt(program.options.bounds, { ...site(program, header.id), dates }, expression)),
        () => activityOrigin(program, header, payload),
        () => handlerPlacement(program, header, payload.envelope, null),
        () => (loop === null ? null
          : MultiInstance.activityLoop(program.options, loopExpression, loopCardinality, Work.instanceBody(payload.work),
            payload.envelope, loop)),
        () => outputTargets(program, header, [...payload.envelope.outputs, ...copiedMappings(call?.outputs ?? [])]),
        () => Subscriptions.boundaries(program.options, subscriptionReading(program, header.parent),
          { transaction: false, escalation: workIsUser(payload.work) || call !== null }, payload.envelope.boundaries),
        () => Subscriptions.payloadHostLocal(payload.envelope.inputs.map((input) => input.target), payload.envelope.boundaries),
        () => boundaryData(program, header, payload.envelope.boundaries),
        () => Scopes.nestedCompensation(program, interruptingEventSubProcess, throws, header, payload.envelope),
        () => Order.boundaryDependency(program, header),
      );
    }
    case ElementTag.Scope: {
      const payload = entry.payload;
      const subProcess = Scopes.eventSubProcessOf(payload);
      return first(
        () => envelopeData(program, header, payload.envelope, []),
        () => Work.handlerCount(payload.envelope),
        () => Work.jobs(Subscriptions.retryCycleAdmitted, payload.envelope),
        () => Scopes.scope(program, header, payload),
        () => handlerPlacement(program, header, payload.envelope, subProcess === null ? null : subProcess[0]),
        () => processEventSubProcess(header, payload),
        // A Sub-Process instance submits no output data item, so `submits` is false (PC-MI-10).
        () => (payload.envelope.multiInstance === null
          ? null
          : MultiInstance.activityLoop(program.options, loopExpression, loopCardinality, false, payload.envelope,
            payload.envelope.multiInstance)),
        () => outputTargets(program, header, payload.envelope.outputs),
        () => {
          const read = eventSubProcessReading(payload);
          return read === null ? null : Subscriptions.carried(read[0]) ?? Subscriptions.eventSubProcess(read[0], read[1]) ??
            Subscriptions.eventSubProcessStartEvent(read[0], programChildren(program, header.id).flatMap((child) => {
              const subscription = elementStart(child)?.[1].subscription ?? null;
              return subscription === null ? [] : [subscription];
            }));
        },
        () => Subscriptions.eventSubProcessDeclarations(eventSubProcessStarts(programChildren(program, header.id))),
        () => Subscriptions.boundaries(
          program.options, subscriptionReading(program, header.parent), { transaction: Scopes.isTransaction(payload), escalation: true },
          payload.envelope.boundaries),
        () => Subscriptions.payloadHostLocal(payload.envelope.inputs.map((input) => input.target), payload.envelope.boundaries),
        () => boundaryData(program, header, payload.envelope.boundaries),
        () => Scopes.nestedCompensation(program, interruptingEventSubProcess, throws, header, payload.envelope),
        () => Order.boundaryDependency(program, header),
      );
    }
    case ElementTag.Event:
      return FlowAdmission.endOutflow(entry.payload) ?? eventRole(program, header, entry.payload) ??
        // An intermediate or End Event's marks stand jobs at the positions `deferredPosition` admits.
        Work.eventEnvelope(Subscriptions.retryCycleAdmitted, null, entry.payload.placement === Placement.Finish, entry.payload.envelope) ??
        (entry.payload.placement === Placement.Finish || eventPayloadLinkThrow(entry.payload) !== null
          ? null
          : FlowAdmission.continues(program.options, entry.payload.outgoing)) ??
        (eventPayloadLinkCatch(entry.payload) !== null ? null : FlowAdmission.isEntered(entry.payload));
    case ElementTag.Gateway:
      return FlowAdmission.gateway(program, entry.payload) ??
        // A Gateway's marks stand jobs at the positions `deferredPosition` admits.
        Work.eventEnvelope(Subscriptions.retryCycleAdmitted, null, false, entry.payload.envelope);
    case ElementTag.Start: {
      const subscription = entry.payload.subscription;
      return first(
        () => Work.startExtensions(program.options, {
          processLevel: header.parent === null, called: programInCalledProcess(program, header.id),
          named: FlowAdmission.siblingStarts(program, header).flatMap(([, payload]) => (payload.initiator === null ? [] : [payload.initiator])),
        }, FlowAdmission.initialStart(program, header), entry.payload),
        () => FlowAdmission.startCombination(program, header),
        () => Scopes.subProcessStart(program, header, entry.payload),
        () => (subscription === null
          ? null
          : Starts.start(program.options, subscriptionReading(program, header.id), header.parent !== null, subscription) ??
            subscriptionData(program, header, header.id, subscription)),
        // A process-level start's Timer job is no job the kernel fails (`timerStart` in `population/timers.ts`), so only an
        // empty cycle is admitted, which leaves its `asyncBefore` job the profile's default (`retryCycleOf`, R-37).
        () => Work.eventEnvelope(
          header.parent !== null ? Subscriptions.retryCycleAdmitted : (text: string) => text.length === 0,
          Work.startPosition(header.parent === null && programInCalledProcess(program, header.id), entry.payload.envelope), false,
          entry.payload.envelope),
        () => FlowAdmission.startFlows(program, header, entry.payload),
      );
    }
  }
  return assertNever(entry);
}

/** Whether a Terminate ends a Sub-Process or a called process's level, which ends the called instance, not the caller. */
function terminatedScope(program: Program): boolean {
  return program.elements.some((entry) => {
    const throw_ = thrown(entry);
    return throw_ !== null && (throw_[0].parent !== null || programInCalledProcess(program, throw_[0].id)) &&
      throw_[1].terminates;
  });
}

/** Whether the program has an interrupting Event Sub-Process. */
function interruptedScope(program: Program): boolean {
  return program.elements.some((entry) => {
    const scope = elementScope(entry);
    return scope !== null && interruptingEventSubProcess(scope[1]);
  });
}

/** Whether the program has a Multi-Instance loop, which `admission/profile.ts` reads. */
function loops(program: Program): boolean {
  return program.elements.some((entry) => (elementEnvelope(entry)?.multiInstance ?? null) !== null);
}

/**
 * Whether a Sub-Process an Error can leave retains compensable work: an element with a compensation handler lies in a
 * Sub-Process, or is itself a looping one, whose body retains its instances' records until the loop ends. Any work may
 * raise an Error, so every such Sub-Process counts.
 */
function errorExit(program: Program): boolean {
  return program.elements.some((entry) =>
    (elementHeader(entry).parent !== null || (elementScope(entry)?.[1].envelope.multiInstance ?? null) !== null) &&
    (elementEnvelope(entry)?.compensationHandlers.length ?? 0) > 0);
}

/** Whether a Multi-Instance Task or Call has a compensation handler. */
function loopedHandler(program: Program): boolean {
  return program.elements.some((entry) => {
    const activity = elementActivity(entry);
    return activity !== null && activity[1].envelope.multiInstance !== null && activity[1].envelope.compensationHandlers.length > 0;
  });
}

/** A throw site that refuses nothing, for reading what a throw does rather than whether it is admitted. */
const neutralSite: Propagation.ThrowSite = {
  signalAddress: () => null,
  eventsExpression: () => null,
  mappings: () => null,
  delegateRoot: () => null,
  literal: () => null,
  reference: () => ({ level: Propagation.ReferenceLevel.Elsewhere, activity: false }),
  envelope: {
    asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: noPriorities, listeners: [],
  },
};

/**
 * What `admission/flow/closure.ts`'s closure walk reads beyond the IL's footprints, each part from its owner: what an element
 * and a fired boundary write (`il/footprint.ts` `writes`, `catchWrites`), whether a work may raise (`admission/work.ts`
 * `traits`), whether a catch catches a raise, which Error codes it takes or whether it starts compensation
 * (`admission/subscriptions.ts`), whether a throw raises, with which Error code, escalates or begins compensation
 * handlers (`admission/propagation.ts` `throwReading`), a loop's own names, whether it may run no instance and whether an
 * instance's completion may begin another (`admission/multi-instance.ts`), and whether a Scope is an interrupting Event
 * Sub-Process (`interruptingEventSubProcess`).
 */
function reading(program: Program): FlowClosure.Reading {
  const thrownOf = (element: Element): Propagation.Thrown | null => {
    const event = elementEvent(element);
    const record = event === null ? null : eventPayloadThrow(event[1]);
    return record === null ? null : Propagation.throwReading(program.options, neutralSite, Propagation.CancelSite.Caught, record);
  };
  const traits = (element: Element): Work.Traits | null => {
    const activity = elementActivity(element);
    return activity === null ? null : Work.traits(activity[1].work);
  };
  const loop = (element: Element) => elementEnvelope(element)?.multiInstance ?? null;
  // Any raise counts, not only an Error's: `Laws.Flow.ExitCompensates` reads the same over-approximation.
  const exits = (element: Element): boolean => program.options.errorExitCompensation === ErrorExitCompensation.CompensatesContained &&
    (traits(element)?.raises === true || thrownOf(element)?.raises === true);
  const read: FlowClosure.Reading = {
    writes,
    locals: (element) => {
      const found = loop(element);
      return found === null ? [] : MultiInstance.loopLocals(found);
    },
    fires: (attached) => ({ names: catchWrites(attached.subscription), all: false }),
    raises: (element) => traits(element)?.raises === true || thrownOf(element)?.raises === true,
    catchesRaise: (subscription) => Subscriptions.catchView(subscription).raised,
    compensates: (element) => thrownOf(element)?.compensates === true || exits(element),
    exitCompensates: exits,
    compensationStart: Subscriptions.compensates,
    mayRunNone: (element) => {
      const found = loop(element);
      return found !== null && MultiInstance.mayRunNone(found);
    },
    nextInstance: (element) => {
      const found = loop(element);
      return found !== null && MultiInstance.beginsNext(program.options, found);
    },
    runsAtOnce: (element) => {
      const found = loop(element);
      return found !== null && MultiInstance.runsAtOnce(found);
    },
    interrupts: (element) => {
      const scope = elementScope(element);
      return scope !== null && interruptingEventSubProcess(scope[1]);
    },
    errorCode: (element) => thrownOf(element)?.errorCode ?? (traits(element)?.raises === true ? { code: null } : null),
    catchesError: Subscriptions.catchesError,
    escalates: (element) => thrownOf(element)?.escalates === true,
    begins: [],
    releases: Level.unblocks(program),
  };
  return { ...read, begins: FlowCheck.handlersBegun(read, program) };
}

/**
 * What one closure from `begun` may reach and write, ascending out of Scopes and called processes: the walk every
 * closure of a run is held to by the closure law (`packages/differential/test/closure-reach.integration-test.ts`).
 */
export function closureReach(program: Program, begun: readonly FlowClosure.Visit[]): FlowClosure.Closure {
  return FlowClosure.closureWalk(reading(program), program, { stop: FlowAdmission.awaitsStimulus, ascends: true }, begun);
}

/**
 * Lean's `startLanding`: where `closureReach`'s walk of a start input that starts the root start Event `id` begins: an
 * unmarked start lands where its entry does (`startEntered` in `admission/flow/concurrency.ts`), the root level's
 * Conditional Event Sub-Processes included, so an interrupting one that leaves the start unbegun too; a start whose
 * `asyncBefore` stands its job (R-37) lands nowhere, its run being the job's (`jobLanding`).
 */
export function startLanding(program: Program, id: ElementId): FlowClosure.Visit[] {
  const start = programRootStart(program, id);
  const element = programElement(program, id);
  return start === null || element === null || start.envelope.asyncBefore ? [] : Concurrency.startEntered(program, element);
}

/**
 * Lean's `jobLanding`: where `closureReach`'s walk of a job's run on the element or boundary `id` begins: a run that
 * begins its element afresh (`JobPhaseView.beginsAfresh`) enters it, so a Scope's run, an Event Sub-Process's that
 * stood its `asyncBefore` (R-06) or a Sub-Process's, enters its interior as any entry does, and a root start's lands
 * where its entry does (`startEntered`); any other completes its element, whose anchor left already; a boundary's job
 * fires the boundary afresh, leaving by its flows. Admission's own walks cross a job's mark inline, holding every run
 * within the closure that stood its job, so only the closure law walks from here.
 */
export function jobLanding(program: Program, id: ElementId, beginsAfresh: boolean): FlowClosure.Visit[] {
  const element = programElement(program, id);
  if (element !== null) {
    if (!beginsAfresh) return [FlowClosure.toComplete(element)];
    return programStandingStart(program, id) !== null ? Concurrency.startEntered(program, element) : [FlowClosure.toEnter(element)];
  }
  const boundary = programBoundary(program, id);
  return boundary === null ? [] : [{ tag: FlowClosure.VisitTag.Fires, boundary: boundary[1] }];
}

/**
 * Whether `found`, an answer of `closureReach`'s walk from `begun`, passes the walk checker (`admission/flow/check.ts`
 * `walkChecked`), with which KD4's corpus guard (`packages/differential/test/walk-checker-corpus.integration-test.ts`)
 * holds the search to the law.
 */
export function closureChecked(program: Program, begun: readonly FlowClosure.Visit[], found: FlowClosure.Closure): boolean {
  return FlowCheck.walkChecked(reading(program), program, { stop: FlowAdmission.awaitsStimulus, ascends: true }, begun, found);
}

/**
 * What `closureReach`'s walk costs from the entry of the program's first element, the operation count that shows how a walk
 * grows with nested Calls (issue #361) and with compensation handlers: the visits it took, the tasks they lead to, and
 * whether the walk checker accepts them.
 */
export function closureCost(program: Program): readonly [visits: number, tasks: number, checked: boolean] {
  const begun = program.elements.slice(0, 1).map(FlowClosure.toEnter);
  const found = closureReach(program, begun);
  const tasks = FlowCheck.tasksLed(reading(program), program, { stop: FlowAdmission.awaitsStimulus, ascends: true }, found);
  return [found.taken.length, tasks, closureChecked(program, begun, found)];
}

/**
 * What each closure an input begins may complete (`admission/flow/order.ts` `completions`), `null` for one the walk
 * checker does not accept: the compensation order checks answer from these, and the schedule oracle holds every run's records
 * to them (`packages/differential/test/schedule-oracle.ts` `unforeseenRecords`).
 */
export function inputCompletions(program: Program): Array<readonly ElementId[] | null> {
  return Order.completions(reading(program), program);
}

/**
 * Where a run of each element stands (`admission/flow/closure.ts` `standsIn`), beside whether the element is a compensation
 * handler: every excuse of the order check rests on this, and the schedule oracle holds each state it reaches to it
 * (`packages/differential/test/schedule-oracle-places.ts`).
 */
export function standingPlaces(program: Program): ReadonlyArray<readonly [id: ElementId, handles: boolean, around: readonly ElementId[] | null]> {
  const read = reading(program);
  return program.elements.map((element) => [elementHeader(element).id, FlowClosure.handler(read, element),
    FlowClosure.standsIn(read, program, element)?.map((around) => elementHeader(around).id) ?? null]);
}

/**
 * Whether a looping element's instances race one another where they begin: the closure is `admission/flow/closure.ts`'s, the
 * loop's mode and condition `admission/multi-instance.ts`'s.
 */
function loopInstances(read: FlowClosure.Reading, program: Program, entry: Element): string | null {
  const loop = elementEnvelope(entry)?.multiInstance ?? null;
  if (loop === null) return null;
  const closure = Concurrency.instanceClosure(read, program, entry);
  return MultiInstance.concurrentInstances(program.options, loop, closure.races, closure.completes);
}

/**
 * Whether a flow is immediate, then its condition, evaluated in its source's enclosing scope, where a looping source's
 * instances are gone, then where it may sit, then whether its branch conflicts with a sibling's.
 */
function flow(read: FlowClosure.Reading, program: Program, entry: Flow): string | null {
  const source = programElement(program, entry.source);
  const envelope = source === null ? null : elementEnvelope(source);
  const here = { ...site(program, source === null ? null : source.header.parent),
    instances: envelope === null ? [] : MultiInstance.instanceNames(program.options, envelope) };
  return FlowAdmission.immediate(entry) ?? Data.flowCondition(program.options.evaluator, here, entry) ??
    FlowAdmission.conditionalOutflow(program, entry) ??
    Scopes.eventSubProcessFlow(program, entry) ?? Concurrency.concurrentBranches(read, program, entry);
}

/**
 * Lean's `definitionBinding`: a process definition's deployment, version and version tag are the population's stamps,
 * which `Population.deploy` validates against its registry (PC-SCOPE-03); the population has one tenant, so a tenant, the
 * root process's or a called process's, stays refused (CIB-LIM-0033, R-N2).
 */
function definitionBinding(tenant: string | null): string | null {
  return tenant !== null ? "process.definition.binding" : null;
}

/**
 * A process not marked executable (BPMN 2.0.2 Table 10.1 `isExecutable`) has no execution meaning; pinned
 * `BpmnParse:560-574` deploys none (CIB-LIM-0008) (PC-BASIC-04). The process-level check also refuses a process's
 * priorities (`priorities` in `admission/work.ts`) and a job definition's overriding priority (`job.priorityOverride`),
 * which the kernel reads nowhere yet (S15).
 */
function executable(marked: boolean): string | null {
  return marked ? null : "process.notExecutable";
}

/**
 * A retained extension passes only where the profile's inert table lists its expanded name and form and its element
 * type is outside the entry's `readOn` (AD1); every other is refused.
 */
function retainedExtension(options: ProfileOptions, extension: RetainedExtension): string | null {
  return options.inertExtensions.some((inert) => inert.name.namespace === extension.name.namespace &&
    inert.name.localName === extension.name.localName && inert.form === extension.form &&
    !inert.readOn.includes(extension.elementType))
    ? null : "extension.retained";
}

/**
 * Lean's `flowScopeInterrupted`: whether an End Event that interrupts its flow scope (`Propagation.Thrown`'s
 * `interruptsFlowScope`) can cancel `entry`: one at `entry`'s own level other than `entry`, or at the level of a Scope
 * enclosing it, or, for an element of a called process, one that can cancel any Call Activity, whose called instance goes
 * with it; every called process counts. A level is a parent Scope, or a process level (`programProcessOf`).
 */
function flowScopeInterrupted(program: Program, entry: Element): boolean {
  const level = (element: Element): string => {
    const header = elementHeader(element);
    if (header.parent !== null) return `scope:${header.parent}`;
    const process = programProcessOf(program, header);
    return process === null ? "root" : `process:${process.definition.key}`;
  };
  const ends = program.elements.filter((element) => {
    const event = elementEvent(element);
    const record = event === null ? null : eventPayloadThrow(event[1]);
    return record !== null &&
      Propagation.throwReading(program.options, neutralSite, Propagation.CancelSite.Caught, record).interruptsFlowScope;
  });
  const reached = (element: Element): boolean => {
    const own = elementHeader(element).id;
    return [element, ...FlowClosure.ancestors(program, elementHeader(element).parent)].some((enclosing) =>
      ends.some((interrupting) => elementHeader(interrupting).id !== own && level(interrupting) === level(enclosing)));
  };
  return reached(entry) || (programProcessOf(program, elementHeader(entry)) !== null && program.elements.some((call) => {
    const activity = elementActivity(call);
    return activity !== null && workCall(activity[1].work) !== null && reached(call);
  }));
}

/**
 * Lean's `listenerHolders`: the execution listeners of every holder, with the source's name for it and its site: each
 * process level, then each Sequence Flow, then each element and its boundary Events, in program order.
 */
function listenerHolders(program: Program): ReadonlyArray<readonly [string, Listeners.Site, readonly ExecutionListener[]]> {
  const processes: ReadonlyArray<readonly [string, readonly ExecutionListener[]]> = [
    [program.identity.processId, program.listeners],
    ...program.processes.map((process) => [process.definition.key, process.listeners] as const),
  ];
  const ofElement = (entry: Element): readonly [Listeners.Site, readonly ExecutionListener[]] => {
    const scope = elementScope(entry);
    const children = scope === null ? [] : scope[1].children.flatMap((id) => {
      const found = programElement(program, id);
      return found === null ? [] : [found];
    });
    const envelope = elementEnvelope(entry);
    const held = elementExecutionListeners(entry);
    return [{
      ...Listeners.plainSite,
      ownErrorHandler: scope !== null && eventSubProcessStarts(children).some(([start]) => Subscriptions.catchView(start).errorCode !== null),
      compensated: envelope !== null && envelope.compensationHandlers.length > 0,
      interruptedOutputs: program.options.errorPathOutputs === ErrorPathOutputs.Mapped && envelope !== null && envelope.outputs.length > 0,
      flowScopeInterrupted: flowScopeInterrupted(program, entry),
    }, held];
  };
  return [
    ...processes.map(([id, listeners]) => [id, { ...Listeners.plainSite, process: true }, listeners] as const),
    ...program.flows.map((flow) => [flow.id, Listeners.plainSite, flow.listeners] as const),
    ...program.elements.flatMap((entry) => {
      const [site, listeners] = ofElement(entry);
      return [
        [elementHeader(entry).id, site, listeners] as const,
        ...(elementEnvelope(entry)?.boundaries ?? []).map((boundary) => [boundary.id, Listeners.plainSite, boundary.envelope.listeners] as const),
      ];
    }),
  ];
}

/**
 * The code of a deployment fact under `DeploymentErrors.cibDeployment`, which refuses each such form as CIB's deployment
 * does (CIB-LIM-0075); the standards reading refuses none, as BPMN 2.0.2 or the Camunda schema allows each.
 */
function deploymentFact(errors: DeploymentErrors, kind: DeploymentFactKind): string | null {
  if (errors === DeploymentErrors.BpmnValidity) return null;
  switch (kind) {
    case DeploymentFactKind.SignalNameRepeated: return "deployment.signal.nameRepeated";
    case DeploymentFactKind.SignalWithoutId: return "deployment.signal.withoutId";
    case DeploymentFactKind.SignalWithoutName: return "deployment.signal.unnamed";
    case DeploymentFactKind.ErrorWithoutId: return "deployment.error.withoutId";
    case DeploymentFactKind.EscalationWithoutId: return "deployment.escalation.withoutId";
    case DeploymentFactKind.MessageNameUnparsed: return "deployment.message.nameSyntax";
    case DeploymentFactKind.SignalNameUnparsed: return "deployment.signal.nameSyntax";
    case DeploymentFactKind.CollaborationRepeated: return "deployment.collaboration.repeated";
    case DeploymentFactKind.PlaneWithoutElement: return "deployment.diagram.planeWithoutElement";
    case DeploymentFactKind.ShapeWithoutElement: return "deployment.diagram.shapeWithoutElement";
    case DeploymentFactKind.EdgeWithoutElement: return "deployment.diagram.edgeWithoutElement";
    case DeploymentFactKind.InputOutputRepeated: return "deployment.inputOutput.repeated";
    case DeploymentFactKind.EventSubProcessInputOutput: return "deployment.inputOutput.eventSubProcess";
    case DeploymentFactKind.FormDataRepeated: return "deployment.formData.repeated";
    case DeploymentFactKind.ValidatorWithoutConfig: return "deployment.formField.validatorWithoutConfig";
    case DeploymentFactKind.ConstraintUnregistered: return "deployment.formField.constraintUnregistered";
    case DeploymentFactKind.LabelUnparsed: return "deployment.formField.labelSyntax";
    case DeploymentFactKind.DefaultValueUnparsed: return "deployment.formField.defaultValueSyntax";
    case DeploymentFactKind.DatePatternRejected: return "deployment.formField.datePattern";
    case DeploymentFactKind.HistoryTimeToLiveInvalid: return "deployment.historyTimeToLive";
  }
  return assertNever(kind);
}

/**
 * A refusal code, the element or flow it names when that element's or flow's own check refused, the other elements
 * a refusal of several names: the second subject of a pair (`compensation.unorderedDependency`), and the refused
 * property of `element` when the refusal is about one of its properties (`extension.retained`).
 */
export type AdmissionRefusal = Readonly<{ code: string; element: string | null; related: readonly string[]; property: QName | null }>;

/** A check of the whole program, which names no element. */
function unlocated(code: string | null): AdmissionRefusal[] {
  return code === null ? [] : [{ code, element: null, related: [], property: null }];
}

/** Every one of `items` whose own check refuses, named by `id`, in the order of `items`. */
function located<T>(items: readonly T[], id: (item: T) => string, check: (item: T) => string | null): AdmissionRefusal[] {
  return items.flatMap((item) => {
    const code = check(item);
    return code === null ? [] : [{ code, element: id(item), related: [], property: null }];
  });
}

/**
 * The process levels, each named by its process: the root process by its identifier, then each called process by its
 * definition's key, with the elements directly at that level and whether the process is marked executable.
 */
function processLevels(program: Program): ReadonlyArray<readonly [string, readonly Element[], boolean]> {
  return [
    [program.identity.processId, programChildren(program, null), program.executable],
    ...program.processes.map((process) => [process.definition.key, process.children.flatMap((id) => {
      const found = programElement(program, id);
      return found === null ? [] : [found];
    }), process.executable] as const),
  ];
}

/** Every process level whose own check refuses, named by its process. */
function levelRefusals(program: Program, check: (elements: readonly Element[], marked: boolean) => string | null): AdmissionRefusal[] {
  return processLevels(program).flatMap(([id, elements, marked]) => {
    const code = check(elements, marked);
    return code === null ? [] : [{ code, element: id, related: [], property: null }];
  });
}

/**
 * The checks of admission, in the order they run and report: references, membership, profile options, a process not
 * marked executable, a process's ItemAwareElement whose `isCollection` differs from its ItemDefinition's
 * (`Data.declaration`), a retained extension attribute outside the profile's inert table, the execution listeners
 * (`admission/listeners.ts`), the carried DMN resources,
 * then called-process bindings, the process levels' Event Sub-Processes, flows and elements in program order, the process
 * levels' start Events (after the elements, so an instantiating gateway or Receive Task names its own refusal), the
 * instances of each loop, the units each element's run fans out to (`admission/flow/concurrency.ts` `fanOutConflict`),
 * the order of one closure's compensation records (`admission/flow/order.ts` `unorderedRecords`), the Conditional starts
 * of each process level, then the Message and the Signal names of the whole program, the items an element names from outside
 * their Scope (`itemNamedOutside`), and last the deployment facts, so a form another rule refuses reports that rule's
 * code first. `checkSequence` is the one enumeration of the checks; `prerequisites` and `checkFindings` are their only dispatch.
 */
export enum Check {
  References = "references",
  Membership = "membership",
  Options = "options",
  Executable = "executable",
  Declarations = "declarations",
  RetainedExtensions = "retainedExtensions",
  Listeners = "listeners",
  DecisionResources = "decisionResources",
  CalledProcesses = "calledProcesses",
  EventSubProcesses = "eventSubProcesses",
  Flows = "flows",
  Elements = "elements",
  ProcessStarts = "processStarts",
  LoopInstances = "loopInstances",
  FanOut = "fanOut",
  CompensationOrder = "compensationOrder",
  StartConditions = "startConditions",
  MessageNames = "messageNames",
  SignalDeclarations = "signalDeclarations",
  ItemsNamedOutside = "itemsNamedOutside",
  DeploymentFacts = "deploymentFacts",
}

/** Every check, in the order admission runs them. */
export const checkSequence: readonly Check[] = [
  Check.References, Check.Membership, Check.Options, Check.Executable, Check.Declarations, Check.RetainedExtensions,
  Check.Listeners, Check.DecisionResources, Check.CalledProcesses, Check.EventSubProcesses, Check.Flows, Check.Elements,
  Check.ProcessStarts, Check.LoopInstances, Check.FanOut, Check.CompensationOrder, Check.StartConditions,
  Check.MessageNames, Check.SignalDeclarations, Check.ItemsNamedOutside, Check.DeploymentFacts,
];

/** The checks before `check` in `checkSequence` that later checks read: every one but the four nothing reads. */
const before = (check: Check): readonly Check[] => checkSequence.slice(0, checkSequence.indexOf(check))
  .filter((entry) => entry !== Check.Executable && entry !== Check.RetainedExtensions && entry !== Check.Listeners &&
    entry !== Check.DecisionResources);

/**
 * The checks whose refusal skips `check`, since it reads the guarantee they give (AD2). References gate every check
 * that looks an element, a flow or a scope up, since each lookup assumes they resolve; membership and the profile options
 * gate every check after them, which read admitted scopes and options. A process level's executable mark, the
 * declarations, the retained extensions and the DMN resources read only their own data, and the listeners only marks
 * and lists their holders carry, so they need no earlier check. No later check reads the mark, a retained extension, a
 * listener or a resource's admitted shape (an element reads only whether
 * its decision exists), so their refusals are reported beside the elements'; a later check may read a declaration's
 * ItemDefinition, so it keeps that prerequisite. The Message and Signal name checks and the deployment facts read only
 * names and facts the reader recorded, never an element's admitted shape, and the items named from outside only the names an
 * element's text gives, so they need only the model-wide checks before `flows`, and report beside an element's refusal.
 */
function prerequisites(check: Check): readonly Check[] {
  switch (check) {
    case Check.References:
    case Check.Executable:
    case Check.Declarations:
    case Check.RetainedExtensions:
    case Check.Listeners:
    case Check.DecisionResources:
      return [];
    case Check.Membership:
    case Check.Options:
    case Check.CalledProcesses:
    case Check.EventSubProcesses:
    case Check.Flows:
    case Check.Elements:
    case Check.ProcessStarts:
    case Check.LoopInstances:
    case Check.FanOut:
    case Check.CompensationOrder:
    case Check.StartConditions:
      return before(check);
    case Check.MessageNames:
    case Check.SignalDeclarations:
    case Check.ItemsNamedOutside:
    case Check.DeploymentFacts:
      return before(Check.Flows);
  }
  return assertNever(check);
}

/**
 * The refusals of one check, each naming its subject; a subject's own check reports its first code. `read` gives the
 * program's reading, which every check of one admission shares, since filling it searches the program (`releases`).
 */
function checkFindings(program: Program, read: () => FlowClosure.Reading, check: Check): AdmissionRefusal[] {
  const elementId = (entry: Element): string => elementHeader(entry).id;
  switch (check) {
    case Check.References:
      return FlowAdmission.references(program).map(([code, element]) => ({ code, element, related: [], property: null }));
    case Check.Membership: return unlocated(Scopes.membership(program));
    case Check.Options: return unlocated(Profile.options({
      terminatedScope: terminatedScope(program), interruptedScope: interruptedScope(program), loops: loops(program), errorExit: errorExit(program),
      loopedHandler: loopedHandler(program),
      defaultRetryCycleOutside: program.options.defaultRetryCycle !== null &&
        !Subscriptions.retryCycleAdmitted(program.options.defaultRetryCycle),
    }, program.options));
    case Check.Executable: {
      const levels: ReadonlyArray<readonly [string, Priorities]> = [
        [program.identity.processId, program.priorities],
        ...program.processes.map((process) => [process.definition.key, process.priorities] as const),
      ];
      const override = program.jobPriorityOverrides[0];
      return [
        ...levelRefusals(program, (_, marked) => executable(marked)),
        ...levels.flatMap(([id, carried]) => {
          const code = Work.priorityRefusal(carried);
          return code === null ? [] : [{ code, element: id, related: [], property: null }];
        }),
        ...(override === undefined ? [] : [{ code: "job.priorityOverride", element: override.definition.element, related: [], property: null }]),
      ];
    }
    case Check.Declarations:
      return located([...program.declarations, ...program.processes.flatMap((process) => process.declarations)], (entry) => entry.id, Data.declaration);
    case Check.RetainedExtensions: return program.retainedExtensions.flatMap((entry) => {
      const code = retainedExtension(program.options, entry);
      return code === null ? [] : [{ code, element: entry.element, related: [], property: entry.name }];
    });
    case Check.Listeners: return listenerHolders(program).flatMap(([holder, site, declared]) => {
      const code = Listeners.siteRefusal(program.options.bounds, (token) => Work.delegateRoot(program, token), site, declared);
      return code === null ? [] : [{ code, element: holder, related: [], property: null }];
    });
    case Check.DecisionResources: return unlocated(Decision.resources(program));
    case Check.CalledProcesses:
      return located([[program.identity.processId, program.identity.tenant] as const,
        ...program.processes.map((entry) => [entry.definition.key, entry.definition.tenant] as const)],
      ([key]) => key, ([, tenant]) => definitionBinding(tenant));
    case Check.EventSubProcesses: return levelRefusals(program, (elements) => processEventSubProcesses(elements));
    case Check.Flows:
      return located(program.flows, (entry) => entry.id, (entry) => flow(read(), program, entry));
    case Check.Elements: {
      const throws = program.elements.filter(read().compensates);
      return located(program.elements, elementId, (entry) => element(program, throws, entry));
    }
    case Check.ProcessStarts: return levelRefusals(program, (elements) => processStart(elements));
    case Check.LoopInstances:
      return located(program.elements, elementId, (entry) => loopInstances(read(), program, entry));
    case Check.FanOut:
      return located(program.elements, elementId, (entry) => Concurrency.fanOutConflict(read(), program, entry));
    case Check.CompensationOrder: {
      const refused = Order.unorderedRecords(read(), program);
      return refused === null ? [] : [{ code: refused[0], element: refused[1], related: refused[2], property: null }];
    }
    case Check.StartConditions: return levelRefusals(program, (elements) => Starts.startConditions(program.options, elements));
    case Check.MessageNames:
      return unlocated(Subscriptions.messageNames(program.options, program.elements.flatMap((entry) => sites(program, messages, entry))));
    case Check.SignalDeclarations: return unlocated(signalDeclarations(program));
    case Check.ItemsNamedOutside: return program.elements.flatMap((entry) => {
      const name = itemNamedOutside(program, entry);
      const declaring = name === null ? null : programItemScope(program, name);
      return name === null ? [] : [{ code: "data.itemNamedOutside", element: elementId(entry), related: declaring === null ? [] : [declaring], property: null }];
    });
    case Check.DeploymentFacts: return program.deploymentFacts.flatMap((fact) => {
      const code = deploymentFact(program.options.deploymentErrors, fact.kind);
      return code === null ? [] : [{ code, element: fact.element, related: [], property: null }];
    });
  }
  return assertNever(check);
}

/**
 * Every refusal admission reports (AD2), in check order and, within a check, in program order; and the checks it
 * skipped because a prerequisite refused, so an empty `refusals` with a non-empty `skipped` cannot occur and a host can
 * tell a complete report from a partial one.
 */
export type AdmissionReport = Readonly<{ refusals: readonly AdmissionRefusal[]; skipped: readonly Check[] }>;

/** Every refusal of `program` and the checks skipped (AD2). */
export function admitAll(program: Program): AdmissionReport {
  const refusals: AdmissionRefusal[] = [];
  const skipped: Check[] = [];
  const refused = new Set<Check>();
  let filled: FlowClosure.Reading | null = null;
  const read = (): FlowClosure.Reading => (filled ??= reading(program));
  for (const check of checkSequence) {
    if (prerequisites(check).some((prerequisite) => refused.has(prerequisite))) {
      skipped.push(check);
      continue;
    }
    const found = checkFindings(program, read, check);
    if (found.length > 0) refused.add(check);
    refusals.push(...found);
  }
  return { refusals, skipped };
}

/**
 * The first refusal (`admitAll`'s head): the refusal admission reported when it stopped at the first. A flow's, an
 * element's or a loop's own refusal names it, so a host can point at the refused element; a deployment fact names its
 * source element.
 */
export function admitLocated(program: Program): AdmissionRefusal | null {
  return admitAll(program).refusals[0] ?? null;
}

/** The code of the first refusal (`admitLocated`). */
export function admit(program: Program): string | null {
  return admitLocated(program)?.code ?? null;
}
