/**
 * Admission of starts, gateways, Links and flow references, and where a token goes next along those flows, which the order
 * checks of `admission/flow/closure.ts` and its readers ask, transcribed from `Kernel/Admission/Flow.lean`. A refusal
 * carries a stable code. A start's trigger is admitted by `admission/subscriptions.ts`.
 */
import {
  AssociationContainerTag,
  DeploymentErrors,
  EventGatewayInstantiation,
  GatewayFlows,
  GatewayKindTag,
  gatewayKindRoutes,
  type Routing,
  LevelEnd,
  LinkCatchInflow,
  Placement,
  SoleConditionalOutflow,
  EventOutflow,
  assertNever,
  distinctCount,
  elementEnvelope,
  elementEvent,
  elementGateway,
  elementHeader,
  elementIncoming,
  elementOutgoing,
  elementScope,
  elementStart,
  eventPayloadCatch,
  eventPayloadLinkCatch,
  eventPayloadLinkThrow,
  programBoundary,
  programElement,
  programFlow,
  programProcessOf,
  programSiblings,
  programTarget,
  scopeKindStart,
  triggerTimer,
  triggerView,
  elementWaitsForInput,
  type AssociationContainer,
  type Boundary,
  type Element,
  type ElementId,
  type EventPayload,
  type Flow,
  type FlowId,
  type GatewayPayload,
  type Header,
  type ProfileOptions,
  type Program,
  type StartPayload,
} from "../il/types.js";
import { onward, programEnteredChildren } from "../il/paths.js";

function distinct<T>(list: readonly T[]): boolean {
  return distinctCount(list) === list.length;
}

// References.

/**
 * Where an element or boundary sits: its parent Scope, and for a process-level element the called process holding it by
 * its position among the carried processes (`null` for the root process), since one key names every carried version of
 * a process (PC-SCOPE-03). A boundary sits where its host does.
 */
function place(program: Program, id: ElementId): string | null {
  const located = (element: Element): string => {
    const header = elementHeader(element);
    const position = header.parent === null ? program.processes.findIndex((candidate) => candidate.children.includes(header.id)) : -1;
    return JSON.stringify([header.parent, position === -1 ? null : position]);
  };
  const element = programElement(program, id);
  if (element !== null) return located(element);
  const boundary = programBoundary(program, id);
  return boundary === null ? null : located(boundary[0]);
}

/** The flows that leave an element or boundary by its own lists. */
export function leaving(program: Program, id: ElementId): readonly FlowId[] {
  const element = programElement(program, id);
  if (element !== null) return elementOutgoing(element);
  return programBoundary(program, id)?.[1].outgoing ?? [];
}

/** A flow joins two endpoints of one place, enters no start, and is listed by both. */
function flowReference(program: Program, flow: Flow): boolean {
  const source = place(program, flow.source);
  const target = programElement(program, flow.target);
  return source !== null && target !== null && source === place(program, flow.target) && elementStart(target) === null &&
    leaving(program, flow.source).includes(flow.id) && elementIncoming(target).includes(flow.id);
}

/** An element's own flow lists name flows that end at, or leave, that element; a boundary's flows leave it. */
function listReference(program: Program, element: Element): boolean {
  const id = elementHeader(element).id;
  const ends = (flow: FlowId): boolean => programFlow(program, flow)?.target === id;
  const leaves = (source: ElementId) => (flow: FlowId): boolean => programFlow(program, flow)?.source === source;
  const incoming = elementIncoming(element);
  const outgoing = elementOutgoing(element);
  const envelope = elementEnvelope(element);
  return distinct(incoming) && distinct(outgoing) && incoming.every(ends) && outgoing.every(leaves(id)) &&
    (envelope === null ||
      ((envelope.defaultFlow === null || outgoing.includes(envelope.defaultFlow)) &&
        envelope.boundaries.every((boundary) => distinct(boundary.outgoing) && boundary.outgoing.every(leaves(boundary.id)))));
}

/** What the admissions read of a Gateway's kind (`gatewayKindRoutes`). */
export function routing(payload: GatewayPayload): Routing {
  return gatewayKindRoutes(payload.kind);
}

/** A gateway's candidates and default are its own outgoing flows, the default not a candidate. */
function gatewayReference(payload: GatewayPayload): boolean {
  const conditional = routing(payload).conditional;
  if (conditional === null) return true;
  const { candidates, defaultFlow } = conditional;
  return candidates.every((flow) => payload.outgoing.includes(flow)) && distinct(candidates) &&
    (defaultFlow === null || (payload.outgoing.includes(defaultFlow) && !candidates.includes(defaultFlow)));
}

/** An element's compensation handlers name elements. */
function handlerResolves(program: Program, element: Element): boolean {
  return (elementEnvelope(element)?.compensationHandlers ?? []).every((id) => programElement(program, id) !== null);
}

/**
 * An element's compensation handlers are elements in its own place, as the handler its compensation boundary's
 * Association names is, or its children, as its Compensation Event Sub-Process is, which is the handler of the Scope
 * containing it alone (BPMN 2.0.2 §13.5.5): named by an element beside it, the throws in it would compensate that
 * element's restored records from a level they do not lie in. `feature/compensation.ts` begins a
 * handler in a context inside the scope occurrence its subject completed in, an occurrence of the parent of a handler
 * beside the subject, and for a Compensation Event Sub-Process a context holding the subject's own variables, so a handler
 * anywhere else would run outside its Scope; BPMN 2.0.2 gives a handler meaning only within its subject's compensation
 * visibility scope (§10.3, Table 10.3, `isForCompensation`). CIB links a handler of another process never, and one at
 * another level of the same process when the Association lies in a scope holding both, where it runs in its own model
 * scope (`BpmnParse.java:848-901`, CIB-LIM-0060); every other Association is refused first (`associationScope`).
 */
function handlerReference(program: Program, element: Element): boolean {
  const subject = elementHeader(element).id;
  return (elementEnvelope(element)?.compensationHandlers ?? []).every((id) => {
    const target = programElement(program, id);
    if (target === null) return false;
    const scope = elementScope(target);
    const start = scope === null ? null : scopeKindStart(scope[1].kind);
    const compensates = start !== null && triggerView(start.trigger).compensation;
    return (place(program, id) === place(program, subject) && !compensates) || elementHeader(target).parent === subject;
  });
}

/**
 * Whether `container` declares the element `id` at any depth: a Sub-Process every element its parent chain passes
 * through, a Process every element of it (`programProcessOf`, the root's otherwise).
 */
function holds(program: Program, container: AssociationContainer, id: ElementId): boolean {
  switch (container.tag) {
    case AssociationContainerTag.Scope: {
      const element = programElement(program, id);
      let parent = element === null ? null : elementHeader(element).parent;
      for (let fuel = program.elements.length; fuel > 0 && parent !== null; fuel -= 1) {
        if (parent === container.id) return true;
        const above = programElement(program, parent);
        parent = above === null ? null : elementHeader(above).parent;
      }
      return false;
    }
    case AssociationContainerTag.Process: {
      const element = programElement(program, id);
      if (element === null) return false;
      return (programProcessOf(program, elementHeader(element))?.definition.key ?? program.identity.processId) === container.id;
    }
  }
  return assertNever(container);
}

/**
 * Each of an element's compensation Associations lies in a container holding both the boundary, which stands where the
 * element does (CIB parses a boundary only beside its host, `BpmnParse.java:3283-3286`), and the handler, which CIB
 * looks up from that container alone, searching nested Sub-Processes (`BpmnParse.java:848-883`,
 * `CoreActivity.java:42-54`); it deploys any other unlinked (CIB-LIM-0060). A handler naming no element is
 * `il.reference`'s.
 */
function associationScope(program: Program, element: Element): boolean {
  const subject = elementHeader(element).id;
  return (elementEnvelope(element)?.compensationAssociations ?? []).every((association) =>
    holds(program, association.declaredIn, subject) &&
      (programElement(program, association.handler) === null || holds(program, association.declaredIn, association.handler)));
}

/**
 * Every identifier names exactly one element, boundary or flow, and every flow and compensation handler reference
 * resolves where it is used: a dangling or misplaced reference would be read as no reference at all (`il.reference`).
 * Once they resolve, a compensation Association declared where CIB does not link it is `compensation.associationScope`
 * (`associationScope`), and a compensation handler outside its subject's place and children is
 * `compensation.handlerPlacement`, a placement restriction on a well-formed program rather than malformed IL. Scope
 * membership is `scopes.ts` `membership`.
 */
export function references(program: Program): ReadonlyArray<readonly [string, string | null]> {
  const elements = program.elements.map((element) => elementHeader(element).id);
  const boundaries = program.elements.flatMap((element) => (elementEnvelope(element)?.boundaries ?? []).map((boundary) => boundary.id));
  const resolved = distinct([...elements, ...boundaries]) && distinct(program.flows.map((flow) => flow.id)) &&
    program.flows.every((flow) => flowReference(program, flow)) &&
    program.elements.every((element) => listReference(program, element)) &&
    program.elements.every((element) => handlerResolves(program, element)) &&
    program.elements.every((element) => {
      const gateway = elementGateway(element);
      return gateway === null || gatewayReference(gateway[1]);
    });
  if (!resolved) return [["il.reference", null]];
  const named = (code: string, elements: readonly Element[]) => elements.map((element) => [code, elementHeader(element).id] as const);
  const unscoped = program.elements.filter((element) => !associationScope(program, element));
  if (unscoped.length > 0) return named("compensation.associationScope", unscoped);
  return named("compensation.handlerPlacement", program.elements.filter((element) => !handlerReference(program, element)));
}

// Gateways.

function conditioned(program: Program, flow: FlowId): boolean {
  return (programFlow(program, flow)?.condition ?? null) !== null;
}

/**
 * An Event-Based Gateway's arms are catch Events. BPMN 2.0.2 §10.6.6 also admits a Receive Task, which pinned CIB refuses
 * at parse like every target that is not an intermediate catch (`BpmnParse#parseEventBasedGateway`, :2139), so any other
 * arm is `receiveArm` (PC-CF-05). §10.6.6 lists Link among the invalid triggers and CIB refuses a catching Link after the
 * gateway (`BpmnParse:1546`), so a Link arm is `linkArm` (PC-CF-05, PC-BASIC-02). §10.6.6 also requires "two or more
 * outgoing Sequence Flows", which pinned CIB never checks (CIB-LIM-0062), and forbids an arm "any additional incoming
 * Sequence Flows": read from its source, not yet run, CIB refuses a flow from elsewhere at parse
 * (`BpmnParse.java:4346-4350`) and a second flow of the gateway to the same arm by parsing the arm twice
 * (`ScopeImpl.java:156-157`, "duplicate activity id").
 */
function eventBasedArms(program: Program, payload: GatewayPayload): string | null {
  const arm = (flow: FlowId): EventPayload | null => {
    const target = programTarget(program, flow);
    const element = target === null ? null : programElement(program, target);
    const event = element === null ? null : elementEvent(element);
    return event === null ? null : event[1];
  };
  if (payload.outgoing.some((flow) => {
    const event = arm(flow);
    return event !== null && eventPayloadLinkCatch(event) !== null;
  })) return "gateway.eventBased.linkArm";
  const shared = (flow: FlowId): boolean => {
    const target = programTarget(program, flow);
    return target !== null && program.flows.filter((entry) => entry.target === target).length >= 2;
  };
  if (!payload.outgoing.every((flow) => {
    const event = arm(flow);
    return event !== null && eventPayloadCatch(event) !== null;
  })) return "gateway.eventBased.receiveArm";
  if (payload.outgoing.length < 2) return "gateway.eventBased.fewerArms";
  return payload.outgoing.some(shared) ? "gateway.eventBased.sharedTarget" : null;
}

/**
 * A diverging Exclusive Gateway routes by its conditions and its default (BPMN 2.0.2 §10.6.2, Table 13.2). A sole
 * unconditioned non-default flow is a candidate whose condition always holds, tried in declaration order like the others
 * (the reading CIB-INT-0005 gives an Inclusive output, which CIB's `ExclusiveGatewayActivityBehavior#doLeave` applies);
 * CIB refuses to parse a second unconditioned flow, an unconditioned flow beside a default, and a sole conditioned flow
 * without a default (`BpmnParse#validateExclusiveGateway`), forms BPMN gives that meaning, so only a profile selecting
 * CIB's deployment errors refuses them (`DeploymentErrors.cibDeployment`, CIB-LIM-0080). A gateway without an outgoing
 * flow is refused under every profile as a restriction: §13.4.2 would raise its exception on every arrival, while
 * §10.5.3 ends a path at a flow object no flow leaves only in a level without End Events; CIB refuses it too. A
 * converging gateway's one unconditioned flow is its merge (PC-CF-02).
 */
function exclusive(program: Program, payload: GatewayPayload, candidates: readonly FlowId[], defaultFlow: FlowId | null): string | null {
  const unconditioned = candidates.filter((flow) => !conditioned(program, flow)).length;
  if (payload.outgoing.length === 0) return "gateway.exclusive.noOutgoingFlow";
  if (program.options.deploymentErrors !== DeploymentErrors.CibDeployment) return null;
  if (payload.outgoing.length >= 2 && (unconditioned >= 2 || (defaultFlow !== null && unconditioned >= 1))) {
    return "gateway.exclusive.unconditionedFlow";
  }
  if (defaultFlow === null && payload.outgoing.length === 1 && candidates.every((flow) => conditioned(program, flow)) &&
    candidates.length > 0) return "gateway.exclusive.singleConditionWithoutDefault";
  return null;
}

/**
 * A Gateway "MUST have either multiple incoming Sequence Flows or multiple outgoing Sequence Flows" (BPMN 2.0.2 §10.6.1,
 * `BPMN-2.0.2.md:8723`), so one with at most one of each is refused unless the profile selects CIB's pass-through
 * (`GatewayFlows.PassThrough`, CIB-EXT-0057), which runs it by its kind's own rule.
 */
export function mergeOrSplit(options: ProfileOptions, payload: GatewayPayload): string | null {
  return options.gatewayFlows === GatewayFlows.MergeOrSplit && payload.incoming.length <= 1 && payload.outgoing.length <= 1
    ? "gateway.neitherMergeNorSplit" : null;
}

/** The refusal a Gateway's kind owes. */
function gatewayKind(program: Program, payload: GatewayPayload): string | null {
  const kind = payload.kind;
  switch (kind.tag) {
    case GatewayKindTag.Exclusive:
      return exclusive(program, payload, kind.candidates, kind.default);
    case GatewayKindTag.Parallel:
      return null;
    case GatewayKindTag.Inclusive:
      return payload.outgoing.length === 0 ? "gateway.inclusive.noOutgoingFlow" : null;
    case GatewayKindTag.EventBased:
      switch (kind.instantiation) {
        case EventGatewayInstantiation.None:
          return eventBasedArms(program, payload);
        case EventGatewayInstantiation.Exclusive:
        case EventGatewayInstantiation.Parallel:
          return "gateway.eventBased.instantiate";
      }
      return assertNever(kind.instantiation);
  }
  return assertNever(kind);
}

/**
 * An Inclusive Gateway joins by `feature/flow.ts`'s reachability rule wherever it converges, and a split that selects
 * nothing rolls back (CIB-INT-0012). One without an outgoing flow would consume every token it takes, where CIB deploys
 * it and rolls back each activation (`InclusiveGatewayActivityBehavior#execute`, `stuckExecutionException`), so it is
 * refused (PC-CF-04). An instantiating Event-Based Gateway starts its Process (BPMN 2.0.2 §10.6.6), which pinned CIB
 * never reads (CIB-LIM-0008) (PC-BASIC-04). CIB refuses deploying an Event-Based Gateway marked `asyncAfter`
 * (`BpmnParse.java:2103-2105`), refused under every profile (`gateway.eventBased.asyncAfter`). A kind's own refusal comes
 * before `mergeOrSplit`.
 */
export function gateway(program: Program, payload: GatewayPayload): string | null {
  return gatewayKind(program, payload) ??
    (routing(payload).waits && payload.envelope.asyncAfter ? "gateway.eventBased.asyncAfter" : null) ??
    mergeOrSplit(program.options, payload);
}

/**
 * A condition is read on a conditional Gateway's candidates and on an Activity's or Scope's flows other than its default
 * (BPMN 2.0.2 §13.3.1). Elsewhere it is refused: BPMN gives it no meaning on a default (§10.3.1 "SHALL be ignored"), a
 * Parallel Gateway's flows (§13.4.1 "without checking any conditions"), an Event-Based Gateway's (§10.6.6 "MUST NOT") or
 * a Start Event's (§10.5.2 "MUST be set to None"), and pinned CIB evaluates it on a Start, intermediate or Boundary
 * Event's flows (`BpmnActivityBehavior#performOutgoingBehavior`), outside the admitted surface: a restriction, not a
 * reading (PC-CF-07, PC-BASIC-01). A conditional flow from an Activity "MUST" have "at least one other outgoing Sequence
 * Flow" (§8.4.13, `BPMN-2.0.2.md:3025`), so an Activity's sole outgoing flow is refused conditioned unless the profile selects
 * CIB's reading (`SoleConditionalOutflow.Evaluated`, CIB-EXT-0053).
 */
export function conditionalOutflow(program: Program, flow: Flow): string | null {
  const refused = "flow.conditionalOutflow";
  if (flow.condition === null) return null;
  const source = programElement(program, flow.source);
  if (source === null) return refused;
  const gateway = elementGateway(source);
  if (gateway !== null) return routing(gateway[1]).conditional?.candidates.includes(flow.id) === true ? null : refused;
  const envelope = elementEnvelope(source);
  if (envelope === null || envelope.defaultFlow === flow.id) return refused;
  return envelope.outgoing.length === 1 && envelope.outgoing[0] === flow.id &&
    program.options.soleConditionalOutflow === SoleConditionalOutflow.Refused ? "flow.soleConditionalOutflow" : null;
}

/**
 * A Sequence Flow of an executable Process is immediate: BPMN 2.0.2 reads an absent `isImmediate` as true and "Executable
 * Processes cannot have a false value" (§10.9, `BPMN-2.0.2.md:9254`; Table 8.51). Pinned CIB never reads the attribute
 * and deploys a false one (CIB-LIM-0073), so it is refused under every profile.
 */
export function immediate(flow: Flow): string | null {
  return flow.immediate ? null : "flow.notImmediate";
}

/**
 * An End Event ends its path: BPMN 2.0.2 §10.5.3 "MUST NOT be a source for Sequence Flows". Pinned CIB deploys one and
 * never takes the flow (CIB-LIM-0062).
 */
export function endOutflow(payload: EventPayload): string | null {
  return payload.placement === Placement.Finish && payload.outgoing.length > 0 ? "event.end.outgoing" : null;
}

/**
 * An intermediate Event in normal flow and an End Event "MUST be a target for a Sequence Flow" (BPMN 2.0.2 §10.5.4,
 * `BPMN-2.0.2.md:7721`; §10.5.3, `:7532`), which the caller asks of no catching Link, whose source is its throwing Link.
 * Pinned CIB deploys one that no execution from a start runs, so a profile that admitted it would drop an Event the model writes
 * (CIB-LIM-0062).
 */
export function isEntered(payload: EventPayload): string | null {
  return payload.incoming.length === 0 ? "event.withoutInflow" : null;
}

/**
 * An Event at a boundary or in normal flow "MUST be a source for a Sequence Flow" (BPMN 2.0.2 §10.5.4,
 * `BPMN-2.0.2.md:7707`, `:7729`), which the caller asks of no Compensation boundary and no throwing Link, its exceptions.
 * Pinned CIB ends the path at the Event, as the kernel does, so the form is refused unless the profile selects CIB's
 * reading (`EventOutflow.EndsPath`, CIB-EXT-0054). Under `orderInvariant` the refusal also carries a race check: an
 * interrupting boundary Event of a Scope's last work ends that Scope, whose way on the closure walk does not follow from
 * the firing (`firedVisits` in `admission/flow/closure.ts`).
 */
export function continues(options: ProfileOptions, outgoing: readonly FlowId[]): string | null {
  return options.eventOutflow === EventOutflow.Required && outgoing.length === 0 ? "event.withoutOutflow" : null;
}

// Concurrent footprints.

/**
 * An element a token waits at for a stimulus: a User, Service, Receive or Script Task (a Script Task waits for its
 * effect's result, `feature/work.ts#arrive`), a catch Event or an Event-Based Gateway.
 */
export function awaitsStimulus(element: Element): boolean {
  if (elementWaitsForInput(element)) return true;
  const gateway = elementGateway(element);
  return gateway !== null && routing(gateway[1]).waits;
}

/** The elements `flows` lead to. */
export const flowTargets = (program: Program, flows: readonly FlowId[]): readonly Element[] => flows.flatMap((flow) => {
  const target = programTarget(program, flow);
  const element = target === null ? null : programElement(program, target);
  return element === null ? [] : [element];
});

/**
 * A Start Event "MUST be a source for a Sequence Flow" (BPMN 2.0.2 §10.5.2, `BPMN-2.0.2.md:7430`), and "If there is a
 * Start Event, then there MUST be at least one End Event" at its level, a Process or an expanded Sub-Process (§10.5.3,
 * `:7490`). Pinned CIB checks neither: a start without an outgoing flow ends its path at once and a level without an End
 * Event ends each path where no flow leaves (`BpmnActivityBehavior.java:118-127`), as the kernel does, so each form is
 * refused unless the profile selects CIB's reading (`EventOutflow.EndsPath`, CIB-EXT-0054; `LevelEnd.Implicit`,
 * CIB-EXT-0055).
 */
export function startFlows(program: Program, header: Header, payload: StartPayload): string | null {
  const here = place(program, header.id);
  const ends = program.elements.some((element) => {
    const event = elementEvent(element);
    return event !== null && event[1].placement === Placement.Finish && place(program, event[0].id) === here;
  });
  if (program.options.eventOutflow === EventOutflow.Required && payload.outgoing.length === 0) return "start.withoutOutflow";
  return program.options.levelEnd === LevelEnd.Required && !ends ? "start.withoutEnd" : null;
}

/** The starts at `header`'s process level or in its Sub-Process, `header`'s own included, in program order. */
export function siblingStarts(program: Program, header: Header): (readonly [Header, StartPayload])[] {
  const here = place(program, header.id);
  return program.elements.flatMap((element): (readonly [Header, StartPayload])[] => {
    const other = elementStart(element);
    return other !== null && place(program, other[0].id) === here ? [other] : [];
  });
}

/**
 * Whether CIB's `selectInitial` can take a start of this kind as its process's initial: a None or a Timer start
 * (`BpmnParse.java:984-995`; probe 2026-12-07: a Timer start beside an earlier Message start is the initial).
 */
export const initialKind = (payload: StartPayload): boolean =>
  payload.subscription === null || triggerTimer(payload.subscription.trigger) !== null;

/**
 * Pinned CIB parses one initial start per process, a None or Timer Start (`BpmnParse#selectInitial`), and one start per
 * Sub-Process (`BpmnParse#parseScopeStartEvent`); BPMN 2.0.2 §10.5.2 admits several, which lie outside the target
 * (PC-BASIC-01).
 */
export function startCombination(program: Program, header: Header): string | null {
  const siblings = siblingStarts(program, header);
  if (header.parent !== null) return siblings.length >= 2 ? "start.subProcessCombination" : null;
  return siblings.filter(([, payload]) => initialKind(payload)).length >= 2 ? "start.rootCombination" : null;
}

/**
 * Whether `header` is the start CIB treats as its process level's initial (`BpmnParse#selectInitial`,
 * `BpmnParse.java:984-1003`), the one start whose form it reads (`parseStartFormHandlers`, `:1052-1074`): the level's
 * None or Timer start, else its only start. A Sub-Process's or an Event Sub-Process's start never is
 * (`parseScopeStartEvent` reads no form).
 */
export function initialStart(program: Program, header: Header): boolean {
  if (header.parent !== null) return false;
  const siblings = siblingStarts(program, header);
  const initial = siblings.filter(([, payload]) => initialKind(payload));
  if (initial.length === 1) return initial[0]![0].id === header.id;
  return initial.length === 0 && siblings.length === 1 && siblings[0]![0].id === header.id;
}

// Links.

/**
 * A throwing Link has exactly one catching Link of its name among its siblings: BPMN 2.0.2 §10.5.4 (Table 10.89) and
 * §10.5.5 keep a Link within one Process level and give a name one target there. A second catching Link of one name
 * anywhere in the definition is refused as a restriction CIB shares, refusing a second catch resource-wide
 * (CIB-AGR-0018); the standard scopes the name to one Process level, so two levels may each hold one. A catching Link
 * "is not allowed to have incoming Sequence Flows" (§10.5.2, `BPMN-2.0.2.md:7312`; §10.5.4, `:7739`), so one a flow
 * enters is refused unless the profile selects CIB's reading (`LinkCatchInflow.PassesOn`, CIB-EXT-0056), which passes
 * that token on like any intermediate Event (PC-BASIC-02). A throwing Link is a flow's target as every intermediate Event
 * is (§10.5.4, `:7721`), so a flow leaving it would make it both a target and a source (`:7739`); that form is refused
 * under every profile, as CIB refuses the flow at deployment as an invalid source (CIB-AGR-0018).
 */
export function link(program: Program, header: Header, payload: EventPayload): string | null {
  const catches = (name: string) => (element: Element): boolean => {
    const event = elementEvent(element);
    return event !== null && eventPayloadLinkCatch(event[1]) === name;
  };
  const thrown = eventPayloadLinkThrow(payload);
  if (thrown !== null) {
    if (programSiblings(program, header).filter(catches(thrown)).length !== 1) return "link.catch";
    return payload.outgoing.length > 0 ? "link.throwWithOutgoing" : null;
  }
  const caught = eventPayloadLinkCatch(payload);
  if (caught === null) return null;
  if (program.elements.filter(catches(caught)).length >= 2) return "link.duplicateCatch";
  return program.options.linkCatchInflow === LinkCatchInflow.Refused && payload.incoming.length > 0 ? "link.catchWithIncoming" : null;
}

/** The flows a token leaving `id`, an element or a boundary Event, goes on along (`Kernel.Laws.Flow.StepsOn`). */
export function leavingOn(program: Program, id: ElementId): readonly FlowId[] {
  const element = programElement(program, id);
  return element === null ? programBoundary(program, id)?.[1].outgoing ?? [] : onward(program, element);
}

/**
 * The flows a token at `id`, an element or a boundary Event, may leave on next: `leavingOn`'s, and an element's boundary
 * Events' flows (`Kernel.Laws.Flow.StepsAround`).
 */
export function around(program: Program, id: ElementId): readonly FlowId[] {
  const element = programElement(program, id);
  const attached = element === null ? [] : elementEnvelope(element)?.boundaries ?? [];
  return [...leavingOn(program, id), ...attached.flatMap((entry) => entry.outgoing)];
}

/**
 * Whether a token leaving one of `sources`, elements or boundary Events, may reach `target` along Sequence Flows, Link
 * pairs (`onward`) and the flows of the boundary Events of every element it reaches, through any element. Unlike
 * `il/paths.ts` `flowReaches`, which ends a path at an Activity because its record carries the order on, this is every
 * place the token can go next. A source's own boundary Events are left out: a token has left it. Each round visits only
 * elements not visited before, so the element count bounds the walk.
 */
export function reaches(program: Program, sources: readonly ElementId[], target: ElementId): boolean {
  const targets = (flows: readonly FlowId[]): ElementId[] => flows.flatMap((flow) => {
    const reached = programTarget(program, flow);
    return reached === null ? [] : [reached];
  });
  const seen = new Set<ElementId>();
  let next = targets(sources.flatMap((id) => leavingOn(program, id)));
  for (let fuel = program.elements.length + 1; fuel > 0; fuel -= 1) {
    if (next.includes(target)) return true;
    const fresh = [...new Set(next.filter((id) => !seen.has(id)))];
    if (fresh.length === 0) return false;
    for (const id of fresh) seen.add(id);
    next = targets(fresh.flatMap((id) => around(program, id)));
  }
  return false;
}

/** The elements `element`'s outgoing flows and throwing Link lead to. */
export function continuing(program: Program, element: Element): readonly Element[] {
  return flowTargets(program, onward(program, element));
}

/** The elements a token entering `element` begins inside it: a Scope's entered children, none for any other element. */
export function begunInside(program: Program, element: Element): readonly Element[] {
  const scope = elementScope(element);
  return scope === null ? [] : programEnteredChildren(program, scope[0].id);
}
