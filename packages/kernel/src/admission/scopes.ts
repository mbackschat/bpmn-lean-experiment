/** Admission of Scopes and scope membership, transcribed from `Kernel/Admission/Scopes.lean`. A refusal carries a stable code. */
import {
  ImplicitCompensation,
  MappingDialect,
  Placement,
  ScopeKindTag,
  ScopeStart,
  TransactionMethodTag,
  TransactionMethods,
  assertNever,
  distinctCount,
  elementActivity,
  elementBeginsImplicitly,
  elementEnvelope,
  elementEvent,
  elementHeader,
  elementScope,
  elementStart,
  programBoundary,
  programChildren,
  programElement,
  triggerIsCompensation,
  type CalledProcess,
  type Element,
  type ElementId,
  type Envelope,
  type Flow,
  type Header,
  type Program,
  type ScopePayload,
  type StartPayload,
  type Subscription,
  type TransactionScope,
} from "../il/types.js";
import { flowReaches, transits } from "../il/paths.js";

/** Whether the Activity is begun by its parent Scope's implicit start. */
export function implicitChild(program: Program, header: Header): boolean {
  if (header.parent === null) return false;
  const children = programChildren(program, header.parent);
  return !children.some((child) => elementStart(child) !== null) &&
    children.some((child) => elementHeader(child).id === header.id && elementBeginsImplicitly(child));
}

/**
 * A Scope without a none start Event begins its Activities without incoming flow; a Gateway or Event without one would
 * also begin (§13.3.4), which the kernel has no token for. One with neither a start Event nor a child to begin, as an
 * empty one, has no entry the clause defines, and `behaveSubProcess` begins none (`scope-without-start-event`).
 */
function implicitStart(program: Program, header: Header): string | null {
  const children = programChildren(program, header.id);
  if (children.some((child) => elementStart(child) !== null)) return null;
  const begun = children.filter(elementBeginsImplicitly);
  const tokenless = begun.some((child) => elementActivity(child) === null && elementScope(child) === null);
  return begun.length === 0 || tokenless ? "scope.implicitStart" : null;
}

/** The Transaction a Scope is, `null` for any other Scope. */
function transactionOf(payload: ScopePayload): TransactionScope | null {
  const kind = payload.kind;
  switch (kind.tag) {
    case ScopeKindTag.Transaction:
      return kind.payload;
    case ScopeKindTag.Embedded:
    case ScopeKindTag.EventSubProcess:
      return null;
  }
  return assertNever(kind);
}

/**
 * A start Event in an embedded Sub-Process or a Transaction waits for nothing: BPMN 2.0.2 Table 10.85 gives a Sub-Process
 * only a None start, and pinned CIB refuses every trigger there (`BpmnParse.java:1154-1176`). An Event Sub-Process's start
 * is its trigger.
 */
export function subProcessStart(program: Program, header: Header, payload: StartPayload): string | null {
  if (payload.subscription === null || header.parent === null) return null;
  const parent = programElement(program, header.parent);
  const scope = parent === null ? null : elementScope(parent);
  return scope !== null && eventSubProcessOf(scope[1]) === null ? "start.subProcessTrigger" : null;
}

/**
 * No Sequence Flow enters or leaves an Event Sub-Process (BPMN 2.0.2 §10.3.5, "MUST NOT have any incoming or outgoing
 * Sequence Flows"), as pinned CIB refuses at parse (`BpmnParse.java:4351-4356`).
 */
export function eventSubProcessFlow(program: Program, flow: Flow): string | null {
  const handler = (id: ElementId): boolean => {
    const element = programElement(program, id);
    const scope = element === null ? null : elementScope(element);
    return scope !== null && eventSubProcessOf(scope[1]) !== null;
  };
  return handler(flow.source) || handler(flow.target) ? "flow.eventSubProcess" : null;
}

/**
 * The start subscription of an Event Sub-Process and the `isInterrupting` its start declares, `null` for any other Scope;
 * whether it interrupts is `admission-registry.ts#eventSubProcessReading`'s.
 */
export function eventSubProcessOf(payload: ScopePayload): readonly [Subscription, boolean] | null {
  const kind = payload.kind;
  switch (kind.tag) {
    case ScopeKindTag.EventSubProcess:
      return [kind.start, kind.interrupting];
    case ScopeKindTag.Embedded:
    case ScopeKindTag.Transaction:
      return null;
  }
  return assertNever(kind);
}

/**
 * The kernel runs a Transaction's compensate method (BPMN 2.0.2 Table 10.21); `CompatibilityAsCompensate` runs the BPMN
 * 1.1 compatibility methods `##Store` and `##Image` as it, as CIB, which reads no method (`BpmnParse.java:3902-3915`,
 * CIB-INT-0039). A protocol URI names a protocol-controlled Transaction, which PC-TX-01 excludes under every profile.
 */
function transaction(methods: TransactionMethods, payload: ScopePayload): string | null {
  const record = transactionOf(payload);
  if (record === null) return null;
  const { method } = record;
  switch (method.tag) {
    case TransactionMethodTag.Compensate:
      return null;
    case TransactionMethodTag.Store:
    case TransactionMethodTag.Image:
      return methods === TransactionMethods.CompatibilityAsCompensate ? null : "scope.transaction.method";
    case TransactionMethodTag.Other:
      return "scope.transaction.method";
  }
  return assertNever(method);
}

export function isTransaction(payload: ScopePayload): boolean {
  return transactionOf(payload) !== null;
}


/**
 * An Event Sub-Process is outside normal flow (BPMN 2.0.2 §10.3.5); a boundary on it would lead its exception flow into
 * the parent's normal flow, which §13.5.4 does not give.
 */
function eventSubProcessBoundary(payload: ScopePayload): string | null {
  return eventSubProcessOf(payload) !== null && payload.envelope.boundaries.length > 0 ? "scope.eventSubProcess.boundary" : null;
}

/**
 * `camunda:inputOutput` is a CIB extension BPMN 2.0.2 does not define, and CIB refuses it on an Event Sub-Process at
 * deployment whatever it holds (`BpmnParse.java:4837-4840`), so the kernel refuses its parameters there under every
 * profile (CIB-LIM-0059). The reader carries them as `ioParameter` mappings and their input targets as locals.
 */
function eventSubProcessIoParameter(payload: ScopePayload): string | null {
  if (eventSubProcessOf(payload) === null) return null;
  const mappings = [...payload.envelope.inputs, ...payload.envelope.outputs];
  return mappings.some((mapping) => mapping.dialect === MappingDialect.IoParameter) || payload.localVariables.length > 0
    ? "scope.eventSubProcess.ioParameter"
    : null;
}

/**
 * Under `ScopeStart.Required` (CIB-LIM-0024) an embedded Sub-Process or Transaction holds a start Event: CIB refuses
 * deploying a Sub-Process without one (`BpmnParse.java:967-968`) and fails entering such a Transaction, which has no
 * initial activity (`SubProcessActivityBehavior.java:41-43`). An Event Sub-Process always holds its triggering start.
 * Under `ScopeStart.Implicit` such a Scope begins its Activities without incoming flow (§13.3.4) unless it holds an End
 * Event: "If there is an End Event, then there MUST be at least one Start Event" at each process level (§10.5.2,
 * `BPMN-2.0.2.md:7302`, `:7294`), so that form is refused as `scope.endWithoutStart`.
 */
function withoutStart(program: Program, header: Header, payload: ScopePayload): string | null {
  const children = programChildren(program, header.id);
  if (eventSubProcessOf(payload) !== null || children.some((child) => elementStart(child) !== null)) return null;
  switch (program.options.scopeStart) {
    case ScopeStart.Required:
      return "scope.withoutStart";
    case ScopeStart.Implicit:
      return children.some((child) => elementEvent(child)?.[1].placement === Placement.Finish) ? "scope.endWithoutStart" : null;
  }
  return assertNever(program.options.scopeStart);
}

/**
 * A local variable is declared by an input mapping; a declared local without one has no initial value the kernel could
 * choose. An embedded Sub-Process or Transaction may loop, which `admission/multi-instance.ts` admits (PC-MI-04 to
 * PC-MI-06, PC-TX-03); a looping Event Sub-Process, which CIB deploys inert, is refused under every profile (CIB-LIM-0174).
 */
export function scope(program: Program, header: Header, payload: ScopePayload): string | null {
  const declared = payload.envelope.inputs.map((mapping) => mapping.target);
  if (payload.envelope.multiInstance !== null && eventSubProcessOf(payload) !== null) {
    return "scope.multiInstance";
  }
  if (payload.localVariables.some((name) => !declared.includes(name))) return "scope.localVariableWithoutInput";
  return eventSubProcessBoundary(payload) ?? eventSubProcessIoParameter(payload) ??
    transaction(program.options.transactionMethods, payload) ?? withoutStart(program, header, payload) ??
    implicitStart(program, header);
}

/**
 * Whether the parent chain from `parent` reaches the process level within `fuel` Scopes, each an element of the program.
 * A chain that runs out of fuel, or names no element, answers false: the check fails closed.
 */
export function rooted(program: Program, fuel: number, parent: ElementId | null): boolean {
  if (parent === null) return true;
  if (fuel === 0) return false;
  const element = programElement(program, parent);
  return element !== null && rooted(program, fuel - 1, elementHeader(element).parent);
}

/**
 * Every parent is a Scope that lists the element as a child, every child a Scope lists, an element or a boundary of one,
 * sits in that Scope, and a called process lists only process-level children that no other called process lists: an
 * element outside its parent's list, or listed by a Scope it does not sit in, would be begun or cleared by one owner and
 * not the other, and a child two processes list would run in the first that lists it (`programProcessOf`), breaking
 * `Laws.IL.ReferencesPlaced.processChildren` for the second. No list repeats a child, which would be begun or opened once
 * per entry (`childrenOf`). Every parent chain reaches the process level within
 * fewer elements than the program holds (`rooted`): a chain longer than that repeats an element, a parent cycle no source
 * reads to, which Scopes listing each other would otherwise pass, and on which every reader that climbs a parent chain
 * on a fuel bound of the element count would answer for a chain cut short (`Kernel.Laws.Admission.Scopes`). Where a
 * compensation handler sits is `flow.ts` `handlerReference`.
 */
export function membership(program: Program): string | null {
  const distinct = (children: readonly ElementId[]): boolean => distinctCount(children) === children.length;
  const parentOf = (id: ElementId): ElementId | null | undefined => {
    const element = programElement(program, id);
    if (element !== null) return elementHeader(element).parent;
    const boundary = programBoundary(program, id);
    return boundary === null ? undefined : elementHeader(boundary[0]).parent;
  };
  const member = (element: Element): boolean => {
    const header = elementHeader(element);
    if (header.parent === null) return true;
    const parent = programElement(program, header.parent);
    const scope = parent === null ? null : elementScope(parent);
    return scope !== null && scope[1].children.includes(header.id);
  };
  const lists = (element: Element): boolean => {
    const scope = elementScope(element);
    return scope === null || (distinct(scope[1].children) && scope[1].children.every((child) => parentOf(child) === scope[0].id));
  };
  const called = (process: CalledProcess): boolean => distinct(process.children) && process.children.every((child) => parentOf(child) === null);
  const shared = program.processes.some((process, index) =>
    program.processes.some((other, otherIndex) => index !== otherIndex && process.children.some((child) => other.children.includes(child))));
  const acyclic = program.elements.every((element) => rooted(program, Math.max(program.elements.length - 1, 0), elementHeader(element).parent));
  const resolved = program.elements.every(member) && program.elements.every(lists) && program.processes.every(called) && !shared && acyclic;
  return resolved ? null : "il.reference";
}

/**
 * The levels whose records a throw in `level` takes, `null` a process level: its own and those outward through Event
 * Sub-Processes, up to the first level of another kind (COMPENSATION-SEMANTICS-SPEC I2). A Compensation Event Sub-Process
 * ends the walk: it is its Scope's own handler, whose throws compensate what the Scope kept (§10.7.1).
 */
function reachedFrom(program: Program, fuel: number, level: ElementId | null): readonly (ElementId | null)[] {
  if (fuel === 0) return [];
  if (level === null) return [null];
  const element = programElement(program, level);
  const scope = element === null ? null : elementScope(element);
  const start = scope === null ? null : eventSubProcessOf(scope[1]);
  const passed = scope !== null && start !== null && !triggerIsCompensation(start[0].trigger);
  return [level, ...(passed ? reachedFrom(program, fuel - 1, scope[0].parent) : [])];
}

/**
 * When a Sub-Process completes, the records retained in it pass to its compensation handler or, without one, to its
 * parent (BPMN 2.0.2 §13.5.5); that implicit compensation is contradictory while BPMN21-403 is open. A subject is
 * refused when the Scope retaining it hands its records to the parent occurrence, whose records a throw that begins
 * compensation takes (`reachedFrom`), unless `ImplicitCompensation.EverySubProcess` keeps them there as the Scope's group
 * (CIB-INT-0036). A throw inside the retaining Scope itself, an Event Sub-Process, finds them only in a later occurrence,
 * which one that interrupts (`interrupts`) never has. A Scope with a handler keeps them for that handler, whose own
 * throws compensate them recursively (§10.7.1). `throws` lists the throws that begin compensation handlers: Compensation throws and Cancel Ends, which compensate their Transaction
 * (§10.5.5 Cancel Event; `admission/propagation.ts` `throwReading`).
 */
function handOn(
  program: Program, interrupts: (payload: ScopePayload) => boolean, throws: readonly Element[], fuel: number, scope: ElementId | null,
): string | null {
  if (fuel === 0 || scope === null) return null;
  const retaining = programElement(program, scope);
  if (retaining === null) return null;
  if ((elementEnvelope(retaining)?.compensationHandlers.length ?? 0) > 0) return null;
  const parent = elementHeader(retaining).parent;
  switch (program.options.implicitCompensation) {
    case ImplicitCompensation.Refused: {
      const held = elementScope(retaining);
      const once = held !== null && interrupts(held[1]);
      const takes = (thrower: Element): boolean => {
        const levels = reachedFrom(program, program.elements.length + 1, elementHeader(thrower).parent);
        return levels.includes(parent) && !(once && levels.includes(scope));
      };
      if (throws.some(takes)) return "compensation.implicit";
      return handOn(program, interrupts, throws, fuel - 1, parent);
    }
    case ImplicitCompensation.EverySubProcess:
      return handOn(program, interrupts, throws, fuel - 1, parent);
  }
  return assertNever(program.options.implicitCompensation);
}

export function nestedCompensation(
  program: Program, interrupts: (payload: ScopePayload) => boolean, throws: readonly Element[], header: Header, envelope: Envelope,
): string | null {
  return envelope.compensationHandlers.length === 0 ? null : handOn(program, interrupts, throws, program.elements.length + 1, header.parent);
}

/**
 * BPMN 2.0.2 §13.5.5: "If a Sub-Process A has a boundary Event connected to Activity B, then compensation of B MUST be
 * performed before compensation of A if that particular Event occurred." Compensation orders B's handler first whenever
 * a path (`flowReaches`) leads from a boundary of A to B, but B's record shows only that B completed, so it shows the
 * Event occurred only when every path into B starts at a boundary of A. A path's origin is the element or boundary
 * Event it starts at, one that `transits` does not pass; a compensable B whose origins include a boundary of a
 * compensable A and anything else is refused, since its record cannot show which arrival it stems from.
 */
export function boundaryDependency(program: Program, header: Header, envelope: Envelope): string | null {
  const origins = program.elements
    .flatMap((element) => [elementHeader(element).id, ...(elementEnvelope(element)?.boundaries ?? []).map((boundary) => boundary.id)])
    .filter((id) => !transits(program, id) && flowReaches(program, [id], header.id));
  const hosts = origins.map((origin) => {
    const found = programBoundary(program, origin);
    return found === null ? null : elementHeader(found[0]).id;
  });
  const compensable = (host: ElementId): boolean => {
    const element = programElement(program, host);
    return element !== null && (elementEnvelope(element)?.compensationHandlers.length ?? 0) > 0;
  };
  return envelope.compensationHandlers.length > 0 &&
      hosts.some((host) => host !== null && compensable(host) && hosts.some((other) => other !== host))
    ? "compensation.dependency.boundary"
    : null;
}
