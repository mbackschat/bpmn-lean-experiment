/** Admission of throw Events, transcribed from `Kernel/Admission/Propagation.lean`. A refusal carries a stable code. */
import {
  CompensationReferenceScope, DeploymentErrors, ExpressionTag, MappingDialect, MessageThrowForms, ImplementationKeys, Placement, SignalPayload, ThrowTag, UnlistedThrow, ValueSourceTag,
  ValueTag, allVariables, assertNever, copiedMappings, utf8ByteSize,
  type Bounds, type ElementId, type EventEnvelope, type Expression,
  type Mapping, type MessageThrow, type ProfileOptions, type QName, type SignalThrow, type Throw, type Value, type ValueSource,
} from "../il/types.js";
import { inValueDomain } from "../il/values.js";

/**
 * Where a Compensation throw's `activityRef` names an element: at the throw's own level or, from inside a Compensation
 * Event Sub-Process, at its parent's level, where BPMN 2.0.2 Tables 10.88 and 10.89 make it visible; at the parent's
 * level of another kind of Event Sub-Process; or elsewhere.
 */
export enum ReferenceLevel {
  Visible = "visible",
  EventSubProcessParent = "eventSubProcessParent",
  Elsewhere = "elsewhere",
}

/** The element a Compensation throw names: where it lies, and whether it is an Activity. */
export interface Reference {
  readonly level: ReferenceLevel;
  readonly activity: boolean;
}

/**
 * What a throw's admission asks of its site, which the registry fills from the other admissions at that site: a Signal
 * address's refusal (`admission/subscriptions.ts#signalAddress`, the one rule catches, starts and throws share), an
 * Events-level expression's refused as the given code, its mappings' refusal, a delegate token's
 * (`admission/work.ts#delegateRoot`, CIB-LIM-0017), where a Compensation throw's reference lies, and the throwing
 * Event's envelope, whose parameters and continuations a Message throw refuses as its own.
 */
export interface ThrowSite {
  readonly signalAddress: (signalRef: QName | null, name: ValueSource | null) => string | null;
  readonly eventsExpression: (refusal: string, expression: Expression) => string | null;
  readonly mappings: (list: readonly Mapping[]) => string | null;
  readonly delegateRoot: (token: string | null) => string | null;
  readonly literal: (value: Value) => string | null;
  readonly reference: (target: ElementId) => Reference;
  readonly envelope: EventEnvelope;
}

/**
 * A CIB business key expression: a literal inside the value domain (a non-String one is CIB's failed cast, which rolls
 * back), else read at the Events level.
 */
function businessKey(site: ThrowSite, expression: Expression): string | null {
  return expression.tag === ExpressionTag.Literal ? site.literal(expression.value) : site.eventsExpression("throw.signal.businessKey", expression);
}

/**
 * A Signal throw (PC-SIGNAL-01). The `camunda:in` copies and business key are CIB's (CIB-EXT-0040), admitted with the
 * Signal payload CIB installs (`SignalPayload.Variables`), refused without it, since BPMN 2.0.2 §10.5.1 fills a
 * Signal from the throw's Data Input alone. Refused under every profile: `camunda:async`, whose delivery runs in
 * separate jobs; `local="true"`, whose locals depend on CIB's execution tree; and Data Input Associations, which CIB
 * never executes.
 */
function signalThrow(options: ProfileOptions, site: ThrowSite, record: SignalThrow): string | null {
  if (record.asynchronous) return "throw.signal.asynchronous";
  if (allVariables(record.payload).some((scopeLocal) => scopeLocal)) return "throw.signal.localVariables";
  const copies = copiedMappings(record.payload);
  if (copies.some((entry) => entry.dialect === MappingDialect.DataAssociation)) return "throw.signal.dataInput";
  const carried = ((): string | null => {
    switch (options.signalPayload) {
      case SignalPayload.None:
        if (record.payload.length > 0) return "throw.signal.payload";
        return record.businessKey === null ? null : "throw.signal.businessKey";
      case SignalPayload.Variables:
        return null;
    }
    return assertNever(options.signalPayload);
  })();
  return carried ?? site.signalAddress(record.signalRef, record.name) ?? site.mappings(copies) ??
    (record.businessKey === null ? null : businessKey(site, record.businessKey));
}

/**
 * A Message throw (PC-MESSAGE-09). BPMN 2.0.2 Tables 10.88 and 10.89 send a Message and name no transport, so the
 * standards profile refuses it bound, by a CIB handler attribute, or unbound, where passing on would drop the send;
 * `MessageThrowForms.CibForms` runs both of CIB's forms (CIB-EXT-0039, CIB-INT-0027). Its Data Input Associations are
 * refused under every profile: CIB never executes them. CIB resolves a bound throw's delegate token as a Service Task's,
 * so a declared name equal to it is refused as one (CIB-LIM-0017), and a token no binding matched, which the reader
 * carries as an empty operation, as an unbound Service Task is (CIB-LIM-0051). What else CIB would run for it, a
 * declared implementation other than a delegate expression, a result variable, parameters, an asynchronous continuation
 * or a field injection (`BpmnParse.java:1643-1653`, `3174-3184`), is refused first under every profile, as CIB's runs are
 * not modeled; its listeners are its Event's (`admission/listeners.ts`). A `camunda:connector` on its definition, which
 * CIB runs as a Service Task's (R-39), is refused before any of them (`throw.message.connector`).
 */
function messageThrow(options: ProfileOptions, site: ThrowSite, record: MessageThrow): string | null {
  if (record.connector !== null) return "throw.message.connector";
  if (record.implementation !== null) return "throw.message.implementation";
  if (record.resultVariable !== null) return "throw.message.resultVariable";
  const envelope = site.envelope;
  if (envelope.inputs.length + envelope.outputs.length > 0) return "throw.message.ioMapping";
  if (envelope.asyncBefore || envelope.asyncAfter) return "throw.message.asynchronous";
  if (record.fields.length > 0) return "throw.message.field";
  if (record.payload.length > 0) return "throw.message.payload";
  switch (options.messageThrowForms) {
    case MessageThrowForms.Refused:
      return record.binding === null ? "throw.message.unbound" : "throw.message.bound";
    case MessageThrowForms.CibForms:
      if (record.binding !== null && (record.binding.protocol.length === 0 || record.binding.operation.length === 0 ||
          (record.keyed && options.implementationKeys === ImplementationKeys.Refused))) {
        return "throw.message.unboundImplementation";
      }
      return site.delegateRoot(record.delegateRoot);
  }
  return assertNever(options.messageThrowForms);
}

/**
 * Where a throw sits for a Cancel End: not directly in a Transaction, or directly in one with or without a Cancel
 * boundary.
 */
/**
 * A Compensation throw's `activityRef` names an Activity visible from the throw (BPMN 2.0.2 §10.7.2, Table 10.94,
 * Tables 10.88 and 10.89). CIB resolves it from any Event Sub-Process at the parent's level (CIB-EXT-0047), which
 * `CompensationReferenceScope.EventSubProcessParent` admits, and deploys a reference to a non-Activity of the level,
 * which compensates nothing (CIB-EXT-0046); every other reference CIB refuses at deployment (`BpmnParse.java:1695-1720`).
 */
function compensationReference(options: ProfileOptions, reference: Reference): string | null {
  const resolved = reference.activity ? null : "throw.compensation.notActivity";
  switch (reference.level) {
    case ReferenceLevel.Visible:
      return resolved;
    case ReferenceLevel.EventSubProcessParent:
      switch (options.compensationReferenceScope) {
        case CompensationReferenceScope.EventSubProcessParent:
          return resolved;
        case CompensationReferenceScope.Visible:
          return "throw.compensation.activityLevel";
      }
      return assertNever(options.compensationReferenceScope);
    case ReferenceLevel.Elsewhere:
      return "throw.compensation.activityLevel";
  }
  return assertNever(reference.level);
}

export enum CancelSite {
  Outside = "outside",
  Uncaught = "uncaught",
  Caught = "caught",
}

function cancelRecord(cancelSite: CancelSite): string | null {
  switch (cancelSite) {
    case CancelSite.Outside:
      return "throw.cancel.outsideTransaction";
    case CancelSite.Uncaught:
      return "throw.cancel.uncaught";
    case CancelSite.Caught:
      return null;
  }
  return assertNever(cancelSite);
}

/**
 * What a throw is read for besides its refusal: whether its raise may reach a catcher (an Error, Escalation or Cancel,
 * or a bound Message throw, whose effect may fail with a business Error), whether it begins compensation handlers (a
 * Compensation throw, or a Cancel End, which compensates its Transaction, §10.3.5), the code of the Error it raises
 * (`admission/flow/closure.ts` `Reading.errorCode`), whether it raises an Escalation and whether CIB starts its End Event
 * by interrupting the flow scope, ending every execution there, cancelled, before the Event's own listeners run
 * (`ActivityStartBehavior.INTERRUPT_FLOW_SCOPE`: a Terminate End's, `BpmnParse.java:3173`, and a Cancel End's, `:3166`).
 * What its receivers install is
 * `il/footprint.ts` `writes`'s.
 */
export type Thrown = Readonly<{
  refusal: string | null;
  endOnly: string | null;
  raises: boolean;
  compensates: boolean;
  errorCode: Readonly<{ code: string | null }> | null;
  escalates: boolean;
  interruptsFlowScope: boolean;
}>;

const nothingThrown: Thrown = {
  refusal: null, endOnly: null, raises: false, compensates: false, errorCode: null, escalates: false, interruptsFlowScope: false,
};

/**
 * The refusal of a definition the BPMN 2.0.2 tables do not list for a throw (`UnlistedThrow`), under every profile:
 * pinned CIB runs a Timer or Conditional throw, and a Link End Event, as a None throw (`BpmnParse.java:1670-1673`,
 * `:3211-3213`, CIB-LIM-0065); a Link joins an intermediate throw only in a Multiple one (CIB-LIM-0008).
 */
export function unlistedThrow(form: UnlistedThrow): string {
  switch (form) {
    case UnlistedThrow.Timer:
      return "throw.timer";
    case UnlistedThrow.Condition:
      return "throw.condition";
    case UnlistedThrow.Link:
      return "throw.link";
  }
  return assertNever(form);
}

/** The refusal of a thrown Error whose code is empty under `DeploymentErrors.cibDeployment` (CIB-LIM-0121). */
export function emptyCode(options: ProfileOptions, code: string | null): string | null {
  return code === "" && options.deploymentErrors === DeploymentErrors.CibDeployment ? "deployment.throw.error.emptyCode" : null;
}

/**
 * The refusal of a thrown Error's code or literal message, or an Escalation's code, that as a String leaves the value
 * domain under `bounds` (`throw.error.textOutsideDomain`, `throw.escalation.codeOutsideDomain`): a catcher's code and
 * message variables write it (CIB-EXT-0028), and a value outside the domain is never written (`feature/data.ts` `write`),
 * so the static text is refused here rather than where a catch writes it (CIB-LIM-0198). A code is a name as well, so it
 * stays within `keyBytes` where a text may be longer.
 */
export function thrownText(bounds: Bounds, code: string, message: string | null, refusal: string): string | null {
  return utf8ByteSize(code) <= bounds.keyBytes && [code, ...(message === null ? [] : [message])].every((text) => inValueDomain(bounds, { tag: ValueTag.String, value: text }))
    ? null : refusal;
}

/**
 * `cancelSite` says where the throw sits: a Cancel End is used only within a Transaction Sub-Process (BPMN 2.0.2
 * §10.3.5, §10.5.5 Cancel Event; `BpmnParse#parseEndEvents` refuses it elsewhere), whose Cancel boundary directs the flow
 * after the cancellation (§10.3.5); CIB deploys one without the boundary and rolls back the command that reaches it
 * (CIB-LIM-0043) (PC-TX-02).
 */
export function throwReading(options: ProfileOptions, site: ThrowSite, cancelSite: CancelSite, record: Throw): Thrown {
  switch (record.tag) {
    case ThrowTag.None:
      return nothingThrown;
    case ThrowTag.Terminate:
      return { ...nothingThrown, endOnly: "throw.intermediate.terminate", interruptsFlowScope: true };
    // A thrown Error or Escalation without a code, which BPMN 2.0.2 requires of an executable Process's throw (Tables
    // 8.41, 8.42): the reader carries none when the reference or its code is absent, and for an empty Escalation code,
    // which CIB-INT-0097 reads as none. CIB refuses deploying an Error End whose code is empty, which CIB-INT-0097 reads
    // as the code `""` (`BpmnParse.java:3146-3152`, CIB-LIM-0121).
    case ThrowTag.Escalation:
      return { ...nothingThrown, raises: true, escalates: true,
        refusal: record.payload.code === null ? "throw.escalation.withoutCode"
          : thrownText(options.bounds, record.payload.code, null, "throw.escalation.codeOutsideDomain") };
    case ThrowTag.Cancel:
      return { ...nothingThrown, refusal: cancelRecord(cancelSite), endOnly: "throw.intermediate.cancel", raises: true, compensates: true,
        interruptsFlowScope: true };
    case ThrowTag.Error:
      return { ...nothingThrown, raises: true, errorCode: { code: record.payload.code }, endOnly: "throw.intermediate.error",
        refusal: record.payload.code === null ? "throw.error.withoutCode"
          : record.payload.message !== null && record.payload.message.tag === ValueSourceTag.Expression ? "throw.error.message"
          : emptyCode(options, record.payload.code) ?? thrownText(options.bounds, record.payload.code,
            record.payload.message === null ? null : record.payload.message.value, "throw.error.textOutsideDomain") };
    case ThrowTag.Message:
      return { ...nothingThrown, refusal: messageThrow(options, site, record.payload), raises: record.payload.binding !== null };
    case ThrowTag.Signal:
      return { ...nothingThrown, refusal: signalThrow(options, site, record.payload) };
    case ThrowTag.Compensation:
      return { ...nothingThrown, compensates: true,
        refusal: (record.payload.activity === null ? null : compensationReference(options, site.reference(record.payload.activity))) ??
          (record.payload.waitForCompletion ? null : "throw.compensation.asynchronous") };
    case ThrowTag.Unlisted:
      return { ...nothingThrown, refusal: unlistedThrow(record.form) };
  }
  return assertNever(record);
}

/**
 * A throw's refusal where it sits. An intermediate one is refused first for what only an End Event throws, checked on
 * every definition of a Multiple throw (BPMN 2.0.2 §10.5.1), its `alternatives` included; then a Multiple throw, of which
 * pinned CIB keeps one definition (`event.multipleDefinitions`, CIB-LIM-0008) (PC-BASIC-04); then its own refusal.
 */
export function throwRecord(
  options: ProfileOptions, site: ThrowSite, cancelSite: CancelSite, placement: Placement, record: Throw, alternatives: readonly Throw[],
): string | null {
  const endOnly = (each: Throw): string | null =>
    placement === Placement.Intermediate ? throwReading(options, site, cancelSite, each).endOnly : null;
  for (const each of [record, ...alternatives]) {
    const refusal = endOnly(each);
    if (refusal !== null) return refusal;
  }
  if (alternatives.length > 0) return "event.multipleDefinitions";
  return throwReading(options, site, cancelSite, record).refusal;
}
