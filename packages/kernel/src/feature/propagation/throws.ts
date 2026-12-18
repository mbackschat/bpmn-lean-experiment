/**
 * Propagation: throw Events, transcribed from `Kernel/Feature/Propagation/Throws.lean`.
 *
 * What a throw Event does when its occurrence arrives (`Hooks.arriveThrow`), the half of `feature/propagation.ts` that
 * owns matching on `Throw`. A none End Event consumes its token; a none intermediate throw passes it on. A Terminate End
 * Event clears the scope occurrence it ends in, which `step.ts` then completes: inside a Sub-Process the Sub-Process
 * completes normally and its parent continues, at the process level the instance ends, terminated where its root's
 * abnormal end ends it (`ctxEndsInstance`) and else completed (BPMN 2.0.2 §13.5.6). An Error or Cancel End Event consumes its token and an Escalation throw stands; each queues a `Signal.raise`, which
 * `feature/propagation.ts#raise` takes, so a throw never searches for a catcher itself. A Compensation throw hands its
 * scope occurrence to `feature/compensation.ts` through `Signal.compensate`; a Signal throw delivers its broadcast; a
 * Message throw opens its effect item.
 */
import {
  Placement,
  SignalNames,
  ThrowTag,
  ValueSourceTag,
  ValueTag,
  VariableCopyTag,
  assertNever,
  copiedMappings,
  BranchSchedule,
  compareStrings,
  mergeSort,
  valueSourceLiteral,
  type CompensationThrow,
  type EventPayload,
  type Expression,
  type Header,
  type MessageThrow,
  type SignalThrow,
  type Throw,
} from "../../il/types.js";
import {
  DeliveryTriggerTag,
  FailureTag,
  FiredTag,
  InstanceStatus,
  RaisedTag,
  ResumeTag,
  SemanticCause,
  SignalReach,
  SignalTag,
  WriteRule,
  committed,
  compareInstanceName,
  completeSignal,
  type InstanceName,
  failed,
  failedWith,
  instanceOf,
  instanceSuspended,
  leaveFlows,
  leaveOutgoing,
  openItem,
  openKindView,
  ownScope,
  OpenKindTag,
  semanticFailure,
  signal,
  signalAddressMatches,
  visible,
  type Binding,
  type BroadcastIntent,
  type SignalFiring,
  type EvalContext,
  type Leave,
  type Occurrence,
  type OccurrenceName,
  type OpenItem,
  type Origin,
  type Outcome,
  type Raised,
  type Result,
  type SignalAddress,
  SignalAddressTag,
  type State,
  orderedSelect,
  requested,
  outputValues,
} from "../../state.js";
import {
  EvaluationTag, clearInside, crossed, ctxEndsInstance, ctxEvaluateBusinessKey, nameWithinBound, ctxNameText, ctxPositionLe, ctxRecordedIssuer, ctxRequireMappings, evalContext, lastWrites,
  type Ctx,
} from "../../hooks.js";

/** How a throw Event leaves once it has done its work. */
export function throwLeave(payload: EventPayload): Leave {
  switch (payload.placement) {
    case Placement.Finish:
      return leaveFlows([]);
    case Placement.Intermediate:
      return leaveOutgoing;
  }
  return assertNever(payload.placement);
}

/**
 * The public identity of a trigger: the thrower's occurrence, as `origin` names it. A thrower is a throw Event's
 * occurrence or the Activity occurrence an effect's item waits for, each numbered under its element's own counter
 * (`Laws.State.ItemRoles`), never a Multi-Instance body, which throws nothing itself.
 */
export function throwerRef(state: State, origin: Origin): OccurrenceName {
  return { processInstanceId: instanceOf(state, origin.scope), element: origin.element, activation: origin.activation };
}

/**
 * A Compensation throw compensates the Activities retained in its scope occurrence, or only its `activityRef`'s, and
 * continues once all handlers have completed. The run lies in the throw's own frame (R-16), so a handler reads the throw's
 * inputs and a write of such a name ends with the throw, as CIB's compensating executions are the throwing one's children
 * (`CompensationUtil.java:55-76`); only the synchronous form is implemented (`throw.compensation.asynchronous` at
 * admission).
 */
function throwCompensation(header: Header, payload: EventPayload, thrown: CompensationThrow, occurrence: Occurrence, state: State): Outcome {
  if (!thrown.waitForCompletion) return failed(FailureTag.Unsupported, "throw-compensation-asynchronous");
  const triggered = throwerRef(state, {
    element: header.id, scope: occurrence.scope, activation: occurrence.activation, thrower: occurrence.id, host: null, patch: [], decided: null,
  });
  return committed(signal(state, {
    tag: SignalTag.Compensate,
    scope: ownScope(state, occurrence.id, occurrence.scope),
    activity: thrown.activity,
    trigger: triggered,
    leave: null,
    resume: { tag: ResumeTag.Complete, occurrence: occurrence.id, leave: throwLeave(payload) },
  }));
}

// Signal throws (PC-SIGNAL-01)
//
// A Signal throw evaluates, in CIB's order, its business key, its payload and its name
// (`ThrowSignalEventActivityBehavior.java:48-51`); the first failure decides. It then fires every open item of the
// Signal's address in its own State, the root instance tree, before it leaves, and appends one `BroadcastIntent` for the
// other States (CIB-OP-0019): receivers are listed before any is delivered, so one armed during the delivery is not, an
// item gone by its turn is skipped (`step.ts`'s `fire`), and the thrower leaves before any receiver's cancellation (#151).

/**
 * The payload (CIB-EXT-0040): the copy list in document order, a `variables="all"` entry copying every variable `seen`
 * from the throw where it stands, a later target replacing an earlier (`VariableMap.put`). Every such entry copies the
 * same names (a `local="true"` one is refused, `throw.signal.localVariables`), so only the last one's place decides what
 * stays. `seen` lists the innermost frame first, and CIB collects a name from the nearest frame that holds it
 * (`AbstractVariableScope.java:110-125`), so the copy is reversed: a shadowed name's innermost binding comes last and
 * `lastWrites` keeps it.
 */
function signalPayload(ctx: Ctx, context: EvalContext, seen: readonly Binding[], record: SignalThrow): Result<readonly Binding[]> {
  const last = record.payload.reduce((found, entry, index) => {
    switch (entry.tag) {
      case VariableCopyTag.AllVariables:
        return index;
      case VariableCopyTag.Copy:
        return found;
    }
    return assertNever(entry);
  }, -1);
  const position = last === -1 ? record.payload.length : last;
  const before = ctxRequireMappings(ctx, context, copiedMappings(record.payload.slice(0, position)));
  if (!before.ok) return failedWith(before.failure);
  const after = ctxRequireMappings(ctx, context, copiedMappings(record.payload.slice(position)));
  if (!after.ok) return failedWith(after.failure);
  return committed(lastWrites([...before.value, ...(last === -1 ? [] : [...seen].reverse()), ...after.value]));
}

/**
 * The address a throw broadcasts to: its `signalRef` under `SignalNames.Identifier`, else its name (CIB-INT-0028), an
 * expression's evaluated at the throw (CIB-EXT-0041). A `null` name matches nothing in CIB or fails on an earlier
 * subscription of the same command (`EventSubscriptionManager.java:120-121`), so it is not claimed.
 */
function thrownAddress(ctx: Ctx, context: EvalContext, record: SignalThrow): Result<SignalAddress> {
  switch (ctx.program.options.signalNames) {
    case SignalNames.Identifier:
      // Admission refuses it (`signal.unspecified`).
      return record.signalRef === null
        ? failed(FailureTag.Unsupported, "signal-unspecified")
        : committed({ tag: SignalAddressTag.Qualified, ref: record.signalRef });
    case SignalNames.Addresses: {
      const name = record.name;
      // Admission refuses it (`signal.unnamed`).
      if (name === null) return failed(FailureTag.Unsupported, "signal-unnamed");
      switch (name.tag) {
        case ValueSourceTag.Literal:
          return committed({ tag: SignalAddressTag.Named, name: name.value });
        case ValueSourceTag.Expression: {
          const evaluation = ctx.evaluate(context, name.body);
          switch (evaluation.tag) {
            case EvaluationTag.Value: {
              const result = evaluation.result;
              switch (result.tag) {
                case ValueTag.String:
                  // dynamic-only(capacity CIB-LIM-0142): the evaluated name is the run's data.
                  if (!nameWithinBound(result.value)) return failed(FailureTag.Unsupported, "signal-name-bound");
                  return committed({ tag: SignalAddressTag.Named, name: result.value });
                case ValueTag.Null:
                  // dynamic-only(interpretation CIB-EXT-0040): the evaluated name is the run's data.
                  return failed(FailureTag.Unsupported, "signal-name-null");
                case ValueTag.Double:
                case ValueTag.Date:
                  // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
                  return failed(FailureTag.Unsupported, "value-kind");
                case ValueTag.Bool:
                case ValueTag.Int:
                case ValueTag.Decimal:
                case ValueTag.StringList:
                case ValueTag.List:
                case ValueTag.Map:
                  return failed(FailureTag.RolledBack, "signal-name-type");
              }
              return assertNever(result);
            }
            case EvaluationTag.Failure:
              return failed(FailureTag.RolledBack, evaluation.code);
            case EvaluationTag.Unsupported:
              return failed(FailureTag.Unsupported, evaluation.code);
            case EvaluationTag.Request:
              return requested(evaluation.request);
          }
          return assertNever(evaluation);
        }
      }
      return assertNever(name);
    }
  }
  return assertNever(ctx.program.options.signalNames);
}

/**
 * Lean's `ownReceivers`: the open items of `address` in the thrower's own State of an instance not suspended, as CIB's
 * query of a Signal's subscriptions skips a suspended execution's (`EventSubscription.xml:138-147`, R-31), by process
 * instance, then in arming
 * order, the order the linearization of the population fixes for CIB's unordered `HashSet`
 * (`EventSubscriptionManager.java:111-126`): under `declarationDepthFirst` by the instance's prospective identifier,
 * exact there, under `orderInvariant` by its name (KD1's structural key, P09), which no schedule changes.
 */
function ownReceivers(ctx: Ctx, state: State, address: SignalAddress): readonly OpenItem[] {
  // Linear in the open items, once per throw: priced debt in docs/PLAN.md#k0-landing-ledger.
  const reached = orderedSelect(state.openItems, (item) => {
    const detail = openKindView(item.kind).signal;
    return detail !== null && signalAddressMatches(address, detail.address) && !instanceSuspended(state, item.scope);
  });
  const positionLe = ctxPositionLe(ctx, state);
  const compareInstances = instanceOrder(ctx, state);
  return mergeSort(reached, (left, right) => {
    const order = compareInstances(instanceOf(state, left.scope), instanceOf(state, right.scope));
    return order < 0 || (order === 0 && positionLe(left.position, right.position));
  });
}

/** `ownReceivers`' order of process instances under the schedule. */
function instanceOrder(ctx: Ctx, state: State): (left: InstanceName, right: InstanceName) => number {
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return (left, right) => compareStrings(ctxNameText(ctx, state, left), ctxNameText(ctx, state, right));
    case BranchSchedule.OrderInvariant:
      return compareInstanceName;
  }
  return assertNever(ctx.program.options.branchSchedule);
}

/**
 * The firing a throw hands each receiver: a broadcast of `address` with the thrown variables, `Scheduled` for a throw
 * with `camunda:async` (R-35), whose own-instance catches each take a delivery job.
 */
function thrownFiring(address: SignalAddress, variables: readonly Binding[], asynchronous: boolean): SignalFiring {
  const reach = asynchronous ? SignalReach.Scheduled : SignalReach.Broadcast;
  return { trigger: { tag: DeliveryTriggerTag.Signal, address, reach }, payload: null, variables };
}

/**
 * Lean's `throwSignal`: a Signal throw fires its receivers in the thrower's own State and hands the population its
 * broadcast. Past a mark the input crossed (`crossed`) it is `unsupported`: CIB throws it in the input's command or in the
 * crossed mark's job, which runs after that command, so which receivers exist when it is thrown depends on which side of
 * the job each lies, and the branch schedule runs the crossed side first when it is declared first (CIB-LIM-0139).
 */
function throwSignal(ctx: Ctx, payload: EventPayload, record: SignalThrow, origin: Origin, occurrence: Occurrence, state: State): Outcome {
  const inside = ownScope(state, occurrence.id, occurrence.scope);
  const context = evalContext(state, ctx.program, inside);
  const businessKey = ctxEvaluateBusinessKey(ctx, context, "signal-business-key-type", record.businessKey);
  if (!businessKey.ok) return failedWith(businessKey.failure);
  const variables = signalPayload(ctx, context, visible(state, ctx.program, inside), record);
  if (!variables.ok) return failedWith(variables.failure);
  const address = thrownAddress(ctx, context, record);
  if (!address.ok) return failedWith(address.failure);
  // dynamic-only(mechanism CIB-LIM-0139): whether a closure crossed a boundary before the throw depends on the run's data and order
  if (crossed(ctx.program, state)) return failed(FailureTag.Unsupported, "signal-after-async-boundary");
  const issuer = ctxRecordedIssuer(ctx, state, record.asynchronous);
  if (!issuer.ok) return failedWith(issuer.failure);
  let fired = state;
  for (const item of ownReceivers(ctx, state, address.value)) {
    fired = signal(fired, {
      tag: SignalTag.Fire, item: item.id,
      fired: { tag: FiredTag.Signal, firing: thrownFiring(address.value, variables.value, record.asynchronous) },
    });
  }
  const intent: BroadcastIntent = {
    address: address.value, variables: variables.value, businessKey: businessKey.value, origin: throwerRef(state, origin),
    issuer: issuer.value,
  };
  return committed(signal({ ...fired, batchIntents: [...fired.batchIntents, intent] },
    completeSignal(occurrence.id, throwLeave(payload), outputValues([]), WriteRule.Outward)));
}

/**
 * A Message throw under `MessageThrowForms.CibForms` (PC-MESSAGE-09): unbound, it passes its token on, as CIB's
 * `IntermediateThrowNoneEventActivityBehavior` does (CIB-INT-0027); bound, it opens one effect item, as CIB runs its
 * delegate as a Service Task's (CIB-EXT-0039), and `feature/work.ts#effectResult` answers it: a throw Event has no
 * envelope, so a success leaves with no outputs and a business failure raises from the throw's occurrence. The effect
 * records the thrower's issuer (`ctxRecordedIssuer`); admission refuses the throw's asynchronous continuations
 * (`throw.message.asynchronous`).
 */
function throwMessage(ctx: Ctx, record: MessageThrow, occurrence: Occurrence, leave: (current: State) => State, state: State): Outcome {
  if (record.binding === null) return committed(leave(state));
  const issuer = ctxRecordedIssuer(ctx, state, false);
  if (!issuer.ok) return failedWith(issuer.failure);
  return committed(openItem(state, {
    tag: OpenKindTag.Effect,
    detail: {
      protocol: record.binding.protocol, operation: record.binding.operation, arguments: [], failures: 0, send: null, issuer: issuer.value, retries: null, dueMs: null,
    },
  }, occurrence));
}

export function arriveThrow(ctx: Ctx, header: Header, payload: EventPayload, thrown: Throw, occurrence: Occurrence, state: State): Outcome {
  const origin: Origin = {
    element: header.id, scope: occurrence.scope, activation: occurrence.activation, thrower: occurrence.id, host: null, patch: [], decided: null,
  };
  const leave = (current: State): State => signal(current, completeSignal(occurrence.id, throwLeave(payload), outputValues([]), WriteRule.Outward));
  const raiseEvent = (event: Raised): Outcome => committed(signal(leave(state), { tag: SignalTag.Raise, event, origin }));
  switch (thrown.tag) {
    case ThrowTag.None:
      return committed(leave(state));
    case ThrowTag.Terminate: {
      const left = signal(clearInside(state, ctxPositionLe(ctx, state), occurrence.scope, [occurrence.id]),
        completeSignal(occurrence.id, leaveFlows([]), outputValues([]), WriteRule.Outward));
      return committed(ctxEndsInstance(ctx, occurrence.scope)
        ? signal(left, { tag: SignalTag.EndInstance, status: InstanceStatus.Terminated, failure: null })
        : left);
    }
    case ThrowTag.Error: {
      const code = thrown.payload.code;
      if (code === null) return failed(FailureTag.Unsupported, "throw-error-without-code");
      // `throw.error.message` at admission refuses an expression, the only message the kernel cannot read.
      const message = thrown.payload.message === null ? null : valueSourceLiteral(thrown.payload.message);
      return raiseEvent({ tag: RaisedTag.Error, code, message });
    }
    // An Escalation is not critical: its thrower leaves after the search, unless the catcher interrupts it (`throwerLeaves`).
    case ThrowTag.Escalation: {
      const code = thrown.payload.code;
      if (code === null) return failed(FailureTag.Unsupported, "throw-escalation-without-code");
      return committed(signal(state, { tag: SignalTag.Raise, event: { tag: RaisedTag.Escalation, code }, origin }));
    }
    case ThrowTag.Message:
      return throwMessage(ctx, thrown.payload, occurrence, leave, state);
    case ThrowTag.Signal:
      return throwSignal(ctx, payload, thrown.payload, origin, occurrence, state);
    case ThrowTag.Compensation:
      return throwCompensation(header, payload, thrown.payload, occurrence, state);
    case ThrowTag.Cancel:
      return raiseEvent({ tag: RaisedTag.Cancel });
    // Admission refuses every unlisted definition (`admission/propagation.ts#unlistedThrow`).
    case ThrowTag.Unlisted:
      return semanticFailure(SemanticCause.Invariant, "throw-unlisted");
  }
  return assertNever(thrown);
}
