/**
 * What an input states besides its payload, transcribed from `Kernel/Step/Inputs.lean`: the clock it advances, its issuer
 * and ranking of competing Conditional items, the variables a start's root instance begins with, a start's form beside its
 * start Event, and the transitions of a command, an effect result and a general cancellation on a running instance.
 * `step.ts` runs them. Lean's
 * `inputHead` has no counterpart: an input's payload carries its time, ranking and issuer.
 */
import {
  untypedNull,
  assertNever, type Bounds, elementActivity, elementStart, Initiator, type Program, programElement, programInitiatorOf, programPublicId, utf8ByteSize,
  MultiInstanceCounters, multiInstanceCounterNames, programItemScope, type Value, ValueTag,
} from "../il/types.js";
import {
  ActivationRole, CommandActionTag, CommandSubjectTag, FailureTag, SignalTag, WriteRule, WriteSourceTag, committed, failed, failedWith,
  continuationBody, declaring, instanceOf, instanceRunning, instanceText, localScope, lookupRun, occurrenceOf, ownScope, root, scopeList, scopeOf,
  semanticFailure, SemanticCause, signal as enqueue, type CancelInstanceInput, type CommandInput, type EffectInput, type Issuer, type TransientMark, type Occurrence, type OccurrenceId, type OccurrenceRef,
  type Binding, type StartInput,
  type OpenItem, jobSuspension, openIncident, openKindView, type Outcome, type Result, type ScopeOccurrenceId, type Signal, type State,
  spelledRole,
} from "../state.js";
import { admitThen, itemDetailOf, itemOf, ownItems, periodMs, refOccurrences, type Ctx, type Hooks } from "../hooks.js";
import { owner } from "../state/variables.js";
import { offerBegun } from "./begin.js";
/**
 * Lean's `occurrenceOf?`: the occurrence with the public identity `ref`, a begun one or a reservation an open item holds,
 * a Multi-Instance body or an instance as the reference's role names.
 */
function occurrenceOfRef(ctx: Ctx, state: State, ref: OccurrenceRef): Occurrence | null {
  return refOccurrences(ctx, state, ref).find((occurrence) =>
    (occurrence.begun || ownItems(state, occurrence.id).some((item) => item.id.occurrence === occurrence.id)) && occurrence.role === spelledRole(ref) && occurrence.activation === ref.activation &&
    programPublicId(ctx.program, occurrence.element) === ref.element &&
    instanceText(instanceOf(state, occurrence.scope)) === ref.processInstanceId) ?? null;
}

/**
 * Lean's `namedInstanceRoot?`: the root scope occurrence of the running process instance `id`, the root instance or a called
 * one; null for an identity no standing instance has.
 */
function namedInstanceRoot(state: State, id: string): ScopeOccurrenceId | null {
  if (id === state.instanceId) return root;
  return scopeList(state.scopes).find((scope) => scope.calledInstance !== null && instanceText(scope.calledInstance) === id)?.id ?? null;
}

/**
 * Lean's `reachesLoopCounter`: whether a write or removal of `name` that begins at `scope` lands on a counter a loop holds
 * (CIB-INT-0018): in the scope occurrence of its body or of one of its instances. The frame decides, not the name: found
 * anywhere else, the name is an ordinary variable's.
 */
function reachesLoopCounter(ctx: Ctx, state: State, scope: ScopeOccurrenceId, name: string): boolean {
  if (ctx.program.options.multiInstanceCounters !== MultiInstanceCounters.CibLocals || !multiInstanceCounterNames.includes(name)) return false;
  const holder = (frame: ScopeOccurrenceId): OccurrenceId | null => scopeOf(state, frame)?.occurrence ?? null;
  const item = programItemScope(ctx.program, name);
  const lands = (item === null ? null : declaring(state, scope, item)) ?? owner(state, scope, name);
  if (lands === null) return false;
  const body = holder(lands);
  return instanceRunning(holder, state.slots.multiInstances, lands) ||
    (body !== null && lookupRun(state.slots.multiInstances, body)?.scope === lands);
}

/**
 * Lean's `command`: a command's transition. Every action but a variable command, a suspension and a modification names an
 * occurrence (`command-subject-instance`). A variable command acts from the occurrence's own scope outward, its input-mapped locals
 * first, as CIB's `setVariables` on the waiting activity's execution does (`AbstractVariableScope#setVariable`); one
 * addressed to a process instance, the root or a called one, starts at that instance's root scope occurrence
 * (`namedInstanceRoot`), as CIB's does on the process instance's execution, which has no parent scope: outward and local are one
 * there. A local one addressed to an occurrence is refused, whether the occurrence owns the scope occurrence it would
 * write (`variable-local`, `localScope`, CIB-LIM-0214) or none (`variable-local-without-scope`, CIB-LIM-0099); one that would change a loop's counter is refused whole
 * (`variable-loop-counter`, `reachesLoopCounter`), which an instance's never does, since no loop holds a counter at its top
 * level. A User Task's raised Error or Escalation is refused until H3 (`user-task-raise-error`, `user-task-raise-escalation`). Suspending or activating an instance or a job
 * is refused until the owner scopes suspension (`suspension-instance`, `suspension-job` for every job kind a wait stands
 * for, `jobSuspension`; a job no open item holds is `unknown-job`). A modification or a migration names a process instance
 * (`command-subject-occurrence`) and is refused whatever its instructions or plan (`instance-modification`,
 * `instance-migration`), a modification that skips custom listeners or input/output mappings by its own code first
 * (`instance-modification-skip-custom-listeners`, `instance-modification-skip-io-mappings`, R-26), then an external one
 * (`instance-modification-cancellation-source-external`, R-18).
 *
 * An operator's job and incident operations (R-32) find their job, occurrence or incident first, so one that names none
 * is rejected as any other command is, and are then refused: a due date's forms that stay limits under every reading
 * (`job-due-null`, `job-due-effect`, `job-due-cascade`, `job-due-creation`, CIB-LIM-0138) before the behaviour after
 * K5b (`job-due-date`, `job-due-recalculate`); a recalculation of a job that is no Timer is rejected as CIB's
 * `checkJobType` rejects it (`job-not-timer`); deleting a job (`job-delete`, CIB-LIM-0135); creating an incident, on an
 * occurrence or a process instance, and resolving one (`incident-create`, `incident-create-instance`,
 * `incident-resolve`, CIB-LIM-0137). A User Task's update finds its task as a completion does and hands it to
 * `hooks.updateUserTask`.
 */
export function command(hooks: Hooks, ctx: Ctx, input: CommandInput, state: State): Outcome {
  const subject = input.subject;
  const atOccurrence = (act: (ref: OccurrenceRef) => Outcome): Outcome =>
    subject.tag === CommandSubjectTag.Occurrence ? act(subject.ref) : failed(FailureTag.Rejected, "command-subject-instance");
  // One address for every open incident, an incident item's or a failed job's (`openIncident`): its occurrence, and its
  // generation, which a command its issuer took from an earlier incident fails to name.
  const incident = (resolve: (item: OpenItem, current: number, cancellable: boolean) => Outcome): Outcome => atOccurrence((ref) => {
    const found = itemDetailOf(ctx, state, ref, openIncident);
    return found === null ? failed(FailureTag.Rejected, "unknown-incident") : resolve(found[0], found[1][0], found[1][1]);
  });
  const stale = (): Outcome => failed(FailureTag.Rejected, "incident-generation-stale");
  const userTask = (act: (item: OpenItem) => Outcome): Outcome => atOccurrence((ref) => {
    const item = itemOf(ctx, state, ref, (view) => view.userTask);
    return item === null ? failed(FailureTag.Rejected, "unknown-user-task") : act(item);
  });
  const variables = (isLocal: boolean, names: readonly string[], act: (scope: ScopeOccurrenceId) => Signal): Outcome => {
    if (subject.tag === CommandSubjectTag.ProcessInstance) {
      const scope = namedInstanceRoot(state, subject.processInstanceId);
      return scope === null ? failed(FailureTag.Rejected, "unknown-process-instance") : committed(enqueue(state, act(scope)));
    }
    const occurrence = occurrenceOfRef(ctx, state, subject.ref);
    if (occurrence === null) return failed(FailureTag.Rejected, "unknown-occurrence");
    if (isLocal) {
      // dynamic-only(mechanism CIB-LIM-0214): an input, which no admission sees; it could hide an outer variable from the steps inside
      if (localScope(state, occurrence.id) !== null) return failed(FailureTag.Unsupported, "variable-local");
      // dynamic-only(mechanism CIB-LIM-0099): an input, which no admission sees; the kernel keeps no per-path frame
      return failed(FailureTag.Unsupported, "variable-local-without-scope");
    }
    const scope = ownScope(state, occurrence.id, occurrence.scope);
    // dynamic-only(extension CIB-LIM-0020): an input, which no admission sees; the engine maintains a loop's counters
    if (names.some((name) => reachesLoopCounter(ctx, state, scope, name))) return failed(FailureTag.Unsupported, "variable-loop-counter");
    return committed(enqueue(state, act(scope)));
  };
  // The job an operator's job operation names: a continuation's, a Timer's or an effect's (`jobSuspension`).
  const job = (act: (item: OpenItem) => Outcome): Outcome => atOccurrence((ref) => {
    const item = itemOf(ctx, state, ref, jobSuspension);
    return item === null ? failed(FailureTag.Rejected, "unknown-job") : act(item);
  });
  const suspension = (): Outcome => {
    // dynamic-only(mechanism PLAN:P2): an input, which no admission sees; suspension waits for the owner's scope (O-S-2)
    if (subject.tag === CommandSubjectTag.ProcessInstance) return failed(FailureTag.Unsupported, "suspension-instance");
    if (itemOf(ctx, state, subject.ref, jobSuspension) === null) return failed(FailureTag.Rejected, "unknown-job");
    // dynamic-only(mechanism PLAN:P2): an input, which no admission sees; suspension waits for the owner's scope (O-S-2)
    return failed(FailureTag.Unsupported, "suspension-job");
  };
  const action = input.action;
  switch (action.tag) {
    case CommandActionTag.CompleteUserTask:
      return userTask((item) => {
        const element = programElement(ctx.program, item.element);
        const activity = element === null ? null : elementActivity(element);
        if (activity === null) return semanticFailure(SemanticCause.Invariant, "activity-item-without-activity");
        return hooks.completeUserTask(ctx, activity[0], activity[1], item, action.values, state);
      });
    case CommandActionTag.UpdateUserTask:
      return atOccurrence((ref) => {
        const found = itemDetailOf(ctx, state, ref, (view) => view.userTask);
        return found === null ? failed(FailureTag.Rejected, "unknown-user-task") : hooks.updateUserTask(ctx, found[0], found[1], action.update, state);
      });
    case CommandActionTag.RetryIncident:
      return incident((item, current) => {
        // A retry runs the failed work once more, at once: no due date, and one retry, which an effect's incident can
        // count only so (AD8), so a failed job's and a failed Timer's too (R4).
        if (action.retries !== 1) return failed(FailureTag.Rejected, "incident-retry-count");
        if (action.dueMs !== null) return failed(FailureTag.Rejected, "incident-retry-due");
        if (action.generation !== current) return stale();
        const view = openKindView(item.kind);
        if (view.incident !== null) return hooks.retryIncident(ctx, item, view.incident, state);
        if (view.job !== null || view.timer !== null) return hooks.setJobRetries(ctx, item, action.retries, null, state);
        return semanticFailure(SemanticCause.Invariant, "incident-without-failure");
      });
    case CommandActionTag.CancelIncidentProcess:
      return incident((_item, current, cancellable) => {
        if (action.generation !== current) return stale();
        return cancellable
          ? hooks.cancelIncidentProcess(ctx, state)
          : failed(FailureTag.Rejected, "incident-process-cancellation-unavailable");
      });
    case CommandActionTag.SetVariables:
      return admitThen(ctx.program.options.bounds, action.values.map(([, value]) => value),
        () => variables(action.isLocal, action.values.map(([name]) => name), (scope) => ({
          tag: SignalTag.Write, scope, writes: action.values, writer: { rule: WriteRule.Outward, source: { tag: WriteSourceTag.Command } },
        })));
    case CommandActionTag.RemoveVariables:
      return variables(action.isLocal, action.names, (scope) => ({ tag: SignalTag.Remove, scope, names: action.names, source: { tag: WriteSourceTag.Command } }));
    case CommandActionTag.RaiseError:
      // dynamic-only(mechanism PLAN:H3): an input, which no admission sees; a User Task's raised Error is H3's
      return userTask(() => failed(FailureTag.Unsupported, "user-task-raise-error"));
    case CommandActionTag.RaiseEscalation:
      // dynamic-only(mechanism PLAN:H3): an input, which no admission sees; a User Task's raised Escalation is H3's
      return userTask(() => failed(FailureTag.Unsupported, "user-task-raise-escalation"));
    case CommandActionTag.Suspend:
    case CommandActionTag.Activate:
      return suspension();
    case CommandActionTag.Modify:
      if (subject.tag === CommandSubjectTag.Occurrence) return failed(FailureTag.Rejected, "command-subject-occurrence");
      // dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping custom listeners is R-26's
      if (action.skipCustomListeners) return failed(FailureTag.Unsupported, "instance-modification-skip-custom-listeners");
      // dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping input/output mappings is R-26's
      if (action.skipIoMappings) return failed(FailureTag.Unsupported, "instance-modification-skip-io-mappings");
      // dynamic-only(mechanism PLAN:G): an input, which no admission sees; an external cancellation's end listeners are R-18's
      if (action.cancellationSourceExternal) return failed(FailureTag.Unsupported, "instance-modification-cancellation-source-external");
      // dynamic-only(mechanism PLAN:G): an input, which no admission sees; its instructions run as deferred tokens (R-N1)
      return failed(FailureTag.Unsupported, "instance-modification");
    case CommandActionTag.SetJobDuedate:
      return job((item) => {
        const view = openKindView(item.kind);
        // dynamic-only(extension CIB-LIM-0138): an input, which no admission sees; the kernel's due time is a logical time
        if (action.dueMs === null) return failed(FailureTag.Unsupported, "job-due-null");
        // dynamic-only(extension CIB-LIM-0138): an input, which no admission sees; an effect's next run is its host's
        if (view.effect !== null) return failed(FailureTag.Unsupported, "job-due-effect");
        // dynamic-only(extension CIB-LIM-0138): an input, which no admission sees; a cycle's successor counts from the deadline
        if (!action.cascade && view.recurrence !== null && periodMs(view.recurrence) !== null) return failed(FailureTag.Unsupported, "job-due-cascade");
        // dynamic-only(mechanism PLAN:G): an input, which no admission sees; an operator's due date is R-32's behaviour
        return failed(FailureTag.Unsupported, "job-due-date");
      });
    case CommandActionTag.RecalculateJobDuedate:
      return job((item) => {
        if (openKindView(item.kind).timer === null) return failed(FailureTag.Rejected, "job-not-timer");
        // dynamic-only(extension CIB-LIM-0138): an input, which no admission sees; a Timer keeps no creation time
        if (action.creationDateBased) return failed(FailureTag.Unsupported, "job-due-creation");
        // dynamic-only(mechanism PLAN:G): an input, which no admission sees; an operator's due date is R-32's behaviour
        return failed(FailureTag.Unsupported, "job-due-recalculate");
      });
    case CommandActionTag.DeleteJob:
      // dynamic-only(extension CIB-LIM-0135): an input, which no admission sees; a deleted job would strand its position
      return job(() => failed(FailureTag.Unsupported, "job-delete"));
    case CommandActionTag.CreateIncident:
      // dynamic-only(extension CIB-LIM-0137): an input, which no admission sees; an incident opens only from a failure
      if (subject.tag === CommandSubjectTag.ProcessInstance) return failed(FailureTag.Unsupported, "incident-create-instance");
      if (occurrenceOfRef(ctx, state, subject.ref) === null) return failed(FailureTag.Rejected, "unknown-occurrence");
      // dynamic-only(extension CIB-LIM-0137): an input, which no admission sees; an incident opens only from a failure
      return failed(FailureTag.Unsupported, "incident-create");
    case CommandActionTag.ResolveIncident:
      // dynamic-only(extension CIB-LIM-0137): an input, which no admission sees; an incident opens only from a failure
      return incident(() => failed(FailureTag.Unsupported, "incident-resolve"));
    case CommandActionTag.Migrate:
      if (subject.tag === CommandSubjectTag.Occurrence) return failed(FailureTag.Rejected, "command-subject-occurrence");
      // dynamic-only(mechanism PLAN:G): an input, which no admission sees; the migration's re-key is R-N5's, undesigned
      return failed(FailureTag.Unsupported, "instance-migration");
  }
  return assertNever(action);
}

/**
 * Lean's `deliverEffectResult`: an effect result on the open effect it names. A retry cycle moves a failed effect's next
 * run (`EffectDetail.dueMs`), which CIB's job executor acquires only once due, so a result before then is refused as a
 * job's early firing is (`jobDue` in `feature/subscriptions.ts`). What the result wrote in place, a Script Task's
 * operations and result (R-48), is offered to the open Conditional items at once (`offerBegun`), before its queued
 * completion runs, as CIB dispatches a leaving Activity's variable events before it leaves
 * (`FlowNodeActivityBehavior.java:52`); a firing it queues runs after the completion, CIB-INT-0042's reading. Where it
 * wrote nothing in place this offers nothing. A loop instance's result is not offered here: its completion, its sole
 * signal, runs inside the micro-step (`absorb`) and offers it before the loop goes on (`continueAfter`), so a firing that
 * interrupts the body ends the loop before its next instance or finish.
 */
export function deliverEffectResult(hooks: Hooks, ctx: Ctx, input: EffectInput, state: State): Outcome {
  const item = itemOf(ctx, state, input.occurrence, (view) => view.effect);
  if (item === null) return failed(FailureTag.Rejected, "unknown-effect");
  const dueMs = openKindView(item.kind).effect?.dueMs ?? null;
  if (dueMs !== null && state.logicalTimeMs < dueMs) return failed(FailureTag.Rejected, "job-not-due");
  const resulted = hooks.effectResult(ctx, item, input.outcome, state);
  if (!resulted.ok) return resulted;
  const owner = occurrenceOf(state, item.id.occurrence);
  return owner !== null && continuationBody(owner.continuation) !== null ? resulted : offerBegun(hooks, ctx, resulted.value);
}

/**
 * A start's form beside its start Event: its instantiation instructions and their execution's options
 * (`StartInput.instructions`). CIB refuses either option without an instruction
 * (`ProcessInstantiationBuilderImpl.java:152-156`).
 */
export function startForm(input: StartInput): Result<null> {
  const skipCustomListeners = input.skipCustomListeners ?? false;
  const skipIoMappings = input.skipIoMappings ?? false;
  if ((input.instructions ?? []).length === 0) {
    return skipCustomListeners || skipIoMappings ? failed(FailureTag.Rejected, "start-skip-without-instructions") : committed(null);
  }
  // dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping custom listeners is R-26's
  if (skipCustomListeners) return failed(FailureTag.Unsupported, "start-skip-custom-listeners");
  // dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping input/output mappings is R-26's
  if (skipIoMappings) return failed(FailureTag.Unsupported, "start-skip-io-mappings");
  // dynamic-only(mechanism PLAN:G): an input, which no admission sees; its instructions run as modification's (R-N1)
  return failed(FailureTag.Unsupported, "start-instructions");
}

/**
 * The bindings a start input's root instance begins with (`initial`): under `Initiator.InstallsActor` the root process's
 * initiator variable bound to the issuing user, `null` without one, first, so a start variable of that name replaces it,
 * as CIB sets it before the start variables (`ExecutionEntity.java:400-406`, `PvmExecutionImpl.java:278-295`). A
 * Conditional start's predicate reads the submitted variables alone (`admittedStartsFired`), never this one.
 */
export function startVariables(program: Program, input: StartInput): readonly Binding[] {
  if (program.options.initiator !== Initiator.InstallsActor) return input.variables;
  const name = programInitiatorOf(program, null);
  if (name === null) return input.variables;
  const actor: Value = input.issuer === null ? untypedNull : { tag: ValueTag.String, value: input.issuer.userId };
  return [[name, actor], ...input.variables];
}

/**
 * Lean's `admitIssuer`: reject an input's issuing user (`Ctx.issuer`) before its transition: any on an input whose kind
 * admits none (`issuer-not-admitted`; a Timer firing or an effect result, which CIB runs in a job or in the command that
 * reached the effect); one naming CIB's reserved identifier `*` as its user or a group (`issuer-reserved-id`,
 * `EnsureUtil.java:339-345`, which `IdentityService#setAuthentication` applies); and one whose identifiers or groups
 * exceed the text and member bounds a variable's String List has (`issuer-outside-domain`), rejected whole, never
 * truncated. Lean reads the kind off the input's tag; `stepUnder`'s arm states it here, which keeps the tag's one match
 * site.
 */
function admitIssuer(bounds: Bounds, admitted: boolean, issuer: Issuer | null): Result<null> {
  if (issuer === null) return committed(null);
  if (!admitted) return failed(FailureTag.Rejected, "issuer-not-admitted");
  const groups = issuer.groupIds ?? [];
  const ids = [issuer.userId, ...groups];
  if (ids.includes("*")) return failed(FailureTag.Rejected, "issuer-reserved-id");
  return ids.every((id) => utf8ByteSize(id) <= bounds.textBytes) && groups.length <= bounds.containerMembers
    ? committed(null)
    : failed(FailureTag.Rejected, "issuer-outside-domain");
}

/**
 * `Kernel.Step.admitHead *> next`: `next` runs only on an input that marks no variable transient, since no profile selects
 * the mark yet (`transient-variables-not-admitted`, R-41), an admitted issuer (`admitIssuer`) and a ranking that repeats no
 * element and names only competing ones.
 */
export function admitHeadThen(
  hooks: Hooks, ctx: Ctx, issuerAdmitted: boolean, transients: readonly TransientMark[], next: () => Outcome,
): Outcome {
  if (transients.length > 0) return failed(FailureTag.Rejected, "transient-variables-not-admitted");
  const issued = admitIssuer(ctx.program.options.bounds, issuerAdmitted, ctx.issuer);
  if (!issued.ok) return failedWith(issued.failure);
  const elements = ctx.conditionChoices.map((choice) => choice.element);
  if (new Set(elements).size !== elements.length) return failed(FailureTag.Rejected, "condition-choice-duplicate");
  return elements.every((element) => hooks.competes(ctx, element)) ? next() : failed(FailureTag.Rejected, "condition-choice-not-candidate");
}

/**
 * Advance the clock to an input's logical time, `null` leaving it where it is; a time before the clock is rejected,
 * since logical time never runs backward.
 */
export function advanceClock(atMs: number | null, state: State): Outcome {
  if (atMs === null) return committed(state);
  return atMs < state.logicalTimeMs ? failed(FailureTag.Rejected, "logical-time-backward") : committed({ ...state, logicalTimeMs: atMs });
}

/**
 * Lean's `cancelInstance`: a general cancellation ends the process instance the input names as cancelled, whatever it
 * waits for and whether or not it waits at all, by the one transition an incident's cancellation runs
 * (`hooks.cancelIncidentProcess`); only the gate differs, so it asks for no incident, no generation and no profile option
 * (CIB-EXT-0077). It is refused in every form but the one CIB's REST interface calls when a request sets no option
 * (`ProcessInstanceResourceImpl.java:69-81`): one that would detach the called instances first by its own code (R-66),
 * then one that would skip custom listeners or input/output mappings (R-26), then one not marked external, CIB's Java
 * default. A called instance is refused as the target, since CIB then ends its Call alone and lets the caller go on, and
 * is never exchanged for its root; an identity no standing instance has is rejected.
 */
export function cancelInstance(hooks: Hooks, ctx: Ctx, input: CancelInstanceInput, state: State): Outcome {
  // dynamic-only(mechanism PLAN:H3): an input, which no admission sees; detaching called instances is R-66's, undesigned
  if (input.skipSubprocesses) return failed(FailureTag.Unsupported, "cancel-instance-skip-subprocesses");
  // dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping custom listeners is R-26's
  if (input.skipCustomListeners) return failed(FailureTag.Unsupported, "cancel-instance-skip-custom-listeners");
  // dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping input/output mappings is R-26's
  if (input.skipIoMappings) return failed(FailureTag.Unsupported, "cancel-instance-skip-io-mappings");
  // dynamic-only(extension CIB-EXT-0077): an input, which no admission sees; an operator's cancellation is external
  if (!input.externallyTerminated) return failed(FailureTag.Unsupported, "cancel-instance-internally-terminated");
  if (input.processInstanceId === state.instanceId) return hooks.cancelIncidentProcess(ctx, state);
  if (scopeList(state.scopes).some(({ calledInstance: name }) => name !== null && instanceText(name) === input.processInstanceId)) {
    // dynamic-only(extension CIB-EXT-0077): an input, which no admission sees; CIB ends only that instance's Call
    return failed(FailureTag.Unsupported, "cancel-instance-called");
  }
  return failed(FailureTag.Rejected, "unknown-process-instance");
}
