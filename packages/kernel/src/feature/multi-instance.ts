/**
 * Multi-Instance Activities, transcribed from `Kernel/Feature/MultiInstance.lean`.
 *
 * Owns matching on `MultiInstanceMode` and the Multi-Instance body. A token reaching an Activity with Multi-Instance
 * loop characteristics begins the body's occurrence, evaluates the input collection once and, for a nonempty
 * collection, enters the body's scope occurrence, which is the host its boundaries attach to. Each instance runs in a
 * scope occurrence of its own holding its input data item, as an occurrence of the Activity that `feature/work.ts` runs
 * like any other. A parallel Activity enters every instance at once and begins them in item order, under
 * `declarationDepthFirst` each once the one before has reached its next wait, join or end (CIB-OP-0016); a sequential
 * one begins the next after each completion (BPMN 2.0.2 §13.3.7).
 *
 * The resolutions of the parallel and sequential Multi-Instance accounts: an instance's completion submits exactly its
 * output data item, which fills the instance's slot whatever the completion order; the output collection, in item
 * order, is written only when every slot is filled (`PMI-FINISH-01`); a completion condition that holds before then
 * closes the Activity, ending the remaining instances, with no output collection (`PMI-EARLY-01`); an empty collection
 * completes at once with an empty output collection. An interrupting boundary leaves the occurrence with every instance
 * in it and writes nothing (`PMI-TIMER-01`).
 */
import { programJobPrioritySource,
  IntClass,
  BranchSchedule,
  CollectionRead,
  ExpressionTag,
  InstanceCountTag,
  MultiInstanceBinding,
  MultiInstanceCount,
  MultiInstanceCounters,
  MultiInstanceFinalBody,
  MultiInstanceInputFailure,
  MultiInstanceMode,
  MultiInstanceOutputs,
  ValueTag,
  assertNever,
  elementActivity,
  elementEnvelope,
  isAscii,
  multiInstanceCounterNames,
  parseJavaInt,
  programElement,
  programStagesInstances,
  withinJavaInt,
  workCall,
  type Envelope,
  type Expression,
  type Header,
  type MultiInstance,
  type Value,
  carrierOf,
  intValue,
} from "../il/types.js";
import { multiInstanceCollectionUnder, multiInstanceItemUnder } from "../il/reads.js";
import {
  ContinuationTag,
  FailureTag,
  IterationTag,
  SignalTag,
  WriteRule,
  occurrenceSource,
  beginRequest,
  committed,
  completeSignal,
  deferBegins,
  enterScope,
  bindingFacts, entryFacts, keyOf, occurrenceOf, recordWrites, ScopeNameTag, variableList, variablesOfBindings, type WriteFact, WriteSourceTag,
  failed,
  failedWith,
  rollBack,
  leaveOutgoing,
  signal,
  signalAll,
  type BeginRequest,
  type Binding,
  type EvalContext,
  type Iteration,
  type MultiInstanceRun,
  type Occurrence,
  type Outcome,
  type Result,
  type ScopeOccurrenceId,
  type State,
  SemanticCause,
  semanticFailure, type OccurrenceId, ownVariables, insertRun, lookupRun, iterationList, orderedSize, orderedInsert, compareOccurrenceId,
  runActiveIndex, runAllEnded, runAwait, runAwaiting, runFill, runTerminate, runBeginAt, waitingFor,
  requested,
  openInstanceJob,
  openInstanceAfterJob,
  activationRoleIsJob,
  bindLocals,
  outputValues,
} from "../state.js";
import {
  EvaluationTag, InstanceCompletion, collectionItems, ctxPositionLe, evalContext, hold, jobPriority, leaveScope, outsideContext, type Ctx,
  NumberViewTag, asBool, asNumber, decimalOfDouble,
} from "../hooks.js";
import { opening, sequential } from "./multi-instance/opening.js";

function slotFilled(slot: Iteration): boolean {
  switch (slot.tag) {
    case IterationTag.Completed:
      return true;
    case IterationTag.Waiting:
    case IterationTag.Active:
    case IterationTag.Terminated:
      return false;
  }
  return assertNever(slot);
}

function output(slot: Iteration): Value | null {
  switch (slot.tag) {
    case IterationTag.Completed:
      return slot.output;
    case IterationTag.Waiting:
    case IterationTag.Active:
    case IterationTag.Terminated:
      return null;
  }
  return assertNever(slot);
}

function completedOutputs(instances: readonly Iteration[]): readonly Value[] {
  return instances.flatMap((slot) => {
    const value = output(slot);
    return value === null ? [] : [value];
  });
}

/** The collection a loop reads under the profile's binding (`multiInstanceCollectionUnder`, which the release of a held body reads too). */
function collectionOf(ctx: Ctx, loop: MultiInstance, items: Expression): Expression {
  return multiInstanceCollectionUnder(loop, ctx.program.options.multiInstanceBinding, items);
}

/** The local each instance holds its item in under the profile's binding (`multiInstanceItemUnder`, which admission reads too). */
function itemName(ctx: Ctx, loop: MultiInstance): string | null {
  return multiInstanceItemUnder(loop, ctx.program.options.multiInstanceBinding);
}

/**
 * The output data item each instance fills its slot with: the loop's own, and none under `MultiInstanceOutputs.None`,
 * since CIB reads no `outputDataItem` (CIB-LIM-0001, `BpmnParse.java:1797-1890`).
 */
function slotItem(ctx: Ctx, loop: MultiInstance): string | null {
  switch (ctx.program.options.multiInstanceOutputs) {
    case MultiInstanceOutputs.Aggregates:
      return loop.outputDataItem;
    case MultiInstanceOutputs.None:
      return null;
  }
  return assertNever(ctx.program.options.multiInstanceOutputs);
}

/** Lean's `runOf?`: the run of the body occurrence `body`, under its key. */
function runOf(state: State, body: OccurrenceId): MultiInstanceRun | null {
  return lookupRun(state.slots.multiInstances, body);
}

/** Lean's `setRun`: a body's run in place of the one under its body occurrence's key. */
function setRun(state: State, run: MultiInstanceRun): State {
  return {
    ...state, slots: {
      ...state.slots, multiInstances: insertRun(state.slots.multiInstances, run),
      touchedBodies: orderedInsert(state.slots.touchedBodies, run.occurrence, true, compareOccurrenceId),
    },
  };
}

type Counts = ReadonlyArray<readonly [string, number]>;

/**
 * CIB's counts on the body (CIB-INT-0018): the count, from entry in sequential mode (CIB-INT-0002); the active
 * instances, which CIB never lowers below 1 in sequential mode (`SequentialMultiInstanceActivityBehavior:38-45`,
 * `:47-61`); the completed ones (`ParallelMultiInstanceActivityBehavior:64-68`, `:84-87`).
 */
function bodyCounts(loop: MultiInstance, total: number, completed: number): Counts {
  const active = sequential(loop.mode) ? 1 : total - completed;
  const [, instancesName, activeName, completedName] = multiInstanceCounterNames;
  return [[instancesName!, total], [activeName!, active], [completedName!, completed]];
}

/** An instance's zero-based `loopCounter` (`MultiInstanceActivityBehavior:76-78`). */
function instanceCounts(index: number): Counts {
  return [[multiInstanceCounterNames[0]!, index]];
}

/**
 * `counts` as the execution locals CIB holds them in (`MultiInstanceActivityBehavior:196-198`) under
 * `MultiInstanceCounters.cibLocals`, each a Java `Integer`, the class CIB autoboxes its `int` counts as (`:76-77`); the
 * standards reading holds none, Table 10.30's counts being instance attributes no expression names.
 */
function counterLocals(ctx: Ctx, counts: Counts): readonly Binding[] {
  switch (ctx.program.options.multiInstanceCounters) {
    case MultiInstanceCounters.None:
      return [];
    case MultiInstanceCounters.CibLocals:
      return counts.map(([name, count]): Binding => [name, intValue(count, IntClass.Integer)]);
  }
  return assertNever(ctx.program.options.multiInstanceCounters);
}

/** Whether `variables` hold exactly the counter locals of `counts`, each with its value and its class. */
function holdsCounts(ctx: Ctx, variables: readonly Binding[], counts: Counts): boolean {
  return counterLocals(ctx, counts).every(([name, expected]) => {
    const actual = variables.find(([held]) => held === name)?.[1];
    if (actual === undefined) return false;
    switch (actual.tag) {
      case ValueTag.Int:
        switch (expected.tag) {
          case ValueTag.Int:
            return actual.value === expected.value && carrierOf(actual) === carrierOf(expected);
          case ValueTag.Null:
          case ValueTag.Bool:
          case ValueTag.Decimal:
          case ValueTag.Double:
          case ValueTag.Date:
          case ValueTag.String:
          case ValueTag.StringList:
          case ValueTag.List:
          case ValueTag.Map:
          case ValueTag.Opaque:
            return false;
        }
        return assertNever(expected);
      case ValueTag.Null:
      case ValueTag.Bool:
      case ValueTag.Decimal:
      case ValueTag.Double:
      case ValueTag.Date:
      case ValueTag.String:
      case ValueTag.StringList:
      case ValueTag.List:
      case ValueTag.Map:
      case ValueTag.Opaque:
        return false;
    }
    return assertNever(actual);
  });
}

/**
 * Queue the begins of instances already entered, in item order. Under `declarationDepthFirst` a parallel body defers
 * them onto the closure's work stack, instance 0 on top: CIB creates every instance's execution, then starts them from the
 * last index down onto its LIFO operation queue, so each runs to its next wait, join or end before the next begins, and
 * all of them before the work queued beneath the body (CIB-OP-0016, `ParallelMultiInstanceActivityBehavior:50-61`).
 * Otherwise each begins as a `begin` signal, before any token moves: under `orderInvariant` the order among parallel
 * instances is no BPMN meaning (§13.3.7), and a sequential body's next instance begins from the completion of the one
 * before, where CIB's `createNextInstance` starts it (`SequentialMultiInstanceActivityBehavior:59`).
 */
function queueInstances(ctx: Ctx, mode: MultiInstanceMode, requests: readonly BeginRequest[], state: State): State {
  const signalled = (): State => signalAll(state, requests.map((request) => ({ tag: SignalTag.Begin, request })));
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.OrderInvariant:
      return signalled();
    case BranchSchedule.DeclarationDepthFirst:
      return sequential(mode) ? signalled() : deferBegins(state, requests);
  }
  return assertNever(ctx.program.options.branchSchedule);
}

/** Lean's `instanceLocals`: the locals the instance at `index` is entered with: its input data item and, under `cibLocals`, its `loopCounter`. */
function instanceLocals(ctx: Ctx, loop: MultiInstance, items: readonly Value[], index: number): readonly Binding[] {
  const name = itemName(ctx, loop);
  const value = items[index];
  return [...counterLocals(ctx, instanceCounts(index)), ...(name !== null && value !== undefined ? [[name, value] as Binding] : [])];
}

/**
 * Lean's `openingFacts`: the journal facts of the locals `generate` enters the instances `opening` names with, written by
 * their body (`MultiInstanceActivityBehavior.java:77-78`) and named by their index, as `state.ts#scopeNamed` names them
 * once the run lists them. Each caller of `generate` records them, on the state it generates from.
 */
function openingFacts(ctx: Ctx, loop: MultiInstance, items: readonly Value[], run: MultiInstanceRun, state: State): readonly WriteFact[] {
  const occurrence = occurrenceOf(state, run.occurrence);
  if (occurrence === null) return [];
  const body = keyOf(state, occurrence);
  return opening(loop.mode, run).flatMap((index) =>
    entryFacts({ tag: ScopeNameTag.Item, body, index }, { tag: WriteSourceTag.Occurrence, key: body }, null,
      variableList(variablesOfBindings(instanceLocals(ctx, loop, items, index)))));
}

/**
 * Lean's `enterInstances`: enter the instances `opening` names, each in a scope occurrence holding its `instanceLocals`:
 * the state, the run with each entered slot active, and each instance's begin
 * request, in item order.
 */
function enterInstances(
  ctx: Ctx, loop: MultiInstance, items: readonly Value[], run: MultiInstanceRun, state: State,
): readonly [State, MultiInstanceRun, readonly BeginRequest[]] {
  let current = state;
  let begun = run;
  const requests: BeginRequest[] = [];
  for (const index of opening(loop.mode, run)) {
    const [entered, scope] = enterScope(current, run.element, run.scope, instanceLocals(ctx, loop, items, index), null);
    current = entered;
    requests.push(beginRequest({ element: run.element, scope, continuation: { tag: ContinuationTag.MultiInstance, body: run.occurrence } }));
    begun = runBeginAt(begun, index, scope);
  }
  return [current, begun, requests];
}

/** Begin the instances `opening` names, entered as `enterInstances` enters them. */
function beginInstances(ctx: Ctx, loop: MultiInstance, items: readonly Value[], run: MultiInstanceRun, state: State): State {
  const [entered, begun, requests] = enterInstances(ctx, loop, items, run, state);
  return setRun(queueInstances(ctx, loop.mode, requests, entered), begun);
}

/**
 * Lean's `stageRequests`: stage each request's instance behind its `asyncBefore` job (R-01, C2), in the order given: a
 * reservation of the element in the request's scope occurrence, continuing into the body `body`, with its job
 * (`openInstanceJob`) and the priority its creator evaluated for it, `priorities` in the same order
 * (`instancePriorities`). Every request is staged whatever `priorities` holds; `generate` passes one per request.
 */
function stageRequests(body: OccurrenceId, requests: readonly BeginRequest[], priorities: readonly (string | null)[], state: State): State {
  return requests.reduce(
    (current, request, index) =>
      openInstanceJob(current, current.logicalTimeMs, priorities[index] ?? null, request.element, request.scope, body)[0],
    state,
  );
}

/**
 * Lean's `generate`: the instances' begins or, where the element stages them (`programStagesInstances`: its loop's
 * `asyncBefore`, each instance standing it as a job of its own), their stagings (R-01): the instances `opening` names are
 * entered as `beginInstances` enters them, and each is then staged in item order instead of begun, so nothing begins
 * until a job runs. An effect host's instances begin, as its effect's wait stands for each instance's job (CIB-EXT-0001).
 */
function generate(
  ctx: Ctx, loop: MultiInstance, items: readonly Value[], run: MultiInstanceRun, priorities: readonly (string | null)[], state: State,
): State {
  if (!programStagesInstances(ctx.program, run.element)) return beginInstances(ctx, loop, items, run, state);
  const [entered, begun, requests] = enterInstances(ctx, loop, items, run, state);
  return setRun(stageRequests(run.occurrence, requests, priorities, entered), begun);
}

/**
 * Lean's `instancePriorities`: the priority of each staged instance's job, in the order `generate` stages the instances,
 * evaluated as CIB creates the job, in the instance's execution once its locals are set (`jobPriority` in `hooks.ts`,
 * `DefaultJobPriorityProvider.java:38-46`, `MultiInstanceActivityBehavior.java:76-78`): from the scope occurrence
 * `enterInstances` enters the instance at, on the state `generate` enters it from, which this reads without keeping.
 * Empty where the element stages none (R-43).
 */
function instancePriorities(
  ctx: Ctx, loop: MultiInstance, items: readonly Value[], run: MultiInstanceRun, state: State,
): Result<readonly (string | null)[]> {
  if (!programStagesInstances(ctx.program, run.element)) return committed([]);
  const [entered, , requests] = enterInstances(ctx, loop, items, run, state);
  const source = programJobPrioritySource(ctx.program, run.element, true);
  const priorities: (string | null)[] = [];
  for (const request of requests) {
    const priority = jobPriority(ctx, outsideContext(entered, ctx.program, run.element, request.scope), source);
    if (!priority.ok) return priority;
    priorities.push(priority.value);
  }
  return committed(priorities);
}

/** Lean's `stringsOf`: whether an input collection is a String List (`MultiInstanceRun.strings`). */
function stringsOf(collection: Value): boolean {
  switch (collection.tag) {
    case ValueTag.StringList:
      return true;
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.Date:
    case ValueTag.String:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return false;
  }
  return assertNever(collection);
}

/**
 * The output collection of `outputs` in the form of the input collection: a String List of Strings when it was one
 * (`strings`), else a List.
 */
function outputCollection(strings: boolean, collected: readonly Value[]): Value {
  if (strings) {
    return { tag: ValueTag.StringList, items: collected.flatMap((value): string[] => {
      switch (value.tag) {
        case ValueTag.String:
          return [value.value];
        case ValueTag.Null:
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return [];
      }
      return assertNever(value);
    }) };
  }
  return { tag: ValueTag.List, items: collected };
}

/** The output collection a filled body writes: BPMN 2.0.2 §13.3.7 aggregates; CIB-LIM-0001 selects none. */
function written(ctx: Ctx, loop: MultiInstance, strings: boolean, collected: readonly Value[]): readonly Binding[] {
  switch (ctx.program.options.multiInstanceOutputs) {
    case MultiInstanceOutputs.Aggregates:
      return loop.outputCollection === null ? [] : [[loop.outputCollection, outputCollection(strings, collected)]];
    case MultiInstanceOutputs.None:
      return [];
  }
  return assertNever(ctx.program.options.multiInstanceOutputs);
}

const notANumber: Result<number> = semanticFailure(SemanticCause.Model, "multiInstance.notANumber");

/** A count, given the rule's width; a refused value is a `semanticFailure` with the rule's code. */
function counted(rule: MultiInstanceCount, count: bigint): Result<number> {
  // dynamic-only(extension CIB-LIM-0010): CIB's `intValue` would keep the low 32 bits.
  if (rule === MultiInstanceCount.JavaInt && !withinJavaInt(count)) return failed(FailureTag.Unsupported, "multiInstance.countRange");
  return count < 0n ? semanticFailure(SemanticCause.Model, "multiInstance.negativeCount") : committed(Number(count));
}

/** An exact Decimal as a count. */
function fixedCount(rule: MultiInstanceCount, coefficient: bigint, scale: number): Result<number> {
  const unit = 10n ** BigInt(scale);
  // dynamic-only(extension CIB-LIM-0010): CIB's `BigDecimal.intValue` and `Double.intValue` truncate a fraction.
  if (coefficient % unit !== 0n) return failed(FailureTag.Unsupported, "multiInstance.fractionalCount");
  return counted(rule, coefficient / unit);
}

/** A Double, which `count` reads as its exact Decimal. */
function exactCount(bits: bigint, count: (coefficient: bigint, scale: number) => Result<number>): Result<number> {
  const exact = decimalOfDouble(bits);
  // dynamic-only(capacity CIB-LIM-0010): as for a result no value domain takes; CIB's `Double.intValue` makes 0 of a NaN and an `int`'s bound of an infinity.
  return exact === null ? failed(FailureTag.Unsupported, "juel.resultOutsideDomain") : count(exact[0], Number(exact[1]));
}

/** `Integer.parseInt` over ASCII text: an optional sign and at least one digit, within `int`. */
function parsedCount(rule: MultiInstanceCount, text: string): Result<number> {
  // dynamic-only(extension CIB-LIM-0010): `Integer.parseInt` reads Unicode digits the kernel does not model.
  if (!isAscii(text)) return failed(FailureTag.Unsupported, "juel.nonAsciiText");
  const parsed = parseJavaInt(text);
  return parsed === null ? notANumber : counted(rule, parsed);
}

/**
 * The instances a cardinality value counts (EXPRESSION-SEMANTICS-SPEC "Multi-Instance level", Results); a value the
 * rule refuses is a `semanticFailure` with the rule's code, which `entryInput` places. Under `integer` only an Integer
 * counts (BPMN 2.0.2 Table 10.29); under `javaInt` CIB's `resolveLoopCardinality` also parses text and takes an
 * integral Decimal or Double, at Java's `int` width (CIB-EXT-0033, `MultiInstanceActivityBehavior:145-155`).
 */
function countOf(rule: MultiInstanceCount, value: Value): Result<number> {
  const number = asNumber(value);
  if (!number.ok) return number;
  const view = number.value;
  // Every form is named under each rule, so a new one decides how it counts (KD7, `docs/REWRITE-2-PROPOSAL.md`).
  switch (rule) {
    case MultiInstanceCount.Integer:
      switch (view.tag) {
        case NumberViewTag.Integer:
          return counted(rule, view.value);
        case NumberViewTag.Double:
          return exactCount(view.bits, () => notANumber);
        case NumberViewTag.Fixed:
        case NumberViewTag.Text:
        case NumberViewTag.Null:
        case NumberViewTag.Other:
          return notANumber;
      }
      return assertNever(view);
    case MultiInstanceCount.JavaInt:
      switch (view.tag) {
        case NumberViewTag.Integer:
          return counted(rule, view.value);
        case NumberViewTag.Fixed:
          return fixedCount(rule, view.coefficient, view.scale);
        case NumberViewTag.Double:
          return exactCount(view.bits, (coefficient, scale) => fixedCount(rule, coefficient, scale));
        case NumberViewTag.Text:
          return parsedCount(rule, view.value);
        case NumberViewTag.Null:
        case NumberViewTag.Other:
          return notANumber;
      }
      return assertNever(view);
  }
  return assertNever(rule);
}

/**
 * One entry input, read before the domain predicate, under the profile's `MultiInstanceInputFailure` (CIB-INT-0019):
 * `null` when an unavailable input holds the occurrence, as an unavailable InputSet does (BPMN 2.0.2 §10.4.2), and a
 * value `rule` refuses a semantic failure; under `rollback` both fail the operation.
 */
function entryInput<T>(ctx: Ctx, state: State, scope: ScopeOccurrenceId, expression: Expression, rule: (value: Value) => Result<T>): Result<T | null> {
  const rollback = ctx.program.options.multiInstanceInputFailure === MultiInstanceInputFailure.Rollback;
  const evaluation = ctx.evaluate({ ...evalContext(state, ctx.program, scope), domainChecked: false }, expression);
  switch (evaluation.tag) {
    case EvaluationTag.Unsupported:
      return failed(FailureTag.Unsupported, evaluation.code);
    case EvaluationTag.Failure:
      return rollback ? failed(FailureTag.RolledBack, evaluation.code) : committed(null);
    case EvaluationTag.Value: {
      const read = rule(evaluation.result);
      return read.ok || !rollback ? read : failedWith(rollBack(read.failure));
    }
    case EvaluationTag.Request:
      return requested(evaluation.request);
  }
  return assertNever(evaluation);
}

type EntryRead = readonly [strings: boolean, items: readonly Value[], count: number];

/**
 * The most instances one loop runs (CIB-LIM-0208): every slot is allocated as the body begins, before the closure's
 * budget or a host's state limit measures anything. It lies above what the Temporal host's 262,144 state bytes can carry
 * waiting (14,563 slots of 18 bytes) and above what the shortest admitted body, a Sub-Process of a start and an End,
 * completes within one closure (19,999 instances, measured 2026-12-27).
 */
const instanceCapacity = 20_000;

/**
 * What an entry reads: whether the collection is a String List, its members and the number of instances, at most
 * `instanceCapacity`; a cardinality loop has no collection and its instances get no item
 * (`MultiInstanceActivityBehavior:85`). The kernel's limit says nothing about the input, so it stands outside
 * `entryInput`, which would hold the occurrence or roll back.
 */
function entryRead(ctx: Ctx, loop: MultiInstance, state: State, scope: ScopeOccurrenceId): Result<EntryRead | null> {
  const read = countRead(ctx, loop, state, scope);
  // dynamic-only(capacity CIB-LIM-0208): the count is the run's data.
  return read.ok && read.value !== null && read.value[2] > instanceCapacity ? failed(FailureTag.Unsupported, "multiInstance.countCapacity") : read;
}

/** What `loop`'s count or collection reads, whatever its size. */
function countRead(ctx: Ctx, loop: MultiInstance, state: State, scope: ScopeOccurrenceId): Result<EntryRead | null> {
  const count = loop.count;
  switch (count.tag) {
    case InstanceCountTag.Collection: {
      const code = ctx.program.options.multiInstanceInputFailure === MultiInstanceInputFailure.Rollback
        ? "multiInstance.notACollection" : "multi-instance-collection";
      return entryInput(ctx, state, scope, collectionOf(ctx, loop, count.items), (collection): Result<EntryRead> => {
        const members = collectionItems(collection);
        return members === null ? semanticFailure(SemanticCause.Model, code) : committed([stringsOf(collection), members, members.length]);
      });
    }
    case InstanceCountTag.Cardinality:
      return entryInput(ctx, state, scope, count.count, (value): Result<EntryRead> => {
        const instances = countOf(ctx.program.options.multiInstanceCount, value);
        return instances.ok ? committed([false, [], instances.value]) : instances;
      });
    case InstanceCountTag.CountAndCollection:
      // Admission refuses it (`multiInstance.countAndCollection`).
      return failed(FailureTag.Unsupported, "multiInstance.countAndCollection");
    case InstanceCountTag.Absent:
      // Admission refuses it (`multiInstance.withoutCount`).
      return failed(FailureTag.Unsupported, "multiInstance.withoutCount");
  }
  return assertNever(count);
}

/**
 * `Hooks.enterBody`: enter the body's scope occurrence, its counters unset, for `behaveBody`, which reads the count or
 * collection once the begin opened the body's boundaries and evaluated their Conditionals (R-69: CIB resolves the count
 * in the behaviour, `MultiInstanceActivityBehavior#execute`, which `PvmAtomicOperationActivityExecute.java:39-47` runs
 * after the first evaluation). Where an unavailable read holds the occurrence, as `Work.enterActivity` holds an
 * unavailable InputSet (§10.4.2), the entry decides only that availability, whether or not a token began it, so a held
 * body, Ready and not Running, opens nothing; a read's semantic failure, and under `rollback` any failing read, is the
 * behaviour's, which an interrupting Conditional suppresses, under every profile.
 */
export function enterBody(
  ctx: Ctx, header: Header, _envelope: Envelope, loop: MultiInstance, occurrence: Occurrence, state: State,
): Result<readonly [State, ScopeOccurrenceId | null]> {
  const read = entryRead(ctx, loop, state, occurrence.scope);
  if (read.ok && read.value === null) return committed([hold(state, occurrence), null]);
  return committed(enterScope(state, header.id, occurrence.scope, [], occurrence.id));
}

/**
 * `Hooks.behaveBody`: read the count or collection, then complete an empty body at once, which withdraws what its
 * begin opened, or set the body's counters in the scope occurrence `scope` its entry entered and begin, or stage, its
 * instances. A read that finds the input unavailable here is an invariant failure: the entry found it available, and the
 * stages between them keep what the read reads (`Proofs.Step.registered_bodyReadAvailable`). A staged instance's job takes the priority evaluated here, before `generate` stages it
 * (`instancePriorities`, R-43).
 */
export function behaveBody(
  ctx: Ctx, header: Header, _envelope: Envelope, loop: MultiInstance, occurrence: Occurrence, scope: ScopeOccurrenceId,
  state: State,
): Outcome {
  const read = entryRead(ctx, loop, state, occurrence.scope);
  if (!read.ok) return read;
  if (read.value === null) return semanticFailure(SemanticCause.Invariant, "multiInstance-read-unavailable");
  const [strings, items, count] = read.value;
  if (count === 0) {
    return committed(signal(state, completeSignal(occurrence.id, leaveOutgoing, outputValues(written(ctx, loop, strings, [])), WriteRule.Outward)));
  }
  const run: MultiInstanceRun = {
    scope, element: header.id, occurrence: occurrence.id, members: items, strings, iterations: waitingFor(count), begun: 0, completed: 0, terminated: 0, active: null,
  };
  const counters = counterLocals(ctx, bodyCounts(loop, count, 0));
  const facts = [...bindingFacts(state, scope, counters, occurrenceSource(state, occurrence.id)), ...openingFacts(ctx, loop, items, run, state)];
  const bound = recordWrites(bindLocals(state, scope, counters), facts);
  const priorities = instancePriorities(ctx, loop, items, run, bound);
  if (!priorities.ok) return failedWith(priorities.failure);
  return committed(generate(ctx, loop, items, run, priorities.value, bound));
}

/**
 * An instance's output, kept as a String when the input collection is a String List, whose output collection holds
 * Strings only. A loop without an output data item to fill (`slotItem`) takes the empty OutputSet; what its completion writes are the
 * instance's result locals (`feature/work.ts` `effectCompletion`). `feature/work.ts` has checked a User Task's
 * submission is exactly the output data item.
 */
function submitted(ctx: Ctx, loop: MultiInstance, run: MultiInstanceRun, writes: readonly Binding[]): Result<Value | null> {
  if (slotItem(ctx, loop) === null) return committed(null);
  const [only] = writes;
  if (writes.length !== 1 || only === undefined) return failed(FailureTag.Rejected, "undeclared-output");
  const value = only[1];
  if (!run.strings) return committed(value);
  switch (value.tag) {
    case ValueTag.String:
      return committed(value);
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.Date:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return failed(FailureTag.Rejected, "instance-output-kind");
  }
  return assertNever(value);
}

/** The body is done: complete it, writing the output collection when every slot is filled. */
function finish(ctx: Ctx, loop: MultiInstance, run: MultiInstanceRun, state: State): State {
  const instances = iterationList(run);
  const writes = instances.every(slotFilled) ? written(ctx, loop, run.strings, completedOutputs(instances)) : [];
  return signal(state, completeSignal(run.occurrence, leaveOutgoing, outputValues(writes), WriteRule.Outward));
}

function loopOf(ctx: Ctx, run: MultiInstanceRun): MultiInstance | null {
  const element = programElement(ctx.program, run.element);
  return (element === null ? null : elementEnvelope(element))?.multiInstance ?? null;
}

/**
 * The names an instance's completion leaves as result locals: an effect's result values, unless each fills an
 * output data item (`slotItem`). A Call's writes are its output mappings, which CIB performs on the instance execution
 * (`CallableElementActivityBehavior.java:132-139`), not results: an item-named target writes the instance's item local,
 * which the completion condition reads and the instance's end discards, as CIB's next `performInstance` or the body's
 * end does (`SequentialMultiInstanceActivityBehavior.java:53`, `ParallelMultiInstanceActivityBehavior.java:96`).
 */
function resultNames(ctx: Ctx, loop: MultiInstance, run: MultiInstanceRun, writes: readonly Binding[]): readonly string[] {
  const element = programElement(ctx.program, run.element);
  const activity = element === null ? null : elementActivity(element);
  const mapped = activity !== null && workCall(activity[1].work) !== null;
  return slotItem(ctx, loop) === null && !mapped ? writes.map(([name]) => name) : [];
}

/** `Hooks.completeBody`: an idle body has nothing more to run. */
export function completeBody(
  ctx: Ctx,
  _header: Header,
  _envelope: Envelope,
  loop: MultiInstance,
  occurrence: Occurrence,
  state: State,
): Outcome {
  const run = runOf(state, occurrence.id);
  return run === null ? semanticFailure(SemanticCause.Invariant, "body-without-multi-instance") : committed(finish(ctx, loop, run, state));
}

/**
 * Whether the final completion evaluates the completion condition: BPMN 2.0.2 §13.3.7 evaluates on every completion;
 * CIB tests exhaustion first in sequential mode and the condition first in parallel mode (CIB-INT-0009,
 * `SequentialMultiInstanceActivityBehavior:53`, `ParallelMultiInstanceActivityBehavior:96`).
 */
function evaluatesFinalCondition(ctx: Ctx, loop: MultiInstance): boolean {
  if (ctx.program.options.multiInstanceFinalBody === MultiInstanceFinalBody.ConditionEveryCompletion) return true;
  return !sequential(loop.mode);
}

/**
 * What a completion condition reads: the completing instance's scope occurrence, before it is left, so the item and the
 * instance's result locals are visible (BPMN 2.0.2 §13.3.7), and under `cibLocals` CIB's counters (CIB-INT-0018): the
 * instance's zero-based index; the count; the active instances, which CIB never lowers
 * below 1 in sequential mode (`SequentialMultiInstanceActivityBehavior:41`); the completed ones, this one included. An item
 * the looping Scope declares is none of what BPMN 2.0.2 §13.3.7 lets the condition refer to, and the completed instance's is
 * disposed (§10.4.1), so its name is the variable outside the Scope (`outsideContext`).
 */
function conditionContext(ctx: Ctx, loop: MultiInstance, run: MultiInstanceRun, index: number, scope: ScopeOccurrenceId, state: State): EvalContext {
  const context = outsideContext(state, ctx.program, run.element, scope);
  const counters = counterLocals(ctx, [...instanceCounts(index), ...bodyCounts(loop, orderedSize(run.iterations), run.completed)]);
  return { ...context, variables: [...counters, ...context.variables] };
}

/**
 * Whether the completion condition holds, read in the instance's scope occurrence before it is left. In sequential
 * mode an earlier instance's result this one did not overwrite, which CIB keeps on the body, has no kernel reading. A
 * failure fails the operation that reached it, so it follows the stimulus table (`MultiInstanceActivityBehavior:157-162`).
 */
function stops(ctx: Ctx, loop: MultiInstance, run: MultiInstanceRun, index: number, scope: ScopeOccurrenceId, results: readonly string[],
  state: State): Result<boolean> {
  if (loop.completionCondition === null) return committed(false);
  // dynamic-only(extension CIB-LIM-0010): which names an earlier instance's result left depends on the run's effect results.
  if ((run.results ?? []).some((name) => !results.includes(name))) return failed(FailureTag.Unsupported, "multiInstance.sequentialResultLeftover");
  const evaluation = ctx.evaluate(conditionContext(ctx, loop, run, index, scope, state), loop.completionCondition);
  switch (evaluation.tag) {
    case EvaluationTag.Value: {
      const held = asBool(evaluation.result);
      if (!held.ok) return held;
      return held.value === null ? failed(FailureTag.RolledBack, "multiInstance.completionNotBoolean") : committed(held.value);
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

/**
 * The collection a sequential loop reads again before each later instance, under `CollectionRead.sequentialReread`: CIB
 * re-reads it in `complete`, before `performInstance` binds the next item
 * (`SequentialMultiInstanceActivityBehavior.java:56-58`); a cardinality loop has none.
 */
function rereadCollection(ctx: Ctx, loop: MultiInstance): Expression | null {
  switch (ctx.program.options.multiInstanceCollection) {
    case CollectionRead.EntrySnapshot:
      return null;
    case CollectionRead.SequentialReread:
      return loop.count.tag === InstanceCountTag.Collection && sequential(loop.mode) ? collectionOf(ctx, loop, loop.count.items) : null;
  }
  return assertNever(ctx.program.options.multiInstanceCollection);
}

/**
 * The items the instance at `next` takes its item from: the entry snapshot, or under a re-read the current collection,
 * while the entry total stays and `run.members` keeps the entry members. CIB reads it in the body's execution, which
 * holds the item, `loopCounter` and the result locals of this and every earlier instance (`Sequential…:53`), so it is
 * read in the completing instance's scope occurrence before that is left, as the completion condition is. A value that
 * is no collection fails the operation (a `ClassCastException`, `MultiInstanceActivityBehavior.java:96-97`), as does one
 * shorter than `next + 1` (`getElementAtIndex`'s iterator, `:131-138`) and a failing JUEL read.
 */
function nextItems(ctx: Ctx, loop: MultiInstance, run: MultiInstanceRun, next: number, scope: ScopeOccurrenceId, results: readonly string[],
  state: State): Result<readonly Value[]> {
  const read = rereadCollection(ctx, loop);
  if (read === null) return committed(run.members);
  // dynamic-only(extension CIB-LIM-0010): which names an earlier instance's result left on CIB's body depends on the run's effect results.
  if ((run.results ?? []).some((name) => !results.includes(name))) return failed(FailureTag.Unsupported, "multiInstance.sequentialResultLeftover");
  // dynamic-only(extension CIB-LIM-0054): a removed or null collection leaves CIB's previous item in place
  // (`MultiInstanceActivityBehavior.java:85-88`), a value the kernel does not reproduce.
  const removed: Result<readonly Value[]> = failed(FailureTag.Unsupported, "multiInstance.collectionRemoved");
  const evaluation = ctx.evaluate({ ...outsideContext(state, ctx.program, run.element, scope), domainChecked: false }, read);
  switch (evaluation.tag) {
    case EvaluationTag.Unsupported:
      return failed(FailureTag.Unsupported, evaluation.code);
    case EvaluationTag.Failure:
      return evaluation.code === "unknown-variable" && read.tag === ExpressionTag.Variable ? removed : failed(FailureTag.RolledBack, evaluation.code);
    case EvaluationTag.Value: {
      const result = evaluation.result;
      switch (result.tag) {
        case ValueTag.Null:
          return removed;
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.String:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
        {
          const members = collectionItems(result);
          if (members === null) return failed(FailureTag.RolledBack, "multiInstance.notACollection");
          return next < members.length ? committed(members) : failed(FailureTag.RolledBack, "multiInstance.collectionShortened");
        }
      }
      return assertNever(result);
    }
    case EvaluationTag.Request:
      return requested(evaluation.request);
  }
  return assertNever(evaluation);
}

/**
 * Lean's `checkInstance`: what the completion of the instance at `index`, which ran in the scope occurrence `scope` with
 * `writes` naming `results` (`resultNames`), must pass before it counts, its slot's output (`submitted`) and the counters' names and values
 * (`multiInstance.resultShadowsInstance`), answering the output. An instance whose writes' offer interrupted the body
 * passes it too (`countOrCheck`), so a completion the count rejects or refuses stays so.
 */
function checkInstance(ctx: Ctx, loop: MultiInstance, found: MultiInstanceRun, index: number, scope: ScopeOccurrenceId,
  writes: readonly Binding[], results: readonly string[], state: State): Result<Value | null> {
  const value = submitted(ctx, loop, found, writes);
  if (!value.ok) return value;
  const item = itemName(ctx, loop);
  const shadows = results.some((name) => multiInstanceCounterNames.includes(name) || name === item);
  const intact = holdsCounts(ctx, ownVariables(state, found.scope), bodyCounts(loop, orderedSize(found.iterations), found.completed)) &&
    holdsCounts(ctx, ownVariables(state, scope), instanceCounts(index));
  // dynamic-only(extension CIB-LIM-0020): an effect result's names, and a write that reached a counter local, are the run's data. CIB's next
  // read of a counter is typed (`MultiInstanceActivityBehavior:200-204`); the kernel decides no other value there.
  if (shadows || !intact) return failed(FailureTag.Unsupported, "multiInstance.resultShadowsInstance");
  return value;
}

/**
 * Lean's `countInstance`: count the instance at `index`, which ran in the scope occurrence `scope` and completed with
 * `writes`: fill its slot, evaluate the completion condition in its scope occurrence, leave it, then finish, close early
 * or continue, updating the body's counter locals first.
 */
function countInstance(ctx: Ctx, loop: MultiInstance, found: MultiInstanceRun, index: number, scope: ScopeOccurrenceId,
  writes: readonly Binding[], state: State): Outcome {
  const results = resultNames(ctx, loop, found, writes);
  const value = checkInstance(ctx, loop, found, index, scope, writes, results, state);
  if (!value.ok) return failedWith(value.failure);
  const completed = runFill(found, index, value.value);
  const exhausted = runAllEnded(completed);
  const stop = exhausted && !evaluatesFinalCondition(ctx, loop) ? committed(false) : stops(ctx, loop, completed, index, scope, results, state);
  if (!stop.ok) return stop;
  const kept = sequential(loop.mode) ? [...new Set([...(found.results ?? []), ...results])] : [];
  const run: MultiInstanceRun = { ...completed, results: kept };
  // CIB updates the body's counters before it decides whether to leave (`ParallelMultiInstanceActivityBehavior:84-87`,
  // `SequentialMultiInstanceActivityBehavior:48-51`), and the body's compensation snapshot copies them as they then
  // stand (`MultiInstanceActivityBehavior.java:172-175`), so every path writes them (#106); without counter locals
  // there is no write.
  const left = setRun(leaveScope(state, ctxPositionLe(ctx, state), scope), run);
  const counts = counterLocals(ctx, bodyCounts(loop, orderedSize(run.iterations), run.completed));
  const counted = counts.length === 0 ? left : signal(left, {
    tag: SignalTag.Write, scope: run.scope, writes: counts, writer: { rule: WriteRule.Own, source: occurrenceSource(left, run.occurrence) },
  });
  if (stop.value || exhausted) return committed(finish(ctx, loop, run, counted));
  const items = nextItems(ctx, loop, run, index + 1, scope, results, state);
  if (!items.ok) return items;
  const recorded = recordWrites(counted, openingFacts(ctx, loop, items.value, run, counted));
  const priorities = instancePriorities(ctx, loop, items.value, run, recorded);
  if (!priorities.ok) return failedWith(priorities.failure);
  return committed(generate(ctx, loop, items.value, run, priorities.value, recorded));
}

/**
 * Lean's `stand`: stand the `asyncAfter` job of the instance at `index` (R-04), which completed in the scope occurrence
 * `scope` with `writes`: its slot keeps the writes (`runAwait`) and the job's anchor opens in `scope`, continuing into the
 * body (`openInstanceAfterJob`), with the priority its creator evaluated in the instance's scope occurrence (R-43). CIB
 * counts the instance only when the job runs (`PvmAtomicOperationActivityEnd` after `asyncAfter`), so nothing of the body
 * changes before it.
 */
function stand(
  run: MultiInstanceRun, index: number, scope: ScopeOccurrenceId, writes: readonly Binding[], priority: string | null, state: State,
): State {
  return openInstanceAfterJob(setRun(state, runAwait(run, index, writes)), state.logicalTimeMs, priority, run.element, scope, run.occurrence)[0];
}

/**
 * Lean's `countOrCheck`: count the instance (`countInstance`), or, for one whose writes' offer interrupted the body
 * (`Interrupted`), only check its completion (`checkInstance`), leaving the state as it was: the loop takes none of its
 * continuation (the multi-instance semantics' Interruption, CIB-INT-0042).
 */
function countOrCheck(ctx: Ctx, loop: MultiInstance, found: MultiInstanceRun, index: number, scope: ScopeOccurrenceId,
  writes: readonly Binding[], completion: InstanceCompletion, state: State): Outcome {
  switch (completion) {
    case InstanceCompletion.Counted:
      return countInstance(ctx, loop, found, index, scope, writes, state);
    case InstanceCompletion.Interrupted: {
      const checked = checkInstance(ctx, loop, found, index, scope, writes, resultNames(ctx, loop, found, writes), state);
      return checked.ok ? committed(state) : failedWith(checked.failure);
    }
  }
  return assertNever(completion);
}

/**
 * `Hooks.instanceCompleted`: an instance of a loop marked `asyncAfter` stands its job (`stand`, R-04); the job's anchor,
 * completing in the instance's scope occurrence when the job runs, counts the instance with the writes its slot kept;
 * any other instance is counted at once (`countInstance`). Where its writes' offer interrupted the body (`Interrupted`)
 * each is only checked where it would be counted (`countOrCheck`): an `asyncAfter` instance's check is its job's, which
 * an interrupted body never runs.
 */
export function instanceCompleted(
  ctx: Ctx, body: OccurrenceId, occurrence: Occurrence, writes: readonly Binding[], completion: InstanceCompletion, state: State,
): Outcome {
  const found = runOf(state, body);
  if (found === null) return semanticFailure(SemanticCause.Invariant, "instance-without-multi-instance");
  const loop = loopOf(ctx, found);
  if (loop === null) return semanticFailure(SemanticCause.Invariant, "instance-without-loop");
  const index = runActiveIndex(found, occurrence.scope);
  if (index === null) return semanticFailure(SemanticCause.Invariant, "instance-without-slot");
  if (activationRoleIsJob(occurrence.role)) {
    const kept = runAwaiting(found, index);
    if (kept === null) return semanticFailure(SemanticCause.Invariant, "instance-anchor-not-awaiting");
    return countOrCheck(ctx, loop, found, index, occurrence.scope, kept, completion, state);
  }
  if (loop.asyncAfter) {
    switch (completion) {
      case InstanceCompletion.Interrupted:
        return committed(state);
      case InstanceCompletion.Counted: {
        const priority = jobPriority(ctx, outsideContext(state, ctx.program, found.element, occurrence.scope), programJobPrioritySource(ctx.program, found.element, true));
        if (!priority.ok) return failedWith(priority.failure);
        return committed(stand(found, index, occurrence.scope, writes, priority.value, state));
      }
    }
    return assertNever(completion);
  }
  return countOrCheck(ctx, loop, found, index, occurrence.scope, writes, completion, state);
}

/**
 * `Hooks.instanceEnded`: an instance left without completing, raised away from a body that stays. It has reached a final
 * state, so it is counted terminated (BPMN 2.0.2 Table 10.30) and the body finishes or begins its next instance as after
 * a completed one; the completion condition is evaluated only "every time an instance completes" (§13.3.7), and a
 * terminated instance has no output.
 */
export function instanceEnded(ctx: Ctx, body: OccurrenceId, occurrence: Occurrence, state: State): Outcome {
  const found = runOf(state, body);
  if (found === null) return semanticFailure(SemanticCause.Invariant, "instance-without-multi-instance");
  const loop = loopOf(ctx, found);
  if (loop === null) return semanticFailure(SemanticCause.Invariant, "instance-without-loop");
  const index = runActiveIndex(found, occurrence.scope);
  if (index === null) return semanticFailure(SemanticCause.Invariant, "instance-without-slot");
  const run = runTerminate(found, index);
  const left = setRun(leaveScope(state, ctxPositionLe(ctx, state), occurrence.scope), run);
  if (runAllEnded(run)) return committed(finish(ctx, loop, run, left));
  const items = nextItems(ctx, loop, run, index + 1, occurrence.scope, [], state);
  if (!items.ok) return items;
  const recorded = recordWrites(left, openingFacts(ctx, loop, items.value, run, left));
  const priorities = instancePriorities(ctx, loop, items.value, run, recorded);
  if (!priorities.ok) return failedWith(priorities.failure);
  return committed(generate(ctx, loop, items.value, run, priorities.value, recorded));
}
