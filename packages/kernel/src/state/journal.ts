/**
 * The occurrence journal, transcribed from `Kernel/State/Journal.lean`: the facts each micro-step records about the
 * occurrences it began and ended, each named by its public key (`key.ts`'s `OccurrenceKey`) and the activation counter
 * that numbers a key's activation. Part of `state.ts`, which
 * re-exports it.
 */
import { assertNever, type DefinitionRef, type ElementId, type FlowId, type Value, type VariableEvent } from "../il/types.js";
import { type InstanceName, type OccurrenceKey, type ScopeOccurrenceId } from "./slots.js";
import { type InputTag, type OpenKind } from "./wait.js";
/** Re-exported for `draft.ts`, as Lean's `Kernel.State.Draft` sees the keys only through the modules it imports. */
export { type OccurrenceKey, type ScopeOccurrenceId };

export enum Terminal { Completed = "completed", Cancelled = "cancelled" }

/** What caused a micro-step. */
export enum CauseTag { Input = "input", Signal = "signal", Arrive = "arrive", Idle = "idle" }

export type Cause =
  | { readonly tag: CauseTag.Input; readonly input: InputTag }
  | { readonly tag: CauseTag.Signal; readonly name: string }
  | { readonly tag: CauseTag.Arrive; readonly flow: FlowId }
  | { readonly tag: CauseTag.Idle; readonly scope: ScopeOccurrenceId };

/**
 * An occurrence began: its key, its parent's key and its element's source type. `parent` is the occurrence that owns the
 * nearest enclosing scope occurrence, `null` at its process instance's root, written at begin (Lean's `StartedFact`).
 */
export interface StartedFact {
  readonly occurrence: OccurrenceKey;
  readonly parent: OccurrenceKey | null;
  readonly sourceType: string;
}

/**
 * A process instance began (Lean's `InstanceFact`): its name, its definition, its business key and the Call occurrence
 * that called it. The root instance's record names no definition (the program's own process) and no caller.
 */
export interface InstanceFact {
  readonly processInstanceId: InstanceName;
  readonly definition: DefinitionRef | null;
  readonly businessKey: string | null;
  readonly caller: OccurrenceKey | null;
}

/** Who wrote a variable (`WriteSource`). */
export enum WriteSourceTag { Occurrence = "occurrence", Take = "take", Instance = "instance", Command = "command" }

/**
 * Who wrote a variable, as CIB's history names it (`DefaultHistoryEventProducer.java:416-421`): a flow-node occurrence; a
 * listener at the take of a sequence flow, which has none; the process instance, for the values it begins with; or a
 * host's command.
 */
export type WriteSource =
  | { readonly tag: WriteSourceTag.Occurrence; readonly key: OccurrenceKey }
  | { readonly tag: WriteSourceTag.Take; readonly flow: FlowId; readonly scope: ScopeOccurrenceId }
  | { readonly tag: WriteSourceTag.Instance; readonly name: InstanceName }
  | { readonly tag: WriteSourceTag.Command };

/** Lean's `WriteSource.map`: `source` with each key, scope occurrence and instance name in it mapped. */
export function mapWriteSource(source: WriteSource, key: (key: OccurrenceKey) => OccurrenceKey,
  scope: (scope: ScopeOccurrenceId) => ScopeOccurrenceId, name: (name: InstanceName) => InstanceName): WriteSource {
  switch (source.tag) {
    case WriteSourceTag.Occurrence:
      return { ...source, key: key(source.key) };
    case WriteSourceTag.Take:
      return { ...source, scope: scope(source.scope) };
    case WriteSourceTag.Instance:
      return { ...source, name: name(source.name) };
    case WriteSourceTag.Command:
      return source;
  }
  return assertNever(source);
}

/** What names a variable scope (`ScopeName`). */
export enum ScopeNameTag { Instance = "instance", Occurrence = "occurrence", Item = "item", Context = "context" }

/**
 * Lean's `ScopeName`, a variable scope by published identities only (`scopeNamed`), so a write names its scope after the
 * scope occurrence is gone: the process instance; the occurrence that owns the scope; the Multi-Instance instance of the
 * body `body` with the zero-based index `index`, which a write can name before the instance's occurrence begins; or the
 * compensation context that restored the snapshot of `subject`.
 */
export type ScopeName =
  | { readonly tag: ScopeNameTag.Instance; readonly name: InstanceName }
  | { readonly tag: ScopeNameTag.Occurrence; readonly key: OccurrenceKey }
  | { readonly tag: ScopeNameTag.Item; readonly body: OccurrenceKey; readonly index: number }
  | { readonly tag: ScopeNameTag.Context; readonly subject: OccurrenceKey };

/** Lean's `ScopeName.map`: `scope` with each key and instance name in it mapped. */
function mapScopeName(scope: ScopeName, key: (key: OccurrenceKey) => OccurrenceKey, name: (name: InstanceName) => InstanceName): ScopeName {
  switch (scope.tag) {
    case ScopeNameTag.Instance:
      return { ...scope, name: name(scope.name) };
    case ScopeNameTag.Occurrence:
      return { ...scope, key: key(scope.key) };
    case ScopeNameTag.Item:
      return { ...scope, body: key(scope.body) };
    case ScopeNameTag.Context:
      return { ...scope, subject: key(scope.subject) };
  }
  return assertNever(scope);
}

/**
 * One variable write (Lean's `WriteFact`): a set with its value, a same-value set included, or a removal, `value` null.
 * CIB records both (`AbstractVariableScope.java:374-375`, `ExecutionEntity.java:1688-1698`) and nothing for the variables
 * a scope's end drops (`ExecutionEntity.java:564-572`), so no fact here says a scope ended.
 */
export interface WriteFact {
  readonly scope: ScopeName;
  readonly name: string;
  readonly kind: VariableEvent;
  readonly value: Value | null;
  readonly source: WriteSource;
}

/** Lean's `WriteFact.map`: `fact` with its scope and source mapped. */
export function mapWriteFact(fact: WriteFact, key: (key: OccurrenceKey) => OccurrenceKey,
  scope: (scope: ScopeOccurrenceId) => ScopeOccurrenceId, name: (name: InstanceName) => InstanceName): WriteFact {
  return { ...fact, scope: mapScopeName(fact.scope, key, name), source: mapWriteSource(fact.source, key, scope, name) };
}

/**
 * Lean's `DroppedFact`: a firing whose work an interruption of the same evaluation removed before it began
 * (`OvertakenFiring.Dropped`): the subscription's event occurred and was consumed, its continuation was cancelled.
 * `occurrence` is the subscription's, which its open wait published and no started fact follows, and `interruptedBy`
 * the interrupting firing's.
 */
export interface DroppedFact {
  readonly occurrence: OccurrenceKey;
  readonly interruptedBy: OccurrenceKey;
}

/** Lean's `DroppedFact.map`: `facts` with both occurrences mapped, absent when the record omits them. */
export function mapDropped(facts: { readonly dropped?: readonly DroppedFact[] }, key: (key: OccurrenceKey) => OccurrenceKey): {
  readonly dropped?: readonly DroppedFact[];
} {
  return facts.dropped === undefined ? {}
    : { dropped: facts.dropped.map((fact) => ({ occurrence: key(fact.occurrence), interruptedBy: key(fact.interruptedBy) })) };
}

/**
 * Lean's `OpenedFact`: an open item a micro-step added, as it opened: `occurrence` is the one it waits for or whose
 * reservation it holds, and `kind` its detail. Of a wait that opens and closes in one closure nothing else tells, since no
 * committed state holds it; CIB writes a task, job-log or incident row for it all the same
 * (`DefaultHistoryEventProducer.java:1042-1166`). Its end is the occurrence's ended fact, or the started fact of a
 * subscription that fired.
 */
export interface OpenedFact {
  readonly occurrence: OccurrenceKey;
  readonly kind: OpenKind;
}

/** Lean's `OpenedFact.map`: `facts` with each occurrence mapped, absent when the record omits them. */
export function mapOpened(facts: { readonly opened?: readonly OpenedFact[] }, key: (key: OccurrenceKey) => OccurrenceKey): {
  readonly opened?: readonly OpenedFact[];
} {
  return facts.opened === undefined ? {}
    : { opened: facts.opened.map((fact) => ({ occurrence: key(fact.occurrence), kind: fact.kind })) };
}

/**
 * Lean's `MatchedRule`: a rule a decision table's hit policy selected: its `id` as the definition carries it, and its output
 * entries, each converted by its output's `typeRef`, in output-clause order (CIB's `HistoricDecisionOutputInstance` per
 * entry, `DefaultDmnHistoryEventProducer.java:277-305`, whose `ruleOrder` is the rule's place in `matched`).
 */
export interface MatchedRule {
  readonly ruleId: string;
  readonly outputs: readonly Value[];
}

/**
 * Lean's `DecisionEvaluation`: what one evaluation of the decision `decision` read and selected, before any result mapping:
 * each input clause's converted value in clause order, and the rules the hit policy selected, in rule order: CIB applies the
 * hit policy before its history listener reads them (`DecisionTableEvaluationHandler.java:84-92`). Clauses are named by
 * position, since the definition names them. `collectResult` is a COLLECT aggregation's value, absent while admission
 * refuses an aggregation (`decision.hitPolicy`).
 */
export interface DecisionEvaluation {
  readonly decision: string;
  readonly inputs: readonly Value[];
  readonly matched: readonly MatchedRule[];
  readonly collectResult?: Value;
}

/**
 * Lean's `DecisionFact`: a decision the occurrence `occurrence` evaluated, CIB's `HistoricDecisionInstance` of its activity
 * instance, and the evaluations of the decisions it requires, absent while admission refuses a requirement
 * (`decision.requirements`). An evaluation that fails rolls back with its command and leaves none, as CIB's history does.
 */
export interface DecisionFact {
  readonly occurrence: OccurrenceKey;
  readonly evaluation: DecisionEvaluation;
  readonly required?: readonly DecisionEvaluation[];
}

/** Lean's `DecisionFact.map`: `facts` with each occurrence mapped, absent when the record omits them. */
export function mapDecisions(facts: { readonly decisions?: readonly DecisionFact[] }, key: (key: OccurrenceKey) => OccurrenceKey): {
  readonly decisions?: readonly DecisionFact[];
} {
  return facts.decisions === undefined ? {}
    : { decisions: facts.decisions.map((fact) => ({ ...fact, occurrence: key(fact.occurrence) })) };
}

/**
 * One micro-step's occurrence facts. `ready` names the occurrences the micro-step leaves in BPMN's Ready state (BPMN
 * 2.0.2 §13.3.2, Fig. 13.2): begun, their InputSet unavailable (§10.4.2); `hooks.ts#hold` is its only writer.
 * `activated` names the held occurrences the micro-step moves from Ready to Active, their InputSet available at their
 * release; `step/release.ts#recordActivation` is its only writer. `writes` are the micro-step's variable writes in order,
 * the ones a scope's entry makes included (`state.ts#recordWrites`). `dropped` are the firings the micro-step consumed
 * without their work, `opened` the open items it added (`state.ts#putItem`), and `decisions` the decisions it evaluated
 * (`state.ts#recordDecision`).
 */
export interface Transition {
  readonly cause: Cause;
  readonly element: ElementId | null;
  readonly owner: ScopeOccurrenceId;
  readonly started: readonly StartedFact[];
  readonly ended: readonly (readonly [OccurrenceKey, Terminal])[];
  readonly ready: readonly OccurrenceKey[];
  readonly activated: readonly OccurrenceKey[];
  /** Absent when empty, since the host encodes committed state whole; read through `instanceFacts`. */
  readonly instances?: readonly InstanceFact[];
  /** Absent when empty, as `instances`; read through `writeFacts`. */
  readonly writes?: readonly WriteFact[];
  /** Absent when empty, as `instances`. */
  readonly dropped?: readonly DroppedFact[];
  /** Absent when empty, as `instances`. */
  readonly opened?: readonly OpenedFact[];
  /** Absent when empty, as `instances`. */
  readonly decisions?: readonly DecisionFact[];
}

/** Lean's `Transition.instances` and `Draft.instances`: the process-instance records, which the record omits when empty. */
export function instanceFacts(facts: { readonly instances?: readonly InstanceFact[] }): readonly InstanceFact[] {
  return facts.instances ?? [];
}
