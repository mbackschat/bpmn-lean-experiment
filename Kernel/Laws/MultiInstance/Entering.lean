module

public import Kernel.Laws.MultiInstance.Rules
public import Kernel.Laws.State.SlotScopes

/-! # Laws of Multi-Instance Activities: what a body keeps while it enters

What a running body keeps while `Kernel.Feature.MultiInstance` enters and queues its instances (`Entering`), the
left-fold lemma the entering runs on (`foldl_prefix`), the begins it queues (`Requested`, `QueuedAs`, `QueueKeeps`),
and what an instance's end records and a body's completion writes (`recorded`, `OutputFits`,
`WritesCollection`), stated without naming the feature so that they stay outside its rebuild cone (guard 15);
`Kernel.Laws.MultiInstance` proves what the hooks keep and do of them. Nothing
executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.MultiInstance

open Kernel

variable {inv : State → Prop} {settled : State → OccurrenceId → Prop}

/-- A property of the members folded so far, which each step of a left fold over `whole` extends by its member, holds
of the fold with all of `whole`. -/
theorem foldl_prefix {α β : Type} (P : List β → α → Prop) (f : α → β → α) (whole : List β) :
    ∀ (rest pre : List β) (a : α), pre ++ rest = whole →
      (∀ pre b post a, whole = pre ++ b :: post → P pre a → P (pre ++ [b]) (f a b)) → P pre a →
      P whole (rest.foldl f a)
  | [], pre, _, split, _, holds => by
    rw [List.append_nil] at split
    exact split ▸ holds
  | b :: rest, pre, a, split, step, holds =>
    foldl_prefix P f whole rest (pre ++ [b]) (f a b) (by rw [← split]; simp) step (step pre b rest a split.symm holds)

/-- What a body keeps while it enters and queues its instances, `instances` its slots so far: `inv`, that its
occurrence has settled, its scope occurrence, its instances' placement, the scope occurrences the queued begins name,
each entered for the begin's element, calling no instance and no frame, the begins continuing the body, and where its element
lies: it is held, or its scope occurrence was entered for its element below its occurrence's, owned by it, calls no
instance and is no frame. -/
def Entering (inv : State → Prop) (settled : State → OccurrenceId → Prop) (run : MultiInstanceRun) (state : State)
    (instances : List Iteration) (requests : List BeginRequest) : Prop :=
  inv state ∧ settled state run.occurrence ∧ run.scope ∈ Laws.State.scopeIds state ∧
    Laws.State.Placed state { run with iterations := Iteration.slotsOf instances } ∧
    (∀ request ∈ requests, Laws.State.names request = [] ∧ request.scope ∈ Laws.State.scopeIds state ∧
      request.incoming = none ∧ request.continuation = .multiInstance run.occurrence ∧
      ∃ entry ∈ state.scopes, entry.id = request.scope ∧
        entry.element = some request.element ∧ entry.calledInstance = none ∧ entry.frame = false) ∧
    (run ∈ state.slots.multiInstances ∨ ∃ entry ∈ state.scopes, entry.id = run.scope ∧
      entry.element = some run.element ∧ (entry.calledInstance = none ∧ entry.frame = false) ∧ entry.parent = some run.occurrence.scope ∧
      entry.occurrence = some run.occurrence)

/-- A change that keeps the scope occurrences, issues no fewer scope keys and keeps the bodies' slot records keeps what
a body keeps while it enters. -/
theorem Entering.frame {run : MultiInstanceRun}
    {state after : State} {instances : List Iteration} {requests : List BeginRequest}
    (entering : Entering inv settled run state instances requests) (holds : inv after)
    (carried : settled after run.occurrence) (scopes : after.scopes = state.scopes)
    (grows : Laws.State.ScopeGrows state after) (runs : after.slots.multiInstances = state.slots.multiInstances) :
    Entering inv settled run after instances requests := by
  obtain ⟨_, _, stands, rest⟩ := entering
  obtain ⟨placed, queued, held⟩ := rest
  have same : Laws.State.scopeIds after = Laws.State.scopeIds state := by simp [Laws.State.scopeIds, scopes]
  exact ⟨holds, carried, same ▸ stands, placed.transport grows
    (fun _ member => .inl (scopes ▸ member)), fun request member =>
      have ⟨bare, standing, rest⟩ := queued request member
      ⟨bare, same ▸ standing, rest.1, rest.2.1, scopes ▸ rest.2.2⟩, held.imp (fun inside => runs ▸ inside) fun entered => scopes ▸ entered⟩

/-- An instance's scope occurrence is entered for no occurrence, below the body's own (`Laws.Flow.EntrySource`). -/
theorem Entering.source {run : MultiInstanceRun} {state : State} {instances : List Iteration}
    {requests : List BeginRequest} (entering : Entering inv settled run state instances requests) :
    Laws.Flow.EntrySource state run.element run.scope none :=
  .inr ⟨rfl, entering.2.2.2.2.2.imp (fun held => ⟨run, held, rfl, rfl⟩) fun ⟨entry, member, facts⟩ =>
    .inl ⟨entry, member, facts.1, facts.2.1, facts.2.2.1⟩⟩

/-- Where a body's element lies while it enters: in its scope occurrence, held or entered for it. -/
theorem Entering.anchored {program : Program} {run : MultiInstanceRun} {state : State} {instances : List Iteration}
    {requests : List BeginRequest} (entering : Entering inv settled run state instances requests) :
    Laws.Flow.Anchored inv program state run.element run.scope := by
  refine ⟨run.element, .inl rfl, .inl ?_⟩
  rcases entering.2.2.2.2.2 with held | ⟨entry, member, facts⟩
  · exact .inr (.inr (.inr (.inr (.inl ⟨run, held, rfl, rfl⟩))))
  · exact .inr (.inl ⟨entry, member, facts.2.1, .inr ⟨facts.1, facts.2.2.1⟩⟩)

/-- A begin a body queues comes from the scope occurrence entered for its instance. -/
theorem Entering.begins {program : Program} {run : MultiInstanceRun} {state : State} {instances : List Iteration}
    {requests : List BeginRequest} (entering : Entering inv settled run state instances requests)
    {request : BeginRequest} (member : request ∈ requests) : Laws.Flow.BeginAnchored inv program state request := by
  obtain ⟨bare, -, rest⟩ := entering.2.2.2.2.1 request member
  obtain ⟨incoming, -, entry, ⟨inside, facts⟩⟩ := rest
  refine ⟨⟨request.element, .inl rfl, .inl (.inr (.inl ⟨entry, inside, facts.2.1, .inr ⟨facts.1, facts.2.2⟩⟩))⟩,
    fun _ _ reserved => ?_, fun _ some_ => by rw [incoming] at some_; cases some_⟩
  simp [Laws.State.names, reserved] at bare

/-- `run` with its instance `index` ended as `how` says and the result names `results`: the slot record an instance's
end sets (`MultiInstance.instanceCompleted`, `MultiInstance.instanceEnded`). -/
def recorded (run : MultiInstanceRun) (index : Nat) (how : Laws.State.InstanceEnd) (results : List String) :
    MultiInstanceRun :=
  { run with iterations := (Laws.State.endedBy run index how).iterations
             completed := (Laws.State.endedBy run index how).completed
             terminated := (Laws.State.endedBy run index how).terminated
             active := (Laws.State.endedBy run index how).active, results
             awaiting := (Laws.State.endedBy run index how).awaiting }

/-- `recorded` is `endedBy`'s run with the result names `results`, which ending a slot keeps apart from the fields it
sets: stated over the run's own fields so that its scope, element and occurrence are the run's by definition,
`MultiInstanceRun.fill` and `MultiInstanceRun.terminate` having their bodies hidden (guard 5). -/
theorem recorded_eq (run : MultiInstanceRun) (index : Nat) (how : Laws.State.InstanceEnd) (results : List String) :
    recorded run index how results = { Laws.State.endedBy run index how with results } := by
  rw [recorded, Laws.State.endedBy_def]

/-- `recorded` lists the instances `endedBy` does. -/
theorem recorded_instances (run : MultiInstanceRun) (index : Nat) (how : Laws.State.InstanceEnd) (results : List String) :
    (recorded run index how results).instances = (Laws.State.endedBy run index how).instances :=
  Laws.State.instances_congr rfl

/-- What an instance that completed fills its slot with fits the loop of the body's element and the input collection:
an output when the loop names an output data item, a String in a String List body (`MultiInstance.submitted`). An
instance terminated fills it with nothing. -/
def OutputFits (program : Program) (run : MultiInstanceRun) (how : Laws.State.InstanceEnd) : Prop :=
  ∀ output, how = .completed output →
    (∀ loop, LoopOf program run.element loop → loop.outputDataItem.isSome → output.isSome) ∧
      ∀ value, output = some value → run.strings = true → ∃ text, value = .string text

/-- A scope occurrence entered for an instance of the body `base`: it stands, directly below the body's scope
occurrence, owned by no occurrence, held by no slot (`Laws.State.SlotScope`), and no slot of `base` is active in it. -/
def EnteredFor (s : State) (base : MultiInstanceRun) (scope : ScopeOccurrenceId) : Prop :=
  scope ∈ Laws.State.scopeIds s ∧
    (∀ entry ∈ s.scopes, entry.id = scope → entry.parent = some base.scope ∧ entry.occurrence = none) ∧
    ¬ Laws.State.SlotScope s scope ∧ Iteration.active scope ∉ base.instances

/-- The begin of `run`'s instance in the scope occurrence `scope`: an occurrence of the run's element that continues into
its body and names no reservation (`MultiInstance.beginInstances`). -/
def instanceRequest (run : MultiInstanceRun) (scope : ScopeOccurrenceId) : BeginRequest :=
  { element := run.element, scope, continuation := .multiInstance run.occurrence }

/-- The begins `requests` of the slots `opened` of `instances`, in the order `opened` lists them: each the begin of the
instance active in its slot (`instanceRequest`). -/
def Requested (run : MultiInstanceRun) (opened : List Nat) (instances : List Iteration) (requests : List BeginRequest) :
    Prop :=
  ∃ slots : List (Nat × ScopeOccurrenceId), slots.map (·.1) = opened ∧
    requests = slots.map (fun slot => instanceRequest run slot.2) ∧
    ∀ slot ∈ slots, instances[slot.1]? = some (.active slot.2)

/-- Where queuing a body's begins `requests` under `mode` put them, from `state` to `queued`: after the queued signals,
in order, or, under `declarationDepthFirst` for a parallel body, on the closure's work stack with the first on top
(`MultiInstance.queueInstances`). -/
def QueuedAs (program : Program) (mode : MultiInstanceMode) (state queued : State) (requests : List BeginRequest) :
    Prop :=
  (queued.batchSignals = state.batchSignals ++ requests.map .begin ∧ queued.batchTokens = state.batchTokens) ∨
    (program.options.branchSchedule = .declarationDepthFirst ∧ mode = .parallel ∧ queued.batchSignals = state.batchSignals ∧
      queued.batchTokens = state.batchTokens ++ (requests.map Token.begin).reverse)

/-- What queuing begins keeps of `state`: everything but the running batch's signals and tokens
(`MultiInstance.queueInstances`). -/
structure QueueKeeps (state queued : State) : Prop where
  queuedSignals : queued.queuedSignals = state.queuedSignals
  queuedTokens : queued.queuedTokens = state.queuedTokens
  scopes : queued.scopes = state.scopes
  occurrences : queued.occurrences = state.occurrences
  variables : queued.variables = state.variables
  slots : queued.slots = state.slots
  occurrenceOrdinals : queued.occurrenceOrdinals = state.occurrenceOrdinals

/-- `value` lists `outputs` as an output collection does: as a List, or as a String List of their texts. -/
def ListsOutputs (value : Value) (outputs : List Value) : Prop :=
  value = .list outputs ∨ ∃ texts, value = .stringList texts ∧ texts.map .string = outputs

/-- What a body's completion may write, `writes`, for the slot record `run` under the loop `loop`: an entry only under
`MultiInstanceOutputs.aggregates` once every slot is filled, listing each slot's output in item order when the loop
names an output data item and the filled slots fit it. -/
def WritesCollection (program : Program) (loop : MultiInstance) (run : MultiInstanceRun)
    (writes : List (String × Value)) : Prop :=
  ∀ name value, (name, value) ∈ writes → program.options.multiInstanceOutputs = .aggregates ∧
    (∀ slot ∈ run.instances, ∃ output, slot = .completed output) ∧
    (loop.outputDataItem.isSome → OutputsFit run loop → ∃ outputs, ListsOutputs value outputs ∧ Collects run (some outputs))

/-- The slot an instance's completion finds active in its scope occurrence. -/
theorem slot_found {run : MultiInstanceRun} {scope : ScopeOccurrenceId} {index : Nat}
    (found : run.instances.findIdx? (·.runningIn? == some scope) = some index) : run.instances[index]? = some (.active scope) := by
  obtain ⟨bound, matched, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  rw [List.getElem?_eq_getElem bound]
  rw [Laws.State.runningIn?_eq.mp (beq_iff_eq.mp matched)]

end Kernel.Laws.MultiInstance
