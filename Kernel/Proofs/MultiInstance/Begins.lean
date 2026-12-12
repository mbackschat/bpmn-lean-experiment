module

public import Kernel.Laws.Step.Commits
public import Kernel.Laws.State.RemovalKeeps
public import Kernel.Proofs.MultiInstance.Occurs
public import Kernel.Proofs.Frame
public import Kernel.Proofs.MultiInstance.NumberedCompacts

/-! # Proofs: the reservations of looping elements and the order instances begin in

What an input keeps, under a program whose identifiers are unique (`IdsUnique`), of the reservations and begins of
looping elements (`BeginsKept`): no reservation names a looping element (`UnbegunUnlooped`), none is still to be made
(`OccurPending`), and the start facts the input has made of a looping element under the element role carry increasing
activations in the order they were made. Every reservation names a `Laws.IL.Reservable` element, a
boundary's identifier (`Laws.IL.BoundaryOf`) or one pending in a state that kept the relation, so none names a looping
element; a begin either begins a reservation, of an element that does not loop, or numbers a fresh activation above
every one its counter has issued, which every start fact of the input counts (`Laws.State.StartsCounted`).

The order is carried in two halves (DC4). A micro-step's body sees the closure's transitions as a fixed snapshot: its
draft's facts lie in order above every fact of the snapshot (`BeginsKept`, kept by `Laws.Step.BodyPhases`, which journal
nothing). Its conclusion journals the draft under its unit, which the run log records last; that half, through a
closure, is `Kernel.Proofs.MultiInstance.BeginsLog`'s. The state operations' lemmas here
are each of what the frame records ask (`Proofs.Frame.FrameAlongside`, `ClosureAlongside`, `Alongside`), which this
module assembles and `Kernel.Proofs.MultiInstance.Registered` composes with the registered hooks, since this module may
not reach a feature's Laws module beyond its fan-in (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.MultiInstance

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Step (RunLog byRun orderJournal microStep settle settleCtx closureBound closureWorkBound)
open Kernel.Laws.State (WellFormed scopeIds)
open Kernel.Laws.IL (BoundaryOf Reservable)
open Kernel.Laws.MultiInstance (LoopOf IdsUnique UnbegunUnlooped BeginsInOrder)
open Kernel.Laws.Step (OccurPending PendingIn)
open Kernel.Proofs.Frame (OccursAlongside ResumesPending Alongside StoresAlongside BodyAlongside)

/-! ## The relation -/

/-- The start facts of the closure's transitions, in no order. -/
def blockFacts (transitions : TreeMap UnitKey Transition compare) : List StartedFact :=
  (transitions.toList.map (·.2)).flatMap (·.started)

/-- A start fact of `element` under the element role. -/
def Looping (element : ElementId) (fact : StartedFact) : Prop :=
  fact.occurrence.element = element ∧ fact.occurrence.role = .element

/-- Every start fact of `element` in `later` carries an activation issued after every one in `earlier`. -/
def MadeAbove (log : RunLog) (earlier later : List StartedFact) (element : ElementId) : Prop :=
  ∀ first ∈ earlier, ∀ second ∈ later, Looping element first → Looping element second →
    FreshBefore log first.occurrence.activation second.occurrence.activation

/-- A queued begin of an instance of `element` (R-01): one that continues into a Multi-Instance body. A begin that
continues by its flows or into a handler begins no instance. -/
def InstanceBegin (element : ElementId) (request : BeginRequest) : Bool :=
  request.element == element && request.continuation.body?.isSome

/-- The queued begins of instances of `element`, signalled or deferred. -/
def queuedInstances (s : State) (element : ElementId) : Nat :=
  (Laws.Step.beginsOf (Laws.State.allSignals s) ++ Laws.Step.deferredOf (Laws.State.allQueuedTokens s)).countP
    (InstanceBegin element)

/-- The start facts of `element` under the element role that the closure's transitions `snapshot` and the draft hold. -/
def startedOf (snapshot : TreeMap UnitKey Transition compare) (s : State) (element : ElementId) : Nat :=
  ((blockFacts snapshot ++ s.draft.started).filter
    (fun fact => fact.occurrence.element == element && fact.occurrence.role.isElement)).length

/-- No reservation, made or still to be made, names a looping element except a staged instance of a held one (R-01),
and the start facts of each looping element under the element role that the micro-step in progress has made carry
pending activations issued in the order they were made, each after every one of the closure's transitions `snapshot`,
which the micro-step's body leaves as it found them. -/
structure Unlooped (program : Program) (snapshot : TreeMap UnitKey Transition compare) (log : RunLog) (s : State) :
    Prop where
  unbegun : UnbegunUnlooped program s
  occurs : ∀ element, OccurPending s element → ∀ loop, ¬ LoopOf program element loop
  transitions : s.transitions = snapshot
  pending : ∀ element loop, LoopOf program element loop → program.stagesInstances element = false →
    ∀ fact ∈ blockFacts snapshot ++ s.draft.started, Looping element fact → ∃ unit index, fact.occurrence.activation = .fresh unit index
  /-- A held element (R-01) starts at most once in a closure, by the release its input's first work queued: its starts
  under the element role and its queued instance begins, signalled or deferred, number at most one. An arrival's or
  any other begin that continues by its flows or into a handler is not counted, since it begins no instance. -/
  released : ∀ element loop, LoopOf program element loop → program.stagesInstances element = true →
    startedOf snapshot s element + queuedInstances s element ≤ 1
  /-- No deferred begin is of a held element's instance: Multi-Instance defers only the instances of an element that
  does not stage them, and an input's first work (`Laws.State.InputStart`) does not fix the batched tokens. -/
  undeferred : ∀ element loop, LoopOf program element loop → program.stagesInstances element = true →
    (Laws.Step.deferredOf (Laws.State.allQueuedTokens s)).countP (InstanceBegin element) = 0
  ordered : ∀ element loop, LoopOf program element loop → MadeInOrder log s.draft.started element
  above : ∀ element loop, LoopOf program element loop → MadeAbove log (blockFacts snapshot) s.draft.started element

/-- `Unlooped` under a program whose identifiers are unique, within a micro-step of the unit `unit` that ran after the
units `log` records (`LogFrame`): the relation the frame and phase records carry, one for each snapshot of the
transitions. -/
def BeginsKept (program : Program) (transitions : TreeMap UnitKey Transition compare) (log : RunLog) (unit : UnitKey)
    (s : State) : Prop :=
  IdsUnique program → Unlooped program transitions log s ∧ s.issuing = unit ∧ LogFrame log unit transitions

variable {T : TreeMap UnitKey Transition compare} {log : RunLog} {unit : UnitKey}

/-- What `t` keeps of what `Unlooped` reads of `s`: each reservation of `t` is one of `s`, a staged instance of a held
element or of an element that does not loop, so is each reservation still to be made, a held element's starts and
queued instance begins stay at most one, and the transitions, the issuer and the draft start facts are `s`'s. -/
structure Keeps (program : Program) (snapshot : TreeMap UnitKey Transition compare) (s t : State) : Prop where
  unbegun : ∀ o ∈ t.occurrences, o.begun = false → o ∈ s.occurrences ∨ (o.role = .element →
    (Laws.State.StagedInstance o ∧ program.stagesInstances o.element = true) ∨
      ∀ loop, ¬ LoopOf program o.element loop)
  pending : ∀ element, OccurPending t element → OccurPending s element ∨ ∀ loop, ¬ LoopOf program element loop
  released : ∀ element loop, LoopOf program element loop → program.stagesInstances element = true →
    startedOf snapshot s element + queuedInstances s element ≤ 1 → startedOf snapshot t element + queuedInstances t element ≤ 1
  deferred : ∀ element loop, LoopOf program element loop → program.stagesInstances element = true →
    (Laws.Step.deferredOf (Laws.State.allQueuedTokens t)).countP (InstanceBegin element) ≤
      (Laws.Step.deferredOf (Laws.State.allQueuedTokens s)).countP (InstanceBegin element)
  transitions : t.transitions = s.transitions
  issuing : t.issuing = s.issuing
  started : t.draft.started = s.draft.started

theorem Unlooped.carry {program : Program} {s t : State} (held : Unlooped program T log s) (keeps : Keeps program T s t) :
    Unlooped program T log t :=
  ⟨fun o inside unbegun roled => (keeps.unbegun o inside unbegun).elim (fun old => held.unbegun o old unbegun roled) (· roled),
    fun element pending => (keeps.pending element pending).elim (held.occurs element) id,
    keeps.transitions.trans held.transitions,
    fun element loop looped => keeps.started ▸ held.pending element loop looped,
    fun element loop looped async => keeps.released element loop looped async (held.released element loop looped async),
    fun element loop looped async => Nat.eq_zero_of_le_zero
      (Nat.le_trans (keeps.deferred element loop looped async) (Nat.le_of_eq (held.undeferred element loop looped async))),
    fun element loop looped => keeps.started ▸ held.ordered element loop looped,
    fun element loop looped => keeps.started ▸ held.above element loop looped⟩

theorem BeginsKept.carry {program : Program} {s t : State} (held : BeginsKept program T log unit s)
    (keeps : IdsUnique program → Keeps program T s t) : BeginsKept program T log unit t :=
  fun apart => have kept := held apart
    ⟨kept.1.carry (keeps apart), (keeps apart).issuing.trans kept.2.1, kept.2.2⟩

/-- An instance begin of `element` is a begin of it that continues into a Multi-Instance body. -/
theorem instanceBegin_iff {element : ElementId} {request : BeginRequest} :
    InstanceBegin element request = true ↔ request.element = element ∧ ∃ body, request.continuation = .multiInstance body := by
  simp [InstanceBegin, Continuation.body?_isSome]

/-- Fewer requests hold no more of any kind. -/
theorem fewer_countP_le {α : Type} {after before : List α} (fewer : Laws.State.Fewer after before) (p : α → Bool) :
    after.countP p ≤ before.countP p := by
  obtain ⟨kept, same, sub⟩ := fewer
  rw [same.countP_eq]
  exact sub.countP_le

/-- The same start facts and no more queued instance begins keep a held element's bound. -/
theorem released_fewer {s t : State} {element : ElementId} (started : t.draft.started = s.draft.started)
    (queued : queuedInstances t element ≤ queuedInstances s element)
    (bound : startedOf T s element + queuedInstances s element ≤ 1) : startedOf T t element + queuedInstances t element ≤ 1 := by
  unfold startedOf at bound ⊢
  rw [started]
  exact Nat.le_trans (Nat.add_le_add_left queued _) bound

/-- Fewer queued signals and tokens hold no more instance begins. -/
theorem queuedInstances_fewer {s t : State} (signals : Laws.State.Fewer (Laws.State.allSignals t) (Laws.State.allSignals s))
    (tokens : Laws.State.Fewer (Laws.State.allQueuedTokens t) (Laws.State.allQueuedTokens s)) (element : ElementId) :
    queuedInstances t element ≤ queuedInstances s element :=
  fewer_countP_le ((Laws.Step.beginsOf_fewer signals).append (Laws.Step.deferredOf_fewer tokens)) _

/-- Fewer queued tokens defer no more instance begins. -/
theorem deferredInstances_fewer {s t : State} (tokens : Laws.State.Fewer (Laws.State.allQueuedTokens t) (Laws.State.allQueuedTokens s))
    (element : ElementId) :
    (Laws.Step.deferredOf (Laws.State.allQueuedTokens t)).countP (InstanceBegin element) ≤
      (Laws.Step.deferredOf (Laws.State.allQueuedTokens s)).countP (InstanceBegin element) :=
  fewer_countP_le (Laws.Step.deferredOf_fewer tokens) _

/-- A change the frame admits (`Proofs.Frame.Unmoved`) keeps the queued begins and the deferred ones. -/
theorem unmoved_begins {s t : State} (moved : Proofs.Frame.Unmoved s t) :
    Laws.Step.beginsOf (Laws.State.allSignals t) = Laws.Step.beginsOf (Laws.State.allSignals s) ∧
      Laws.Step.deferredOf (Laws.State.allQueuedTokens t) = Laws.Step.deferredOf (Laws.State.allQueuedTokens s) := by
  unfold Laws.State.allSignals Laws.State.allQueuedTokens
  rw [Laws.Step.beginsOf_append, Laws.Step.beginsOf_append, Laws.Step.deferredOf_append, Laws.Step.deferredOf_append,
    moved.queuedSignals, moved.begins,
    moved.queuedTokens, moved.deferred]
  exact ⟨rfl, rfl⟩

/-- A change that adds no occurrence, no reservation still to be made, no queued signal or token and no start fact, and
keeps the transitions and the issuer, keeps `BeginsKept`. -/
theorem BeginsKept.frame {program : Program} {s t : State} (held : BeginsKept program T log unit s)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences)
    (pending : ∀ element, OccurPending t element → OccurPending s element) (transitions : t.transitions = s.transitions)
    (issuing : t.issuing = s.issuing) (started : t.draft.started = s.draft.started)
    (queued : ∀ element, queuedInstances t element ≤ queuedInstances s element := by exact fun _ => Nat.le_refl _)
    (deferred : ∀ element, (Laws.Step.deferredOf (Laws.State.allQueuedTokens t)).countP (InstanceBegin element) ≤
      (Laws.Step.deferredOf (Laws.State.allQueuedTokens s)).countP (InstanceBegin element) := by
      exact fun _ => Nat.le_refl _) :
    BeginsKept program T log unit t :=
  held.carry fun _ => ⟨fun o inside _ => .inl (occurrences o inside), fun element named => .inl (pending element named),
    fun element _ _ _ => released_fewer started (queued element), fun element _ _ _ => deferred element,
    transitions, issuing, started⟩

/-- `BeginsKept.frame` for a change that queues fewer signals and tokens. -/
theorem BeginsKept.fewer {program : Program} {s t : State} (held : BeginsKept program T log unit s)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences)
    (pending : ∀ element, OccurPending t element → OccurPending s element) (transitions : t.transitions = s.transitions)
    (issuing : t.issuing = s.issuing) (started : t.draft.started = s.draft.started)
    (signals : Laws.State.Fewer (Laws.State.allSignals t) (Laws.State.allSignals s))
    (tokens : Laws.State.Fewer (Laws.State.allQueuedTokens t) (Laws.State.allQueuedTokens s)) :
    BeginsKept program T log unit t :=
  held.frame occurrences pending transitions issuing started (queuedInstances_fewer signals tokens)
    (deferredInstances_fewer tokens)

/-! ## The state operations the hooks apply -/

/-- Queuing a signal adds its begin, if it is one, to the queued begins. -/
theorem queuedInstances_signal (s : State) (signal : Signal) (element : ElementId) :
    queuedInstances { s with batchSignals := s.batchSignals ++ [signal] } element =
      queuedInstances s element + (Laws.Step.beginsOf [signal]).countP (InstanceBegin element) := by
  have tokens : Laws.State.allQueuedTokens { s with batchSignals := s.batchSignals ++ [signal] } =
      Laws.State.allQueuedTokens s := rfl
  unfold queuedInstances
  rw [Laws.State.allSignals_append, tokens]
  rw [Laws.Step.beginsOf_append, List.countP_append, List.countP_append, List.countP_append]
  omega

/-- Queuing a signal whose reservations name no looping element, and which keeps a held element's bound, keeps
`BeginsKept`. -/
theorem BeginsKept.signalBounded {program : Program} {s : State} (held : BeginsKept program T log unit s) (signal : Signal)
    (unlooped : IdsUnique program → ∀ element ∈ Laws.Step.occursOf [signal], ∀ loop, ¬ LoopOf program element loop)
    (bound : IdsUnique program → ∀ element loop, LoopOf program element loop → program.stagesInstances element = true →
      startedOf T s element + queuedInstances s element ≤ 1 →
      startedOf T (s.signal signal) element + queuedInstances (s.signal signal) element ≤ 1) :
    BeginsKept program T log unit (s.signal signal) := by
  have bounded := bound
  rw [Laws.State.signal_eq] at bounded ⊢
  refine held.carry fun apart => ⟨fun o inside _ => .inl inside, fun element named => ?_, bounded apart,
    fun _ _ _ _ => Nat.le_refl _, rfl, rfl, rfl⟩
  have queued : element ∈ Laws.Step.occursOf (Laws.State.allSignals { s with batchSignals := s.batchSignals ++ [signal] }) →
      OccurPending s element ∨
      ∀ loop, ¬ LoopOf program element loop := fun inside => by
    rw [Laws.State.allSignals_append, Laws.Step.occursOf_append] at inside
    rcases List.mem_append.mp inside with old | new
    · exact .inl ((Laws.Step.mem_occursOf.mp old).elim .inl (.inr ∘ .inl))
    · exact .inr (unlooped apart element new)
  rcases named with occur | compensate | resumed
  · exact queued (Laws.Step.mem_occursOf.mpr (.inl occur))
  · exact queued (Laws.Step.mem_occursOf.mpr (.inr compensate))
  · exact .inl (.inr (.inr resumed))

/-- Queuing a signal that is no instance begin and whose reservations name no looping element keeps `BeginsKept`. -/
theorem BeginsKept.signal {program : Program} {s : State} (held : BeginsKept program T log unit s) (signal : Signal)
    (unlooped : IdsUnique program → ∀ element ∈ Laws.Step.occursOf [signal], ∀ loop, ¬ LoopOf program element loop)
    (uncounted : ∀ element, (Laws.Step.beginsOf [signal]).countP (InstanceBegin element) = 0 := by exact fun _ => rfl) :
    BeginsKept program T log unit (s.signal signal) :=
  held.signalBounded signal unlooped fun _ element _ _ _ bound => by
    rw [Laws.State.signal_eq]
    refine released_fewer (s := s) rfl (Nat.le_of_eq ?_) bound
    rw [queuedInstances_signal, uncounted, Nat.add_zero]

/-- Queuing a begin another feature fits (`Proofs.Frame.BeginFits`) keeps `BeginsKept`: it begins no instance, or it is
a staged instance's release, queued as its input's first work, when the closure holds no start and no other queued
instance begin of any held element. -/
theorem BeginsKept.signalBegin {program : Program} {s : State} (held : BeginsKept program T log unit s) (request : BeginRequest)
    (fits : Proofs.Frame.BeginFits s request) : BeginsKept program T log unit (s.signal (.begin request)) := by
  rcases fits with ⟨single, -⟩ | ⟨first, -⟩
  · refine held.signal _ (fun _ _ inside => absurd inside List.not_mem_nil) fun element =>
      List.countP_eq_zero.mpr fun other inside counted => ?_
    have same : other = request := by simpa using inside
    subst same
    obtain ⟨-, body, into⟩ := instanceBegin_iff.mp counted
    exact single body into
  · refine held.signalBounded _ (fun _ _ inside => absurd inside List.not_mem_nil) fun apart element loop looped async _ => ?_
    have kept := (held apart).1
    have batch := first.1
    have signals := first.2.1
    have transitions := first.2.2.2.1
    have started := first.2.2.2.2.1
    have noBlocks : blockFacts T = [] := by
      rw [← kept.transitions]
      unfold blockFacts
      rw [Std.ExtTreeMap.toList_eq_nil_iff.mpr (Std.ExtTreeMap.isEmpty_iff.mp transitions)]
      rfl
    have signalsNil : Laws.State.allSignals s = [] := by
      unfold Laws.State.allSignals
      rw [batch, Std.ExtTreeMap.toList_eq_nil_iff.mpr (Std.ExtTreeMap.isEmpty_iff.mp signals)]
      rfl
    have queued : queuedInstances s element = 0 := by
      unfold queuedInstances
      rw [signalsNil, List.countP_append, kept.undeferred element loop looped async]
      rfl
    have startedZero : startedOf T { s with batchSignals := s.batchSignals ++ [.begin request] } element = 0 := by
      unfold startedOf
      show ((blockFacts T ++ s.draft.started).filter _).length = 0
      rw [noBlocks, started]
      rfl
    have one : (Laws.Step.beginsOf [Signal.begin request]).countP (InstanceBegin element) ≤ 1 :=
      List.countP_le_length
    rw [Laws.State.signal_eq, queuedInstances_signal, startedZero, queued]
    omega

/-- Queuing an instance begin of an element that does not stage its instances keeps `BeginsKept`: no held element's
count moves. -/
theorem BeginsKept.instanceBegin {program : Program} {s : State} (held : BeginsKept program T log unit s)
    (request : BeginRequest) (unheld : program.stagesInstances request.element = false) :
    BeginsKept program T log unit (s.signal (.begin request)) :=
  held.signalBounded _ (fun _ _ inside => absurd inside List.not_mem_nil) fun _ element loop looped async bound => by
    rw [Laws.State.signal_eq]
    refine released_fewer (s := s) rfl (Nat.le_of_eq ?_) bound
    rw [queuedInstances_signal]
    have uncounted : (Laws.Step.beginsOf [Signal.begin request]).countP (InstanceBegin element) = 0 :=
      List.countP_eq_zero.mpr fun other inside counted => by
        have same : other = request := by simpa using inside
        subst same
        obtain ⟨same, -⟩ := instanceBegin_iff.mp counted
        subst same
        rw [unheld] at async
        cases async
    rw [uncounted, Nat.add_zero]

theorem BeginsKept.enterScope {program : Program} {s : State} (held : BeginsKept program T log unit s) (element : ElementId)
    (parent : ScopeOccurrenceId) (locals : List (String × Value)) (owner : Option OccurrenceId) :
    BeginsKept program T log unit (s.enterScope element parent locals owner).1 := by
  rw [Laws.State.enterScope_eq]
  exact held.frame (fun _ inside => inside) (fun _ named => named) rfl rfl rfl

theorem BeginsKept.enterCalled {program : Program} {s : State} (held : BeginsKept program T log unit s) (called : Program)
    (call : Occurrence) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) : BeginsKept program T log unit (s.enterCalled called call variables definition businessKey).1 := by
  rw [Laws.State.enterCalled_eq _ _ _ _ _]
  exact held.frame (fun _ inside => inside) (fun element named => pending_kept (.of_eq rfl rfl rfl rfl) rfl named) rfl rfl rfl

/-- A reservation, under a program whose identifiers are unique, of an element that does not loop or of a held element's
staged instance (R-01) keeps `BeginsKept`. -/
theorem BeginsKept.reserve {program : Program} {s : State} {element : ElementId} {role : ActivationRole}
    {continuation : Continuation} (held : BeginsKept program T log unit s)
    (fits : IdsUnique program → role = .element →
      ((∃ body, continuation = .multiInstance body) ∧ program.stagesInstances element = true) ∨
        ∀ loop, ¬ LoopOf program element loop) (scope : ScopeOccurrenceId) :
    BeginsKept program T log unit (s.reserve element scope role continuation).1 :=
  have reserves := Laws.State.reserve_reserves s element scope role continuation
  held.carry fun apart => ⟨fun o inside _ => by
      rcases reserves.mem_occurrences inside with old | new
      · exact .inl old
      · rw [new, reserves.kind, reserves.role]
        refine .inr fun roled => (fits apart roled).imp_left fun ⟨⟨body, into⟩, async⟩ => ⟨?_, async⟩
        exact ⟨reserves.unbegun, body, reserves.continued.trans into⟩,
    fun element named => .inl (pending_kept reserves.queues (congrArg (·.compensation.runs) reserves.slots) named),
    fun _ _ _ _ => released_fewer (by rw [reserves.draft])
      (Nat.le_of_eq (by unfold queuedInstances; rw [reserves.signals, reserves.tokens])),
    fun _ _ _ _ => Nat.le_of_eq (by rw [reserves.tokens]),
    reserves.transitions, reserves.issuing, by rw [reserves.draft]⟩

/-- Leaving a scope occurrence that stands keeps `BeginsKept`: it only takes away. -/
theorem BeginsKept.leaveScope (le : Issue → Issue → Bool) {program other : Program} {s : State} (formed : WellFormed other s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit (s.leaveScope le scope) :=
  have left := Laws.State.leaveScope_left (le := le) formed present
  held.fewer (fun o inside => ((left.occurrences o).mp inside).1)
    (fun _ named => pending_of_sublist left.queues.signal_mem left.slots.runs named)
    left.transitions left.issuing left.started (by rw [left.signals]; exact .refl _) (.of_sublist left.tokensSublist)

/-- Clearing a scope occurrence that stands keeps `BeginsKept`: it only takes away. -/
theorem BeginsKept.clearInside (le : Issue → Issue → Bool) {program other : Program} {s : State} (formed : WellFormed other s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) (keep : List OccurrenceId) (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit (s.clearInside le scope keep) :=
  have cleared := Laws.State.clearInside_cleared (le := le) formed present keep
  held.fewer (fun o inside => ((cleared.occurrences o).mp inside).1)
    (fun _ named => pending_of_sublist cleared.queues.signal_mem cleared.slots.runs named)
    cleared.transitions cleared.issuing cleared.started (by rw [cleared.signals]; exact .refl _)
    (.of_sublist cleared.tokensSublist)

theorem BeginsKept.disarm {program : Program} {s : State} (host : OccurrenceId) (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit (s.disarm host) := by
  have within := fun o (inside : o ∈ (s.disarm host).occurrences) => (Laws.State.disarm_occurrences s host).subset inside
  rw [Laws.State.disarm_def] at within ⊢
  exact held.frame within (fun _ named => named) rfl rfl rfl

theorem BeginsKept.setVariable {program : Program} {s : State} (target : ScopeOccurrenceId) (name : String)
    (value : Value) (held : BeginsKept program T log unit s) : BeginsKept program T log unit (s.setVariable target name value) :=
  have same := Laws.State.setVariable_same s target name value
  held.fewer (fun _ inside => same.occurrences ▸ inside)
    (fun _ named => pending_kept same.queues (congrArg (·.compensation.runs) same.slots) named) same.transitions
    same.issuing (congrArg (·.started) same.draft) (by rw [same.signals]; exact .refl _) (by rw [same.tokens]; exact .refl _)

theorem BeginsKept.removeVariable {program : Program} {s : State} (target : ScopeOccurrenceId) (name : String)
    (held : BeginsKept program T log unit s) : BeginsKept program T log unit (s.removeVariable target name) :=
  have same := Laws.State.removeVariable_same s target name
  held.fewer (fun _ inside => same.occurrences ▸ inside)
    (fun _ named => pending_kept same.queues (congrArg (·.compensation.runs) same.slots) named) same.transitions
    same.issuing (congrArg (·.started) same.draft) (by rw [same.signals]; exact .refl _) (by rw [same.tokens]; exact .refl _)

/-- Storing compensation runs that resume only by reservations pending in `s` or in a state that kept the relation
keeps `BeginsKept`. -/
theorem BeginsKept.storeRuns {program : Program} {s : State} (compensation : Compensations) {reporting : List ScopeOccurrenceId}
    (resumes : ResumesPending (BeginsKept program T log unit) s compensation) (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit { s with slots := { s.slots with compensation }, reporting } :=
  held.carry fun apart => ⟨fun o inside _ => .inl inside, fun element named => by
      rcases named with occur | compensate | resumed
      · exact .inl (.inl occur)
      · exact .inl (.inr (.inl compensate))
      · obtain ⟨run, member, rest⟩ := resumed
        obtain ⟨at_, leave, resume⟩ := rest
        exact (resumes run member element at_ leave resume).imp_right
          (PendingIn.unlooped fun _ kept => (kept apart).1.occurs),
    fun _ _ _ _ bound => bound, fun _ _ _ _ => Nat.le_refl _, rfl, rfl, rfl⟩

/-- Deferring the instance begins of elements that do not stage their instances keeps `BeginsKept`: no held element's
count moves. -/
theorem BeginsKept.defer {program : Program} {s : State} (requests : List BeginRequest)
    (unheld : ∀ request ∈ requests, program.stagesInstances request.element = false)
    (held : BeginsKept program T log unit s) : BeginsKept program T log unit (s.deferBegins requests) := by
  have none : ∀ element loop, LoopOf program element loop → program.stagesInstances element = true →
      (Laws.Step.deferredOf (requests.map Token.begin).reverse).countP (InstanceBegin element) = 0 :=
    fun element loop looped async => by
      rw [List.countP_eq_zero]
      intro request inside counted
      have member : request ∈ requests := by
        rw [← List.map_reverse, Laws.Step.deferredOf_map] at inside
        exact List.mem_reverse.mp inside
      rw [← (instanceBegin_iff.mp counted).1, unheld request member] at async
      cases async
  have tokens := Laws.State.allQueuedTokens_deferBegins s requests
  rw [Laws.State.deferBegins_eq] at tokens ⊢
  refine held.carry fun _ => ⟨fun o inside _ => .inl inside, fun element named => .inl named,
    fun element loop looped async bound => released_fewer (s := s) rfl (Nat.le_of_eq ?_) bound,
    fun element loop looped async => Nat.le_of_eq ?_, rfl, rfl, rfl⟩
  · unfold queuedInstances
    rw [tokens, Laws.Step.deferredOf_append, ← List.append_assoc, List.countP_append, none element loop looped async, Nat.add_zero]
    rfl
  · rw [tokens, Laws.Step.deferredOf_append, List.countP_append, none element loop looped async, Nat.add_zero]

theorem BeginsKept.runs {program : Program} {s : State} (runs : MultiInstanceMap) (marks : TreeMap OccurrenceId Unit compare)
    (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit { s with slots := { s.slots with multiInstanceMap := runs, touchedBodies := marks } } :=
  held.frame (fun _ inside => inside) (fun _ named => named) rfl rfl rfl

/-- Dropping an occurrence's record keeps `BeginsKept`. -/
theorem BeginsKept.withoutRecord {program : Program} {s : State} (id : OccurrenceId) (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit (State.withoutRecord s id) := by
  have fewer := (Laws.State.withoutRecord_occurrences_sublist s id).subset
  rw [Laws.State.withoutRecord_eq] at fewer ⊢
  exact held.frame (fun _ inside => fewer inside) (fun _ named => named) rfl rfl rfl

/-- Replacing the draft by one with the same start facts keeps `BeginsKept`. -/
theorem BeginsKept.draft {program : Program} {s : State} (draft : Draft) (started : draft.started = s.draft.started)
    (held : BeginsKept program T log unit s) : BeginsKept program T log unit { s with draft } :=
  held.frame (fun _ inside => inside) (fun _ named => named) rfl rfl started

/-! ## The phases a closure runs -/

/-- A start fact of the closure's transitions or of the draft is one of the closure's start facts. -/
theorem starts_mem {s : State} {fact : StartedFact} (inside : fact ∈ blockFacts s.transitions ∨ fact ∈ s.draft.started) :
    fact ∈ Laws.State.starts s := by
  rw [Laws.State.starts]
  rcases inside with blocked | drafted
  · exact List.mem_append_left _ blocked
  · exact List.mem_append_right _ drafted

/-- The order of `element`'s start facts holds of a sublist. -/
theorem BeginsInOrder.sublist {facts fewer : List StartedFact} {processInstance : InstanceName} {element : ElementId}
    (ordered : BeginsInOrder facts processInstance element) (sub : fewer.Sublist facts) :
    BeginsInOrder fewer processInstance element :=
  List.Pairwise.sublist ((sub.filter _).map _) ordered

/-- A fact made last keeps `element`'s start facts in order when, if it is one of them, its activation was issued
after every earlier one's. -/
theorem MadeInOrder.append {facts : List StartedFact} {fact : StartedFact} {element : ElementId}
    (ordered : MadeInOrder log facts element)
    (above : Looping element fact → ∀ earlier ∈ facts, Looping element earlier →
      FreshBefore log earlier.occurrence.activation fact.occurrence.activation) :
    MadeInOrder log (facts ++ [fact]) element := by
  unfold MadeInOrder at ordered ⊢
  rw [List.filter_append, List.map_append]
  refine List.pairwise_append.mpr ⟨ordered, List.pairwise_map.mpr (List.Pairwise.sublist List.filter_sublist
    (List.pairwise_singleton _ _)), fun a aIn b bIn => ?_⟩
  obtain ⟨earlier, earlierIn, rfl⟩ := List.mem_map.mp aIn
  obtain ⟨last, lastIn, rfl⟩ := List.mem_map.mp bIn
  obtain ⟨earlierMember, earlierKept⟩ := List.mem_filter.mp earlierIn
  obtain ⟨lastMember, lastKept⟩ := List.mem_filter.mp lastIn
  rw [List.mem_singleton.mp lastMember] at lastKept ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Laws.State.ActivationRole.isElement_iff] at earlierKept lastKept
  exact above lastKept earlier earlierMember earlierKept

/-- A start fact of a transition the closure journals under `unit` is one of the transitions' before or the
transition's own. -/
theorem mem_blockFacts_insert {transitions : TreeMap UnitKey Transition compare} {key : UnitKey} {transition : Transition}
    {fact : StartedFact} (inside : fact ∈ blockFacts (transitions.insert key transition)) :
    fact ∈ blockFacts transitions ∨ fact ∈ transition.started := by
  obtain ⟨block, blockIn, factIn⟩ := List.mem_flatMap.mp inside
  rcases Laws.State.mem_values_insert blockIn with rfl | old
  · exact .inr factIn
  · exact .inl (List.mem_flatMap.mpr ⟨block, old, factIn⟩)

/-- Journalling the draft as the transition of the micro-step's unit keeps `BeginsKept` of the transitions that hold
it: the draft it empties holds no fact, and its facts join the snapshot's. -/
theorem BeginsKept.journal {program : Program} {s : State} (transition : Transition)
    (held : BeginsKept program T log unit s) (fresh : s.transitions[unit]? = none)
    (started : transition.started = s.draft.started := by exact rfl) :
    BeginsKept program (s.transitions.insert unit transition) log unit
      { s with transitions := s.transitions.insert unit transition, offerRounds := s.offerCounted unit, draft := {}, writes := [] } := fun apart =>
  have kept := held apart
  ⟨⟨kept.1.unbegun, fun element named => kept.1.occurs element named, rfl,
    fun element loop looped sync fact inside looping => by
      rcases List.mem_append.mp inside with blocked | drafted
      · rcases mem_blockFacts_insert blocked with old | new
        · exact kept.1.pending element loop looped sync fact
            (List.mem_append_left _ (by rw [← kept.1.transitions]; exact old)) looping
        · exact kept.1.pending element loop looped sync fact (List.mem_append_right _ (started ▸ new)) looping
      · simp at drafted,
    fun element loop looped async => by
      have bound := kept.1.released element loop looped async
      have moved : ((blockFacts (s.transitions.insert unit transition) ++ ([] : List StartedFact))).Perm
          (blockFacts T ++ s.draft.started) := by
        rw [List.append_nil, ← kept.1.transitions, ← started]
        exact ((Laws.State.values_insert_perm fresh).flatMap_right (·.started)).trans List.perm_append_comm
      unfold startedOf at bound ⊢
      rw [(moved.filter _).length_eq]
      exact bound,
    fun element loop looped async => kept.1.undeferred element loop looped async,
    fun _ _ _ => by simp [MadeInOrder], fun _ _ _ _ _ _ inside => by simp at inside⟩, kept.2.1,
    ⟨kept.2.2.running, fun other inside => by
      by_cases same : other = unit
      · exact .inl same
      · have old : s.transitions.contains other = true := by
          rw [← Std.ExtTreeMap.mem_iff_contains] at inside ⊢
          rcases Std.ExtTreeMap.mem_insert.mp inside with equal | old
          · exact absurd (Std.LawfulEqOrd.eq_of_compare equal).symm same
          · exact old
        exact kept.2.2.logged other (kept.1.transitions ▸ old)⟩⟩

/-- Moving a micro-step's batches under its unit key keeps `BeginsKept`: the queue views keep their signals. -/
theorem BeginsKept.queueBatch {program : Program} {s : State} (key : UnitKey)
    (grouped : Nat → Option UnitKey := fun _ => none) (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit (s.queueBatch key grouped) := by
  have signals := Laws.State.allSignals_queueBatch s key grouped
  have same := Laws.State.queueBatch_grouped_eq s key grouped
  exact held.fewer (t := s.queueBatch key grouped) (fun _ inside => by rw [same] at inside; exact inside)
    (fun _ named => pending_of_sublist (fun _ inside => signals.subset inside)
      (fun _ member => by rw [same] at member; exact member) named)
    (by rw [same]) (by rw [same]) (by rw [same]) (Laws.State.allSignals_queueBatch s key grouped)
    (Laws.State.allQueuedTokens_queueBatch s key grouped)

/-- Taking signals off the queue keeps `BeginsKept`. -/
theorem BeginsKept.dequeue {program : Program} {s : State} {signals : List Signal} (fewer : signals.Sublist s.batchSignals)
    (held : BeginsKept program T log unit s) : BeginsKept program T log unit { s with batchSignals := signals } :=
  held.fewer (t := { s with batchSignals := signals }) (fun _ inside => inside) (fun _ named =>
    pending_of_sublist (s := s) (t := { s with batchSignals := signals }) (fun _ inside =>
      (List.mem_append.mp inside).elim (List.mem_append_left _) fun batch => List.mem_append_right _ (fewer.subset batch))
    (fun _ member => member) named) rfl rfl rfl (Laws.State.Fewer.append (.refl _) (.of_sublist fewer)) (.refl _)

/-- Taking the closure's next signal off the queue keeps `BeginsKept`. -/
theorem BeginsKept.unqueue {program : Program} {s : State} (key : UnitKey) (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit { s with queuedSignals := s.queuedSignals.erase key } :=
  held.fewer (t := { s with queuedSignals := s.queuedSignals.erase key }) (fun _ inside => inside) (fun _ named =>
    pending_of_sublist (s := s) (t := { s with queuedSignals := s.queuedSignals.erase key }) (fun _ inside => by
      rcases List.mem_append.mp inside with keyed | batch
      · obtain ⟨key, found⟩ := Laws.State.mem_values.mp keyed
        exact List.mem_append_left _ (Laws.State.mem_values.mpr ⟨key, (Laws.State.getElem?_of_erase found).1⟩)
      · exact List.mem_append_right _ batch) (fun _ member => member) named) rfl rfl rfl
    (Laws.State.Fewer.append Laws.State.values_erase_fewer (.refl _)) (.refl _)

/-- Taking the closure's next token off the queue keeps `BeginsKept`. -/
theorem BeginsKept.untoken {program : Program} {s : State} (key : UnitKey) (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit (s.takeToken key) := by
  rw [Laws.State.takeToken_eq]
  exact held.fewer (fun _ inside => inside) (fun _ named => named) rfl rfl rfl (.refl _)
    (Laws.State.Fewer.append Laws.State.values_erase_fewer (.refl _))

/-- A start fact made last that is no start of `element` under the element role keeps the element's bound. -/
theorem released_append {s t : State} {element : ElementId} {fact : StartedFact}
    (started : t.draft.started = s.draft.started ++ [fact]) (other : ¬ Looping element fact)
    (queued : queuedInstances t element = queuedInstances s element)
    (bound : startedOf T s element + queuedInstances s element ≤ 1) : startedOf T t element + queuedInstances t element ≤ 1 := by
  unfold startedOf at bound ⊢
  rw [started, ← List.append_assoc, List.filter_append, List.length_append, queued]
  have none : ([fact].filter fun fact => fact.occurrence.element == element && fact.occurrence.role.isElement) = [] := by
    simp only [List.filter_cons, List.filter_nil]
    split
    · rename_i counted
      simp only [Bool.and_eq_true, beq_iff_eq, Laws.State.ActivationRole.isElement_iff] at counted
      exact absurd counted other
    · rfl
  rw [none, List.length_nil, Nat.add_zero]
  exact bound

/-- No start fact of `element` under the element role lies in a closure whose count of them is zero. -/
theorem startedOf_zero {s : State} {element : ElementId} (zero : startedOf T s element = 0) {fact : StartedFact}
    (inside : fact ∈ blockFacts T ++ s.draft.started) (looping : Looping element fact) : False := by
  unfold startedOf at zero
  have member : fact ∈ (blockFacts T ++ s.draft.started).filter
      (fun fact => fact.occurrence.element == element && fact.occurrence.role.isElement) :=
    List.mem_filter.mpr ⟨inside, by
      simp only [Bool.and_eq_true, beq_iff_eq, Laws.State.ActivationRole.isElement_iff]
      exact looping⟩
  rw [List.eq_nil_of_length_eq_zero zero] at member
  exact List.not_mem_nil member

/-- A queued instance begin of `element` taken off the queue leaves one fewer, and the start facts as they were. -/
theorem queuedInstances_dequeued {program : Program} {queue s : State} {request : BeginRequest} {element : ElementId}
    (dequeued : Laws.Step.Dequeued .free program queue request s) (counted : InstanceBegin element request = true) :
    queuedInstances s element + 1 = queuedInstances queue element ∧ s.draft.started = queue.draft.started := by
  rcases dequeued with ⟨u, picked, rfl⟩ | taken
  · refine ⟨?_, rfl⟩
    have moved : (Laws.Step.beginsOf (Laws.State.allSignals queue)).Perm
        (request :: Laws.Step.beginsOf (Laws.State.allSignals { queue with queuedSignals := queue.queuedSignals.erase u })) :=
      Laws.Step.beginsOf_perm (Laws.State.allSignals_pop picked.queued)
    have tokens : Laws.State.allQueuedTokens { queue with queuedSignals := queue.queuedSignals.erase u } =
        Laws.State.allQueuedTokens queue := rfl
    unfold queuedInstances
    rw [tokens, List.countP_append, List.countP_append, moved.countP_eq, List.countP_cons]
    simp only [counted, ite_true]
    omega
  · obtain ⟨u, found, rfl⟩ := taken.found
    refine ⟨?_, by rw [Laws.State.takeToken_eq]⟩
    have moved : (Laws.Step.deferredOf (Laws.State.allQueuedTokens queue)).Perm
        (request :: Laws.Step.deferredOf (Laws.State.allQueuedTokens (queue.takeToken u))) := by
      rw [Laws.State.takeToken_eq]
      exact Laws.Step.deferredOf_perm ((Laws.State.values_erase_perm found).append_right queue.batchTokens)
    have signals : Laws.State.allSignals (queue.takeToken u) = Laws.State.allSignals queue := by
      rw [Laws.State.takeToken_eq]
      rfl
    unfold queuedInstances
    rw [signals, List.countP_append, List.countP_append, moved.countP_eq, List.countP_cons]
    simp only [counted, ite_true]
    omega

/-- An instance begin of a held element (R-01) is taken off a queue that kept `BeginsKept`, which counted it: the
closure holds no start and no other queued instance begin of the element. -/
theorem released_taken {program : Program} {s : State} {request : BeginRequest} {element : ElementId}
    {loop : MultiInstance} (apart : IdsUnique program) (looped : LoopOf program element loop) (async : program.stagesInstances element = true)
    (counted : InstanceBegin element request = true)
    (origin : Laws.Step.BeginOrigin .free (fun program s => WellFormed program s ∧ BeginsKept program T log unit s)
      program s request) :
    startedOf T s element = 0 ∧ queuedInstances s element = 0 := by
  rcases origin with ⟨flows, -, -⟩ | ⟨queue, ⟨-, keptQueue⟩, dequeued, -⟩
  · obtain ⟨-, body, into⟩ := instanceBegin_iff.mp counted
    exact absurd (flows.symm.trans into) (Laws.Step.flow_ne_multiInstance body)
  · have bound := ((keptQueue apart).1).released element loop looped async
    obtain ⟨fewer, started⟩ := queuedInstances_dequeued dequeued counted
    have same : startedOf T s element = startedOf T queue element := by
      unfold startedOf
      rw [started]
    omega

/-- A begin numbered under the element role at a looping element continues into an instance's body. -/
theorem instance_of_roled {program : Program} {request : BeginRequest} {loop : MultiInstance}
    (looped : LoopOf program request.element loop) (roled : Step.roleOf program request = .element) :
    ∃ body, request.continuation = .multiInstance body := by
  by_cases into : ∃ body, request.continuation = .multiInstance body
  · exact into
  · have looping : (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true := by
      unfold LoopOf at looped
      simp only [looped, Option.isSome_some]
    rw [roleOf_other (fun body same => into ⟨body, same⟩) looping] at roled
    simpa using congrArg ActivationRole.isElement roled

/-- Beginning an admitted request keeps `BeginsKept`. A start of a looping element under the element role begins an
instance of the request's element: a held element's (R-01) is the release of its staged instance (`Laws.State.NamedFits`)
or a fresh instance begin, taken off a queue that counted it, so the closure holds no other start of it
(`released_taken`); any other is fresh, its activation the running unit's next issue, after every issue a start fact of
the input carries, which is the running unit's at a lower index or one of a unit that ran (`ranBefore_issued`). -/
theorem BeginsKept.begin {program other : Program} {s : State} {request : BeginRequest} (formed : WellFormed other s)
    (admitted : Laws.Step.Admitted s request) (role : ActivationRole) (sourceType : String)
    (instanced : ∀ loop, LoopOf program request.element loop → role = .element →
      ∃ body, request.continuation = .multiInstance body)
    (origin : Laws.Step.BeginOrigin .free (fun program s => WellFormed program s ∧ BeginsKept program T log unit s)
      program s request)
    (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit (s.beginOccurrence request role sourceType).1 := by
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  intro apart
  obtain ⟨kept, issuing, frame⟩ := held apart
  have framed : LogFrame log s.issuing s.transitions := by rw [issuing, kept.transitions]; exact frame
  have instanceOf : ∀ (fact : StartedFact) element loop, LoopOf program element loop →
      fact.occurrence = Laws.State.key (s.beginOccurrence request role sourceType).1
        (s.beginOccurrence request role sourceType).2 → Looping element fact →
      InstanceBegin element request = true ∧ (program.stagesInstances element = false →
        (∃ unit index, fact.occurrence.activation = .fresh unit index) ∧ ∀ earlier ∈ Laws.State.starts s,
          (∃ unit index, earlier.occurrence.activation = .fresh unit index) →
          FreshBefore log earlier.occurrence.activation fact.occurrence.activation) := by
    intro fact element loop looped named ⟨elementNamed, roledFact⟩
    rw [named] at elementNamed roledFact ⊢
    simp only [Laws.State.key] at elementNamed roledFact ⊢
    have reservedFits : ∀ reserved : Occurrence, reserved ∈ s.occurrences → request.reserved = some reserved.id →
        reserved.element = element → reserved.role = .element →
        InstanceBegin element request = true ∧ program.stagesInstances element = true := by
      intro reserved member named' elementOf roleOf
      have inNames : reserved.id ∈ Laws.State.names request := by simp [Laws.State.names, named']
      have unbegun := ((admitted.2.1 reserved.id inNames).1.2 reserved member rfl).1
      rcases kept.unbegun reserved member unbegun roleOf with ⟨staged, async⟩ | unlooped
      · obtain ⟨-, sameElement, continues⟩ := admitted.2.2.2.2 reserved.id inNames reserved member rfl staged
        obtain ⟨-, body, into⟩ := staged
        exact ⟨instanceBegin_iff.mpr ⟨sameElement.trans elementOf, body, continues.trans into⟩,
          elementOf ▸ async⟩
      · exact absurd (elementOf ▸ looped) (unlooped loop)
    rcases begins.source with ⟨reserved, reservation⟩ | ⟨reserved, reservation⟩ | issued
    · obtain ⟨counted, async⟩ := reservedFits reserved reservation.member reservation.named
        (reservation.element ▸ elementNamed) (reservation.role ▸ roledFact)
      exact ⟨counted, fun sync => by rw [async] at sync; cases sync⟩
    · obtain ⟨counted, async⟩ := reservedFits reserved reservation.member reservation.named
        (reservation.element ▸ elementNamed) (reservation.role ▸ roledFact)
      exact ⟨counted, fun sync => by rw [async] at sync; cases sync⟩
    · have requestElement : request.element = element := issued.element.symm.trans elementNamed
      obtain ⟨body, continues⟩ := instanced _ (requestElement ▸ looped) (by rw [← issued.roled]; exact roledFact)
      refine ⟨instanceBegin_iff.mpr ⟨requestElement, body, continues⟩, fun _ => ?_⟩
      obtain ⟨index, above, pending⟩ := issued.activated.pending
      rw [pending]
      refine ⟨⟨_, _, rfl⟩, fun earlier earlierIn ⟨u, k, at_⟩ => ⟨⟨u, k, at_⟩, ⟨_, _, rfl⟩, ?_⟩⟩
      have counted := formed.counted earlier earlierIn
      unfold Laws.State.Counted at counted
      rw [at_] at counted ⊢
      exact ranBefore_issued formed framed counted above
  obtain ⟨newFact, startedNew, named⟩ : ∃ fact, (s.beginOccurrence request role sourceType).1.draft.started =
      s.draft.started ++ [fact] ∧ fact.occurrence = Laws.State.key (s.beginOccurrence request role sourceType).1
        (s.beginOccurrence request role sourceType).2 := ⟨_, begins.started, rfl⟩
  have queued : ∀ element, queuedInstances (s.beginOccurrence request role sourceType).1 element =
      queuedInstances s element := fun _ => by
    unfold queuedInstances
    rw [begins.signals, begins.tokens]
  refine ⟨⟨fun o inside unbegun => ?_, fun element named => kept.occurs element
    (pending_kept begins.queues (congrArg (·.compensation.runs) begins.slots) named),
    begins.transitions.trans kept.transitions, fun element loop looped sync fact inside looping => ?_,
    fun element loop looped async => ?_, fun element loop looped async => ?_,
    fun element loop looped => ?_, fun element loop looped => ?_⟩, begins.issuing.trans issuing, frame⟩
  · rcases begins.mem_occurrences inside with old | new
    · exact kept.unbegun o old unbegun
    · rw [new, begins.isBegun] at unbegun
      cases unbegun
  · rw [startedNew] at inside
    rcases List.mem_append.mp inside with blocked | drafted
    · exact kept.pending element loop looped sync fact (List.mem_append_left _ blocked) looping
    · rcases List.mem_append.mp drafted with old | new
      · exact kept.pending element loop looped sync fact (List.mem_append_right _ old) looping
      · rw [List.mem_singleton.mp new] at looping ⊢
        exact ((instanceOf _ element loop looped named looping).2 sync).1
  · by_cases looping : Looping element newFact
    · obtain ⟨zero, none⟩ := released_taken apart looped async (instanceOf _ element loop looped named looping).1 origin
      have one := List.length_filter_le
        (fun fact : StartedFact => fact.occurrence.element == element && fact.occurrence.role.isElement) [newFact]
      unfold startedOf at zero ⊢
      rw [queued, none, startedNew, ← List.append_assoc, List.filter_append, List.length_append]
      simp only [List.length_singleton] at one
      omega
    · exact released_append startedNew looping (queued element) (kept.released element loop looped async)
  · rw [begins.tokens]
    exact kept.undeferred element loop looped async
  · rw [startedNew]
    exact MadeInOrder.append (kept.ordered element loop looped) fun looping earlier earlierIn earlierLooping => by
      cases sync : program.stagesInstances element
      · exact ((instanceOf _ element loop looped named looping).2 sync).2 earlier (starts_mem (.inr earlierIn))
          (kept.pending element loop looped sync earlier (List.mem_append_right _ earlierIn) earlierLooping)
      · exact (startedOf_zero (released_taken apart looped sync (instanceOf _ element loop looped named looping).1
          origin).1 (List.mem_append_right _ earlierIn) earlierLooping).elim
  · rw [startedNew]
    intro first firstIn second secondIn firstLooping secondLooping
    rcases List.mem_append.mp secondIn with old | new
    · exact kept.above element loop looped first firstIn second old firstLooping secondLooping
    · rw [List.mem_singleton.mp new] at secondLooping ⊢
      cases sync : program.stagesInstances element
      · exact ((instanceOf _ element loop looped named secondLooping).2 sync).2 first
          (starts_mem (.inl (by rw [kept.transitions]; exact firstIn)))
          (kept.pending element loop looped sync first (List.mem_append_left _ firstIn) firstLooping)
      · exact (startedOf_zero (released_taken apart looped sync (instanceOf _ element loop looped named secondLooping).1
          origin).1 (List.mem_append_left _ firstIn) firstLooping).elim

/-! ## The completion pipeline's own phases -/

/-- Starting a reservation that is no staged instance (R-01) where it stands and closing its items keeps `BeginsKept`:
the reservation is of an element that does not loop, so its start fact is none of a looping element's. -/
theorem BeginsKept.startReserved {program : Program} {s : State} {occurrence : Occurrence} (sourceType : String)
    (member : occurrence ∈ s.occurrences) (unstaged : ¬ Laws.State.StagedInstance occurrence)
    (held : BeginsKept program T log unit s) :
    BeginsKept program T log unit ((s.startReserved occurrence sourceType).1.closeOwnItems occurrence.id) := by
  rw [Laws.State.closeOwnItems_def]
  cases begun : occurrence.begun
  · have starts := Laws.State.startReserved_starts s sourceType begun
    intro apart
    obtain ⟨kept, issuing, frame⟩ := held apart
    have unlooping : ∀ element loop, LoopOf program element loop → ∀ fact,
        fact.occurrence = Laws.State.key (s.startReserved occurrence sourceType).1 { occurrence with begun := true } →
        Looping element fact → False := fun element loop looped fact named looping => by
      have elementNamed := looping.1
      rw [named] at elementNamed
      simp only [Laws.State.key] at elementNamed
      have roled := looping.2
      rw [named] at roled
      simp only [Laws.State.key] at roled
      exact absurd (elementNamed ▸ looped)
        ((kept.unbegun occurrence member begun roled).resolve_left (fun staged => unstaged staged.1) loop)
    refine ⟨⟨fun o inside unbegun => ?_, fun element named => kept.occurs element
      (pending_kept starts.queues (congrArg (·.compensation.runs) starts.slots) named),
      starts.transitions.trans kept.transitions, fun element loop looped sync fact inside looping => ?_,
      fun element loop looped async => ?_, fun element loop looped async => ?_,
      fun element loop looped => ?_, fun element loop looped => ?_⟩, starts.issuing.trans issuing, frame⟩
    · rcases starts.mem_occurrences inside with oldIn | made
      · exact kept.unbegun o oldIn unbegun
      · rw [made] at unbegun
        cases unbegun
    · rw [starts.started] at inside
      rcases List.mem_append.mp inside with blocked | drafted
      · exact kept.pending element loop looped sync fact (List.mem_append_left _ blocked) looping
      · rcases List.mem_append.mp drafted with old | new
        · exact kept.pending element loop looped sync fact (List.mem_append_right _ old) looping
        · exact (unlooping element loop looped fact (by rw [List.mem_singleton.mp new]; rfl) looping).elim
    · exact released_append starts.started (unlooping element loop looped _ rfl)
        (by unfold queuedInstances; rw [← starts.signals, ← starts.tokens]; rfl) (kept.released element loop looped async)
    · have tokens : Laws.State.allQueuedTokens ((s.startReserved occurrence sourceType).1.closeOwnItems occurrence.id) =
          Laws.State.allQueuedTokens s := by rw [← starts.tokens, Laws.State.closeOwnItems_def]; rfl
      rw [Laws.State.closeOwnItems_def] at tokens
      rw [tokens]
      exact kept.undeferred element loop looped async
    · rw [starts.started]
      exact MadeInOrder.append (kept.ordered element loop looped) fun looping =>
        (unlooping element loop looped _ rfl looping).elim
    · rw [starts.started]
      intro first firstIn second secondIn firstLooping secondLooping
      rcases List.mem_append.mp secondIn with old | new
      · exact kept.above element loop looped first firstIn second old firstLooping secondLooping
      · exact (unlooping element loop looped second (by rw [List.mem_singleton.mp new]; rfl) secondLooping).elim
  · rw [Laws.State.startReserved_begun s sourceType begun]
    exact held.frame (fun _ inside => inside) (fun _ named => named) rfl rfl rfl

/-- Journalling an end keeps `BeginsKept`. -/
theorem BeginsKept.recordEnd {program : Program} {s : State} (key : OccurrenceKey) (terminal : Terminal)
    (held : BeginsKept program T log unit s) : BeginsKept program T log unit (s.recordEnd key terminal) := by
  rw [Laws.State.recordEnd_eq]
  exact held.draft _ rfl

/-! ## Subscriptions' reservations and queued occurrences -/

/-- A reservation `OccursAlongside.reserve` admits is, under the element role, of a reservable element, which does not
loop, or a held element's staged instance (R-01). -/
theorem reserve_fits {program : Program} {s : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {role : ActivationRole} {continuation : Continuation} (apart : IdsUnique program)
    (on : Proofs.Frame.ReservationAdmitted program s element scope role continuation) :
    role = .element →
      ((∃ body, continuation = .multiInstance body) ∧ program.stagesInstances element = true) ∨
        ∀ loop, ¬ LoopOf program element loop := fun roled => by
  rcases on with ⟨-, -, reservable⟩ | ⟨job, -⟩ | ⟨-, ⟨body, into, -⟩, async, -⟩
  · exact .inr (reservable_unlooped apart reservable)
  · exact absurd (job.symm.trans roled) nofun
  · exact .inl ⟨⟨body, into⟩, async⟩

/-- A reservation or queued occurrence a subscription makes names a reservable element, a boundary's identifier or one
pending in a state that kept the relation, none of which loops under a program whose identifiers are unique. -/
theorem beginsKept_occursAlongside (program : Program) (T : TreeMap UnitKey Transition compare) (log : RunLog)
    (unit : UnitKey) :
    OccursAlongside program (BeginsKept program T log unit) where
  reserve s _ scope role continuation _ _ on _ held := held.reserve (fun apart => reserve_fits apart on) scope
  occur s element scope leave writes rule _ named _ held := held.signal _ fun apart other inside => by
    rw [List.mem_singleton.mp inside]
    exact named.elim (boundaryOf_unlooped apart) (PendingIn.unlooped fun _ kept => (kept apart).1.occurs)
  compensate s scope activity trigger leave element at_ resumed named _ _ held := held.signal _ fun apart other inside => by
    rw [List.mem_singleton.mp inside]
    exact named.elim (boundaryOf_unlooped apart) (PendingIn.unlooped fun _ kept => (kept apart).1.occurs)
  throwCompensate s _ _ _ _ _ _ _ _ _ held := held.signal _ fun _ _ inside => absurd inside List.not_mem_nil
  raise s _ _ _ _ held := held.signal _ fun _ _ inside => absurd inside List.not_mem_nil
  enterCalled _ call variables definition businessKey formed _ _ _ _ _ held :=
    held.enterCalled program call variables definition businessKey


/-! ## The frame records -/

/-- The state operations the hooks apply keep `BeginsKept`. -/
theorem beginsKept_alongside (program : Program) (T : TreeMap UnitKey Transition compare) (log : RunLog)
    (unit : UnitKey) :
    Alongside program (BeginsKept program T log unit) where
  frame _ _ moved held := held.frame (fun _ inside => moved.occurrences ▸ inside) moved.pending moved.transitions
    moved.issuing moved.started (fun _ => Nat.le_of_eq (by unfold queuedInstances; rw [(unmoved_begins moved).1,
      (unmoved_begins moved).2])) (fun _ => Nat.le_of_eq (by rw [(unmoved_begins moved).2]))
  emit s occurrence flows _ _ _ held := by
    have tokens : Laws.Step.deferredOf (Laws.State.allQueuedTokens (s.emit flows occurrence.scope)) =
        Laws.Step.deferredOf (Laws.State.allQueuedTokens s) := by
      rw [Laws.State.emit_eq, ← List.append_nil (Laws.Step.deferredOf (Laws.State.allQueuedTokens s)),
        ← Laws.Step.deferredOf_flows flows occurrence.scope, ← Laws.Step.deferredOf_append, ← Laws.State.allQueuedTokens_append]
      rfl
    have signals : Laws.State.allSignals (s.emit flows occurrence.scope) = Laws.State.allSignals s := by
      rw [Laws.State.emit_eq]
      rfl
    exact held.frame (fun _ inside => by rw [Laws.State.emit_eq] at inside; exact inside)
      (fun _ named => by rw [Laws.State.emit_eq] at named; exact named) (by rw [Laws.State.emit_eq])
      (by rw [Laws.State.emit_eq]) (by rw [Laws.State.emit_eq])
      (fun _ => Nat.le_of_eq (by unfold queuedInstances; rw [signals, tokens])) (fun _ => Nat.le_of_eq (by rw [tokens]))
  complete _ _ _ _ _ _ held := held.signal _ fun _ _ inside => absurd inside List.not_mem_nil
  park _ _ _ _ held := by rw [Laws.State.park_eq]; exact held.frame (fun _ inside => inside) (fun _ named => named) rfl rfl rfl
  arm _ _ _ _ _ _ held := held.signal _ fun _ _ inside => absurd inside List.not_mem_nil
  armGateway _ _ _ _ _ _ _ held := held.signal _ fun _ _ inside => absurd inside List.not_mem_nil
  raise _ _ _ _ _ _ held := held.signal _ fun _ _ inside => absurd inside List.not_mem_nil
  signalBegin _ request _ fits _ held := held.signalBegin request fits
  enterScope _ element parent locals owner _ _ _ held := held.enterScope element parent locals owner
  reserve _ _ scope _ _ pending _ held :=
    held.reserve (fun apart _ => .inr (PendingIn.unlooped (fun _ kept => (kept apart).1.occurs) pending)) scope
  leaveScope le _ _ formed present _ held := held.leaveScope le formed present
  clearInside le _ _ keep formed present _ held := held.clearInside le formed present keep
  disarm _ host _ held := held.disarm host
  setVariable _ target name value _ held := held.setVariable target name value
  removeVariable _ target name _ held := held.removeVariable target name
  instanceBegin _ request _ unheld _ held := held.instanceBegin request unheld
  defer _ requests _ unheld _ held := held.defer requests unheld
  leaveInstance le _ _ _ formed _ _ present held := held.leaveScope le formed present
  runs _ runs marks _ _ held := held.runs runs marks

/-- Storing compensation runs that resume only by pending reservations keeps `BeginsKept`. -/
theorem beginsKept_stores (program : Program) (T : TreeMap UnitKey Transition compare) (log : RunLog)
    (unit : UnitKey) :
    StoresAlongside program (BeginsKept program T log unit) :=
  { (beginsKept_alongside program T log unit).toFrameAlongside with
    storeRuns := fun _ compensation _ _ resumes _ held _ _ => held.storeRuns compensation resumes }

/-- The phases a micro-step's body runs keep `BeginsKept` of a snapshot of the transitions, which they journal nothing
to; cancelling is `FrameAlongside.cancelOccurrence`. -/
theorem beginsKept_bodyAlongside (program : Program) (T : TreeMap UnitKey Transition compare) (log : RunLog)
    (unit : UnitKey) :
    BodyAlongside program (BeginsKept program T log unit) where
  toFrameAlongside := (beginsKept_alongside program T log unit).toFrameAlongside
  dequeue _ _ _ fewer held := held.dequeue fewer
  unqueue _ unit _ held := held.unqueue unit
  untoken _ unit _ _ held := held.untoken unit
  begin _ _ role sourceType formed _ admitted roled origin held := held.begin formed admitted role sourceType
    (fun _ looped element => instance_of_roled looped (roled.symm.trans element)) origin
  cancel le _ _ formed held := (beginsKept_alongside program T log unit).toFrameAlongside.cancelOccurrence le
    (fun _ id _ _ kept => kept.withoutRecord id) (fun _ _ _ kept => kept.draft _ rfl) formed held

/-- The completion pipeline's own phases keep `BeginsKept` where they keep `WellFormed`. -/
theorem beginsKept_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) (T : TreeMap UnitKey Transition compare)
    (log : RunLog) (unit : UnitKey) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ BeginsKept program T log unit s where
  startReserved _ _ occurrence sourceType holds member completable :=
    ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member completable,
      holds.2.startReserved sourceType member completable.2⟩
  removeOccurrence program le _ occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (beginsKept_alongside program T log unit).toFrameAlongside.removeOccurrence le
      (fun _ id _ _ kept => kept.withoutRecord id) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, holds.2.recordEnd key terminal⟩

end Kernel.Proofs.MultiInstance
