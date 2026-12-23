module

public import Kernel.Proofs.Frame.Alongside
public import Kernel.Laws.State.Writes

/-! # Proofs: frame records derived from read and write sets

A property carried beside `Laws.State.WellFormed` states once which clauses of `Unmoved` it reads (`Transfers`); a
clause is a view over State's parts (`Clause.parts`). Each state operation of `FrameAlongside` declares once which parts
it writes (`Laws.State.Writes`), and its clause frame follows (`KeptBut.ofOutside`): it writes the clauses over a written
part (`Clause.written`), but for the relational clauses whose relation it is shown to keep. Where the property's reads
and the operation's written clauses are apart, the property's field for that operation follows (`Transfers.across`), so
`FrameAlongside.derive` asks a property only for the operations that write what it reads (`Fill.given`); the others it
derives (`Fill.derived`), its disjointness decided at the instance. A new operation then costs its part write set, the
relations it keeps, and the fills of the properties that read what it writes; a new property costs its read set and
the fills of the operations that write what it reads.
-/

@[expose] public section

namespace Kernel.Proofs.Frame

open Kernel
open Kernel.Laws.State (WellFormed scopeIds)

open Kernel.Laws.State (Part KeptOutside)

/-- The parts of the state a clause reads (`Laws.State.Part`): it holds between states that agree on them
(`Clause.holds_of_agree`). A clause is a view of its parts, never a part of its own, so the frame and the footprints
name one description of the state. -/
def Clause.parts : Clause → List Part
  | .scopeMap => [.scopeMap] | .scopeOrdinals => [.scopeOrdinals] | .occurrences => [.occurrenceMap]
  | .occurrenceOrdinals => [.occurrenceOrdinals] | .itemOrdinals => [.itemOrdinals] | .table => [.issued]
  | .nextOrder => [.nextOrder] | .activations => [.activations] | .journal => [.journal] | .transitions => [.transitions]
  | .issuing => [.issuing] | .started => [.draft] | .ended => [.draft] | .instanceId => [.instanceId]
  | .multiInstances => [.multiInstanceMap] | .compensation => [.compensation] | .begins => [.batchSignals]
  | .triggers => [.queuedSignals, .batchSignals] | .resumes => [.queuedSignals, .batchSignals]
  | .deferred => [.batchTokens] | .queuedSignals => [.queuedSignals] | .queuedTokens => [.queuedTokens]
  | .outboxes => [.outboxes] | .pending => [.queuedSignals, .batchSignals, .compensation] | .instances => [.instances]
  | .unbegun => [.queuedTokens, .batchTokens] | .parked => [.parkedMap] | .placings => [.queuedSignals, .batchSignals]
  | .idle => [.busyCount, .idled] | .parkedStep => [.parkedMap, .parkedBy]
  | .reachStep => [.reachIn, .occurrenceMap, .reporting, .compensation] | .held => [.heldMap]

/-- A clause holds between states that agree on its parts. -/
theorem Clause.holds_of_agree {s t : State} : ∀ c : Clause, (∀ p ∈ c.parts, p.Agree s t) → c.Holds s t := by
  intro c agree
  have a : ∀ p ∈ c.parts, p.Agree s t := agree
  cases c <;> simp only [Clause.parts, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at a <;>
    dsimp only [Clause.Holds, Part.Agree] at a ⊢
  case occurrences => rw [Laws.State.occurrences_eq, Laws.State.occurrences_eq, a]
  case table => exact .of_eq a
  case started => rw [a]
  case ended => rw [a]
  case multiInstances => rw [FeatureSlots.multiInstances, FeatureSlots.multiInstances, a]
  case begins => rw [a]
  case triggers => rw [Laws.State.allSignals, Laws.State.allSignals, a.1, a.2]
  case resumes => rw [Laws.State.allSignals, Laws.State.allSignals, a.1, a.2]
  case deferred => rw [a]
  case pending =>
    exact fun _ pending => by
      unfold Laws.Step.OccurPending Laws.State.allSignals at pending ⊢
      rwa [a.1, a.2.1, a.2.2] at pending
  case unbegun => exact fun _ inside _ => by unfold Laws.State.allQueuedTokens at inside ⊢; rwa [a.1, a.2] at inside
  case parked => exact fun _ inside => by rwa [FeatureSlots.parked, a] at inside
  case placings => exact fun _ member _ => by unfold Laws.State.allSignals at member ⊢; rwa [a.1, a.2] at member
  case idle => exact .same a.1 a.2
  case parkedStep => exact .same a.1 a.2
  case reachStep => exact .same a.1 a.2.1 a.2.2.1 (by rw [a.2.2.2])
  case held => exact fun _ inside => .inl (by rwa [FeatureSlots.held, a] at inside)
  all_goals first | exact a | skip

/-- `t` agrees with `s` on every clause of `reads`. -/
def AgreeOn (reads : List Clause) (s t : State) : Prop := ∀ c ∈ reads, c.Holds s t

/-- `rel` reads only the clauses `reads`: it holds of every state that agrees on them with one it holds of. -/
def Transfers (reads : List Clause) (rel : State → Prop) : Prop := ∀ s t, AgreeOn reads s t → rel s → rel t

/-- `t` agrees with `s` on every clause outside `writes`. -/
def KeptBut (writes : List Clause) (s t : State) : Prop := ∀ c, c ∉ writes → c.Holds s t

/-- A property is kept by an operation that writes none of the clauses it reads. -/
theorem Transfers.across {reads writes : List Clause} {rel : State → Prop} {s t : State} (transfer : Transfers reads rel)
    (keeps : KeptBut writes s t) (apart : ∀ c ∈ reads, c ∉ writes) (kept : rel s) : rel t :=
  transfer s t (fun c inside => keeps c (apart c inside)) kept

/-- A property is kept by an update of nothing it may read. -/
theorem Transfers.unmoved {reads : List Clause} {rel : State → Prop} {s t : State} (transfer : Transfers reads rel)
    (moved : Unmoved s t) (kept : rel s) : rel t :=
  transfer s t (fun c _ => moved c) kept

/-- Closes a clause an operation's equation leaves untouched, by its relation's reflexive form. -/
syntax "keeps_rfl" : tactic
macro_rules
  | `(tactic| keeps_rfl) => `(tactic| first | exact rfl | exact fun _ held => held | exact fun _ _ held => held | exact fun _ held _ => held | exact .same rfl rfl | exact .same rfl rfl rfl | exact fun _ inside => .inl inside)

/-- Every clause, for `Clause.written`; a clause missing here fails `Clause.mem_all`. -/
def Clause.all : List Clause :=
  [.scopeMap, .scopeOrdinals, .occurrences, .occurrenceOrdinals, .itemOrdinals, .table, .nextOrder, .activations,
    .journal, .transitions, .issuing, .started, .ended, .instanceId, .multiInstances, .compensation, .begins, .triggers,
    .resumes, .deferred, .queuedSignals, .queuedTokens, .outboxes, .pending, .instances, .unbegun, .parked, .placings,
    .idle, .parkedStep, .reachStep, .held]

theorem Clause.mem_all : ∀ c : Clause, c ∈ Clause.all := by
  intro c; cases c <;> simp [Clause.all]

/-- A clause that is not the equality of its parts but a relation or a view over them (a growth, a filtered list, an
index's report), which an operation writing one of its parts may still keep. -/
def Clause.relational : Clause → Bool
  | .table | .started | .ended | .occurrences | .multiInstances | .begins | .triggers | .resumes | .deferred | .pending
  | .unbegun | .parked | .placings | .idle | .parkedStep | .reachStep | .held => true
  | _ => false

/-- The clauses a change writing the parts `writes` may write: those over a written part, but the relational ones of
`kept`, whose relations the change is shown to keep (`KeptBut.ofOutside`). -/
def Clause.written (writes : List Part) (kept : List Clause) : List Clause :=
  Clause.all.filter fun c => c.parts.any (· ∈ writes) && !(kept.contains c && c.relational)

/-- An operation's clause frame from its part write set: it keeps every clause over parts it does not write, and the
relational clauses of `kept` by `fine`. -/
theorem KeptBut.ofOutside {writes : List Part} {kept : List Clause} {s t : State} (outside : KeptOutside writes s t)
    (fine : ∀ c ∈ kept, c.Holds s t) : KeptBut (Clause.written writes kept) s t := by
  intro c out
  cases excused : (kept.contains c && c.relational)
  · cases meets : c.parts.any (· ∈ writes)
    · exact c.holds_of_agree fun p inside => outside p fun written => by
        have := List.any_eq_false.mp meets p inside
        simp_all
    · exact absurd (List.mem_filter.mpr ⟨Clause.mem_all c, by simp only [meets, excused]; rfl⟩) out
  · exact fine c (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp excused).1)

/-- Marking an occurrence whose end listeners raised moves no clause: none reads `State.endRaised`. -/
theorem markEndRaised_unmoved (s : State) (id : OccurrenceId) : Unmoved s (s.markEndRaised id) := fun c =>
  KeptBut.ofOutside (kept := []) (Laws.State.markEndRaised_keptOutside s id) (fun _ none => nomatch none) c
    (by rw [show Clause.written [.endRaised] [] = [] by rfl]; exact List.not_mem_nil)

/-- Marking the micro-step's writes offered (`Kernel.State.raiseCarrying`) moves no clause: none reads
`Draft.offered`. -/
theorem offered_unmoved (s : State) (count : Nat) : Unmoved s { s with draft := { s.draft with offered := count } } :=
  fun c => by cases c <;> first | keeps_rfl | exact .of_eq rfl

/-- A read set is apart from a change's written clauses, decided over the clauses read rather than over every clause
(`Clause.written` filters all of them, which the kernel would evaluate for each field of each record). -/
theorem Clause.apart {reads kept : List Clause} {writes : List Part}
    (unwritten : (reads.all fun c => !(c.parts.any (· ∈ writes) && !(kept.contains c && c.relational))) = true) :
    ∀ c ∈ reads, c ∉ Clause.written writes kept := fun c inside written => by
  have := List.all_eq_true.mp unwritten c inside
  rw [(List.mem_filter.mp written).2] at this
  cases this

/-! ## Write sets -/

namespace WriteSet

def emit : List Clause := Clause.written Laws.State.Writes.emit [.deferred, .idle, .reachStep]
/-- A completion's or a raise's queuing, whose begins, triggers, resumes and pending reservations it adds none of. -/
def signal : List Clause := Clause.written Laws.State.Writes.signal [.begins, .triggers, .resumes, .pending]
/-- A begin's queuing, which places no work and queues no trigger, resume or reservation. -/
def signalBegin : List Clause := Clause.written Laws.State.Writes.signal [.triggers, .resumes, .pending, .placings]
def park : List Clause := Clause.written Laws.State.Writes.park [.parkedStep, .idle, .reachStep]
def enterScope : List Clause := Clause.written Laws.State.Writes.enterScope [.table, .idle, .reachStep]
def reserve : List Clause := Clause.written Laws.State.Writes.reserve [.table, .reachStep]
def leaveScope : List Clause := Clause.written Laws.State.Writes.leaveScope [.started]
def clearInside : List Clause := Clause.written Laws.State.Writes.clearInside [.started]
def disarm : List Clause := Clause.written Laws.State.Writes.disarm [.idle, .reachStep]
def setVariable : List Clause := Clause.written Laws.State.Writes.setVariable []
def removeVariable : List Clause :=
  Clause.written Laws.State.Writes.removeVariable [.triggers, .resumes, .placings, .pending]

end WriteSet

/-! ## What each operation keeps -/

/-! ## The parked arrivals and the reach index -/

open Kernel.Laws.State (ParkedStep ReachStep)

/-- A writer that keeps the slots keeps the parked arrivals and their reports. -/
theorem parkedStep_slots {s t : State} (slots : t.slots = s.slots) : ParkedStep s t :=
  .same (by rw [slots]) (by rw [slots])

/-- Parking reports the arrival it parks and the one it replaces. -/
theorem park_parkedStep (s : State) (waiting : Parked) : ParkedStep s (s.park waiting) := by
  rw [Laws.State.park_eq]
  refine .report (listed := waiting :: (s.slots.parkedMap[waiting.occurrence]?).toList.map fun flow =>
    { occurrence := waiting.occurrence, flow }) rfl fun w => ?_
  by_cases same : w.occurrence = waiting.occurrence
  · by_cases flow : w.flow = waiting.flow
    · exact .inr (by cases w; cases waiting; simp_all)
    · cases old : s.slots.parkedMap[waiting.occurrence]? with
      | none =>
        refine .inl ⟨fun member => ?_, fun member => ?_⟩
        · rw [FeatureSlots.parked, Laws.State.mem_parkedList_insert] at member
          rcases member with rfl | ⟨_, apart⟩
          · exact absurd rfl flow
          · exact absurd same apart
        · rw [FeatureSlots.parked, Laws.State.mem_parkedList, same, old] at member
          cases member
      | some replaced =>
        by_cases was : w.flow = replaced
        · exact .inr (List.mem_cons_of_mem _ (by cases w; simp_all))
        · refine .inl ⟨fun member => ?_, fun member => ?_⟩
          · rw [FeatureSlots.parked, Laws.State.mem_parkedList_insert] at member
            rcases member with rfl | ⟨_, apart⟩
            · exact absurd rfl flow
            · exact absurd same apart
          · rw [FeatureSlots.parked, Laws.State.mem_parkedList, same, old] at member
            exact absurd (Option.some.inj member) (Ne.symm was)
  · refine .inl ⟨fun member => ?_, fun member => ?_⟩
    · rw [FeatureSlots.parked, Laws.State.mem_parkedList_insert] at member
      rcases member with rfl | ⟨old, _⟩
      · exact absurd rfl same
      · exact old
    · rw [FeatureSlots.parked, Laws.State.mem_parkedList_insert]
      exact .inr ⟨member, same⟩

/-- A reservation reports the record it inserts. -/
theorem reserve_reachStep (s : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element)
    (continuation : Continuation := .flow) (released : Option FlowSource := none) : ReachStep s (s.reserve element scope role continuation released).1 :=
  have kept := Laws.State.reserve_reserves s element scope role continuation released
  .records kept.reachIndex (fun _ outside => by rw [kept.occurrenceMap]; exact Laws.State.insertIfNew_getElem?_other _ _ outside)
    kept.reporting (congrArg (·.compensation.resumes) kept.slots)

/-- Discharges the clauses outside an override list, leaving the kept ones as goals. -/
syntax "kept_cases" : tactic
macro_rules
  | `(tactic| kept_cases) => `(tactic| (intro c inside; cases c <;> (try (simp at inside; done)) <;> dsimp only [Clause.Holds]))

/-- Queuing a signal keeps the relations of `kept` whose views of it are empty. -/
theorem signal_keptBut (s : State) (signal : Signal) {kept : List Clause}
    (begins : Clause.begins ∈ kept → Laws.Step.beginsOf [signal] = [] := by
      first | exact fun _ => rfl | exact fun inside => absurd inside (by decide +kernel))
    (occurs : Clause.pending ∈ kept → Laws.Step.occursOf [signal] = [] := by
      first | exact fun _ => rfl | exact fun inside => absurd inside (by decide +kernel))
    (triggers : Clause.triggers ∈ kept → Laws.Step.triggersOf [signal] = [] := by
      first | exact fun _ => rfl | exact fun inside => absurd inside (by decide +kernel))
    (resumes : Clause.resumes ∈ kept → Laws.Step.resumesOf [signal] = [] := by
      first | exact fun _ => rfl | exact fun inside => absurd inside (by decide +kernel))
    (placing : Clause.placings ∈ kept → Laws.Step.placing signal = false := by
      first | exact fun _ => rfl | exact fun inside => absurd inside (by decide +kernel)) :
    KeptBut (Clause.written Laws.State.Writes.signal kept) s (s.signal signal) :=
  KeptBut.ofOutside (Laws.State.signal_keptOutside s signal) fun c inside => by
    rw [Laws.State.signal_eq]
    cases c <;> dsimp only [Clause.Holds]
    case begins => exact (Laws.Step.beginsOf_append _ _).trans (by rw [begins inside, List.append_nil])
    case triggers =>
      exact (by rw [Laws.State.allSignals_append, Laws.Step.triggersOf_append, triggers inside, List.append_nil])
    case resumes =>
      exact (by rw [Laws.State.allSignals_append, Laws.Step.resumesOf_append, resumes inside, List.append_nil])
    case pending =>
      exact fun _ pending => Laws.Step.occurPending_of (s := s) (t := { s with batchSignals := s.batchSignals ++ [signal] })
        (fun element inside' => by
          rwa [Laws.State.allSignals_append, Laws.Step.occursOf_append, occurs inside, List.append_nil] at inside')
        (fun _ member => member) pending
    case placings =>
      exact fun queued member placed => by
        rcases List.mem_append.mp (Laws.State.allSignals_append _ _ ▸ member) with old | new
        · exact old
        · rw [List.mem_singleton.mp new, placing inside] at placed
          cases placed
    all_goals keeps_rfl

theorem emit_keptBut (s : State) (flows : List FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    KeptBut WriteSet.emit s (s.emit flows scope source) :=
  KeptBut.ofOutside (Laws.State.emit_keptOutside s flows scope source) <| by
    kept_cases
    all_goals rw [Laws.State.emit_eq]
    case deferred => exact (by rw [Laws.Step.deferredOf_append, Laws.Step.deferredOf_flows, List.append_nil])
    case idle =>
      exact .unmark (unmarked := []) (reported := []) (by rw [Laws.State.busyUnmark_nil] <;> rfl)
        (by rw [Laws.State.idleReport_nil] <;> rfl) fun _ none => none
    case reachStep =>
      exact .move _ [] (by simp only [Laws.State.reachUnmark_nil] <;> rfl) (fun _ _ => rfl) rfl fun _ member =>
        List.mem_map_of_mem (by simpa using member)

theorem park_keptBut (s : State) (waiting : Parked) : KeptBut WriteSet.park s (s.park waiting) :=
  KeptBut.ofOutside (Laws.State.park_keptOutside s waiting) <| by
    kept_cases
    case parkedStep => exact park_parkedStep s waiting
    all_goals rw [Laws.State.park_eq]
    case idle => exact .unmark rfl rfl fun _ inside => inside
    case reachStep => exact .shift _ _ rfl rfl rfl

theorem enterScope_keptBut {frame : Bool} {program : Program} {s : State} (formed : WellFormed program s) (element : ElementId)
    (parent : ScopeOccurrenceId) (locals : List (String × Value)) (owner : Option OccurrenceId) :
    KeptBut WriteSet.enterScope s (s.enterScope element parent locals owner frame).1 :=
  KeptBut.ofOutside (Laws.State.enterScope_keptOutside s element parent locals owner) <| by
    kept_cases
    all_goals rw [Laws.State.enterScope_eq]
    case table => exact .insert_insert formed.issuer rfl
    case idle => exact .unmark rfl rfl fun _ inside => List.mem_cons_of_mem _ inside
    case reachStep => exact .shift _ _ rfl rfl rfl

theorem reserve_keptBut {program : Program} {s : State} (formed : WellFormed program s) (element : ElementId)
    (scope : ScopeOccurrenceId) (role : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    KeptBut WriteSet.reserve s (s.reserve element scope role continuation released).1 :=
  KeptBut.ofOutside (Laws.State.reserve_keptOutside formed.activations element scope role continuation released) <| by
    kept_cases
    case table => exact (Laws.State.reserve_reserves s element scope role continuation released).table formed.issuer
    case reachStep => exact reserve_reachStep s element scope role continuation released

theorem leaveScope_keptBut (le : Issue → Issue → Bool) {program : Program} {s : State} (formed : WellFormed program s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) : KeptBut WriteSet.leaveScope s (s.leaveScope le scope) :=
  KeptBut.ofOutside (Laws.State.leaveScope_keptOutside le s scope) <| by
    kept_cases
    case started => exact (Laws.State.leaveScope_left (le := le) formed present).started

theorem clearInside_keptBut (le : Issue → Issue → Bool) {program : Program} {s : State} (formed : WellFormed program s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) (keep : List OccurrenceId) :
    KeptBut WriteSet.clearInside s (s.clearInside le scope keep) :=
  KeptBut.ofOutside (Laws.State.clearInside_keptOutside le s scope keep) <| by
    kept_cases
    case started => exact (Laws.State.clearInside_cleared (le := le) formed present keep).started

theorem disarm_keptBut (s : State) (host : OccurrenceId) : KeptBut WriteSet.disarm s (s.disarm host) :=
  KeptBut.ofOutside (Laws.State.disarm_keptOutside s host) <| by
    kept_cases
    all_goals rw [Laws.State.disarm_def]
    case idle => exact .unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside
    case reachStep =>
      exact .move [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl)
        (fun _ outside => Laws.State.foldl_erase_getElem? _ _ outside) rfl fun _ member => List.mem_map_of_mem member

theorem setVariable_keptBut (s : State) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    KeptBut WriteSet.setVariable s (s.setVariable target name value) :=
  KeptBut.ofOutside (Laws.State.setVariable_keptOutside s target name value) fun _ inside => by cases inside

theorem removeVariable_keptBut (s : State) (target : ScopeOccurrenceId) (name : String) :
    KeptBut WriteSet.removeVariable s (s.removeVariable target name) :=
  KeptBut.ofOutside (Laws.State.removeVariable_keptOutside s target name) <| by
    have same := Laws.State.removeVariable_same s target name
    kept_cases
    case triggers => rw [same.signals]
    case resumes => rw [same.signals]
    case placings => exact fun _ member _ => same.signals ▸ member
    case pending =>
      exact fun _ pending => Laws.Step.occurPending_of (by rw [same.signals]; exact fun _ inside => inside)
        (by rw [same.slots]; exact fun _ inside => inside) pending

/-! ## Deriving a frame record -/

/-- One field of a frame record: derived where the property reads no clause the operation writes, or given. -/
inductive Fill (reads writes : List Clause) (field : Prop) : Prop where
  | derived (apart : ∀ c ∈ reads, c ∉ writes)
  | given (proof : field)

/-- `FrameAlongside` of a property that reads only `reads`: each field derived (`Fill.derived`, decided at the
instance) unless given. -/
theorem FrameAlongside.derive {program : Program} {rel srel : State → Prop} (reads : List Clause)
    (transfer : Transfers reads rel)
    (emit : Fill reads WriteSet.emit (∀ s occurrence flows source, WellFormed program s →
      (∃ entry ∈ s.scopes, entry.id = occurrence.scope) →
      occurrence.continuation = .flow →
      Laws.Flow.LeavesFrom (fun held => WellFormed program held ∧ srel held) program s occurrence (.flows flows) → rel s →
      rel (s.emit flows occurrence.scope source)) := by exact .derived (Clause.apart (by decide +kernel)))
    (complete : Fill reads WriteSet.signal (∀ s id leave writes rule, CompletesFrom rel program s id leave → rel s →
      rel (s.signal (.complete id leave writes rule))) := by exact .derived (Clause.apart (by decide +kernel)))
    (park : Fill reads WriteSet.park (∀ s waiting, WellFormed program s → (∃ occurrence ∈ s.occurrences,
      occurrence.id = waiting.occurrence ∧ occurrence.begun = true ∧ occurrence.scope = waiting.occurrence.scope ∧
        occurrence.incoming = some waiting.flow) → rel s → rel (s.park waiting)) := by exact .derived (Clause.apart (by decide +kernel)))
    (raise : Fill reads WriteSet.signal (∀ s raised origin, WellFormed program s → raised.isCancel = false →
      RaisePlaced (fun t => WellFormed program t ∧ rel t) program s origin → rel s →
      rel (s.signal (.raise raised origin))) := by exact .derived (Clause.apart (by decide +kernel)))
    (signalBegin : Fill reads WriteSet.signalBegin (∀ s request, WellFormed program s → BeginFits s request →
      Laws.Flow.BeginAnchored (fun t => WellFormed program t ∧ rel t) program s request → rel s →
      rel (s.signal (.begin request))) := by exact .derived (Clause.apart (by decide +kernel)))
    (enterScope : Fill reads WriteSet.enterScope (∀ {frame} s element parent locals owner, WellFormed program s →
      parent ∈ Laws.State.scopeIds s → Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element parent →
      Laws.Flow.EntrySource s element parent owner → (frame = true → (program.element? element).bind (·.scope?) = none) → rel s →
      rel (s.enterScope element parent locals owner frame).1) := by exact .derived (Clause.apart (by decide +kernel)))
    (reserve : Fill reads WriteSet.reserve (∀ s element scope, WellFormed program s → Laws.Step.ScopeStands s scope →
      Laws.Step.PendingIn rel element → (∃ leave writes rule offers, Laws.State.Popped (fun t => WellFormed program t ∧ rel t)
        (.occur element scope leave writes rule offers) s) → rel s → rel (s.reserve element scope).1) :=
      by exact .derived (Clause.apart (by decide +kernel)))
    (leaveScope : Fill reads WriteSet.leaveScope (∀ le s scope, WellFormed program s → scope ∈ scopeIds s →
      LeavesOwned s scope → rel s → rel (s.leaveScope le scope)) := by exact .derived (Clause.apart (by decide +kernel)))
    (clearInside : Fill reads WriteSet.clearInside (∀ le s scope keep, WellFormed program s → scope ∈ scopeIds s →
      (∀ o ∈ s.occurrences, o.id ∈ keep → ¬ Laws.State.StrictlyWithin s o.scope scope) → rel s →
      rel (s.clearInside le scope keep)) := by exact .derived (Clause.apart (by decide +kernel)))
    (disarm : Fill reads WriteSet.disarm (∀ s host, WellFormed program s → rel s → rel (s.disarm host)) :=
      by exact .derived (Clause.apart (by decide +kernel)))
    (setVariable : Fill reads WriteSet.setVariable (∀ s target name value, WellFormed program s → rel s →
      rel (s.setVariable target name value)) := by exact .derived (Clause.apart (by decide +kernel)))
    (removeVariable : Fill reads WriteSet.removeVariable (∀ s target name, WellFormed program s → rel s →
      rel (s.removeVariable target name)) := by exact .derived (Clause.apart (by decide +kernel))) :
    FrameAlongside program rel srel where
  frame _ _ moved kept := transfer.unmoved moved kept
  emit := by
    cases emit with
    | given proof => exact proof
    | derived apart =>
      exact fun s occurrence flows source _ _ _ _ kept =>
        transfer.across (emit_keptBut s flows occurrence.scope source) apart kept
  complete := by
    cases complete with
    | given proof => exact proof
    | derived apart => exact fun s _ _ _ _ _ kept => transfer.across (show KeptBut WriteSet.signal _ _ from signal_keptBut s _) apart kept
  park := by
    cases park with
    | given proof => exact proof
    | derived apart => exact fun s waiting _ _ kept => transfer.across (park_keptBut s waiting) apart kept
  raise := by
    cases raise with
    | given proof => exact proof
    | derived apart =>
      exact fun s raised _ _ cancel _ kept => transfer.across (show KeptBut WriteSet.signal _ _ from signal_keptBut s _
        (triggers := fun _ => by rw [Laws.Step.triggersOf_raise, cancel]; rfl)) apart kept
  signalBegin := by
    cases signalBegin with
    | given proof => exact proof
    | derived apart => exact fun s _ _ _ _ kept => transfer.across (show KeptBut WriteSet.signalBegin _ _ from signal_keptBut s _) apart kept
  enterScope := by
    cases enterScope with
    | given proof => exact proof
    | derived apart =>
      exact fun s element parent locals owner formed _ _ _ _ kept =>
        transfer.across (enterScope_keptBut formed element parent locals owner) apart kept
  reserve := by
    cases reserve with
    | given proof => exact proof
    | derived apart => exact fun s element scope formed _ _ _ kept => transfer.across (reserve_keptBut formed element scope) apart kept
  leaveScope := by
    cases leaveScope with
    | given proof => exact proof
    | derived apart => exact fun le s _ formed present _ kept => transfer.across (leaveScope_keptBut le formed present) apart kept
  clearInside := by
    cases clearInside with
    | given proof => exact proof
    | derived apart =>
      exact fun le s _ keep formed present _ kept => transfer.across (clearInside_keptBut le formed present keep) apart kept
  disarm := by
    cases disarm with
    | given proof => exact proof
    | derived apart => exact fun s host _ kept => transfer.across (disarm_keptBut s host) apart kept
  setVariable := by
    cases setVariable with
    | given proof => exact proof
    | derived apart => exact fun s target name value _ kept => transfer.across (setVariable_keptBut s target name value) apart kept
  removeVariable := by
    cases removeVariable with
    | given proof => exact proof
    | derived apart => exact fun s target name _ kept => transfer.across (removeVariable_keptBut s target name) apart kept

end Kernel.Proofs.Frame
