import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Proofs.Step
import Kernel.Proofs.Concurrency.Removal

/-! # Spike (K5b ctxedge): the compensation-context edge of reason C's `EnteredUnder`

A handler context entered under the scope occurrence of a Compensation Event Sub-Process is placed when a compensation
run in that scope occurrence holds a record with that handler (`EnteredUnderC.context`), the external interpretation
review's narrow cure for C5 (README item 7). Proved at the C5 witness through the real `Step.step` results; controls
injected at the relation. The checker below is reason C's, copied from `spikes/k5b-leaves/C5.lean`. -/

namespace K5bCtxEdge.Check

open Kernel Kernel.Laws.State

def rootProcB (program : Program) (id : ElementId) : Bool :=
  match placeHeader? program id with
  | some header => (program.processOf header).isNone
  | none => true

def calledB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  holder.calledInstance.isSome &&
  match holder.element with
  | none => false
  | some call => match program.element? call with
    | none => false
    | some callElement => match callElement.activity? with
      | none => false
      | some (_, payload) => match payload.work.call? with
        | none => false
        | some work => match placeHeader? program id with
          | none => false
          | some host => host.parent.isNone && match program.processOf host with
            | none => false
            | some process => match program.calledProcessFor program.options.calledElementResolution
                (program.caller callElement.header) work with
              | [bound] => decide (bound.definition = process.definition)
              | _ => false

theorem called_of {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : calledB program holder id = true) : LiesIn program holder work id := by
  unfold calledB at b
  simp only [Bool.and_eq_true] at b
  obtain ⟨isCalled, b⟩ := b
  split at b
  · cases b
  rename_i call held
  split at b
  · cases b
  rename_i callElement found
  split at b
  · cases b
  rename_i header payload activity
  split at b
  · cases b
  rename_i works works'
  split at b
  · cases b
  rename_i host placed
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at b
  obtain ⟨level, b⟩ := b
  split at b
  · cases b
  rename_i process processOf
  split at b
  · rename_i bound only
    exact .called isCalled held found activity works' placed level processOf only (of_decide_eq_true b)
  · cases b

def liesB (program : Program) (holder : ScopeOccurrence) (work : Continuation) (id : ElementId) : Bool :=
  (holder.element.isNone && (ilParent program id).isNone && rootProcB program id) ||
  (holder.element.isNone && (program.children none).any (·.header.id == id)) ||
  (match holder.element with | some x => ilParent program id == some x | none => false) ||
  (holder.element == some id && selfReason program work id) ||
  calledB program holder id

theorem lies_of {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : liesB program holder work id = true) : LiesIn program holder work id := by
  unfold liesB at b
  rcases Bool.or_eq_true_iff.mp b with b | called
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true, beq_iff_eq] at b
    rcases b with ((⟨⟨none_, parent⟩, process⟩ | ⟨none_, el, member, named⟩) | inside) | ⟨self, reasoned⟩
    · refine .root none_ parent fun header found => ?_
      unfold rootProcB at process
      rw [found] at process
      exact Option.isNone_iff_eq_none.mp process
    · exact .top none_ ⟨el, member, named⟩
    · split at inside
      · rename_i x held; exact .inside held (by simpa using inside)
      · cases inside
    · exact .self self reasoned
  · exact called_of called

theorem lies_complete {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (lies : LiesIn program holder work id) : liesB program holder work id = true := by
  unfold liesB
  cases lies with
  | root none_ parent process =>
    have proc : rootProcB program id = true := by
      unfold rootProcB
      split
      · rename_i header found; simp [process header found]
      · rfl
    simp [none_, parent, proc]
  | top none_ found =>
    obtain ⟨el, member, named⟩ := found
    simp only [none_, Option.isNone_none, Bool.true_and, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact .inl (.inl (.inl (.inr ⟨el, member, named⟩)))
  | inside held parent => simp [held, parent]
  | self held reasoned => simp [held, reasoned]
  | called isCalled held found activity works placed level processOf only same =>
    have c : calledB program holder id = true := by
      simp [calledB, isCalled, held, found, activity, works, placed, level, processOf, only, same]
    simp [c]

def placedB (program : Program) (holder : ScopeOccurrence) (work : Continuation) (id : ElementId) : Bool :=
  liesB program holder work id || match ilParent program id with
    | some sub => liesB program holder work sub
    | none => false

theorem placed_of {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (b : placedB program holder work id = true) : PlacedIn program holder work id := by
  unfold placedB at b
  rcases Bool.or_eq_true_iff.mp b with lies | below
  · exact .lies (lies_of lies)
  · split at below
    · rename_i sub up; exact .below up (lies_of below)
    · cases below

theorem placed_complete {program : Program} {holder : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (placed : PlacedIn program holder work id) : placedB program holder work id = true := by
  unfold placedB
  cases placed with
  | lies lies => simp [lies_complete lies]
  | below up lies => simp [up, lies_complete lies]

def placedAtB (program : Program) (s : State) (work : Continuation) (scope : ScopeOccurrenceId) (id : ElementId) : Bool :=
  s.scopes.all fun holder => holder.id != scope || placedB program holder work id

theorem placedAt_of {program : Program} {s : State} {work : Continuation} {scope : ScopeOccurrenceId} {id : ElementId}
    (b : placedAtB program s work scope id = true) : PlacedAt program s work scope id := fun holder held named => by
  have one := List.all_eq_true.mp b holder held
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
  exact placed_of (one.resolve_left (fun ne => ne named))

def beginB (program : Program) (s : State) (request : BeginRequest) : Bool :=
  placedAtB program s request.continuation request.scope request.element &&
    s.occurrences.all fun o => request.reserved != some o.id || o.element == request.element

theorem begin_of {program : Program} {s : State} {request : BeginRequest} (b : beginB program s request = true) :
    BeginPlaced program s request := by
  unfold beginB at b
  simp only [Bool.and_eq_true] at b
  refine ⟨placedAt_of b.1, fun o member named => ?_⟩
  have one := List.all_eq_true.mp b.2 o member
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at one
  exact one.resolve_left (fun ne => ne named)

/-- The nesting placed under some continuation: `.flow`, a handler's and an instance's cover every value `selfReason`
reads (`body?`). -/
def enteredB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  placedB program holder .flow id || placedB program holder (.multiInstance default) id

def nestsB (program : Program) (s : State) : Bool :=
  (s.scopes.all fun child => s.scopes.all fun holder => child.parent != some holder.id ||
    match child.element with
    | some id => (program.element? id).isSome && enteredB program holder id
    | none => false) &&
  (s.scopes.all fun holder => holder.id != State.root || holder.element.isNone) &&
  (s.occurrences.all fun o => placedAtB program s o.continuation o.scope o.element) &&
  ((allQueuedTokens s).all fun token => match token with
    | .flow flow scope _ => match program.target? flow with
      | some target => placedAtB program s .flow scope target
      | none => true
    | .begin request => beginB program s request
    | _ => true) &&
  ((allSignals s).all fun signal => match signal with
    | .begin request => beginB program s request
    | .occur element scope _ _ _ _ => placedAtB program s .flow scope element
    | _ => true)

theorem nests_of {program : Program} {s : State} (b : nestsB program s = true) : Nests program s := by
  unfold nestsB at b
  simp only [Bool.and_eq_true] at b
  obtain ⟨⟨⟨⟨key, root⟩, occurrences⟩, tokens⟩, signals⟩ := b
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder held named => ?_, fun o member => ?_,
    fun flow scope source member target found => ?_, fun request queued => ?_,
    fun element scope leave writes rule offers member => ?_⟩⟩
  · have one := List.all_eq_true.mp (List.all_eq_true.mp key child inside) holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
    have rest := one.resolve_left (fun ne => ne linked)
    split at rest
    · rename_i id named
      simp only [Bool.and_eq_true] at rest
      unfold enteredB at rest
      rcases Bool.or_eq_true_iff.mp rest.2 with flowed | inst
      · exact .intro named rest.1 (placed_of flowed)
      · exact .intro named rest.1 (placed_of inst)
    · cases rest
  · have one := List.all_eq_true.mp root holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at one
    exact one.resolve_left (fun ne => ne named)
  · exact placedAt_of (List.all_eq_true.mp occurrences o member)
  · have one := List.all_eq_true.mp tokens _ member
    simp only [found] at one
    exact placedAt_of one
  · rcases queued with signalled | token
    · exact begin_of (List.all_eq_true.mp signals _ signalled)
    · exact begin_of (List.all_eq_true.mp tokens _ token)
  · exact placedAt_of (List.all_eq_true.mp signals _ member)

/-- The occurrence clause decided: which standing occurrence is unplaced, the counterexample a `false` names. -/
def unplaced (program : Program) (s : State) : List Occurrence :=
  s.occurrences.filter fun o => !placedAtB program s o.continuation o.scope o.element

end K5bCtxEdge.Check

namespace K5bCtxEdge

open Kernel Kernel.Laws.State

/-- Whether `id` is a Compensation Event Sub-Process: a Scope whose start is a Compensation trigger, `handles`'s second
disjunct. -/
def compensationEsp (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any fun element =>
    element.scope?.any fun (_, payload) => payload.kind.start?.any (·.trigger.isCompensation)

/-- A compensation run in `holder` holds a record whose handler is `id`: pending, the record `beginHandler` enters the
context for (`RunsOps.enter`'s `RecordAnchor`), or running in `child`, where `advance` and `ready` move it. -/
def ContextHeld (runs : List CompensationRun) (holder child : ScopeOccurrence) (id : ElementId) : Prop :=
  ∃ run ∈ runs, run.scope = holder.id ∧ ∃ record : Compensable,
    (run.running[child.id]? = some record ∨ ∃ completion : Issue, run.pending[completion]? = some record) ∧
      record.handler = some id

/-- Reason C's `EnteredUnder` with the compensation-context edge: `intro` is reason C's only case, unchanged; `context`
places a compensation handler's context directly under a Compensation Event Sub-Process's scope occurrence whose run
holds a record of that handler (C5). -/
inductive EnteredUnderC (program : Program) (runs : List CompensationRun) (holder child : ScopeOccurrence) : Prop where
  | intro {id : ElementId} {work : Continuation} : child.element = some id → (program.element? id).isSome = true →
      PlacedIn program holder work id → EnteredUnderC program runs holder child
  | context {id esp : ElementId} : child.element = some id → (program.element? id).isSome = true →
      handles program id = true → holder.element = some esp → compensationEsp program esp = true →
      ContextHeld runs holder child id → EnteredUnderC program runs holder child

def NestedKeyC (program : Program) (s : State) : Prop :=
  ∀ child ∈ s.scopes, ∀ holder ∈ s.scopes, child.parent = some holder.id →
    EnteredUnderC program s.slots.compensation.runs holder child

def NestsC (program : Program) (s : State) : Prop := NestedKeyC program s ∧ ScopePlaced program s

theorem enteredToC {program : Program} {runs : List CompensationRun} {holder child : ScopeOccurrence}
    (enters : EnteredUnder program holder child) : EnteredUnderC program runs holder child := by
  cases enters with
  | intro named known placed => exact .intro named known placed

theorem nestedKeyToC {program : Program} {s : State} (key : NestedKey program s) : NestedKeyC program s :=
  fun child inside holder held linked => enteredToC (key child inside holder held linked)

theorem nestsToC {program : Program} {s : State} (nests : Nests program s) : NestsC program s :=
  ⟨nestedKeyToC nests.1, nests.2⟩

/-! ## Checkers -/

def contextB (program : Program) (runs : List CompensationRun) (holder child : ScopeOccurrence) : Bool :=
  match child.element, holder.element with
  | some id, some esp => (program.element? id).isSome && handles program id && compensationEsp program esp &&
      runs.any fun run => decide (run.scope = holder.id) &&
        (run.running[child.id]?).any fun record => decide (record.handler = some id)
  | _, _ => false

theorem context_of {program : Program} {runs : List CompensationRun} {holder child : ScopeOccurrence}
    (b : contextB program runs holder child = true) : EnteredUnderC program runs holder child := by
  unfold contextB at b
  split at b
  · rename_i id esp named held
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Option.any_eq_true] at b
    obtain ⟨⟨⟨known, handler⟩, isEsp⟩, run, member, atHolder, record, running, handled⟩ := b
    exact .context named known handler held isEsp ⟨run, member, atHolder, record, .inl running, handled⟩
  · cases b

def keyCB (program : Program) (s : State) : Bool :=
  s.scopes.all fun child => s.scopes.all fun holder => child.parent != some holder.id ||
    (match child.element with
     | some id => (program.element? id).isSome && Check.enteredB program holder id
     | none => false) || contextB program s.slots.compensation.runs holder child

theorem keyC_of {program : Program} {s : State} (b : keyCB program s = true) : NestedKeyC program s := by
  intro child inside holder held linked
  have one := List.all_eq_true.mp (List.all_eq_true.mp b child inside) holder held
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
  rcases one with (ne | plain) | ctx
  · exact (ne linked).elim
  · split at plain
    · rename_i id named
      simp only [Bool.and_eq_true] at plain
      unfold Check.enteredB at plain
      rcases Bool.or_eq_true_iff.mp plain.2 with flowed | inst
      · exact .intro named plain.1 (Check.placed_of flowed)
      · exact .intro named plain.1 (Check.placed_of inst)
    · cases plain
  · exact context_of ctx

/-- `ScopePlaced`'s four clauses decided, `Check.nestsB` without its key conjunct. -/
def placedB (program : Program) (s : State) : Bool :=
  (s.scopes.all fun holder => holder.id != State.root || holder.element.isNone) &&
  (s.occurrences.all fun o => Check.placedAtB program s o.continuation o.scope o.element) &&
  ((allQueuedTokens s).all fun token => match token with
    | .flow flow scope _ => match program.target? flow with
      | some target => Check.placedAtB program s .flow scope target
      | none => true
    | .begin request => Check.beginB program s request
    | _ => true) &&
  ((allSignals s).all fun signal => match signal with
    | .begin request => Check.beginB program s request
    | .occur element scope _ _ _ _ => Check.placedAtB program s .flow scope element
    | _ => true)

theorem placed_of {program : Program} {s : State} (b : placedB program s = true) : ScopePlaced program s := by
  unfold placedB at b
  simp only [Bool.and_eq_true] at b
  obtain ⟨⟨⟨root, occurrences⟩, tokens⟩, signals⟩ := b
  refine ⟨fun holder held named => ?_, fun o member => ?_, fun flow scope source member target found => ?_,
    fun request queued => ?_, fun element scope leave writes rule offers member => ?_⟩
  · have one := List.all_eq_true.mp root holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at one
    exact one.resolve_left (fun ne => ne named)
  · exact Check.placedAt_of (List.all_eq_true.mp occurrences o member)
  · have one := List.all_eq_true.mp tokens _ member
    simp only [found] at one
    exact Check.placedAt_of one
  · rcases queued with signalled | token
    · exact Check.begin_of (List.all_eq_true.mp signals _ signalled)
    · exact Check.begin_of (List.all_eq_true.mp tokens _ token)
  · exact Check.placedAt_of (List.all_eq_true.mp signals _ member)

end K5bCtxEdge

/-! ## Preservation -/

namespace K5bCtxEdge

open Kernel Kernel.Laws.State

variable {program : Program}

/-- `ScopePlaced` reads only what stands and what is queued, so every removal keeps it (`Nests.shrink`'s second half). -/
theorem placed_shrink {s t : State} (placed : ScopePlaced program s) (shrinks : Shrinks s t) : ScopePlaced program t :=
  ⟨fun holder held named => placed.root holder (shrinks.scopes holder held) named,
    fun o inside => (placed.occurrences o (shrinks.occurrences o inside)).shrink shrinks.scopes,
    fun flow scope source inside target found =>
      (placed.flows flow scope source (shrinks.flows flow scope source inside) target found).shrink shrinks.scopes,
    fun request queued => (placed.queued request (shrinks.queued request queued)).shrink shrinks.scopes shrinks.occurrences,
    fun element scope leave writes rule offers inside =>
      (placed.occurs element scope leave writes rule offers (shrinks.occurs element scope leave writes rule offers inside)).shrink
        shrinks.scopes⟩

/-- **A writer of the compensation runs alone** keeps the edge's `Nests` when every standing pair keeps a holding record
for its handler: the only clause the runs feed is the edge's `ContextHeld`. -/
theorem runs_nestsC {s t : State} (nests : NestsC program s) (scopes : t.scopeMap = s.scopeMap)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (tokens : allQueuedTokens t = allQueuedTokens s)
    (signals : allSignals t = allSignals s)
    (keeps : ∀ child ∈ s.scopes, ∀ holder ∈ s.scopes, child.parent = some holder.id → ∀ id,
      ContextHeld s.slots.compensation.runs holder child id → ContextHeld t.slots.compensation.runs holder child id) :
    NestsC program t := by
  obtain ⟨key, placed⟩ := nests
  have same := scopes_congr scopes
  refine ⟨fun child inside holder held linked => ?_, placed_shrink placed (.same scopes occurrences tokens signals)⟩
  rw [same] at inside held
  cases key child inside holder held linked with
  | intro named known placed => exact .intro named known placed
  | context named known handler at_ isEsp holding =>
    exact .context named known handler at_ isEsp (keeps child inside holder held linked _ holding)

/-- **Entering a scope occurrence** `entry` under a key no history held, for a writer that keeps the compensation runs:
`enter_nests` with the edge. -/
theorem enter_nestsC {s t : State} (formed : WellFormed program s) (nests : NestsC program s) {entry : ScopeOccurrence}
    (scopes : t.scopeMap = s.scopeMap.insert entry.id entry) (unissued : ¬ ScopeIssued s entry.id)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (tokens : allQueuedTokens t = allQueuedTokens s)
    (signals : allSignals t = allSignals s) (runs : t.slots.compensation.runs = s.slots.compensation.runs)
    (parentStands : ∀ parent, entry.parent = some parent → parent ∈ scopeIds s)
    (enters : ∀ holder ∈ s.scopes, entry.parent = some holder.id →
      EnteredUnderC program s.slots.compensation.runs holder entry)
    (occursIssued : ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s →
      ScopeIssued s scope) : NestsC program t := by
  obtain ⟨key, placed⟩ := nests
  have absent : entry.id ∉ scopeIds s := fun standing => by
    obtain ⟨old, inside, named⟩ := List.mem_map.mp standing
    exact unissued (named ▸ formed.issued.scopes old inside)
  have cases_ : ∀ x ∈ t.scopes, x = entry ∨ x ∈ s.scopes := fun x inside => by
    rw [scopes_eq, scopes] at inside
    exact mem_scopeList_insert_sub inside
  have standing : ∀ {work scope id}, PlacedAt program s work scope id → scope ∈ scopeIds s → PlacedAt program t work scope id :=
    fun placed stands holder held named => by
      rcases cases_ holder held with rfl | inside
      · exact absurd (named ▸ stands) absent
      · exact placed holder inside named
  have issued : ∀ {work scope id}, PlacedAt program s work scope id → ScopeIssued s scope → PlacedAt program t work scope id :=
    fun placed issued holder held named => by
      rcases cases_ holder held with rfl | inside
      · exact absurd (named ▸ issued) unissued
      · exact placed holder inside named
  have same := occurrences_congr occurrences
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder held named => ?_, fun o inside => ?_,
    fun flow scope source inside target found => ?_, fun request queued => ?_,
    fun element scope leave writes rule offers inside => ?_⟩⟩
  · rw [runs]
    rcases cases_ child inside with rfl | childOld <;> rcases cases_ holder held with rfl | holderOld
    · exact absurd (parentStands _ linked) absent
    · exact enters holder holderOld linked
    · exact absurd (parent_mem formed.rooted childOld linked) absent
    · exact key child childOld holder holderOld linked
  · rcases cases_ holder held with rfl | inside
    · exact absurd (named ▸ formed.rooted.1) absent
    · exact placed.root holder inside named
  · rw [same] at inside
    exact standing (placed.occurrences o inside) (formed.owned.occurrenceScopes o inside)
  · rw [tokens] at inside
    exact standing (placed.flows flow scope source inside target found) (busyScope_flow flow scope source ▸ formed.owned.tokenScopes _ inside)
  · have before := (queued_congr tokens signals).mp queued
    exact ⟨issued (placed.queued request before).1 (formed.claimed.scopesIssued request before),
      fun reserved member named => (placed.queued request before).2 reserved (same ▸ member) named⟩
  · rw [signals] at inside
    exact issued (placed.occurs element scope leave writes rule offers inside) (occursIssued element scope leave writes rule offers inside)

/-- **Compensation's handler entry** (`Feature.Compensation.beginHandler`, `some handler` branch: `State.enterScope handler
scope record.snapshot.toList none` while the run `{scope, trigger}` holds `record` pending) under a Compensation Event
Sub-Process's scope occurrence: the new context is placed by the edge, its holding record the pending one. The
`held` premise is `RunsOps.enter`'s `RecordAnchor` at its handler disjunct; `isEsp` selects the edge (the other holders
are reason C's `enterScope_nests`). -/
theorem enterContext_nestsC {s : State} (formed : WellFormed program s) (nests : NestsC program s) {handler : ElementId}
    {parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s) (known : (program.element? handler).isSome = true)
    (handlerOk : handles program handler = true)
    (isEsp : ∀ holder ∈ s.scopes, holder.id = parent → ∃ esp, holder.element = some esp ∧ compensationEsp program esp = true)
    (held : ∃ run ∈ s.slots.compensation.runs, run.scope = parent ∧ ∃ (completion : Issue) (record : Compensable),
      run.pending[completion]? = some record ∧ record.handler = some handler)
    (occursIssued : ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s →
      ScopeIssued s scope) (locals : List (String × Value)) :
    NestsC program (s.enterScope handler parent locals none).1 := by
  rw [enterScope_eq]
  refine enter_nestsC (entry :=
      { id := parent.child handler (.fresh s.issuing s.issueNext), element := some handler
        position := .fresh s.issuing (s.issueNext + 1), occurrence := none, frame := false }) formed nests rfl
    (entered_unissued parent handler formed.issuer.next) rfl rfl rfl rfl ?_ ?_ occursIssued
  · intro up linked
    simp only [ScopeOccurrence.parent, ScopeOccurrenceId.parent?_child, Option.some.injEq] at linked
    exact linked ▸ stands
  · intro holder member linked
    simp only [ScopeOccurrence.parent, ScopeOccurrenceId.parent?_child, Option.some.injEq] at linked
    obtain ⟨esp, at_, espOk⟩ := isEsp holder member linked.symm
    obtain ⟨run, inRuns, atParent, completion, record, pending, handled⟩ := held
    exact .context rfl known handlerOk at_ espOk ⟨run, inRuns, atParent.trans linked, record, .inr ⟨completion, pending⟩, handled⟩

end K5bCtxEdge

namespace K5bCtxEdge.C5

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step K5bCtxEdge

def read (program stimuli : String) : Except String (Program × List Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict program)
  let inputs ← Run.stimuliFromJson (← Codec.parseStrict stimuli)
  pure (p, inputs.map (·.2.1))

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

def pair : Program × List Input :=
  (read (include_str "../k5b-leaves/fixtures/throws-parent-activity-standards.program.json")
    (include_str "../k5b-leaves/fixtures/throws-parent-activity-standards.stimuli.json")).toOption.get (by native_decide)
def p : Program := pair.1
def i1 : Input := (pair.2[0]?).get (by native_decide)
def i2 : Input := (pair.2[1]?).get (by native_decide)
def i3 : Input := (pair.2[2]?).get (by native_decide)
def i4 : Input := (pair.2[3]?).get (by native_decide)

theorem admitted : AdmissionRegistry.admit p = none := by native_decide

def s1 : State := (Step.step Registry.hooks p none i1).toOption.get (by native_decide)
theorem ran1 : Step.step Registry.hooks p none i1 = .ok s1 := toOption_ok (Option.some_get _).symm
def s2 : State := (Step.step Registry.hooks p (some s1) i2).toOption.get (by native_decide)
theorem ran2 : Step.step Registry.hooks p (some s1) i2 = .ok s2 := toOption_ok (Option.some_get _).symm
def s3 : State := (Step.step Registry.hooks p (some s2) i3).toOption.get (by native_decide)
theorem ran3 : Step.step Registry.hooks p (some s2) i3 = .ok s3 := toOption_ok (Option.some_get _).symm
def s4 : State := (Step.step Registry.hooks p (some s3) i4).toOption.get (by native_decide)
theorem ran4 : Step.step Registry.hooks p (some s3) i4 = .ok s4 := toOption_ok (Option.some_get _).symm

def undoTask : ElementId := ⟨"UserTask_UndoTask"⟩
def esp : ElementId := ⟨"EventSubProcess_Group"⟩

def child : ScopeOccurrence := (s4.scopes.find? fun c => c.element == some undoTask).get (by native_decide)
theorem child_mem : child ∈ s4.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
def holder : ScopeOccurrence := (s4.scopes.find? fun h => child.parent == some h.id).get (by native_decide)
theorem holder_mem : holder ∈ s4.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
theorem linked : child.parent = some holder.id := by native_decide
theorem shape : child.element = some undoTask ∧ holder.element = some esp ∧
    Laws.State.ilParent p undoTask = some ⟨"SubProcess_Group"⟩ ∧ Laws.State.ilParent p esp = some ⟨"SubProcess_Group"⟩ ∧
    Laws.State.handles p undoTask = true ∧ compensationEsp p esp = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- **The edge places the C5 witness**: with the compensation-context case, `Nests` holds at the reached state `s4`. -/
theorem nestsC : NestsC p s4 := ⟨keyC_of (by native_decide), placed_of (by native_decide)⟩

/-- Reason C's own `Nests` at the three states before, so the edge's at them by `intro` alone. -/
theorem before_nests : Nests p s1 ∧ Nests p s2 ∧ Nests p s3 :=
  ⟨Check.nests_of (by native_decide), Check.nests_of (by native_decide), Check.nests_of (by native_decide)⟩

theorem before_nestsC : NestsC p s1 ∧ NestsC p s2 ∧ NestsC p s3 :=
  ⟨nestsToC before_nests.1, nestsToC before_nests.2.1, nestsToC before_nests.2.2⟩

/-- No `PlacedIn` case places `UserTask_UndoTask` in `h` for any continuation, given the two the checker reads fail. -/
theorem unplaced_in (h : ScopeOccurrence) (flowNo : Check.placedB p h .flow undoTask = false)
    (instNo : Check.placedB p h (.multiInstance default) undoTask = false) (work : Continuation) :
    ¬ PlacedIn p h work undoTask := by
  intro placed
  cases bodied : work.body?.isSome with
  | false =>
    have b := Check.placed_complete (placed.rework (work' := .flow) (by rw [bodied]; rfl))
    rw [flowNo] at b; cases b
  | true =>
    have b := Check.placed_complete (placed.rework (work' := .multiInstance default) (by rw [bodied]; rfl))
    rw [instNo] at b; cases b

/-- Reason C's `NestedKey` stays false at `s4` (C5): the pair is placed by the edge alone. -/
theorem not_nested : ¬ NestedKey p s4 := by
  intro key
  cases key child child_mem holder holder_mem linked with
  | intro named _ placed =>
    rename_i id work _
    have same : id = undoTask := by rw [shape.1] at named; exact (Option.some.inj named).symm
    subst same
    exact unplaced_in holder (by native_decide) (by native_decide) work placed

/-- An `EnteredUnderC` of the C5 child under a holder that places `UserTask_UndoTask` by no `PlacedIn` case is the
edge, with its holding record. -/
theorem edge_only {runs : List CompensationRun} {h : ScopeOccurrence}
    (flowNo : Check.placedB p h .flow undoTask = false)
    (instNo : Check.placedB p h (.multiInstance default) undoTask = false)
    (enters : EnteredUnderC p runs h child) :
    ∃ e, h.element = some e ∧ compensationEsp p e = true ∧ ContextHeld runs h child undoTask := by
  cases enters with
  | @intro id work named _ placed =>
    have same : id = undoTask := by rw [shape.1] at named; exact (Option.some.inj named).symm
    subst same
    exact (unplaced_in h flowNo instNo work placed).elim
  | @context id e named _ _ held isEsp holding =>
    have same : id = undoTask := by rw [shape.1] at named; exact (Option.some.inj named).symm
    subst same
    exact ⟨e, held, isEsp, holding⟩

/-! ## Controls -/

/-- Negative control 1: the same context under the same Event Sub-Process scope occurrence with no run holding a record
is placed by no case. -/
theorem control_no_record : ¬ EnteredUnderC p [] holder child := fun enters => by
  obtain ⟨_, _, _, run, member, _⟩ := edge_only (by native_decide) (by native_decide) enters
  cases member

/-- The run `s4` holds in the holder, and its record running in the child. -/
def run4 : CompensationRun := (s4.slots.compensation.runs.find? fun run => decide (run.scope = holder.id)).get (by native_decide)
def record4 : Compensable := (run4.running[child.id]?).get (by native_decide)
theorem record4_shape : record4.subject = ⟨"UserTask_Task"⟩ ∧ record4.handler = some undoTask := by
  refine ⟨?_, ?_⟩ <;> native_decide

/-- The same run with its record's handler another element and nothing pending. -/
def otherRecord : Compensable := { record4 with handler := some ⟨"UserTask_UndoGroup"⟩ }
def otherRunning : TreeMap ScopeOccurrenceId Compensable compare := (∅ : TreeMap ScopeOccurrenceId Compensable compare).insert child.id otherRecord
def otherRun : CompensationRun := { run4 with pending := ∅, running := otherRunning }

/-- Negative control 2: a run in the holder whose record running in the context has another handler places nothing. -/
theorem control_other_handler : ¬ EnteredUnderC p [otherRun] holder child := fun enters => by
  obtain ⟨_, _, _, run, member, _, record, found, handled⟩ := edge_only (by native_decide) (by native_decide) enters
  rw [List.mem_singleton] at member
  subst member
  rcases found with running | ⟨completion, pending⟩
  · have handler : (otherRun.running[child.id]?).map (·.handler) = some (some ⟨"UserTask_UndoGroup"⟩) := by native_decide
    rw [running] at handler
    simp only [Option.map_some, Option.some.injEq] at handler
    rw [handler] at handled
    exact absurd (Option.some.inj handled) (by native_decide)
  · simp [otherRun] at pending

/-- Negative control 3: the same run, but the holder's element not a Compensation Event Sub-Process (`UserTask_Pause`,
under the key the run names): the edge needs the Event Sub-Process. -/
theorem control_not_esp :
    ¬ EnteredUnderC p s4.slots.compensation.runs { holder with element := some ⟨"UserTask_Pause"⟩ } child :=
  fun enters => by
    obtain ⟨e, held, isEsp, _⟩ := edge_only (by native_decide) (by native_decide) enters
    cases held
    exact absurd isEsp (by native_decide)

/-- Positive control: the holding record is in `s4`'s run, so the edge's premise is read off the state, not supplied. -/
theorem held4 : ContextHeld s4.slots.compensation.runs holder child undoTask :=
  ⟨run4, List.mem_of_find?_eq_some (Option.some_get _).symm, by native_decide, record4, .inl (Option.some_get _).symm,
    record4_shape.2⟩

/-- Reason C's re-parenting control kept: re-parented to a holder of `SubProcess_Group`, the same child is placed by
`intro` (`inside`), not by the edge, for both continuations the refutation reads. -/
theorem control_reparented : Check.placedB p { holder with element := some ⟨"SubProcess_Group"⟩ } .flow undoTask = true ∧
    Check.placedB p { holder with element := some ⟨"SubProcess_Group"⟩ } (.multiInstance default) undoTask = true ∧
    PlacedIn p { holder with element := some ⟨"SubProcess_Group"⟩ } .flow undoTask :=
  ⟨by native_decide, by native_decide, Check.placed_of (by native_decide)⟩

#print axioms nestsC
#print axioms before_nestsC
#print axioms not_nested
#print axioms control_no_record
#print axioms control_other_handler
#print axioms control_not_esp
#print axioms held4
#print axioms control_reparented
#print axioms admitted

end K5bCtxEdge.C5

#print axioms K5bCtxEdge.enter_nestsC
#print axioms K5bCtxEdge.enterContext_nestsC
#print axioms K5bCtxEdge.runs_nestsC

/-! ## Stop: a compensation context under a throw's frame, which neither reason C nor the edge places

Under `localValues = .activityLocals` (the `cibseven-2.2.0` profile) a Compensation throw stands its own frame (R-16,
`Program.framesElement`) and queues its run there (`Feature.Propagation.throwCompensation`: `state.ownScope occurrence.id
occurrence.scope`), so every handler context it begins stands directly under the throw's frame, a scope occurrence of an
Event. On the admitted `scenarios/open-rows/compensation-eligibility/completed-then-throw.scenario.json`, at its second
committed state, `UserTask_UndoWork`'s context stands under the frame of `IntermediateThrow_All`. -/

namespace K5bCtxEdge.Frame

open Kernel Kernel.Step Kernel.Laws.State K5bCtxEdge

def pair : Program × List Input :=
  (C5.read (include_str "fixtures/completed-then-throw.program.json")
    (include_str "fixtures/completed-then-throw.stimuli.json")).toOption.get (by native_decide)
def p : Program := pair.1
def i1 : Input := (pair.2[0]?).get (by native_decide)
def i2 : Input := (pair.2[1]?).get (by native_decide)

theorem admitted : AdmissionRegistry.admit p = none := by native_decide
theorem options : p.options.localValues = .activityLocals ∧ p.options.branchSchedule = .declarationDepthFirst := by
  refine ⟨?_, ?_⟩ <;> native_decide

def s1 : State := (Step.step Registry.hooks p none i1).toOption.get (by native_decide)
theorem ran1 : Step.step Registry.hooks p none i1 = .ok s1 := C5.toOption_ok (Option.some_get _).symm
def s2 : State := (Step.step Registry.hooks p (some s1) i2).toOption.get (by native_decide)
theorem ran2 : Step.step Registry.hooks p (some s1) i2 = .ok s2 := C5.toOption_ok (Option.some_get _).symm

def undoWork : ElementId := ⟨"UserTask_UndoWork"⟩
def thrower : ElementId := ⟨"IntermediateThrow_All"⟩

def child : ScopeOccurrence := (s2.scopes.find? fun c => c.element == some undoWork).get (by native_decide)
theorem child_mem : child ∈ s2.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
def holder : ScopeOccurrence := (s2.scopes.find? fun h => child.parent == some h.id).get (by native_decide)
theorem holder_mem : holder ∈ s2.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
theorem linked : child.parent = some holder.id := by native_decide

/-- The holder is the throw's frame, owned by the throw's occurrence; `UserTask_UndoWork` is a root-level compensation
handler; a run in the frame holds its record running in the child (what a frame edge would read). -/
theorem shape : holder.element = some thrower ∧ State.eventFrame p holder = true ∧ holder.occurrence.isSome = true ∧
    child.element = some undoWork ∧ ilParent p undoWork = none ∧ handles p undoWork = true ∧
    compensationEsp p thrower = false ∧
    (s2.slots.compensation.runs.any fun run => decide (run.scope = holder.id) &&
      (run.running[child.id]?).any fun record => decide (record.handler = some undoWork)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Control: the state before nests under reason C (and so under the edge). -/
theorem before_nests : Nests p s1 := Check.nests_of (by native_decide)

/-- **Neither reason C nor the edge places the reached pair**: no `PlacedIn` case places `UserTask_UndoWork` in the
throw's frame, and the frame is no Compensation Event Sub-Process. -/
theorem not_nestedC : ¬ NestedKeyC p s2 := by
  intro key
  cases key child child_mem holder holder_mem linked with
  | @intro id work named _ placed =>
    have same : id = undoWork := by rw [shape.2.2.2.1] at named; exact (Option.some.inj named).symm
    subst same
    cases bodied : work.body?.isSome with
    | false =>
      have b := Check.placed_complete (placed.rework (work' := .flow) (by rw [bodied]; rfl))
      have no : Check.placedB p holder .flow undoWork = false := by native_decide
      rw [no] at b; cases b
    | true =>
      have b := Check.placed_complete (placed.rework (work' := .multiInstance default) (by rw [bodied]; rfl))
      have no : Check.placedB p holder (.multiInstance default) undoWork = false := by native_decide
      rw [no] at b; cases b
  | @context id e _ _ _ held isEsp _ =>
    rw [shape.1] at held
    cases held
    rw [shape.2.2.2.2.2.2.1] at isEsp
    cases isEsp

theorem not_nested : ¬ NestedKey p s2 := fun key => not_nestedC (nestedKeyToC key)

#print axioms admitted
#print axioms options
#print axioms shape
#print axioms before_nests
#print axioms not_nestedC
#print axioms not_nested

end K5bCtxEdge.Frame
