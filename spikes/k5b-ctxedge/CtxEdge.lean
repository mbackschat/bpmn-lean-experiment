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

/-! ## Resume (#422 decision): `dropWithin` on the `orderInvariant` domain

The witness `fixtures/drop-root-error-oi.program.json` is `review-c/ctxedge/models/drop-root-error.bpmn` (the C5 model
with a parallel branch `UserTask_Fail` into an Error End and a root-level interrupting Error Event Sub-Process) compiled
under `bpmn-2.0.2`, with `interruptedScopeEnd := completed`, a value every schedule admits (`Admission/Profile.lean`),
and `branchSchedule := orderInvariant`. The four committed states are `Step.step`'s; the fifth input's closure is opened as
`Proofs.Concurrency.OpensAttempt` opens a command (`advanceClock` on the cleared state, `admitHead`, the input's
`microStep`) and run by the closure relation's `fire`, each unit the first enabled one. -/

namespace K5bCtxEdge.Drop

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency K5bCtxEdge

def pair : Program × List Input :=
  (C5.read (include_str "fixtures/drop-root-error-oi.program.json")
    (include_str "fixtures/drop-root-error-oi.stimuli.json")).toOption.get (by native_decide)
def p : Program := pair.1
def inputAt (n : Nat) (h : (pair.2[n]?).isSome = true) : Input := (pair.2[n]?).get h
def i1 : Input := inputAt 0 (by native_decide)
def i2 : Input := inputAt 1 (by native_decide)
def i3 : Input := inputAt 2 (by native_decide)
def i4 : Input := inputAt 3 (by native_decide)
def i5 : Input := inputAt 4 (by native_decide)

theorem admitted : AdmissionRegistry.admit p = none := by native_decide
theorem scheduled : p.options.branchSchedule = .orderInvariant ∧ p.options.localValues = .outputSet ∧
    p.options.interruptedScopeEnd = .completed := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

def s1 : State := (Step.step Registry.hooks p none i1).toOption.get (by native_decide)
theorem ran1 : Step.step Registry.hooks p none i1 = .ok s1 := C5.toOption_ok (Option.some_get _).symm
def s2 : State := (Step.step Registry.hooks p (some s1) i2).toOption.get (by native_decide)
theorem ran2 : Step.step Registry.hooks p (some s1) i2 = .ok s2 := C5.toOption_ok (Option.some_get _).symm
def s3 : State := (Step.step Registry.hooks p (some s2) i3).toOption.get (by native_decide)
theorem ran3 : Step.step Registry.hooks p (some s2) i3 = .ok s3 := C5.toOption_ok (Option.some_get _).symm
def s4 : State := (Step.step Registry.hooks p (some s3) i4).toOption.get (by native_decide)
theorem ran4 : Step.step Registry.hooks p (some s3) i4 = .ok s4 := C5.toOption_ok (Option.some_get _).symm
def s5 : State := (Step.step Registry.hooks p (some s4) i5).toOption.get (by native_decide)
theorem ran5 : Step.step Registry.hooks p (some s4) i5 = .ok s5 := C5.toOption_ok (Option.some_get _).symm

abbrev ctx : Ctx := Laws.Step.inputCtx Registry.hooks p (some s4) i5
def data : CommandInput := (match i5 with | .command d => some d | _ => none).get (by native_decide)
def cleared : State := { s4 with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s4.nextOrder }
def clocked : State := (advanceClock (inputHead i5).2.1 cleared).toOption.get (by native_decide)
theorem admitHead_ok : (admitHead Registry.hooks ctx (inputHead i5).1 (inputHead i5).2.2.2.2).toOption = some () := by
  native_decide
def start : State := (microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead i5).1) none State.root
  (command Registry.hooks ctx data) clocked).toOption.get (by native_decide)

def toUnit : Step.Enabled → ClosureUnit
  | .signal u _ _ => .signal u
  | .token u _ => .token u
  | .idle scope => .idle scope.id

def pickUnit (draining : Option UnitKey) (s : State) : Option ClosureUnit :=
  ((Step.enabledUnits s draining (Step.idleChecks s) ++ rootFirst s).head?).map toUnit

def walk : Nat → Option UnitKey → State → List (ClosureUnit × Option UnitKey × State)
  | 0, _, _ => []
  | n + 1, draining, s => match pickUnit draining s with
    | none => []
    | some u => match fire Registry.hooks ctx draining u s with
      | some (.ok (_, m)) => (u, draining, m) :: walk n u.draining m
      | _ => []

def unitName : ClosureUnit → String
  | .signal _ => "signal"
  | .token _ => "token"
  | .idle _ => "idle"
  | .round => "round"
  | .finish => "finish"

def okOf {α : Type} : Option (Except Failure α) → Option α
  | some (.ok r) => some r
  | _ => none

theorem okOf_eq {α : Type} {o : Option (Except Failure α)} {r : α} (h : okOf o = some r) : o = some (.ok r) := by
  match o, h with
  | some (.ok _), h => cases h; rfl

def runningB (s : State) : Bool := match s.status with | .running => true | _ => false
theorem running_of {s : State} (b : runningB s = true) : s.status = .running := by
  unfold runningB at b; split at b <;> simp_all

def u1 : ClosureUnit := (pickUnit none start).get (by native_decide)
def r1 : List UnitKey × State := (okOf (fire Registry.hooks ctx none u1 start)).get (by native_decide)
def a1 : State := r1.2
def u2 : ClosureUnit := (pickUnit u1.draining a1).get (by native_decide)
def r2 : List UnitKey × State := (okOf (fire Registry.hooks ctx u1.draining u2 a1)).get (by native_decide)
def a2 : State := r2.2
def u3 : ClosureUnit := (pickUnit u2.draining a2).get (by native_decide)
def r3 : List UnitKey × State := (okOf (fire Registry.hooks ctx u2.draining u3 a2)).get (by native_decide)
def a3 : State := r3.2

theorem fire1 : fire Registry.hooks ctx none u1 start = some (.ok (r1.1, a1)) := okOf_eq (Option.some_get _).symm
theorem fire2 : fire Registry.hooks ctx u1.draining u2 a1 = some (.ok (r2.1, a2)) := okOf_eq (Option.some_get _).symm
theorem fire3 : fire Registry.hooks ctx u2.draining u3 a2 = some (.ok (r3.1, a3)) := okOf_eq (Option.some_get _).symm

/-- The opening is `OpensAttempt`'s command form: `admitHead` passes (`admitHead_ok`), and the input's micro-step ran. -/
theorem opened : microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead i5).1) none State.root
    (command Registry.hooks ctx data) clocked = .ok start := C5.toOption_ok (Option.some_get _).symm
theorem clockedOk : advanceClock (inputHead i5).2.1 cleared = .ok clocked := C5.toOption_ok (Option.some_get _).symm

/-- **The closure relation reaches `a3` from the opening** by three units, each the first enabled one. -/
theorem reaches : Reaches Registry.hooks ctx none (Step.RunLog.record {} (UnitKey.ofRoot .input)) start u3.draining
    (recorded (recorded (recorded (Step.RunLog.record {} (UnitKey.ofRoot .input)) r1.1) r2.1) r3.1) a3 :=
  .step (running_of (by native_decide)) fire1 (.step (running_of (by native_decide)) fire2
    (.step (running_of (by native_decide)) fire3 (.refl _ _ _)))

/-- The third unit is a queued raise (the Error End's), with the interrupting root Event Sub-Process its catcher. -/
def raiseB : Bool := match u3 with
  | .signal k => match a2.queuedSignals[k]? with
    | some (.raise _ _) => true
    | _ => false
  | _ => false
theorem third_is_raise : raiseB = true := by native_decide

def undoTask : ElementId := ⟨"UserTask_UndoTask"⟩
def child : ScopeOccurrence := (a3.scopes.find? fun c => c.element == some undoTask).get (by native_decide)
theorem child_mem : child ∈ a3.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
def holder : ScopeOccurrence := (a3.scopes.find? fun h => child.parent == some h.id).get (by native_decide)
theorem holder_mem : holder ∈ a3.scopes := List.mem_of_find?_eq_some (Option.some_get _).symm
theorem linked : child.parent = some holder.id := by native_decide
theorem shape : child.element = some undoTask ∧ holder.element = some ⟨"EventSubProcess_Group"⟩ ∧
    compensationEsp p ⟨"EventSubProcess_Group"⟩ = true ∧ a3.slots.compensation.runs.isEmpty = true ∧
    a2.slots.compensation.runs.isEmpty = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Controls: the edge holds at the committed `s4`, at `a1` and `a2` (the micro-step before the raise), and at the
committed `s5` (the interruption has left the context). -/
theorem around : NestsC p s4 ∧ NestsC p a1 ∧ NestsC p a2 ∧ NestsC p s5 :=
  ⟨⟨keyC_of (by native_decide), placed_of (by native_decide)⟩, ⟨keyC_of (by native_decide), placed_of (by native_decide)⟩,
    ⟨keyC_of (by native_decide), placed_of (by native_decide)⟩, ⟨keyC_of (by native_decide), placed_of (by native_decide)⟩⟩

/-- **The raise's micro-step breaks the edge**: at `a3` the handler context stands under the Compensation Event
Sub-Process's scope occurrence and no run holds a record (`dropWithin` dropped them; the interruption is queued). -/
theorem orphan : ¬ NestedKeyC p a3 := by
  intro key
  cases key child child_mem holder holder_mem linked with
  | @intro id work named _ placed =>
    have same : id = undoTask := by rw [shape.1] at named; exact (Option.some.inj named).symm
    subst same
    cases bodied : work.body?.isSome with
    | false =>
      have b := Check.placed_complete (placed.rework (work' := .flow) (by rw [bodied]; rfl))
      have no : Check.placedB p holder .flow undoTask = false := by native_decide
      rw [no] at b; cases b
    | true =>
      have b := Check.placed_complete (placed.rework (work' := .multiInstance default) (by rw [bodied]; rfl))
      have no : Check.placedB p holder (.multiInstance default) undoTask = false := by native_decide
      rw [no] at b; cases b
  | @context id e _ _ _ _ _ holding =>
    obtain ⟨run, member, _⟩ := holding
    have empty := shape.2.2.2.1
    rw [List.isEmpty_iff] at empty
    rw [empty] at member
    cases member

/-- Negative control: the same pair with the runs `a2` held, which the raise dropped, is placed by the edge, so the
refutation rests on the dropped run alone. -/
theorem control_restored : EnteredUnderC p a2.slots.compensation.runs holder child := context_of (by native_decide)

#print axioms reaches
#print axioms third_is_raise
#print axioms around
#print axioms orphan
#print axioms control_restored
#print axioms admitted
#print axioms scheduled

end K5bCtxEdge.Drop

/-! ## Resume item 2: the removal half (`MayRemove.begun`), measured

`removes_of_run` (T55) concludes `Removes` from `NestedKey` by `Removal.covered_child`. Under the edge a handler context's
work is not removed by the region that removes its holder, only may be (`MayRemove.begun`), so the bridge's `.context`
step concludes the weaker `CoveredM`. `covered_context` proves that step from one isolated premise, `Begun`: a thrower the
region may remove that `Compensates` and whose `HandlersOf` holds of the context's handler. `C5Begun` supplies `Begun`
at the C5 witness from the program alone; what no state invariant of today supplies in general is the link from the
holding run to that thrower (see the report). -/

namespace K5bCtxEdge.Removal

open Kernel Kernel.Laws.Flow Kernel.Laws.State Kernel.Proofs.Concurrency.Removal

/-- `Covered` with `MayRemove` for `Removes`: every element whose work may lie in `holder` is one `region` may remove. -/
def CoveredM (program : Program) (region : Region) (anchor holder : ScopeOccurrence) : Prop :=
  ∀ work id, LiesIn program holder work id → (program.element? id).isSome = true →
    MayRemove program region id ∨ (region.inclusive = false ∧ anchor.element = some id)

/-- The premise `MayRemove.begun` needs beyond the scope tree: a thrower of the program the region may remove, which
`Compensates`, and of which the handler `handler` is one of the `HandlersOf`. -/
def Begun (program : Program) (region : Region) (handler : ElementId) : Prop :=
  ∃ thrower element, thrower ∈ program.elements ∧ Compensates program thrower ∧ HandlersOf program thrower element ∧
    MayRemove program region thrower.header.id ∧ element.header.id = handler

/-- **The edge's removal step**: work lying in a handler context is work the region may remove, given `Begun`. -/
theorem covered_context {program : Program} {region : Region} {anchor child : ScopeOccurrence} {handler : ElementId}
    (named : child.element = some handler) (begun : Begun program region handler) :
    CoveredM program region anchor child := by
  obtain ⟨thrower, hel, member, comp, handlers, may, hid⟩ := begun
  intro _ id lies known
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  refine .inl ?_
  cases lies with
  | root none_ _ _ => rw [named] at none_; cases none_
  | top none_ _ => rw [named] at none_; cases none_
  | inside named' parent =>
    rw [named] at named'
    cases named'
    rw [ilParent_of_element here] at parent
    exact .begun member comp handlers may here (.inr (hid ▸ .parent here parent))
  | self self _ =>
    rw [named] at self
    cases self
    exact .begun member comp handlers may here (.inl hid.symm)
  | called _ named' found activity works placed _ processOf only same =>
    rw [placeHeader?_of_element here] at placed
    cases placed
    have bound_mem := only ▸ List.mem_singleton_self _
    rw [named] at named'
    cases named'
    have callIs : (program.element? handler).isSome = true := by rw [found]; rfl
    exact .called here processOf (Laws.IL.element?_mem found) (calls_of activity works bound_mem same)
      (by rw [Laws.IL.element?_header found]
          exact .begun member comp handlers may found (.inl hid.symm))

#print axioms covered_context

end K5bCtxEdge.Removal

namespace K5bCtxEdge.C5Begun

open Kernel Kernel.Laws.Flow Kernel.Laws.State K5bCtxEdge.Removal

abbrev p : Program := K5bCtxEdge.C5.p

def idOf (name : String) : ElementId := ⟨name⟩
def esp : ElementId := idOf "EventSubProcess_Group"
def group : ElementId := idOf "SubProcess_Group"
def fromEsp : ElementId := idOf "IntermediateThrow_FromEsp"
def undo : ElementId := idOf "UserTask_UndoTask"
def task : ElementId := idOf "UserTask_Task"

theorem espIs : (p.element? esp).isSome = true := by native_decide
theorem groupIs : (p.element? group).isSome = true := by native_decide
theorem fromIs : (p.element? fromEsp).isSome = true := by native_decide
theorem undoIs : (p.element? undo).isSome = true := by native_decide
theorem taskIs : (p.element? task).isSome = true := by native_decide
def eEsp : Element := (p.element? esp).get espIs
def eGroup : Element := (p.element? group).get groupIs
def eFrom : Element := (p.element? fromEsp).get fromIs
def eUndo : Element := (p.element? undo).get undoIs
def eTask : Element := (p.element? task).get taskIs
theorem fEsp : p.element? esp = some eEsp := (Option.some_get _).symm
theorem fGroup : p.element? group = some eGroup := (Option.some_get _).symm
theorem fFrom : p.element? fromEsp = some eFrom := (Option.some_get _).symm
theorem fUndo : p.element? undo = some eUndo := (Option.some_get _).symm
theorem fTask : p.element? task = some eTask := (Option.some_get _).symm

/-- The parent chain of `id`, `fuel` steps deep. -/
def chain : Nat → ElementId → List ElementId
  | 0, _ => []
  | n + 1, id => match (p.element? id).bind (·.header.parent) with
    | some up => up :: chain n up
    | none => []

def F : Nat := 8

theorem closed : ∀ e ∈ p.elements, ∀ m ∈ chain F e.header.id, ∀ y ∈ chain F m, y ∈ chain F e.header.id := by
  native_decide

theorem within_chain {x y : ElementId} (w : Within p x y) : y ∈ chain F x ∧ (p.element? x).isSome = true := by
  induction w with
  | @parent inner outer element here parent =>
    refine ⟨?_, by rw [here]; rfl⟩
    have e : chain F inner = outer :: chain (F - 1) outer := by
      show (match (p.element? inner).bind (·.header.parent) with
        | some up => up :: chain 7 up | none => []) = _
      simp [here, parent]; rfl
    rw [e]; exact List.mem_cons_self
  | @trans inner middle outer _ _ ih1 ih2 =>
    refine ⟨?_, ih1.2⟩
    obtain ⟨el, here⟩ := Option.isSome_iff_exists.mp ih1.2
    have mem := Laws.IL.element?_mem here
    have hid := Laws.IL.element?_header here
    have c := closed el mem middle (hid ▸ ih1.1) outer ih2.1
    rwa [hid] at c

theorem espStart : ∃ subscription, EventSubProcessStart eEsp subscription := by
  have h : (eEsp.scope?.bind fun (_, payload) => payload.kind.start?).isSome = true := by native_decide
  obtain ⟨sub, hs⟩ := Option.isSome_iff_exists.mp h
  cases sc : eEsp.scope? with
  | none => rw [sc] at hs; cases hs
  | some hp =>
    rw [sc] at hs
    exact ⟨sub, hp.1, hp.2, by rw [sc], hs⟩

theorem groupNotEsp : ¬ EventSubProcess eGroup := by
  rintro ⟨sub, header, payload, sc, start⟩
  have h : (eGroup.scope?.bind fun (_, payload) => payload.kind.start?).isNone = true := by native_decide
  rw [sc] at h; simp [start] at h

theorem chainFrom : chain F fromEsp = [esp, group] := by native_decide

theorem level : HandlerLevel p eFrom (some group) (p.children (some group)) := by
  refine .inl ⟨eGroup, ⟨?_, ?_⟩, groupNotEsp, ?_, ?_, ?_⟩
  · rw [Laws.IL.element?_header fFrom, Laws.IL.element?_header fGroup]
    exact .trans (.parent fFrom (by native_decide : eFrom.header.parent = some esp))
      (.parent fEsp (by native_decide : eEsp.header.parent = some group))
  · rw [Laws.IL.element?_header fGroup]; exact fGroup
  · intro inner ⟨w, found⟩ w'
    have c := (within_chain w).1
    rw [Laws.IL.element?_header fFrom, chainFrom] at c
    have c' := (within_chain w').1
    rw [Laws.IL.element?_header fGroup] at c'
    rcases List.mem_cons.mp c with is | rest
    · rw [is] at found; rw [fEsp] at found; cases found; exact espStart
    · rw [List.mem_singleton] at rest
      rw [rest] at c'
      have : chain F group = [] := by native_decide
      rw [this] at c'; cases c'
  · rw [Laws.IL.element?_header fGroup]
  · rw [Laws.IL.element?_header fGroup]

theorem handler : Handler eUndo := .inl (by native_decide)

theorem declared : DeclaredIn p (p.children (some group)) eUndo :=
  .here (List.mem_filter.mpr ⟨Laws.IL.element?_mem fUndo, by native_decide⟩)

theorem subject : SubjectOf p eUndo task :=
  .inl ⟨eTask, Laws.IL.element?_mem fTask, by native_decide, (Laws.IL.element?_header fTask).symm⟩

theorem handlersOf : HandlersOf p eFrom eUndo :=
  ⟨handler, .inl ⟨some group, _, level, declared, task, eTask, subject, fTask, by
    rw [(by native_decide : eTask.header.parent = some group)]; exact .here⟩⟩

theorem compensates : Compensates p eFrom := by
  have h : (eFrom.event?.bind fun (_, payload) => payload.throw?).isSome = true := by native_decide
  obtain ⟨thrown, ht⟩ := Option.isSome_iff_exists.mp h
  have k : (match eFrom.event?.bind fun (_, payload) => payload.throw? with
    | some (.compensation _) => true | _ => false) = true := by native_decide
  rw [ht] at k
  cases ev : eFrom.event? with
  | none => rw [ev] at ht; cases ht
  | some hp =>
    rw [ev] at ht
    refine .inl ⟨thrown, ⟨hp.1, hp.2, by rw [ev], ht⟩, ?_⟩
    cases thrown <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl | simp at k

/-- A region the Compensation Event Sub-Process's occurrence bounds, holding not its root: a removal inside it. -/
def region : Region := { source := fromEsp, root := some esp, inclusive := false }

theorem mayThrower : MayRemove p region eFrom.header.id := .removes (.inside rfl
  (by rw [Laws.IL.element?_header fFrom]; exact fFrom) fEsp
  (by rw [Laws.IL.element?_header fFrom]; exact .parent fFrom (by native_decide)))

/-- **`Begun` at the C5 witness** from the program alone. -/
theorem begun : Begun p region undo :=
  ⟨eFrom, eUndo, Laws.IL.element?_mem fFrom, compensates, handlersOf, mayThrower, Laws.IL.element?_header fUndo⟩

/-- Control: the region does not statically remove the handler, so the removal step needs `begun`. -/
theorem undo_outside : ¬ Removes p region undo := by
  intro r
  cases r with
  | everything e => cases e
  | host _ inc _ => cases inc
  | inside root _ _ w =>
    cases root
    have c := (within_chain w).1
    have : chain F undo = [group] := by native_decide
    rw [this] at c
    simp [esp, group, idOf] at c
  | level root => cases root
  | called here proc _ _ _ =>
    rw [fUndo] at here; cases here
    have none_ : p.processOf eUndo.header = none := by native_decide
    rw [none_] at proc; cases proc

#print axioms begun
#print axioms undo_outside

end K5bCtxEdge.C5Begun

namespace K5bCtxEdge.DropBegun

open Kernel Kernel.Laws.Flow Kernel.Laws.State K5bCtxEdge.Removal

abbrev p : Program := K5bCtxEdge.Drop.p

def idOf (name : String) : ElementId := ⟨name⟩
def esp : ElementId := idOf "EventSubProcess_Group"
def group : ElementId := idOf "SubProcess_Group"
def fromEsp : ElementId := idOf "IntermediateThrow_FromEsp"
def undo : ElementId := idOf "UserTask_UndoTask"
def task : ElementId := idOf "UserTask_Task"

theorem espIs : (p.element? esp).isSome = true := by native_decide
theorem groupIs : (p.element? group).isSome = true := by native_decide
theorem fromIs : (p.element? fromEsp).isSome = true := by native_decide
theorem undoIs : (p.element? undo).isSome = true := by native_decide
theorem taskIs : (p.element? task).isSome = true := by native_decide
def eEsp : Element := (p.element? esp).get espIs
def eGroup : Element := (p.element? group).get groupIs
def eFrom : Element := (p.element? fromEsp).get fromIs
def eUndo : Element := (p.element? undo).get undoIs
def eTask : Element := (p.element? task).get taskIs
theorem fEsp : p.element? esp = some eEsp := (Option.some_get _).symm
theorem fGroup : p.element? group = some eGroup := (Option.some_get _).symm
theorem fFrom : p.element? fromEsp = some eFrom := (Option.some_get _).symm
theorem fUndo : p.element? undo = some eUndo := (Option.some_get _).symm
theorem fTask : p.element? task = some eTask := (Option.some_get _).symm

/-- The parent chain of `id`, `fuel` steps deep. -/
def chain : Nat → ElementId → List ElementId
  | 0, _ => []
  | n + 1, id => match (p.element? id).bind (·.header.parent) with
    | some up => up :: chain n up
    | none => []

def F : Nat := 8

theorem closed : ∀ e ∈ p.elements, ∀ m ∈ chain F e.header.id, ∀ y ∈ chain F m, y ∈ chain F e.header.id := by
  native_decide

theorem within_chain {x y : ElementId} (w : Within p x y) : y ∈ chain F x ∧ (p.element? x).isSome = true := by
  induction w with
  | @parent inner outer element here parent =>
    refine ⟨?_, by rw [here]; rfl⟩
    have e : chain F inner = outer :: chain (F - 1) outer := by
      show (match (p.element? inner).bind (·.header.parent) with
        | some up => up :: chain 7 up | none => []) = _
      simp [here, parent]; rfl
    rw [e]; exact List.mem_cons_self
  | @trans inner middle outer _ _ ih1 ih2 =>
    refine ⟨?_, ih1.2⟩
    obtain ⟨el, here⟩ := Option.isSome_iff_exists.mp ih1.2
    have mem := Laws.IL.element?_mem here
    have hid := Laws.IL.element?_header here
    have c := closed el mem middle (hid ▸ ih1.1) outer ih2.1
    rwa [hid] at c

theorem espStart : ∃ subscription, EventSubProcessStart eEsp subscription := by
  have h : (eEsp.scope?.bind fun (_, payload) => payload.kind.start?).isSome = true := by native_decide
  obtain ⟨sub, hs⟩ := Option.isSome_iff_exists.mp h
  cases sc : eEsp.scope? with
  | none => rw [sc] at hs; cases hs
  | some hp =>
    rw [sc] at hs
    exact ⟨sub, hp.1, hp.2, by rw [sc], hs⟩

theorem groupNotEsp : ¬ EventSubProcess eGroup := by
  rintro ⟨sub, header, payload, sc, start⟩
  have h : (eGroup.scope?.bind fun (_, payload) => payload.kind.start?).isNone = true := by native_decide
  rw [sc] at h; simp [start] at h

theorem chainFrom : chain F fromEsp = [esp, group] := by native_decide

theorem level : HandlerLevel p eFrom (some group) (p.children (some group)) := by
  refine .inl ⟨eGroup, ⟨?_, ?_⟩, groupNotEsp, ?_, ?_, ?_⟩
  · rw [Laws.IL.element?_header fFrom, Laws.IL.element?_header fGroup]
    exact .trans (.parent fFrom (by native_decide : eFrom.header.parent = some esp))
      (.parent fEsp (by native_decide : eEsp.header.parent = some group))
  · rw [Laws.IL.element?_header fGroup]; exact fGroup
  · intro inner ⟨w, found⟩ w'
    have c := (within_chain w).1
    rw [Laws.IL.element?_header fFrom, chainFrom] at c
    have c' := (within_chain w').1
    rw [Laws.IL.element?_header fGroup] at c'
    rcases List.mem_cons.mp c with is | rest
    · rw [is] at found; rw [fEsp] at found; cases found; exact espStart
    · rw [List.mem_singleton] at rest
      rw [rest] at c'
      have : chain F group = [] := by native_decide
      rw [this] at c'; cases c'
  · rw [Laws.IL.element?_header fGroup]
  · rw [Laws.IL.element?_header fGroup]

theorem handler : Handler eUndo := .inl (by native_decide)

theorem declared : DeclaredIn p (p.children (some group)) eUndo :=
  .here (List.mem_filter.mpr ⟨Laws.IL.element?_mem fUndo, by native_decide⟩)

theorem subject : SubjectOf p eUndo task :=
  .inl ⟨eTask, Laws.IL.element?_mem fTask, by native_decide, (Laws.IL.element?_header fTask).symm⟩

theorem handlersOf : HandlersOf p eFrom eUndo :=
  ⟨handler, .inl ⟨some group, _, level, declared, task, eTask, subject, fTask, by
    rw [(by native_decide : eTask.header.parent = some group)]; exact .here⟩⟩

theorem compensates : Compensates p eFrom := by
  have h : (eFrom.event?.bind fun (_, payload) => payload.throw?).isSome = true := by native_decide
  obtain ⟨thrown, ht⟩ := Option.isSome_iff_exists.mp h
  have k : (match eFrom.event?.bind fun (_, payload) => payload.throw? with
    | some (.compensation _) => true | _ => false) = true := by native_decide
  rw [ht] at k
  cases ev : eFrom.event? with
  | none => rw [ev] at ht; cases ht
  | some hp =>
    rw [ev] at ht
    refine .inl ⟨thrown, ⟨hp.1, hp.2, by rw [ev], ht⟩, ?_⟩
    cases thrown <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl | simp at k

/-- A region the Compensation Event Sub-Process's occurrence bounds, holding not its root: a removal inside it. -/
def region : Region := { source := fromEsp, root := some esp, inclusive := false }

theorem mayThrower : MayRemove p region eFrom.header.id := .removes (.inside rfl
  (by rw [Laws.IL.element?_header fFrom]; exact fFrom) fEsp
  (by rw [Laws.IL.element?_header fFrom]; exact .parent fFrom (by native_decide)))

/-- **`Begun` at the C5 witness** from the program alone. -/
theorem begun : Begun p region undo :=
  ⟨eFrom, eUndo, Laws.IL.element?_mem fFrom, compensates, handlersOf, mayThrower, Laws.IL.element?_header fUndo⟩

/-- Control: the region does not statically remove the handler, so the removal step needs `begun`. -/
theorem undo_outside : ¬ Removes p region undo := by
  intro r
  cases r with
  | everything e => cases e
  | host _ inc _ => cases inc
  | inside root _ _ w =>
    cases root
    have c := (within_chain w).1
    have : chain F undo = [group] := by native_decide
    rw [this] at c
    simp [esp, group, idOf] at c
  | level root => cases root
  | called here proc _ _ _ =>
    rw [fUndo] at here; cases here
    have none_ : p.processOf eUndo.header = none := by native_decide
    rw [none_] at proc; cases proc

#print axioms begun
#print axioms undo_outside

end K5bCtxEdge.DropBegun

/-! ## Resume 2, item 2c: `Begun` from the run's own trigger, the value an owner-set `thrower` field would hold

The holding run's trigger names the thrower (`run4.trigger.element`, the value `throwerOf` would store at `compensate`);
`Begun` follows from it and the program's static facts. The negative control injects a run whose trigger names
`UserTask_Pause`, an element that no `Compensates` holds of, so the same derivation has no thrower. -/

namespace K5bCtxEdge.C5Field

open Kernel Kernel.Laws.Flow Kernel.Laws.State K5bCtxEdge.Removal K5bCtxEdge.C5Begun

/-- The run holding the context names the Event Sub-Process's own throw, which lies directly in the holder's element. -/
theorem field : K5bCtxEdge.C5.run4.trigger.element = fromEsp ∧ eFrom.header.parent = K5bCtxEdge.C5.holder.element := by
  refine ⟨?_, ?_⟩ <;> native_decide

/-- **`Begun` from the field**: any thrower the run names that is `eFrom`'s identifier gives `Begun`. -/
theorem begun_of_field {t : ElementId} (named : t = K5bCtxEdge.C5.run4.trigger.element) (found : p.element? t = some eFrom) :
    Begun p region undo :=
  ⟨eFrom, eUndo, Laws.IL.element?_mem found, compensates, handlersOf, mayThrower, Laws.IL.element?_header fUndo⟩

theorem begun_here : Begun p region undo := begun_of_field rfl (by rw [field.1]; exact fFrom)

def pause : ElementId := idOf "UserTask_Pause"
theorem pauseIs : (p.element? pause).isSome = true := by native_decide
def ePause : Element := (p.element? pause).get pauseIs
/-- The injected run: the same run with its trigger renamed to `UserTask_Pause`. -/
def injected : CompensationRun := { K5bCtxEdge.C5.run4 with trigger := { K5bCtxEdge.C5.run4.trigger with element := pause } }

/-- **Negative control**: the injected run's named element `Compensates` not, so it supplies no `Begun` thrower. -/
theorem control_injected : injected.trigger.element = pause ∧ ¬ Compensates p ePause := by
  refine ⟨rfl, ?_⟩
  have none_ : ePause.event? = none := by native_decide
  have mode : (match p.options.errorExitCompensation with | .compensatesContained => true | _ => false) = false := by
    native_decide
  rintro (⟨_, ⟨_, _, ev, _⟩, _⟩ | ⟨contained, _⟩)
  · rw [none_] at ev; cases ev
  · rw [contained] at mode; cases mode

#print axioms begun_here
#print axioms control_injected

end K5bCtxEdge.C5Field

namespace K5bCtxEdge.DropField

open Kernel Kernel.Laws.Flow Kernel.Laws.State K5bCtxEdge.Removal K5bCtxEdge.DropBegun

/-- The run in the Event Sub-Process's occurrence at `a2`, the state before the raise, holding the context. -/
def run2 : CompensationRun := (K5bCtxEdge.Drop.a2.slots.compensation.runs.find? fun run =>
  decide (run.running.contains K5bCtxEdge.Drop.child.id)).get (by native_decide)
theorem field : run2.trigger.element = fromEsp := by native_decide
theorem begun_here : Begun p region undo :=
  ⟨eFrom, eUndo, Laws.IL.element?_mem fFrom, compensates, handlersOf, mayThrower, Laws.IL.element?_header fUndo⟩

#print axioms begun_here
#print axioms field

end K5bCtxEdge.DropField


/-! ## Resume 3, M2a: an IL-static edge for `NestedKey`

The new case reads the IL and the child's and holder's `element` only, never a run: the child's element is a
compensation handler the IL lists for the holder's element. A handler is listed for a level `L` when its subject (the
Activity naming it in `compensationHandlers`, or the parent Scope of a Compensation Event Sub-Process) has its IL parent
in `L`'s reference levels (`refLevels`), the levels whose records a throw standing in an occurrence of `L` sees:
`visibleScopes` read statically. An Event Sub-Process or an Event's frame sees outward, the next level up; a handler's own
context sees its subjects' interiors, whose records `beginHandler` moved in; any other level sees itself. -/

namespace K5bCtxEdge.Listed

open Kernel Kernel.Laws.State

def anyEsp (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any fun element => element.scope?.any fun (_, payload) => payload.kind.start?.isSome

def eventElement (program : Program) (id : ElementId) : Bool := (program.element? id).any fun element => element.event?.isSome

/-- The subjects a handler compensates: Activities naming it, or a Compensation Event Sub-Process's parent Scope. -/
def subjectsOf (program : Program) (handler : ElementId) : List ElementId :=
  (program.elements.filter fun s => ((s.envelope?.map (·.compensationHandlers)).getD []).contains handler).map
    (·.header.id) ++
  (if compensationEsp program handler then (ilParent program handler).toList else [])

/-- The levels whose records a throw standing in an occurrence of `level` sees (`Feature.Compensation.visibleScopes`
read on the IL), `fuel` steps outward. -/
def refLevels (program : Program) : Nat → Option ElementId → List (Option ElementId)
  | _, none => [none]
  | 0, some x => [some x]
  | fuel + 1, some x =>
    if handles program x then some x :: (subjectsOf program x).map some
    else if anyEsp program x || eventElement program x then some x :: refLevels program fuel (ilParent program x)
    else [some x]

/-- `handler` is listed for the holder level `level`: it is a handler of a subject lying at one of `level`'s reference
levels. -/
def listedB (program : Program) (level : Option ElementId) (handler : ElementId) : Bool :=
  handles program handler &&
    (subjectsOf program handler).any fun s => (refLevels program program.elements.length level).contains (ilParent program s)

inductive EnteredUnderL (program : Program) (holder child : ScopeOccurrence) : Prop where
  | intro {id : ElementId} {work : Continuation} : child.element = some id → (program.element? id).isSome = true →
      PlacedIn program holder work id → EnteredUnderL program holder child
  | listed {id : ElementId} : child.element = some id → (program.element? id).isSome = true →
      listedB program holder.element id = true → EnteredUnderL program holder child

def NestedKeyL (program : Program) (s : State) : Prop :=
  ∀ child ∈ s.scopes, ∀ holder ∈ s.scopes, child.parent = some holder.id → EnteredUnderL program holder child

/-- **Soundness**: the case places a context only for an element the IL lists for that holder: a compensation handler
with a subject whose IL parent is one of the holder's reference levels. -/
theorem listed_sound {program : Program} {holder child : ScopeOccurrence} {id : ElementId}
    (named : child.element = some id) (listed : listedB program holder.element id = true) :
    handles program id = true ∧ ∃ s ∈ subjectsOf program id,
      ilParent program s ∈ refLevels program program.elements.length holder.element := by
  unfold listedB at listed
  simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem] at listed
  exact ⟨listed.1, listed.2⟩

def keyLB (program : Program) (s : State) : Bool :=
  s.scopes.all fun child => s.scopes.all fun holder => child.parent != some holder.id ||
    (match child.element with
     | some id => (program.element? id).isSome && (Check.enteredB program holder id || listedB program holder.element id)
     | none => false)

theorem keyL_of {program : Program} {s : State} (b : keyLB program s = true) : NestedKeyL program s := by
  intro child inside holder held linked
  have one := List.all_eq_true.mp (List.all_eq_true.mp b child inside) holder held
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
  rcases one with ne | plain
  · exact (ne linked).elim
  · split at plain
    · rename_i id named
      simp only [Bool.and_eq_true, Bool.or_eq_true] at plain
      rcases plain.2 with entered | listed
      · unfold Check.enteredB at entered
        rcases Bool.or_eq_true_iff.mp entered with flowed | inst
        · exact .intro named plain.1 (Check.placed_of flowed)
        · exact .intro named plain.1 (Check.placed_of inst)
      · exact .listed named plain.1 listed
    · cases plain

/-! ### The witnesses: C5, Frame and Drop, through their real `Step.step` and `Reaches` states -/

theorem c5 : NestedKeyL C5.p C5.s4 := keyL_of (by native_decide)
theorem c5_all : NestedKeyL C5.p C5.s1 ∧ NestedKeyL C5.p C5.s2 ∧ NestedKeyL C5.p C5.s3 :=
  ⟨keyL_of (by native_decide), keyL_of (by native_decide), keyL_of (by native_decide)⟩
theorem frame : NestedKeyL Frame.p Frame.s2 := keyL_of (by native_decide)
theorem frame1 : NestedKeyL Frame.p Frame.s1 := keyL_of (by native_decide)
theorem drop_a3 : NestedKeyL Drop.p Drop.a3 := keyL_of (by native_decide)
theorem drop_rest : NestedKeyL Drop.p Drop.s4 ∧ NestedKeyL Drop.p Drop.a1 ∧ NestedKeyL Drop.p Drop.a2 ∧
    NestedKeyL Drop.p Drop.s5 :=
  ⟨keyL_of (by native_decide), keyL_of (by native_decide), keyL_of (by native_decide), keyL_of (by native_decide)⟩
/-- Every closure state of the Drop witness's opened command, under the kernel's own pick. -/
theorem drop_walk : ((Drop.walk 40 none Drop.start).all fun (_, _, m) => keyLB Drop.p m) = true := by native_decide

/-- The C5 pair is placed by the new case alone: reason C does not place it. -/
theorem c5_listed_only : Check.enteredB C5.p C5.holder ⟨"UserTask_UndoTask"⟩ = false ∧
    listedB C5.p C5.holder.element ⟨"UserTask_UndoTask"⟩ = true := by
  refine ⟨?_, ?_⟩ <;> native_decide

/-- **Injected negative control**: a scope occurrence of the non-handler `UserTask_Pause` under the same holder is not
placed, by either case. -/
def injected : ScopeOccurrence := { C5.child with element := some ⟨"UserTask_Pause"⟩ }
theorem control_injected : ¬ EnteredUnderL C5.p C5.holder injected := by
  intro entered
  cases entered with
  | @intro id work named known placed =>
    cases named
    cases bodied : work.body?.isSome with
    | false =>
      have b := Check.placed_complete (placed.rework (work' := .flow) (by rw [bodied]; rfl))
      have no : Check.placedB C5.p C5.holder .flow ⟨"UserTask_Pause"⟩ = false := by native_decide
      rw [no] at b; cases b
    | true =>
      have b := Check.placed_complete (placed.rework (work' := .multiInstance default) (by rw [bodied]; rfl))
      have no : Check.placedB C5.p C5.holder (.multiInstance default) ⟨"UserTask_Pause"⟩ = false := by native_decide
      rw [no] at b; cases b
  | @listed id named _ listed =>
    cases named
    have no : listedB C5.p C5.holder.element ⟨"UserTask_Pause"⟩ = false := by native_decide
    rw [no] at listed; cases listed

#print axioms listed_sound
#print axioms c5
#print axioms frame
#print axioms drop_a3
#print axioms drop_walk
#print axioms control_injected

end K5bCtxEdge.Listed

/-! ## Resume 3, M2b: a context no run holds whose removal no `Removes` case covers

The witness `fixtures/nested-esp-oi.*` (`review-c/ctxedge/m2c/nested-esp.bpmn`, compiled under `bpmn-2.0.2` with
`orderInvariant`, `outputSet` and `completed`): `UserTask_Task` (handler `UserTask_UndoTask`, at the process level)
completes; `UserTask_Fail`'s Error starts the interrupting Error Event Sub-Process `EventSubProcess_E`, which forks into a
Compensation throw `IntermediateThrow_InE` (its run, in E's occurrence, begins the handler in a context under E's
occurrence) and `UserTask_Fail2`; `UserTask_Fail2`'s Error is caught by `EventSubProcess_E2`, nested in E and
interrupting it, whose decided catch drops the run (`dropWithin` of E's occurrence) while the context stands. -/

namespace K5bCtxEdge.NestedEsp

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Flow Kernel.Proofs.Concurrency K5bCtxEdge

def pair : Program × List Input :=
  (C5.read (include_str "fixtures/nested-esp-oi.program.json")
    (include_str "fixtures/nested-esp-oi.stimuli.json")).toOption.get (by native_decide)
def p : Program := pair.1
def inputAt (n : Nat) (h : (pair.2[n]?).isSome = true) : Input := (pair.2[n]?).get h
def i1 : Input := inputAt 0 (by native_decide)
def i2 : Input := inputAt 1 (by native_decide)
def i3 : Input := inputAt 2 (by native_decide)
def i4 : Input := inputAt 3 (by native_decide)

theorem admitted : AdmissionRegistry.admit p = none := by native_decide
theorem scheduled : p.options.branchSchedule = .orderInvariant ∧ p.options.localValues = .outputSet ∧
    p.options.interruptedScopeEnd = .completed := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

def s1 : State := (Step.step Registry.hooks p none i1).toOption.get (by native_decide)
theorem ran1 : Step.step Registry.hooks p none i1 = .ok s1 := C5.toOption_ok (Option.some_get _).symm
def s2 : State := (Step.step Registry.hooks p (some s1) i2).toOption.get (by native_decide)
theorem ran2 : Step.step Registry.hooks p (some s1) i2 = .ok s2 := C5.toOption_ok (Option.some_get _).symm
def s3 : State := (Step.step Registry.hooks p (some s2) i3).toOption.get (by native_decide)
theorem ran3 : Step.step Registry.hooks p (some s2) i3 = .ok s3 := C5.toOption_ok (Option.some_get _).symm

abbrev ctx : Ctx := Laws.Step.inputCtx Registry.hooks p (some s3) i4
def data : CommandInput := (match i4 with | .command d => some d | _ => none).get (by native_decide)
def cleared : State := { s3 with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s3.nextOrder }
def clocked : State := (advanceClock (inputHead i4).2.1 cleared).toOption.get (by native_decide)
theorem clockedOk : advanceClock (inputHead i4).2.1 cleared = .ok clocked := C5.toOption_ok (Option.some_get _).symm
theorem admitHead_ok : (admitHead Registry.hooks ctx (inputHead i4).1 (inputHead i4).2.2.2.2).toOption = some () := by
  native_decide
def start : State := (microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead i4).1) none State.root
  (command Registry.hooks ctx data) clocked).toOption.get (by native_decide)
theorem opened : microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead i4).1) none State.root
    (command Registry.hooks ctx data) clocked = .ok start := C5.toOption_ok (Option.some_get _).symm

def pickUnit (draining : Option UnitKey) (s : State) : Option ClosureUnit :=
  ((Step.enabledUnits s draining (Step.idleChecks s) ++ rootFirst s).head?).map Drop.toUnit

def walk : Nat → Option UnitKey → State → List (ClosureUnit × Option UnitKey × State)
  | 0, _, _ => []
  | n + 1, draining, s => match pickUnit draining s with
    | none => []
    | some u => match fire Registry.hooks ctx draining u s with
      | some (.ok (_, m)) => (u, draining, m) :: walk n u.draining m
      | _ => []

def undoTask : ElementId := ⟨"UserTask_UndoTask"⟩
def standsB (s : State) : Bool := s.scopes.any fun c => c.element == some undoTask

def u1 : ClosureUnit := (pickUnit none start).get (by native_decide)
def r1 : List UnitKey × State := (Drop.okOf (fire Registry.hooks ctx none u1 start)).get (by native_decide)
def a1 : State := r1.2
def u2 : ClosureUnit := (pickUnit u1.draining a1).get (by native_decide)
def r2 : List UnitKey × State := (Drop.okOf (fire Registry.hooks ctx u1.draining u2 a1)).get (by native_decide)
def a2 : State := r2.2
def u3 : ClosureUnit := (pickUnit u2.draining a2).get (by native_decide)
def r3 : List UnitKey × State := (Drop.okOf (fire Registry.hooks ctx u2.draining u3 a2)).get (by native_decide)
def a3 : State := r3.2
theorem fire1 : fire Registry.hooks ctx none u1 start = some (.ok (r1.1, a1)) := Drop.okOf_eq (Option.some_get _).symm
theorem fire2 : fire Registry.hooks ctx u1.draining u2 a1 = some (.ok (r2.1, a2)) := Drop.okOf_eq (Option.some_get _).symm
theorem fire3 : fire Registry.hooks ctx u2.draining u3 a2 = some (.ok (r3.1, a3)) := Drop.okOf_eq (Option.some_get _).symm

/-- **The closure relation reaches `a3`** from the command's opening by three units, each the first enabled one. -/
theorem reaches : Reaches Registry.hooks ctx none (Step.RunLog.record {} (UnitKey.ofRoot .input)) start u3.draining
    (recorded (recorded (recorded (Step.RunLog.record {} (UnitKey.ofRoot .input)) r1.1) r2.1) r3.1) a3 :=
  .step (Drop.running_of (by native_decide)) fire1 (.step (Drop.running_of (by native_decide)) fire2
    (.step (Drop.running_of (by native_decide)) fire3 (.refl _ _ _)))

/-- The third unit is the queued raise of `UserTask_Fail2`'s Error; at `a2` a run held the context, at `a3` the context
stands under `EventSubProcess_E`'s occurrence and no run is left. -/
def raiseB : Bool := match u3 with
  | .signal k => match a2.queuedSignals[k]? with
    | some (.raise _ _) => true
    | _ => false
  | _ => false
theorem shape : raiseB = true ∧
    standsB a2 = true ∧ a2.slots.compensation.runs.isEmpty = false ∧
    standsB a3 = true ∧ a3.slots.compensation.runs.isEmpty = true ∧
    (a3.scopes.any fun c => c.element == some undoTask && (a3.scopes.any fun h =>
      c.parent == some h.id && h.element == some ⟨"EventSubProcess_E"⟩)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Reason C does not place the pair, at `a3` and already at the committed `s3`; the IL-static case (M2a) does, at every
state of the closure and at the commits. -/
theorem reasonC_fails : Check.nestsB p s3 = false ∧ Check.nestsB p a3 = false := by
  refine ⟨?_, ?_⟩ <;> native_decide
theorem listed_holds : Listed.NestedKeyL p s3 ∧ Listed.NestedKeyL p a3 ∧
    ((walk 40 none start).all fun (_, _, m) => Listed.keyLB p m) = true :=
  ⟨Listed.keyL_of (by native_decide), Listed.keyL_of (by native_decide), by native_decide⟩

/-- The region the interrupting `EventSubProcess_E2` removes: everything else in its parent `EventSubProcess_E`'s
interior (`Laws.Flow.Interrupts`), the root's own occurrence kept. -/
def region : Region := { source := ⟨"StartEvent_E2"⟩, root := some ⟨"EventSubProcess_E"⟩, inclusive := false }

def chain : Nat → ElementId → List ElementId
  | 0, _ => []
  | n + 1, id => match (p.element? id).bind (·.header.parent) with
    | some up => up :: chain n up
    | none => []

theorem closed : ∀ e ∈ p.elements, ∀ m ∈ chain 8 e.header.id, ∀ y ∈ chain 8 m, y ∈ chain 8 e.header.id := by
  native_decide

theorem within_chain {x y : ElementId} (w : Within p x y) : y ∈ chain 8 x ∧ (p.element? x).isSome = true := by
  induction w with
  | @parent inner outer element here parent =>
    refine ⟨?_, by rw [here]; rfl⟩
    have e : chain 8 inner = outer :: chain 7 outer := by
      show (match (p.element? inner).bind (·.header.parent) with
        | some up => up :: chain 7 up | none => []) = _
      simp [here, parent]
    rw [e]; exact List.mem_cons_self
  | @trans inner middle outer _ _ ih1 ih2 =>
    refine ⟨?_, ih1.2⟩
    obtain ⟨el, here⟩ := Option.isSome_iff_exists.mp ih1.2
    have mem := Laws.IL.element?_mem here
    have hid := Laws.IL.element?_header here
    have c := closed el mem middle (hid ▸ ih1.1) outer ih2.1
    rwa [hid] at c

/-- **The finding**: no `Removes` case covers the context's element for that region, so only `MayRemove.begun` can,
while no run holds the context at `a3` (`shape`). -/
theorem not_removes : ¬ Removes p region undoTask := by
  intro r
  cases r with
  | everything e => cases e
  | host _ inc _ => cases inc
  | inside root _ _ w =>
    cases root
    have c := (within_chain w).1
    have : chain 8 undoTask = [] := by native_decide
    rw [this] at c; cases c
  | level root => cases root
  | called here proc _ _ _ =>
    have all : (p.element? undoTask).all (fun (e : Element) => (p.processOf e.header).isNone) = true := by native_decide
    rw [here] at all
    simp only [Option.all_some, Option.isNone_iff_eq_none] at all
    rw [all] at proc; cases proc

/-- Control: the thrower `IntermediateThrow_InE` lies in E, so the region removes it (`Removes.inside`); a `begun` read
of the dropped run's trigger would have covered the handler while the run stood. -/
theorem thrower_removed : Removes p region ⟨"IntermediateThrow_InE"⟩ := by
  have f1 : (p.element? ⟨"IntermediateThrow_InE"⟩).isSome = true := by native_decide
  have f2 : (p.element? ⟨"EventSubProcess_E"⟩).isSome = true := by native_decide
  obtain ⟨e1, h1⟩ := Option.isSome_iff_exists.mp f1
  obtain ⟨e2, h2⟩ := Option.isSome_iff_exists.mp f2
  have par : e1.header.parent = some ⟨"EventSubProcess_E"⟩ := by
    have : (p.element? ⟨"IntermediateThrow_InE"⟩).map (·.header.parent) = some (some ⟨"EventSubProcess_E"⟩) := by
      native_decide
    rw [h1] at this; simpa using this
  exact .inside rfl h1 h2 (.parent h1 par)

/-- Resume 4: the committed state after the fourth input, and the stimuli with a completion of `UserTask_UndoTask` after
it (`nested-esp-oi-undo`). -/
def s4 : State := (Step.step Registry.hooks p (some s3) i4).toOption.get (by native_decide)
theorem ran4 : Step.step Registry.hooks p (some s3) i4 = .ok s4 := C5.toOption_ok (Option.some_get _).symm
def undoPair : Program × List Input :=
  (C5.read (include_str "fixtures/nested-esp-oi.program.json")
    (include_str "fixtures/nested-esp-oi-undo.stimuli.json")).toOption.get (by native_decide)
def undoIn : Input := (undoPair.2[4]?).get (by native_decide)
def handledIn : Input := (undoPair.2[5]?).get (by native_decide)
def waitsB (s : State) (e : ElementId) : Bool := (itemList s.openItems).any fun i => i.element == e
def rejectedCode : Outcome → Option String
  | .error (.rejected c) => some c
  | _ => none
def runningB (s : State) : Bool := match s.status with | .running => true | _ => false
def completedB (s : State) : Bool := match s.status with | .completed => true | _ => false
def completesB : Outcome → Bool
  | .ok s => completedB s
  | .error _ => false

/-- **The orphan lasts one unit.** The closure of the fourth input stands the context with a run through its second unit,
without one after the third (the raise, `shape`), and the fourth unit, `EventSubProcess_E2`'s interrupting begin, removes
it with its wait, though `not_removes` finds no static `Removes` case for it: the runtime removes the context as part of
`EventSubProcess_E`'s occurrence, which the IL-static region does not name. -/
theorem removed_at_fourth : ((walk 40 none start).map fun x => (standsB x.2.2, waitsB x.2.2 undoTask)) =
    [(true, true), (true, true), (true, true), (false, false), (false, false), (false, false)] := by native_decide

/-- At the commit `s4` the context is gone with no run and no wait, `UserTask_Handled` waits and the instance runs; a
completion of `UserTask_UndoTask` is rejected as `unknown-user-task`, and completing `UserTask_Handled` completes the
instance. -/
theorem s4_shape : standsB s4 = false ∧ s4.slots.compensation.runs.isEmpty = true ∧ waitsB s4 undoTask = false ∧
    waitsB s4 ⟨"UserTask_Handled"⟩ = true ∧ runningB s4 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide
theorem undo_rejected : rejectedCode (Step.step Registry.hooks p (some s4) undoIn) = some "unknown-user-task" := by
  native_decide
theorem handled_completes : completesB (Step.step Registry.hooks p (some s4) handledIn) = true := by native_decide

def u4 : ClosureUnit := (pickUnit u3.draining a3).get (by native_decide)
def r4 : List UnitKey × State := (Drop.okOf (fire Registry.hooks ctx u3.draining u4 a3)).get (by native_decide)
def a4 : State := r4.2
def request? : Option BeginRequest := match u4 with
  | .signal k => match a3.queuedSignals[k]? with
    | some (.begin r) => some r
    | _ => none
  | _ => none
def context3 : ScopeOccurrence := (a3.scopes.find? fun c => c.element == some undoTask).get (by native_decide)
def holderId : ScopeOccurrenceId := context3.parent.getD State.root
def e2 : ElementId := ⟨"EventSubProcess_E2"⟩
def espE : ElementId := ⟨"EventSubProcess_E"⟩
theorem fire4 : fire Registry.hooks ctx u3.draining u4 a3 = some (.ok (r4.1, a4)) := Drop.okOf_eq (Option.some_get _).symm

/-- **The real unit 4**: the closure reaches `a4` from the command's opening through `a3` by the fourth enabled unit. -/
theorem reaches4 : Reaches Registry.hooks ctx none (Step.RunLog.record {} (UnitKey.ofRoot .input)) start u4.draining
    (recorded (recorded (recorded (recorded (Step.RunLog.record {} (UnitKey.ofRoot .input)) r1.1) r2.1) r3.1) r4.1) a4 :=
  .step (Drop.running_of (by native_decide)) fire1 (.step (Drop.running_of (by native_decide)) fire2
    (.step (Drop.running_of (by native_decide)) fire3 (.step (Drop.running_of (by native_decide)) fire4 (.refl _ _ _))))

/-- **The traced removal.** Unit 4 is the queued `Signal.begin` of `EventSubProcess_E2` in the context's own holder, the
occurrence of `EventSubProcess_E`; `EventSubProcess_E2` interrupts and stands no `asyncBefore`, so
`Feature.Scopes.enterSubProcess` (registered as `Hooks.enterSubProcess`, `Registry.lean:86`, called from
`Step/Begin.lean:258`) takes its interrupting branch, `ctx.interruptInside occurrence.scope …` (`Scopes.lean:101-102`),
whose `State.clearInside` (`Hooks.lean:427`) erases the key range below the holder (`Removal.lean:152`) and its items
(`Removal.lean:132`, `:146`). The context and its wait stand at `a3` and are gone at `a4`, and that clearing, applied to
`a3` alone, removes them too. -/
theorem traced : (request?.any fun r => r.element == e2 && r.scope == holderId) = true ∧
    ((a3.scopeOf? holderId).any fun h => h.element == some espE) = true ∧
    ((p.element? e2).any fun e => e.scope?.any fun (_, pl) => (Feature.Scopes.eventStart pl).any (·.2)) = true ∧
    p.standsParent e2 = false ∧
    a3.scopes.any (·.id == context3.id) = true ∧ a4.scopes.any (·.id == context3.id) = false ∧
    waitsB a3 undoTask = true ∧ waitsB a4 undoTask = false ∧
    (ctx.interruptInside holderId [] none a3).scopes.any (·.id == context3.id) = false ∧
    waitsB (ctx.interruptInside holderId [] none a3) undoTask = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- E2's removal region (`Laws.Flow.Removal`): its parent's interior. -/
def region4 : Region := { source := e2, root := some espE, inclusive := false }
/-- `region4` is `Laws.Flow.Removal`'s region for E2, whose root is E2's parent. -/
theorem region4_parent : ((p.element? e2).map fun e => (e.header.id, e.header.parent)) = some (e2, some espE) := by
  native_decide

/-! The clause, `MayRemove.held` as it would read in `Laws.Flow`: a region may remove a compensation handler, and what lies
in it, that M2a's `listed` edge places under a holder the region clears: the region's own root, whose interior an
interrupting begin clears, or an element the region may remove. -/
def Held (program : Program) (region : Region) (id : ElementId) : Prop :=
  ∃ holder handler, (region.root = some holder ∨ MayRemove program region holder) ∧
    Listed.listedB program (some holder) handler = true ∧ (id = handler ∨ Within program id handler)

/-- The state-level reading the bridge discharges it from: the context's holder stands with an element the clause names. -/
def heldB (s : State) (region : Region) (c : ScopeOccurrence) : Bool :=
  s.scopes.any fun h => c.parent == some h.id && match h.element, c.element with
    | some x, some handler => region.root == some x && Listed.listedB p (some x) handler
    | _, _ => false

/-- **The clause at unit 4**: the context unit 4 removes is one the clause names, from its holder at `a3`, and its
handler is `Held` for E2's region with no thrower named. -/
theorem held_at_unit4 : heldB a3 region4 context3 = true ∧ context3.element = some undoTask ∧ Held p region4 undoTask := by
  refine ⟨by native_decide, by native_decide, espE, undoTask, .inl rfl, by native_decide, .inl rfl⟩

/-- The injected context: the same handler's context directly under the root, outside the holder E2 clears. -/
def stray : ScopeOccurrence := { context3 with id := .ofSegments (context3.id.segments.take 1) }
def strayed : State := { a3 with scopeMap := a3.scopeMap.insert stray.id stray }

/-- **Negative control**: the same clearing leaves the injected context standing, and the clause does not name it. -/
theorem control_stray : strayed.scopes.any (·.id == stray.id) = true ∧
    (ctx.interruptInside holderId [] none strayed).scopes.any (·.id == stray.id) = true ∧
    (ctx.interruptInside holderId [] none strayed).scopes.any (·.id == context3.id) = false ∧
    heldB strayed region4 stray = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

#print axioms reaches
#print axioms shape
#print axioms not_removes
#print axioms listed_holds
#print axioms reasonC_fails
#print axioms removed_at_fourth
#print axioms s4_shape
#print axioms undo_rejected
#print axioms handled_completes
#print axioms reaches4
#print axioms traced
#print axioms region4_parent
#print axioms held_at_unit4
#print axioms control_stray

end K5bCtxEdge.NestedEsp

/-! ## Resume 3, M2b: what removes the Drop witness's orphaned context

After `a3` the queued interruption is the root-level interrupting Error Event Sub-Process `EventSubProcess_Root`'s start,
whose region is the process level (`Interrupts`: everything else in its parent's interior, the parent being the process).
`Removes.level` covers the orphaned context's element there, so no `begun` is read for it. -/

namespace K5bCtxEdge.DropRemoval

open Kernel Kernel.Laws.Flow

def region : Region := { source := ⟨"StartEvent_Root"⟩, root := none, inclusive := false }

theorem removes_undo : Removes Drop.p region Drop.undoTask := by
  have f1 : (Drop.p.element? ⟨"StartEvent_Root"⟩).isSome = true := by native_decide
  have f2 : (Drop.p.element? Drop.undoTask).isSome = true := by native_decide
  obtain ⟨src, h1⟩ := Option.isSome_iff_exists.mp f1
  obtain ⟨el, h2⟩ := Option.isSome_iff_exists.mp f2
  have same : (Drop.p.element? ⟨"StartEvent_Root"⟩).bind (fun s => (Drop.p.element? Drop.undoTask).map fun e =>
      decide ((Drop.p.processOf s.header).map (·.definition) = (Drop.p.processOf e.header).map (·.definition))) =
      some true := by native_decide
  rw [h1, h2] at same
  simp only [Option.bind_some, Option.map_some, Option.some.injEq, decide_eq_true_eq] at same
  exact .level rfl h1 h2 same

#print axioms removes_undo

end K5bCtxEdge.DropRemoval
