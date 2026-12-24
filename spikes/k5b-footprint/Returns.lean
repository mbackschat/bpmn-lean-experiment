module

public import Calls
public import Completed
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Busy
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.AdmissionRegistry
import all Kernel.Admission.Data
import all Kernel.Admission.Work
import all Kernel.IL.Types
import all Kernel.IL.Types.Options
import all Kernel.IL.Types.Work
import all Kernel.IL.Footprint
import all Kernel.Laws.Admission.Profile
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk
import all Kernel.Feature.Data
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import Kernel.Laws.Listeners

/-! Scratch (K5b Q3, second half): `completeCall`, a called instance's return, which the idle check of the instance's root runs.

It reads the variables of the root it ends, and queues the Call's output write and its completion; a loop's instance writes its outputs at
once. -/

@[expose] public section

namespace K5bReturns

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bHosted K5bJobs K5bWrites K5bRaised K5bThrown K5bContests K5bCompleted K5bCalls
open Kernel.Laws.State hiding ordered HangsOn
open K5bAccuracy (Wired)
open Kernel.Laws.Flow (WorkUnit Walked Visit Region)
open Kernel.Feature.Work

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## What admission leaves of a Call's outputs -/

/-- A Call copies single values, none marked local (`work.call.propagateAll`, `mapping.local`). -/
theorem copies_of_admit {program : Program} (stage : Laws.AdmissionRegistry.StageOne program) {owner : Element} (member : owner ∈ program.elements) {header : Header} {payload : ActivityPayload}
    (typed : owner.activity? = some (header, payload)) {work : CallWork} (called : payload.work.call? = some work) :
    ∀ copy ∈ work.outputs, ∃ mapping, copy = .copy mapping ∧ mapping.scopeLocal = false := by
  have shape : payload.work = .call work := by cases kind : payload.work <;> rw [kind] at called <;> cases called; rfl
  obtain rfl : owner = .activity header payload := by cases owner <;> cases typed; rfl
  have passed := Laws.AdmissionRegistry.element_of_admit stage.admitted member
  have works := Laws.AdmissionRegistry.work_of_activity passed
  have refuses : program.options.structuredParameters = .refused := by rw [Laws.AdmissionRegistry.standards_of_admit stage.admitted stage.invariant]; rfl
  simp only [Admission.Work.activity, shape, Admission.Work.call, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at works
  obtain ⟨⟨-, -, -, -, -, -, works⟩, -⟩ := works
  have whole : (allVariables (work.inputs ++ work.outputs)).isEmpty = true := by
    repeat' split at works
    all_goals first | (cases works; done) | simp_all
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, called, Option.bind_some, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  obtain ⟨-, -, ⟨-, -, -, ⟨mapped, -⟩, -⟩, -⟩ := passed
  simp only [Admission.Data.mappings, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff, List.findSome?_eq_none_iff] at mapped
  obtain ⟨-, mapped, -⟩ := mapped
  intro copy inside
  cases copy with
  | allVariables scopeLocal =>
    have held := Laws.IL.mem_allVariables.mpr (List.mem_append_right work.inputs inside)
    rw [List.isEmpty_iff.mp whole] at held; cases held
  | copy mapping =>
    refine ⟨mapping, rfl, ?_⟩
    have passed := mapped _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) mapping (Laws.IL.mem_copiedMappings.mpr inside)
    unfold Admission.Data.mapping at passed
    split at passed
    · simp only [Admission.Data.structured, refuses, Admission.Data.structuredSelection, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, reduceCtorEq] at passed
    · cases marked : mapping.scopeLocal with
      | false => rfl
      | true => simp [marked] at passed

/-! ## What the return reads -/

/-- A called root sees its own variables alone, so what stands of it decides what an expression reads there. -/
theorem root_context {program : Program} {x : ScopeOccurrenceId} {s' : State} (root : ∃ entry, s.scopeOf? x = some entry ∧ entry.calledInstance.isSome = true)
    (scope : (Cell.scope x).Agree s s') (bindings : ∀ name, (Cell.binding x name).Agree s s') (clock : Cell.clock.Agree s s') :
    s'.evalContext program x = s.evalContext program x := by
  simp only [Cell.Agree] at scope clock
  have found : s'.scopeOf? x = s.scopeOf? x := by unfold State.scopeOf?; rw [scope]
  have own := ownVariables_seen bindings
  have shows : ∀ name, s'.shows program x name = s.shows program x name := fun name => by unfold State.shows; rw [found]
  obtain ⟨entry, at_, called⟩ := root
  have callsS : s.calledRoot x = true := by unfold State.calledRoot; rw [at_]; exact called
  have callsS' : s'.calledRoot x = true := by unfold State.calledRoot; rw [found, at_]; exact called
  have alone : ∀ t : State, t.calledRoot x = true → t.visible program x = (t.ownVariables x).filter (t.shows program x ·.1) := fun t calls => by
    obtain ⟨go, start, -, -, step⟩ := visible_go t program
    rw [start, step, calls]; simp
  unfold State.evalContext
  rw [alone _ callsS, alone _ callsS', own, clock]
  simp only [shows]

/-- What a return decides: its outward copies, the scope occurrence they are written from and who writes them. -/
def returning (ctx : Ctx) (header : Header) (work : CallWork) (root : ScopeOccurrenceId) (owner : Occurrence) (u : State) :
    Except Failure (List (String × Value) × ScopeOccurrenceId × WriteSource) :=
  (Call.calledProcess ctx header work).bind fun _ => (Call.outputCopies ctx u root work.outputs).bind fun copied => match copied with
    | some (outputs, _) => .ok (outputs, u.ownScope owner.id owner.scope, .occurrence (u.keyOf owner))
    | none => .error (.semanticFailure .model "mapping-source-unavailable")

def completion (owner : Occurrence) : Signal := .complete owner.id .outgoing (.activity .outputSet [] []) .outward

def returnWriter (source : WriteSource) : Writer := { rule := .outward, source }

/-- What it does with them. -/
def returns (ctx : Ctx) (owner : Occurrence) (made : List (String × Value) × ScopeOccurrenceId × WriteSource) (u : State) : Outcome :=
  if made.1.isEmpty then .ok (queue [completion owner] u)
  else if owner.continuation.body?.isSome then (Feature.Data.writeOutputs ctx made.2.1 made.1 (returnWriter made.2.2) u).map (queue [completion owner])
  else .ok (queue [.write made.2.1 made.1 (returnWriter made.2.2), completion owner] u)

theorem splice_nil {context : EvalContext} {all : Bool → List (String × Value)} : ctx.spliceCopies context all [] = .ok (some []) := by
  unfold Ctx.spliceCopies
  simp only [List.foldlM_nil, bind, Except.bind, pure, Except.pure, ite_true, Except.ok.injEq, Option.some.injEq]
  exact List.eq_nil_of_length_eq_zero (by unfold lastWrites; rw [List.length_mergeSort]; rfl)

theorem return_picks (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {work : CallWork} {element : Element} (member : element ∈ ctx.program.elements)
    (typed : element.activity? = some (header, payload)) (called : payload.work.call? = some work) (root : ScopeOccurrence) (owner : Occurrence) (u : State) :
    completeCall Registry.workHooks Feature.Data.writeOutputs ctx header payload root owner u =
      (returning ctx header work root.id owner u).bind fun made => returns ctx owner made u := by
  have shape : payload.work = .call work := by cases kind : payload.work <;> rw [kind] at called <;> cases called; rfl
  have none_ : work.outputs.filter Call.copyLocal = [] := List.filter_eq_nil_iff.mpr fun copy inside => by
    obtain ⟨mapping, rfl, outward⟩ := copies_of_admit wired.stage member typed called copy inside
    simp [Call.copyLocal, outward]
  unfold completeCall
  simp only [shape]
  unfold Call.returnFromCall returning
  simp only [bind, Except.bind]
  cases processed : Call.calledProcess ctx header work with
  | error => rfl
  | ok process =>
    dsimp only
    have silent := (Laws.AdmissionRegistry.unheard_of_admit wired.stage.admitted).2 process (Laws.Work.calledProcess_mem processed)
    rw [Laws.Registry.workHooks_calledListen, Laws.Listeners.calledEnd_silent fun listener inside => by rw [silent] at inside; cases inside]
    dsimp only
    unfold Call.outputCopies
    simp only [none_, splice_nil, bind, Except.bind]
    cases ctx.spliceCopies _ _ (work.outputs.filter (!Call.copyLocal ·)) with
    | error => rfl
    | ok outward =>
      cases outward with
      | none => rfl
      | some outward =>
        simp only [pure, Except.pure]
        generalize outward.filter _ = outputs
        unfold returns
        have local_ : ∀ place source scope t, completionLocals Feature.Data.writeOutputs ctx owner.continuation.body?.isSome place source scope [] t = .ok t := fun _ _ _ _ => by
          unfold completionLocals localWrites; simp
        simp only [local_]
        cases outputs with
        | nil => rfl
        | cons first rest =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
          cases owner.continuation.body?.isSome with
          | false => rfl
          | true =>
            simp only [ite_true]
            show _ = (Feature.Data.writeOutputs ctx (u.ownScope owner.id owner.scope) (first :: rest) (returnWriter (.occurrence (u.keyOf owner))) u).map _
            unfold returnWriter
            cases Feature.Data.writeOutputs ctx (u.ownScope owner.id owner.scope) (first :: rest) _ u <;> rfl

/-! ## The hook -/

/-- What it reads: what stands of each scope occurrence the Call's occurrence owns, the ended root among them, and what names the Call's
occurrence. -/
inductive ReturnReads (owner : Occurrence) (s : State) : Cell → Prop where
  | clock : ReturnReads owner s .clock
  | instanceId : ReturnReads owner s .instanceId
  | scope {x} : Above owner.scope x → ReturnReads owner s (.scope x)
  | owners : ReturnReads owner s (.owners owner.id)
  | owned {x c} : Owning s owner.id x → Closed s owner.id x c → ReturnReads owner s c

theorem returning_seen {header : Header} {work : CallWork} {root : ScopeOccurrenceId} {owner : Occurrence} (owns : Owning s owner.id root)
    (called : ∃ entry, s.scopeOf? root = some entry ∧ entry.calledInstance.isSome = true) {s' : State} (agree : ∀ c, ReturnReads owner s c → c.Agree s s') :
    returning ctx header work root owner s' = returning ctx header work root owner s := by
  have bindings : ∀ name, (Cell.binding root name).Agree s s' := fun name => agree _ (.owned owns (.binding name))
  have context := root_context (program := ctx.program) called (agree _ (.owned owns .scope)) bindings (agree _ .clock)
  have chain : ∀ c, Chain owner.scope c → c.Agree s s' := fun c read => by cases read with | scope above => exact agree _ (.scope above)
  have frame : s'.ownScope owner.id owner.scope = s.ownScope owner.id owner.scope := by
    rw [ownScope_eq, ownScope_eq, ownedBy_seen (agree _ .owners) fun k inside => agree _ (.owned (Std.ExtTreeMap.mem_keys.mp inside) .scope)]
  unfold returning Call.outputCopies
  simp only [context, ownVariables_seen bindings, frame, keyOf_seen chain (agree _ .instanceId)]

/-- A state it runs in. -/
structure Returning (owner : Occurrence) (s : State) : Prop where
  sound : Sound s
  /-- A loop's instance has no frame of its own but its scope occurrence. -/
  unframed : owner.continuation.body?.isSome = true → s.ownScope owner.id owner.scope = owner.scope

def Now (owner : Occurrence) (made : List (String × Value) × ScopeOccurrenceId × WriteSource) : Prop := made.1.isEmpty = false ∧ owner.continuation.body?.isSome = true

/-- What it does with its decision: a loop's instance writes, anything else queues. -/
def endCells (owner : Occurrence) (made : List (String × Value) × ScopeOccurrenceId × WriteSource) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := c = .running ∨ Now owner made ∧ (writeCells made.2.1 (targets made.1) s).reads c
  writes c := c = .running ∨ Now owner made ∧ (writeCells made.2.1 (targets made.1) s).writes c

theorem returns_runs (owner : Occurrence) (made : List (String × Value) × ScopeOccurrenceId × WriteSource) (at_ : Returning owner s) :
    Runs (Returning owner) (lift (returns ctx owner made)) (endCells owner made s) s := by
  have covers : ∀ c, (endCells owner made s).writes c → ¬ c.Scan → (endCells owner made s).reads c := fun c written keyed => written.imp_right fun ⟨now, written⟩ => ⟨now, K5bWorks.write_covers c written keyed⟩
  have queues : ∀ {Holds : State → Prop} (signals : List Signal) (t : State), Runs Holds (lift fun u => .ok (queue signals u)) (endCells owner made s) t := fun signals t =>
    (batched_run (batched_queue signals)).widen (fun _ => .inl) (fun _ => .inl) covers
  unfold returns
  cases empty : made.1.isEmpty with
  | true => exact queues _ _
  | false =>
    cases looping : owner.continuation.body?.isSome with
    | false => exact queues _ _
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have plain : Plain (returnWriter made.2.2) := ⟨rfl, rfl, rfl⟩
      have writes := runs_of_local (writeOutputs_local ctx made.2.1 plain (names := targets made.1) fun entry inside => held_targets.mpr (List.mem_map_of_mem inside)) at_.sound
      rw [Laws.Registry.hooks_writeOutputs] at writes
      have now : Now owner made := ⟨empty, looping⟩
      have both : Runs Sound (andThen (lift (Feature.Data.writeOutputs ctx made.2.1 made.1 (returnWriter made.2.2))) fun _ => lift fun u => .ok (queue [completion owner] u)) (endCells owner made s) s :=
        Runs.next (Then := Any) covers (writes.widen (fun _ read => .inr ⟨now, read⟩) (fun _ written => .inr ⟨now, written⟩) covers) at_.sound (fun t _ _ => queues _ t) fun _ _ _ _ _ _ => trivial
      refine both.on at_ (fun _ held => held.sound) fun u _ => ?_
      unfold lift andThen
      dsimp only
      cases Feature.Data.writeOutputs ctx made.2.1 made.1 (returnWriter made.2.2) u <;> rfl

def returnCells (ctx : Ctx) (header : Header) (work : CallWork) (root : ScopeOccurrenceId) (owner : Occurrence) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := ReturnReads owner s c ∨ ∃ made, returning ctx header work root owner s = .ok made ∧ (endCells owner made s).reads c
  writes c := ∃ made, returning ctx header work root owner s = .ok made ∧ (endCells owner made s).writes c

theorem completeCall_runs (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {work : CallWork} {element : Element} (member : element ∈ ctx.program.elements)
    (typed : element.activity? = some (header, payload)) (called : payload.work.call? = some work) {root : ScopeOccurrence} {owner : Occurrence} (owns : Owning s owner.id root.id)
    (stands : ∃ entry, s.scopeOf? root.id = some entry ∧ entry.calledInstance.isSome = true) (at_ : Returning owner s) :
    Runs (Returning owner) (lift (Registry.hooks.completeCall ctx header payload root owner)) (returnCells ctx header work root.id owner s) s := by
  rw [Laws.Registry.hooks_completeCall]
  exact runs_picked at_ (fun u _ => return_picks wired member typed called root owner u) (fun s' _ agree => returning_seen owns stands agree) fun made _ => returns_runs owner made at_

/-! ## Its effect -/

/-- What a return does: it ends the called instance for the Call's occurrence, and in a loop writes the Call's outputs at once. -/
def returningEffect (element : Element) (owner : Occurrence) (work : CallWork) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads _ := False
  writes cell := owner.continuation.body?.isSome = true ∧ Above owner.scope cell.1 ∧ cell.2 ∈ (copiedMappings work.outputs).map (·.target)
  removes _ := False
  places := (· = ⟨owner.scope, element.header.id⟩)
  acts := (· = owner.id)

theorem spliced_targets {context : EvalContext} {all : Bool → List (String × Value)} {copies : List VariableCopy} (single : ∀ copy ∈ copies, ∃ mapping, copy = .copy mapping) {found : List (String × Value)}
    (spliced : ctx.spliceCopies context all copies = .ok (some found)) : ∀ entry ∈ found, entry.1 ∈ (copiedMappings copies).map (·.target) := by
  unfold Ctx.spliceCopies at spliced
  obtain ⟨⟨bound, available⟩, folded, spliced⟩ := Laws.Step.bind_ok spliced
  have all_ : ∀ (rest : List VariableCopy) (init last : List (String × Value) × Bool), (∀ copy ∈ rest, copy ∈ copies) →
      (∀ entry ∈ init.1, entry.1 ∈ (copiedMappings copies).map (·.target)) →
      rest.foldlM (fun (made, available) entry =>
        match entry with
        | .copy mapping => do
          match ← ctx.evaluateMappings context [mapping] with
          | some bindings => .ok (made ++ bindings, available)
          | none => .ok (made, false)
        | .allVariables scopeLocal => .ok (made ++ (all scopeLocal).reverse, available)) init = (.ok last : Except Failure _) →
      ∀ entry ∈ last.1, entry.1 ∈ (copiedMappings copies).map (·.target) := by
    intro rest
    induction rest with
    | nil => intro init last _ start ran; cases ran; exact start
    | cons copy rest ih =>
      intro init last listed start ran
      rw [List.foldlM_cons] at ran
      obtain ⟨next, one, ran⟩ := Laws.Step.bind_ok ran
      refine ih next last (fun m inside => listed m (.tail _ inside)) ?_ ran
      obtain ⟨mapping, rfl⟩ := single copy (listed _ (.head _))
      dsimp only at one
      obtain ⟨evaluated, made, one⟩ := Laws.Step.bind_ok one
      cases evaluated with
      | none => cases one; exact start
      | some bindings =>
        cases one
        intro entry inside
        rcases List.mem_append.mp inside with inside | inside
        · exact start entry inside
        · obtain ⟨from_, among, target⟩ := evaluateMappingsWith_targets made entry inside
          cases List.mem_singleton.mp among
          exact List.mem_map.mpr ⟨mapping, Laws.IL.mem_copiedMappings.mpr (listed _ (.head _)), target⟩
  have within_ := all_ copies ([], true) (bound, available) (fun _ h => h) (fun _ h => (nomatch h)) folded
  dsimp only at spliced
  cases available <;> cases spliced
  exact fun entry inside => within_ entry (lastWrites_mem inside)

theorem returning_targets (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {work : CallWork} {element : Element} (member : element ∈ ctx.program.elements)
    (typed : element.activity? = some (header, payload)) (called : payload.work.call? = some work) {root : ScopeOccurrenceId} {owner : Occurrence} {made : List (String × Value) × ScopeOccurrenceId × WriteSource}
    (decided : returning ctx header work root owner s = .ok made) :
    made.2.1 = s.ownScope owner.id owner.scope ∧ ∀ entry ∈ made.1, entry.1 ∈ (copiedMappings work.outputs).map (·.target) := by
  unfold returning at decided
  obtain ⟨_, -, decided⟩ := Laws.Step.bind_ok decided
  obtain ⟨copied, copies, decided⟩ := Laws.Step.bind_ok decided
  cases copied with
  | none => cases decided
  | some copied =>
    cases decided
    refine ⟨rfl, fun entry inside => ?_⟩
    unfold Call.outputCopies at copies
    obtain ⟨outward, spliced, copies⟩ := Laws.Step.bind_ok copies
    obtain ⟨own, -, copies⟩ := Laws.Step.bind_ok copies
    cases outward <;> cases own <;> cases copies
    have named := spliced_targets (fun copy among => (copies_of_admit wired.stage member typed called copy (List.mem_filter.mp among).1).imp fun _ held => held.1) spliced entry (List.mem_filter.mp inside).1
    obtain ⟨mapping, among, target⟩ := List.mem_map.mp named
    exact List.mem_map.mpr ⟨mapping, Laws.IL.mem_copiedMappings.mpr (List.mem_filter.mp (Laws.IL.mem_copiedMappings.mp among)).1, target⟩

theorem return_told (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {work : CallWork} {element : Element} (member : element ∈ ctx.program.elements)
    (typed : element.activity? = some (header, payload)) (called : payload.work.call? = some work) {root : ScopeOccurrenceId} {owner : Occurrence} (stands : owner.scope ∈ s.scopeMap)
    (free : ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) (at_ : Returning owner s) {effect : Effect} (places : effect.places ⟨owner.scope, element.header.id⟩)
    (writes : ∀ cell, (returningEffect element owner work).writes cell → effect.writes cell) (idle : ByIdle v) (ends : ∀ x, Owning s owner.id x → Ending s effect owner.id x) (owns : Owning s owner.id root) :
    Told (conditionReads ctx) ctx.program v s effect (returnCells ctx header work root owner s) where
  writes c written := by
    obtain ⟨made, decided, rfl | ⟨⟨-, looping⟩, written⟩⟩ := written
    · exact .own .running
    · obtain ⟨base, named⟩ := returning_targets wired member typed called decided
      rw [base, at_.unframed looping] at written
      cases written with
      | running => exact .own .running
      | binding above held =>
        obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp (held_targets.mp held)
        exact .binding places stands above (writes _ ⟨looping, above, named _ inside⟩)
  reads c read := by
    rcases read with read | ⟨made, decided, rfl | ⟨⟨-, looping⟩, read⟩⟩
    · cases read with
      | clock => exact .clock
      | instanceId => exact .instanceId
      | scope above => exact .placed places stands (.scope above)
      | owners => exact .leaving (ends _ owns) idle .owners
      | owned owns closed => exact .leaving (ends _ owns) idle closed
    · exact .own .running
    · obtain ⟨base, named⟩ := returning_targets wired member typed called decided
      rw [base, at_.unframed looping] at read
      cases read with
      | running => exact .own .running
      | transients => exact .transients
      | named above named => exact .named places stands above (free _) named
      | landing landing =>
        cases landing with
        | calls above => exact .placed places stands (.calls above)
        | chain reads =>
          cases reads with
          | scope above => exact .placed places stands (.scope above)
          | binding above held =>
            obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp (held_targets.mp held)
            exact .rewritten places stands above (writes _ ⟨looping, above, named _ inside⟩)

theorem returning_sound {element : Element} {owner : Occurrence} {header : Header} {payload : ActivityPayload} {work : CallWork} (typed : element.activity? = some (header, payload)) (called : payload.work.call? = some work)
    {bounded : Region → (Place → Prop) → Prop} {unit : WorkUnit} {chain : List ElementId} (walked : Walked ctx.program unit (.completes element) chain) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (returningEffect element owner work) where
  reads _ held := held.elim
  writes cell held := by
    obtain ⟨-, -, named⟩ := held
    refine ⟨_, ⟨_, _, walked, .inl rfl⟩, ?_⟩
    unfold Laws.Flow.runFootprint
    refine Laws.IL.NameSet.union_holds (.inl (.inr ?_))
    unfold Kernel.footprint
    simp only [typed, called, Option.bind_some, Option.map_some, Option.getD_some, List.mem_append]
    exact .inr named
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws _ removed := removed.elim

/-- **The second half of Q3 for `completeCall`**, run by the idle check of the called root. -/
theorem completeCall_held (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {work : CallWork} {element : Element} (member : element ∈ ctx.program.elements)
    (typed : element.activity? = some (header, payload)) (called : payload.work.call? = some work) {root : ScopeOccurrence} {owner : Occurrence} (owns : Owning s owner.id root.id)
    (rooted : ∃ entry, s.scopeOf? root.id = some entry ∧ entry.calledInstance.isSome = true) (stands : owner.scope ∈ s.scopeMap) (free : ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) (at_ : Returning owner s) :
    Runs (Returning owner) (lift (Registry.hooks.completeCall ctx header payload root owner)) (returnCells ctx header work root.id owner s) s ∧
      (∀ effect, effect.places ⟨owner.scope, element.header.id⟩ → (∀ cell, (returningEffect element owner work).writes cell → effect.writes cell) → ByIdle v →
        (∀ x, Owning s owner.id x → Ending s effect owner.id x) → Told (conditionReads ctx) ctx.program v s effect (returnCells ctx header work root.id owner s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.completes element) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (returningEffect element owner work) :=
  ⟨completeCall_runs wired member typed called owns rooted at_, fun _ places writes idle ends => return_told wired member typed called stands free at_ places writes idle ends owns,
    fun _ _ _ walked => returning_sound typed called walked⟩

end K5bReturns

#print axioms K5bReturns.completeCall_held
