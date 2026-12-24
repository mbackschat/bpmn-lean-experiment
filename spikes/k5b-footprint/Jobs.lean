module

public import Hosted
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.Laws.IL.Reads
import all Kernel.State.Issue
import all Kernel.Feature.Flow

/-! Scratch (K5b Q3, second half): the hooks that stand a job, `standBefore` and `outflow` where the occurrence leaves by its
`asyncAfter` jobs.

A job hangs on no element, so the account names nothing for it: its item is the unit's own and no unit looks for a job but by its own
key (`Wrote.stood`). The check that a job's source is numbered (`State.sourceTabled`) reads the issue table under an activation another
unit may have issued. Admitted histories make it constantly true, which the state the hook runs in says (`Numbered`), so no cell tells it. -/

@[expose] public section

namespace K5bJobs

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bOpens K5bHung K5bHosted
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Flow (WorkUnit)
open Kernel.Feature.Flow
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-- The unit runs, and the commit numbers the source its jobs persist. -/
structure Numbered (v : UnitKey) (source : Option FlowSource) (s : State) : Prop where
  opening : Opening v s
  source : ∀ from_, source = some from_ → s.sourceTabled from_ = true

theorem still_tabled {t : State} (still : Still s t) {from_ : FlowSource} (tabled : s.sourceTabled from_ = true) : t.sourceTabled from_ = true := by
  unfold State.sourceTabled at tabled ⊢
  rw [Bool.or_eq_true] at tabled ⊢
  refine tabled.imp id fun some_ => ?_
  obtain ⟨slot, found⟩ := Option.isSome_iff_exists.mp some_
  obtain ⟨claim, held, claimed⟩ := Option.bind_eq_some_iff.mp found
  rw [still.issued _ _ held, Option.bind_some, claimed]; rfl

theorem Numbered.still {source : Option FlowSource} {t : State} (at_ : Numbered v source s) (opening : Opening v t) (still : Still s t) : Numbered v source t where
  opening := opening
  source from_ named := still_tabled still (at_.source from_ named)

/-- **The source an occurrence that stands leaves by is numbered.** -/
theorem numbered_of {program : Program} (formed : WellFormed program s) {occurrence : Occurrence} (member : occurrence ∈ s.occurrences) (role : ActivationRole) :
    s.sourceTabled { activation := occurrence.activation, role } = true := by
  unfold State.sourceTabled
  dsimp only
  cases named : occurrence.activation with
  | fresh unit index =>
    obtain ⟨slot, tabled⟩ := formed.covered.activations _ member unit index named
    rw [tabled, Option.bind_some, (ClaimSlot.claimActivation_eq_some (slot := slot)).mpr rfl, Option.isSome_some, Bool.or_true]
  | committed n => rw [isFresh_committed]; rfl

/-- One job of a run of them. -/
def jobOne (ctx : Ctx) (scope : ScopeOccurrenceId) (source : Option FlowSource) (job : ElementId × JobPhase) : Opened :=
  ⟨job.1, scope, .job, fun s =>
    if (s.childrenOf ctx.program scope).any (fun child => (ctx.program.element? child.header.id).any (·.declares job.1)) then
      if !(jobSource source job.2).all s.sourceTabled then .error (.semanticFailure .invariant "job-source-unnumbered") else
      (jobPriority ctx (s.evalContext ctx.program scope) (ctx.program.jobPrioritySource job.1 false)).map fun priority =>
        some (.job { phase := job.2, dueMs := s.logicalTimeMs, priority }, jobSource source job.2)
    else .error (.semanticFailure .invariant "job-unplaced")⟩

theorem openJob_step (scope : ScopeOccurrenceId) (source : Option FlowSource) (job : ElementId × JobPhase) (t : State) :
    openJob ctx scope source t job = (jobOne ctx scope source job).step t := by
  unfold openJob jobOne Opened.step
  dsimp only
  split
  · split
    · rfl
    · cases jobPriority ctx (t.evalContext ctx.program scope) (ctx.program.jobPrioritySource job.1 false) <;> rfl
  · rfl

/-- What a run of jobs in `scope` is picked by: the level the scope occurrence declares, and the clock. -/
inductive JobReads (scope : ScopeOccurrenceId) : Cell → Prop where
  | clock : JobReads scope .clock
  | scope : JobReads scope (.scope scope)
  | calls : JobReads scope (.calls scope)

theorem children_same {program : Program} {scope : ScopeOccurrenceId} {t : State} (scopes : t.scopeMap[scope]? = s.scopeMap[scope]?)
    (calls : t.slots.instances[scope]? = s.slots.instances[scope]?) : t.childrenOf program scope = s.childrenOf program scope := by
  unfold State.childrenOf State.scopeOf?
  rw [scopes, calls]

theorem numbered_all {source : Option FlowSource} (tabled : ∀ from_, source = some from_ → s.sourceTabled from_ = true) (phase : JobPhase) : (jobSource source phase).all s.sourceTabled = true := by
  unfold jobSource
  split
  · cases named : source with
    | none => rfl
    | some from_ => exact tabled from_ named
  · rfl

/-- **Each job is picked by those cells alone**: an admitted program declares no priority, and the source is numbered. -/
theorem jobOne_seen (wired : Wired ctx) (scope : ScopeOccurrenceId) (source : Option FlowSource) (job : ElementId × JobPhase) :
    (jobOne ctx scope source job).Seen (Numbered v source) (JobReads scope) := by
  refine ⟨fun s s' at_ at' agree => ?_, fun s t at_ still => ?_⟩
  · have clock := agree _ .clock
    simp only [Cell.Agree] at clock
    simp only [jobOne, K5bPriced.unpriced wired.stage.admitted, numbered_all at_.source, numbered_all at'.source, clock, children_same (agree _ .scope) (agree _ .calls), jobPriority]
  · have level : t.childrenOf ctx.program scope = s.childrenOf ctx.program scope := children_same (by rw [still.scopes]) (by rw [still.slots])
    simp only [jobOne, K5bPriced.unpriced wired.stage.admitted, numbered_all at_.source, numbered_all fun from_ named => still_tabled still (at_.source from_ named), still.clock, level, jobPriority]

theorem created_job {suspended : JobDefinitionRef → Bool} {element : ElementId} {detail : JobDetail} :
    ((OpenKind.job detail).created suspended element).view.job.isSome = true := by
  obtain ⟨made, same, -⟩ := created_job_kind suspended element detail
  rw [same, job_view]; rfl

/-- **A run of jobs is told by any effect that places the unit's work in their scope occurrence**, also where the unit stands them in a
later state `t`, around whose scope occurrence nothing is new. -/
theorem jobs_told {t : State} {scope : ScopeOccurrenceId} {source : Option FlowSource} {jobs : List (ElementId × JobPhase)} {effect : Effect} {place : Place} {R : Cell → Prop}
    (places : effect.places place) (same : place.scope = scope) (stands : place.scope ∈ s.scopeMap) (reads : ∀ c, R c → Read (conditionReads ctx) ctx.program v s effect c)
    (less : ∀ c, Placed t scope c → Placed s scope c := by exact fun _ => id) :
    Told (conditionReads ctx) ctx.program v s effect ⟨RunReads v R (jobs.map (jobOne ctx scope source)) t, RunWrites v (jobs.map (jobOne ctx scope source)) t⟩ where
  reads c read := by
    cases read with
    | picks read => exact reads c read
    | opens inside read =>
      obtain ⟨job, -, rfl⟩ := List.mem_map.mp inside
      cases read with
      | own owned => exact .own owned
      | placed at_ => exact .placed places stands (same ▸ less _ at_)
      | hosted hangs => cases hangs
  writes c written := by
    obtain ⟨one, inside, kind, released, picked, writes⟩ := written
    obtain ⟨job, -, rfl⟩ := List.mem_map.mp inside
    cases writes with
    | own owned => exact .own owned
    | hosted hangs => cases hangs
    | scanned anchored _ _ _ opens hit =>
      obtain ⟨suspended, made⟩ := opens
      refine .stood anchored ?_ hit
      rw [made]
      dsimp only [jobOne] at picked
      split at picked
      · split at picked
        · cases picked
        · cases priced : jobPriority ctx (t.evalContext ctx.program scope) (ctx.program.jobPrioritySource job.1 false) with
          | error => rw [priced] at picked; cases picked
          | ok => rw [priced] at picked; cases picked; exact created_job
      · cases picked

theorem jobReads_told {place : Place} {effect : Effect} (places : effect.places place) (stands : place.scope ∈ s.scopeMap) (c : Cell) (read : JobReads place.scope c) :
    Read (conditionReads ctx) ctx.program v s effect c := by
  cases read with
  | clock => exact .clock
  | scope => exact .placed places stands (.scope (List.suffix_refl _))
  | calls => exact .placed places stands (.calls (List.suffix_refl _))

theorem jobs_runs (wired : Wired ctx) {scope : ScopeOccurrenceId} {source : Option FlowSource} (jobs : List (ElementId × JobPhase)) (at_ : Numbered v source s) :
    Runs (Numbered v source) (lift (openAll (jobs.map (jobOne ctx scope source))))
      ⟨RunReads v (JobReads scope) (jobs.map (jobOne ctx scope source)) s, RunWrites v (jobs.map (jobOne ctx scope source)) s⟩ s :=
  openAll_runs (fun _ at_ => at_.opening) (fun _ _ at_ mid still => at_.still mid still) (fun one inside => by
    obtain ⟨job, -, rfl⟩ := List.mem_map.mp inside
    exact jobOne_seen wired scope source job) at_

/-- **The second half of Q3 for `standBefore`.** -/
theorem standBefore_held (wired : Wired ctx) (element : ElementId) (incoming : Option FlowId) (scope : ScopeOccurrenceId) (at_ : Numbered v none s) (stands : scope ∈ s.scopeMap) :
    Runs (Numbered v none) (lift (Registry.hooks.standBefore ctx element incoming scope))
        ⟨RunReads v (JobReads scope) [jobOne ctx scope none (element, .before incoming)] s, RunWrites v [jobOne ctx scope none (element, .before incoming)] s⟩ s ∧
      Told (conditionReads ctx) ctx.program v s (choosingEffect ⟨scope, element⟩ {})
        ⟨RunReads v (JobReads scope) [jobOne ctx scope none (element, .before incoming)] s, RunWrites v [jobOne ctx scope none (element, .before incoming)] s⟩ ∧
      ∀ bounded (unit : WorkUnit), Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (choosingEffect ⟨scope, element⟩ {}) := by
  refine ⟨(jobs_runs wired [(element, .before incoming)] at_).on at_ (fun _ => id) fun u _ => ?_,
    jobs_told (jobs := [(element, .before incoming)]) (place := ⟨scope, element⟩) rfl rfl stands (jobReads_told (place := ⟨scope, element⟩) rfl stands),
    fun bounded unit => choosing_sound fun name held => by simp [Laws.IL.Holds] at held⟩
  unfold lift
  rw [Laws.Registry.hooks_standBefore, standBefore, openJob_step]
  unfold openAll
  rw [List.map_singleton, List.foldlM_cons]
  cases (jobOne ctx scope none (element, .before incoming)).step u <;> rfl

/-! ## The leave that stands a job a flow -/

/-- A hook that first picks from the cells `R` what it then runs, or fails. -/
theorem runs_picked {β : Type} {Holds : State → Prop} {f : State → Outcome} {pick : State → Except Failure β} {g : β → State → Outcome} {R : Cell → Prop}
    {F : β → Kernel.Proofs.Concurrency.Equal.Footprint} (holds : Holds s) (same : ∀ u, Holds u → f u = (pick u).bind fun b => g b u)
    (seen : ∀ s', Holds s' → (∀ c, R c → c.Agree s s') → pick s' = pick s) (runs : ∀ b, pick s = .ok b → Runs Holds (lift (g b)) (F b) s) :
    Runs Holds (lift f) ⟨fun c => R c ∨ ∃ b, pick s = .ok b ∧ (F b).reads c, fun c => ∃ b, pick s = .ok b ∧ (F b).writes c⟩ s := by
  refine ⟨fun s' at' agree t a ran => ?_, fun s' at' agree e ran => ?_⟩
  · have alike := seen s' at' fun c read => agree c (.inl read)
    rw [lift_ok, same s holds] at ran
    cases picked : pick s with
    | error => rw [picked] at ran; cases ran
    | ok b =>
      rw [picked] at ran
      obtain ⟨t', ran', cells⟩ := (runs b picked).located s' at' (fun c read => agree c (.inr ⟨b, picked, read⟩)) t a (lift_ok.mpr ran)
      refine ⟨t', lift_ok.mpr ?_, fun c => ⟨fun writes => ?_, fun other => (cells c).2 fun writes => other ⟨b, rfl, writes⟩⟩⟩
      · rw [same s' at', alike, picked]; exact lift_ok.mp ran'
      · obtain ⟨b', picked', writes⟩ := writes
        cases picked'
        exact (cells c).1 writes
  · have alike := seen s' at' fun c read => agree c (.inl read)
    unfold lift at ran ⊢
    rw [same s holds] at ran
    rw [same s' at', alike]
    cases picked : pick s with
    | error e' => exact ⟨e', rfl⟩
    | ok b =>
      rw [picked] at ran
      obtain ⟨e', ran'⟩ := (runs b picked).fails s' at' (fun c read => agree c (.inr ⟨b, picked, read⟩)) e ran
      exact ⟨e', ran'⟩

/-- The flows a leave takes: those its completion named, or what its element's conditions choose. -/
def leaveFlows (ctx : Ctx) (occurrence : Occurrence) (leave : Leave) (s : State) : Except Failure (List FlowId) :=
  match leave with
  | .flows selected => .ok selected
  | .raised => .error (.semanticFailure .invariant "outflow-of-raised-occurrence")
  | .outgoing => match ctx.program.element? occurrence.element with
    | none => .error (.semanticFailure .invariant "outflow-without-element")
    | some element => ownFlows ctx element (s.evalContext ctx.program occurrence.scope)

/-- The jobs it stands for them. -/
def leaveJobs (ctx : Ctx) (occurrence : Occurrence) (flows : List FlowId) : List (ElementId × JobPhase) :=
  (if flows.isEmpty && (ctx.program.outgoing? occurrence.element).any (·.isEmpty) then [JobPhase.finish] else flows.map .after).map (occurrence.element, ·)

/-- **`outflow` where the occurrence leaves by its jobs** picks its flows and stands one job for each, or the one that finishes. -/
theorem outflow_jobs (wired : Wired ctx) (declaredOrder : ∀ s id, ctx.takeOrder s id = .declared) (occurrence : Occurrence) (leave : Leave)
    (jobs : leavesByJobs ctx occurrence = true) (u : State) :
    Registry.hooks.outflow ctx occurrence leave u = (leaveFlows ctx occurrence leave u).bind fun flows =>
      openAll ((leaveJobs ctx occurrence flows).map (jobOne ctx occurrence.scope (leaveSource occurrence))) u := by
  have leaves : ∀ selected, leaveBy ctx occurrence selected u =
      openAll ((leaveJobs ctx occurrence selected).map (jobOne ctx occurrence.scope (leaveSource occurrence))) u := fun selected => by
    unfold leaveBy
    rw [declaredOrder, jobs]
    show ((leaveJobs ctx occurrence selected).foldlM (openJob ctx occurrence.scope (leaveSource occurrence)) u) = _
    rw [← List.filterMap_eq_map]
    exact fold_run _ _ (fun t job => openJob_step ..) _ _
  rw [Laws.Registry.hooks_outflow]
  unfold outflow leaveFlows
  cases leave with
  | raised => rfl
  | flows selected => dsimp only; rw [rerun_none wired, Bool.and_false]; exact leaves selected
  | outgoing =>
    dsimp only
    cases ctx.program.element? occurrence.element with
    | none => rfl
    | some element =>
      dsimp only
      rw [rerun_none wired, Bool.and_false]
      simp only [Bool.false_eq_true, ite_false, leaves]
      cases ownFlows ctx element (u.evalContext ctx.program occurrence.scope) <;> rfl

/-- The names the choice reads: the conditions of the element's outgoing flows. -/
abbrev leaveNames (ctx : Ctx) (occurrence : Occurrence) : NameSet := conditionsOf ctx.program (((ctx.program.element? occurrence.element).map (·.outgoing)).getD [])

theorem leaveFlows_seen (wired : Wired ctx) (occurrence : Occurrence) (leave : Leave) {s' : State}
    (agree : ∀ c, EvalAt occurrence.scope (leaveNames ctx occurrence) c → c.Agree s s') : leaveFlows ctx occurrence leave s' = leaveFlows ctx occurrence leave s := by
  unfold leaveFlows
  cases leave with
  | raised | flows => rfl
  | outgoing =>
    unfold leaveNames at agree
    cases located : ctx.program.element? occurrence.element with
    | none => rfl
    | some element =>
      rw [located] at agree
      obtain ⟨variables, same, reads⟩ := evalContext_sameAt (program := ctx.program) agree
      dsimp only
      rw [same, ownFlows_same wired.declared reads]

/-- What `outflow` by jobs reads and writes. -/
def leaveCells (ctx : Ctx) (v : UnitKey) (occurrence : Occurrence) (leave : Leave) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := EvalAt occurrence.scope (leaveNames ctx occurrence) c ∨ ∃ flows, leaveFlows ctx occurrence leave s = .ok flows ∧
    RunReads v (JobReads occurrence.scope) ((leaveJobs ctx occurrence flows).map (jobOne ctx occurrence.scope (leaveSource occurrence))) s c
  writes c := ∃ flows, leaveFlows ctx occurrence leave s = .ok flows ∧
    RunWrites v ((leaveJobs ctx occurrence flows).map (jobOne ctx occurrence.scope (leaveSource occurrence))) s c

/-- **The second half of Q3 for `outflow` where the occurrence leaves by its jobs**; `K5bLeaves.outflow_posts` has the rest. -/
theorem outflow_held (wired : Wired ctx) (declaredOrder : ∀ s id, ctx.takeOrder s id = .declared) (occurrence : Occurrence) (leave : Leave)
    (jobs : leavesByJobs ctx occurrence = true) (at_ : Numbered v (leaveSource occurrence) s) (stands : occurrence.scope ∈ s.scopeMap) :
    Runs (Numbered v (leaveSource occurrence)) (lift (Registry.hooks.outflow ctx occurrence leave)) (leaveCells ctx v occurrence leave s) s ∧
      Told (conditionReads ctx) ctx.program v s (choosingEffect ⟨occurrence.scope, occurrence.element⟩ (leaveNames ctx occurrence)) (leaveCells ctx v occurrence leave s) ∧
      ∀ bounded unit, (∀ name, Laws.IL.Holds (leaveNames ctx occurrence) name → Asks ctx.program unit name) →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (choosingEffect ⟨occurrence.scope, occurrence.element⟩ (leaveNames ctx occurrence)) := by
  refine ⟨runs_picked at_ (fun u _ => outflow_jobs wired declaredOrder occurrence leave jobs u) (fun s' _ agree => leaveFlows_seen wired occurrence leave agree)
    fun flows _ => jobs_runs wired _ at_, ⟨fun c written => ?_, fun c read => ?_⟩, fun _ _ => choosing_sound⟩
  · obtain ⟨flows, -, written⟩ := written
    exact (jobs_told (place := ⟨occurrence.scope, occurrence.element⟩) rfl rfl stands (jobReads_told (place := ⟨occurrence.scope, occurrence.element⟩) rfl stands)).writes c written
  · rcases read with read | ⟨flows, -, read⟩
    · exact (choosing_told (place := ⟨occurrence.scope, occurrence.element⟩) stands _ v).reads c (.inr read)
    · exact (jobs_told (place := ⟨occurrence.scope, occurrence.element⟩) rfl rfl stands (jobReads_told (place := ⟨occurrence.scope, occurrence.element⟩) rfl stands)).reads c read

end K5bJobs

#print axioms K5bJobs.standBefore_held
#print axioms K5bJobs.outflow_held
#print axioms K5bJobs.numbered_of
