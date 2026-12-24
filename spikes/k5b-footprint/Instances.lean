module

public import Loops
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Slots
import all Kernel.State.Busy
import all Kernel.State.MultiInstanceRun
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.IL.Types
import all Kernel.IL.Types.Options
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Admission.Profile
import all Kernel.Feature.MultiInstance
import Kernel.Laws.MultiInstance
import all Kernel.Feature.MultiInstance.Opening

/-! Scratch (K5b Q3, second half): a loop's instances begin. Its body's behaviour and each completion of an instance enter the next ones,
queue or stage them, and record the run. -/

@[expose] public section

namespace K5bInstances

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bOpens K5bHosted K5bJobs K5bWrites K5bRaised K5bThrown K5bContests K5bCompleted K5bBegins K5bEnters K5bScoped K5bLoops
open Kernel.Laws.State hiding ordered HangsOn Placed
open K5bAccuracy (Wired)
open Kernel.Feature.MultiInstance

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## The next instances are entered -/

/-- The unit runs, and no scope occurrence is under an issue it has yet to make. -/
structure Sited (v : UnitKey) (s : State) : Prop where
  opening : Opening v s
  unentered : ∀ (parent : ScopeOccurrenceId) (element : ElementId) index, s.issueNext ≤ index → s.scopeMap[parent.child element (.fresh v index)]? = none

theorem Sited.of {program : Program} (formed : WellFormed program s) : Sited s.issuing s where
  opening := .of formed
  unentered parent element index above := by
    cases found : s.scopeMap[parent.child element (.fresh s.issuing index)]? with
    | none => rfl
    | some entry =>
      obtain ⟨H, history, own⟩ := formed.issued.scopes entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩)
      rw [formed.distinct.scopesKeyed _ _ found, ← ScopeOccurrenceId.ofSegments_eta (parent.child element _), ScopeOccurrenceId.child_segments] at own
      have := formed.issuer.below index _ (history.tabled _ _ s.issuing index own rfl)
      omega

/-- What entering `element` below `base` with no owner leaves as it was. -/
structure Grown (v : UnitKey) (base : ScopeOccurrenceId) (element : ElementId) (s t : State) : Prop where
  scopes : ∀ x, t.scopeMap[x]? = s.scopeMap[x]? ∨ (∃ index, x = base.child element (.fresh v index)) ∧ ∃ entry, t.scopeMap[x]? = some entry ∧ entry.occurrence = none
  records : t.occurrenceMap = s.occurrenceMap
  slots : t.slots = s.slots
  instanceId : t.instanceId = s.instanceId
  issues : s.issueNext ≤ t.issueNext

theorem Grown.refl {base : ScopeOccurrenceId} {element : ElementId} (s : State) : Grown v base element s s := ⟨fun _ => .inl rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem Grown.trans {base : ScopeOccurrenceId} {element : ElementId} {s t u : State} (one : Grown v base element s t) (two : Grown v base element t u) : Grown v base element s u where
  scopes x := (two.scopes x).elim (fun same => (one.scopes x).imp same.trans fun ⟨made, entry, found, bare⟩ => ⟨made, entry, same.trans found, bare⟩) .inr
  records := two.records.trans one.records
  slots := two.slots.trans one.slots
  instanceId := two.instanceId.trans one.instanceId
  issues := Nat.le_trans one.issues two.issues

variable {base : ScopeOccurrenceId} {element : ElementId}

theorem enter_sited (at_ : Sited v s) (locals : List (String × Value)) :
    Sited v (s.enterScope element base locals none).1 ∧ Grown v base element s (s.enterScope element base locals none).1 ∧
      (s.enterScope element base locals none).2 = base.child element (.fresh v s.issueNext) := by
  rw [enterScope_eq, at_.opening.issuing]
  refine ⟨⟨⟨rfl, fun id index above => at_.opening.unheld id index (Nat.le_trans (Nat.le_add_right _ 2) above),
    fun key index above => at_.opening.unwaited key index (Nat.le_trans (Nat.le_add_right _ 2) above), fun x entry o index above found owned => ?_, fun index above => ?_⟩,
    fun parent other index above => ?_⟩, ⟨fun x => ?_, rfl, rfl, rfl, Nat.le_add_right _ 2⟩, rfl⟩
  · dsimp only at found
    rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; cases owned
    · exact at_.opening.unowning x entry o index (Nat.le_trans (Nat.le_add_right _ 2) above) found owned
  · have above : s.issueNext + 1 + 1 ≤ index := above
    have one : Issue.fresh v s.issueNext ≠ .fresh v index := fun same => by have := (Issue.fresh.inj same).2; omega
    have two : Issue.fresh v (s.issueNext + 1) ≠ .fresh v index := fun same => by have := (Issue.fresh.inj same).2; omega
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, one, two, ite_false]
    exact at_.opening.unissued index (by omega)
  · have above : s.issueNext + 1 + 1 ≤ index := above
    have other : base.child element (.fresh v s.issueNext) ≠ parent.child other (.fresh v index) := fun same => by
      have := (Issue.fresh.inj (child_inj same)).2; omega
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, other, ite_false]
    exact at_.unentered parent _ index (by omega)
  · dsimp only
    rw [Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i same; exact .inr ⟨⟨_, (Std.compare_eq_iff_eq.mp same).symm⟩, _, rfl, rfl⟩
    · exact .inl rfl

theorem enter_runs (at_ : Sited v s) (locals : List (String × Value)) :
    Runs (Sited v) (fun u => .ok (u.enterScope element base locals none)) ⟨Owns v, Owns v⟩ s := by
  have own : ∀ c, EnterWrites element base none s c → Owns v c := fun c written => by
    have none_ : s.scopeMap[entered element base s]? = none := by unfold entered; rw [at_.opening.issuing]; exact at_.unentered _ _ _ (Nat.le_refl _)
    cases written with
    | running => exact .running
    | scope => exact .scope ⟨_, by rw [at_.opening.issuing]⟩
    | binding => exact .binding _ ⟨_, by rw [at_.opening.issuing]⟩
    | bound => exact .bound ⟨_, by rw [at_.opening.issuing]⟩
    | issue => exact .issued ⟨_, by rw [at_.opening.issuing]⟩
    | position => exact .issued ⟨_, by rw [at_.opening.issuing]⟩
    | idled => rw [at_.opening.issuing]; exact .idled
    | owners moved => simp [Moved, ownerIn, none_] at moved
    | left listed => simp [State.calledAt, none_] at listed
  exact (runs_of_local (enterScope_local (Holds := Sited v) element base locals none) at_).widen own own fun _ owned _ => owned

/-- What entering a run of instances answers: the loop's run and each instance's begin, newest first. -/
abbrev Entries := MultiInstanceRun × List BeginRequest

/-- The instances `indices` entered below `base`, one after another. -/
def growAll (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) : List Nat → Entries → State → State × Entries
  | [], made, u => (u, made)
  | index :: rest, made, u =>
    let entered := u.enterScope run.element run.scope (instanceLocals ctx loop items index) none
    growAll ctx loop items run rest (made.1.beginAt index entered.2, { element := run.element, scope := entered.2, continuation := .multiInstance run.occurrence } :: made.2) entered.1

theorem enterInstances_grow (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (u : State) :
    enterInstances ctx loop items run u = growAll ctx loop items run (opening loop.mode run) (run, []) u := by
  unfold enterInstances
  suffices all : ∀ (indices : List Nat) (made : Entries) (u : State),
      indices.foldl (fun (acc : State × MultiInstanceRun × List BeginRequest) index =>
        ((acc.1.enterScope run.element run.scope (instanceLocals ctx loop items index) none).1,
          acc.2.1.beginAt index (acc.1.enterScope run.element run.scope (instanceLocals ctx loop items index) none).2,
          { element := run.element, scope := (acc.1.enterScope run.element run.scope (instanceLocals ctx loop items index) none).2, continuation := .multiInstance run.occurrence } :: acc.2.2))
        (u, made.1, made.2) = growAll ctx loop items run indices made u from all _ (run, []) u
  intro indices
  induction indices with
  | nil => intro _ _; rfl
  | cons index rest ih =>
    intro made u
    rw [List.foldl_cons]
    exact ih (made.1.beginAt index (u.enterScope run.element run.scope (instanceLocals ctx loop items index) none).2, _ :: made.2) _

/-- What the run and the begins made of `before` hold: the run seats new instances alone, and each begin is of one. -/
structure Entering (v : UnitKey) (first : Nat) (run : MultiInstanceRun) (before after : Entries) : Prop where
  seated : ∀ y, (∀ index, y ≠ run.scope.child run.element (.fresh v index)) → after.1.activeIndex y = before.1.activeIndex y
  keyed : after.1.occurrence = before.1.occurrence
  begun : ∀ request ∈ after.2, request ∈ before.2 ∨ request.element = run.element ∧ ∃ index, first ≤ index ∧ request.scope = run.scope.child run.element (.fresh v index)

theorem activeIndex_begin (run : MultiInstanceRun) (index : Nat) {x y : ScopeOccurrenceId} (other : y ≠ x) : (run.beginAt index x).activeIndex y = run.activeIndex y := by
  have apart : ¬ x = y := fun same => other same.symm
  rw [activeIndex_def, activeIndex_def, beginAt_def]
  simp only [activeAdd_def, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, apart, ite_false]

/-- **Entering a run of instances touches the unit's own cells alone.** -/
theorem grow_runs (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) : ∀ (indices : List Nat) (made : Entries) (t : State), Sited v t →
    Runs (Sited v) (fun u => .ok (growAll ctx loop items run indices made u)) ⟨Owns v, Owns v⟩ t ∧
      Sited v (growAll ctx loop items run indices made t).1 ∧ Grown v run.scope run.element t (growAll ctx loop items run indices made t).1 ∧
      Entering v t.issueNext run made (growAll ctx loop items run indices made t).2
  | [], made, t, at_ => ⟨runs_answer (fun _ owned _ => owned) (q := fun _ => made) fun _ _ _ => rfl, at_, .refl t, fun _ _ => rfl, rfl, fun _ => .inl⟩
  | index :: rest, made, t, at_ => by
    obtain ⟨site, grown, named⟩ := enter_sited (base := run.scope) (element := run.element) at_ (instanceLocals ctx loop items index)
    have tail := grow_runs loop items run rest (made.1.beginAt index (t.enterScope run.element run.scope (instanceLocals ctx loop items index) none).2,
      { element := run.element, scope := (t.enterScope run.element run.scope (instanceLocals ctx loop items index) none).2, continuation := .multiInstance run.occurrence } :: made.2) _ site
    refine ⟨(Runs.next (Then := Sited v) (g := fun scope u => .ok (growAll ctx loop items run rest (made.1.beginAt index scope,
        { element := run.element, scope, continuation := .multiInstance run.occurrence } :: made.2) u)) (fun _ owned _ => owned)
      (enter_runs at_ (instanceLocals ctx loop items index)) at_ (fun u scope ran => ?_) fun s' u scope at' _ ran => ?_).map id fun u => rfl, tail.2.1, grown.trans tail.2.2.1, ?_⟩
    · cases ran; exact tail.1
    · cases ran; exact (enter_sited at' _).1
    · obtain ⟨seated, keyed, begun⟩ := tail.2.2.2
      refine ⟨fun y other => (seated y other).trans (activeIndex_begin _ _ (named ▸ other _)), keyed.trans (by rw [beginAt_def]), fun request inside => ?_⟩
      rcases begun request inside with there | new
      · rcases List.mem_cons.mp there with rfl | there
        · exact .inr ⟨rfl, _, Nat.le_refl _, named⟩
        · exact .inl there
      · obtain ⟨same, index, later, lies⟩ := new
        exact .inr ⟨same, index, Nat.le_trans grown.issues later, lies⟩

/-- What names the place of an instance just entered is the unit's own or names the body's. -/
theorem Grown.placed {t : State} (at_ : Sited v s) (grown : Grown v base element s t) {index : Nat} (new : s.issueNext ≤ index) {c : Cell} (placed : Placed t (base.child element (.fresh v index)) c) :
    Owns v c ∨ Placed s base c := by
  have split : ∀ {x entry}, Above (base.child element (.fresh v index)) x → t.scopeMap[x]? = some entry → entry.occurrence = none ∨ Above base x ∧ s.scopeMap[x]? = some entry :=
    fun {x entry} above found => by
      rcases above_child above with same | above
      · rcases grown.scopes x with kept | ⟨_, entry', found', bare⟩
        · rw [kept, same, at_.unentered _ _ _ new] at found; cases found
        · cases found.symm.trans found'; exact .inl bare
      · rcases grown.scopes x with kept | ⟨_, entry', found', bare⟩
        · exact .inr ⟨above, kept ▸ found⟩
        · cases found.symm.trans found'; exact .inl bare
  cases placed with
  | instanceId => exact .inr .instanceId
  | scope above => exact (above_child above).elim (fun same => same ▸ .inl (.scope ⟨_, rfl⟩)) fun above => .inr (.scope above)
  | calls above => exact (above_child above).elim (fun same => same ▸ .inl (.calls ⟨_, rfl⟩)) fun above => .inr (.calls above)
  | owner above found names =>
    rcases split above found with bare | ⟨above, found⟩
    · rw [bare] at names; cases names
    · exact .inr (.owner above found names)
  | home above found names record above' =>
    rw [grown.records] at record
    rcases split above found with bare | ⟨above, found⟩
    · rw [bare] at names; cases names
    · exact .inr (.home above found names record above')

/-! ## They begin, or wait behind their jobs -/

theorem openInstanceJob_opens (t : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId) (body : OccurrenceId) :
    (t.openInstanceJob dueMs priority element scope body).1 = opensAt .element (.multiInstance body) t (.job { phase := .staged, dueMs, priority }) element scope .staged none := by rfl

/-- What beginning the instances touches: the unit's own cells, the clock, what `P` names, the loop's record, and the scans a job enters. -/
def instanceCells (v : UnitKey) (body : OccurrenceId) (P : Cell → Prop) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := Owns v c ∨ c = .clock ∨ P c ∨ c = .body body ∨ c = .touchedBody body
  writes c := Owns v c ∨ (∃ (item : OpenItem) (p : OpenItem → Bool), Of v item.id.occurrence.ordinal ∧ item.kind.view.job.isSome = true ∧ p item = true ∧ c = .itemsWhere p) ∨
    c = .body body ∨ c = .touchedBody body

theorem instance_covers {body : OccurrenceId} {P : Cell → Prop} (c : Cell) (written : (instanceCells v body P).writes c) (keyed : ¬ c.Scan) : (instanceCells v body P).reads c := by
  rcases written with own | ⟨_, _, _, _, _, rfl⟩ | same | same
  · exact .inl own
  · exact absurd trivial keyed
  · exact .inr (.inr (.inr (.inl same)))
  · exact .inr (.inr (.inr (.inr same)))

/-- **Staging instances opens each one's job in its own scope occurrence.** -/
theorem stage_runs {body : OccurrenceId} {P : Cell → Prop} : ∀ (requests : List BeginRequest) (priorities : List (Option Int)) (t : State), Opening v t → (∀ priority ∈ priorities, priority = none) →
    (∀ request ∈ requests, ∀ c, Placed t request.scope c → Owns v c ∨ P c) →
    Runs (Opening v) (fun u => .ok (stageRequests body requests priorities u, ())) (instanceCells v body P) t
  | [], _, t, _, _, _ => (runs_answer instance_covers (q := fun _ => ()) fun _ _ _ => rfl).map id fun _ => by rw [stageRequests]; rfl
  | request :: rest, priorities, t, at_, free, placed => by
    have none_ : priorities.head?.join = none := by
      cases priorities with
      | nil => rfl
      | cons first _ => rw [List.head?_cons, free first (.head _)]; rfl
    have one : Runs (Opening v) (fun u => .ok ((u.openInstanceJob u.logicalTimeMs priorities.head?.join request.element request.scope body).1, ())) (instanceCells v body P) t := by
      have opened := (Runs.mk (opensAt_local .element (.multiInstance body) (.job { phase := .staged, dueMs := t.logicalTimeMs, priority := none }) request.element request.scope .staged none at_)
        (fun _ _ _ _ failed => by cases failed)).widen (G := instanceCells v body P) (fun c read => ?_) (fun c written => ?_) instance_covers
      · refine ⟨opened.located.congr at_ fun u _ agree => ?_, fun _ _ _ _ failed => by cases failed⟩
        have clock := agree _ (.inr (.inl rfl))
        simp only [Cell.Agree] at clock
        rw [openInstanceJob_opens, none_, clock]
      · cases read with
        | own own => exact .inl own
        | placed there => exact (placed request (.head _) c there).imp id fun there => .inr (.inl there)
        | hosted hangs => cases hangs
      · cases written with
        | own own => exact .inl own
        | hosted hangs => cases hangs
        | @scanned p item own _ _ _ made hit =>
          obtain ⟨suspended, made⟩ := made
          exact .inr (.inl ⟨item, p, own, by rw [made]; exact created_job, hit, rfl⟩)
    refine (Runs.next (Then := Opening v) (g := fun _ u => .ok (stageRequests body rest priorities.tail u, ())) instance_covers one at_ (fun u _ ran => ?_) fun s' u _ at' _ ran => ?_).map id fun u => ?_
    · cases ran
      rw [openInstanceJob_opens]
      exact stage_runs rest _ _ (opensAt_opening _ _ at_ ..) (fun _ inside => free _ (List.mem_of_mem_tail inside))
        fun other inside c there => placed other (.tail _ inside) c ((opensAt_still _ _ at_ ..).placed there)
    · cases ran; rw [openInstanceJob_opens]; exact opensAt_opening _ _ at' ..
    · rw [Laws.MultiInstance.stageRequests_cons]; rfl

/-! ## The run is recorded -/

/-- **Recording a run touches the loop's record**, and which item runs where only where the run says otherwise. -/
theorem record_runs {Holds : State → Prop} (run : MultiInstanceRun) {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c)
    (body : F.writes (.body run.occurrence)) (touched : F.writes (.touchedBody run.occurrence)) {t : State}
    (seats : ∀ y, F.writes (.seat run.occurrence y) ∨ run.activeIndex y = seatIn t run.occurrence y) :
    Runs Holds (fun u => .ok (setRun u run, ())) F t := by
  refine ⟨LocalAt.step covers fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have before := agree _ (covers _ body id)
  simp only [Cell.Agree] at before
  have made : ∀ (u : State) y, seatIn (setRun u run) run.occurrence y = run.activeIndex y := fun u y => by
    simp only [seatIn, setRun, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, run_record]
  unfold setRun
  cases c
  case body id =>
    by_cases same : run.occurrence = id
    · subst same; exact .inl ⟨body, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case touchedBody id =>
    by_cases same : run.occurrence = id
    · subst same; exact .inl ⟨touched, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case seat id y =>
    by_cases same : run.occurrence = id
    · subst same
      rcases seats y with written | kept
      · exact .inl ⟨written, fun _ => (made u y).trans (made t y).symm⟩
      · exact .inr ⟨(made t y).trans kept, (made u y).trans (kept.trans (by simp only [seatIn, before]))⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, seatIn, Std.ExtTreeMap.getElem?_insert, same]
  all_goals exact .inr ⟨rfl, rfl⟩

/-! ## They are generated -/

theorem stage_unpriced {body : OccurrenceId} : ∀ (requests : List BeginRequest) (priorities : List (Option Int)) (u : State), (∀ priority ∈ priorities, priority = none) →
    stageRequests body requests priorities u = stageRequests body requests [] u
  | [], _, _, _ => by rw [stageRequests, stageRequests]
  | request :: rest, priorities, u, free => by
    have none_ : priorities.head?.join = none := by
      cases priorities with
      | nil => rfl
      | cons first _ => rw [List.head?_cons, free first (.head _)]; rfl
    rw [Laws.MultiInstance.stageRequests_cons, Laws.MultiInstance.stageRequests_cons, none_, stage_unpriced rest _ _ fun _ inside => free _ (List.mem_of_mem_tail inside)]
    rfl

theorem generate_unpriced (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) {priorities : List (Option Int)} (u : State) (free : ∀ priority ∈ priorities, priority = none) :
    generate ctx loop items run priorities u = generate ctx loop items run [] u := by
  unfold generate
  split
  · dsimp only; rw [stage_unpriced _ _ _ free]
  · rfl

/-- No instance of an admitted loop's has a priority. -/
theorem instances_unpriced (wired : Wired ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (u : State) :
    ∃ priorities, instancePriorities ctx loop items run u = .ok priorities ∧ ∀ priority ∈ priorities, priority = none := by
  unfold instancePriorities
  split
  · dsimp only
    simp only [K5bPriced.unpriced wired.stage.admitted, jobPriority]
    generalize (enterInstances ctx loop items run u).2.2.reverse = requests
    induction requests with
    | nil => exact ⟨[], rfl, fun _ inside => by cases inside⟩
    | cons first rest ih =>
      obtain ⟨priorities, ran, free⟩ := ih
      refine ⟨none :: priorities, by rw [List.mapM_cons, ran]; rfl, fun priority inside => ?_⟩
      exact (List.mem_cons.mp inside).elim id (free _)
  · exact ⟨[], rfl, fun _ inside => by cases inside⟩

/-- The begins of the instances, once entered: queued, or staged behind their jobs. -/
def starting (ctx : Ctx) (run : MultiInstanceRun) (requests : List BeginRequest) (u : State) : State :=
  if ctx.program.stagesInstances run.element then stageRequests run.occurrence requests.reverse [] u else queue (requests.reverse.map .begin) u

theorem generate_eq (ordered : ctx.program.options.branchSchedule = .orderInvariant) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (u : State) :
    generate ctx loop items run [] u =
      setRun (starting ctx run (growAll ctx loop items run (opening loop.mode run) (run, []) u).2.2 (growAll ctx loop items run (opening loop.mode run) (run, []) u).1)
        (growAll ctx loop items run (opening loop.mode run) (run, []) u).2.1 := by
  unfold generate beginInstances starting
  rw [enterInstances_grow]
  split
  · rfl
  · simp only [queueInstances, ordered, queue, List.foldl_map]

theorem stage_still {body : OccurrenceId} : ∀ (requests : List BeginRequest) (u : State), Opening v u → Opening v (stageRequests body requests [] u) ∧ K5bOpens.Still u (stageRequests body requests [] u)
  | [], u, at_ => by rw [stageRequests]; exact ⟨at_, .refl u⟩
  | request :: rest, u, at_ => by
    rw [Laws.MultiInstance.stageRequests_cons, openInstanceJob_opens]
    obtain ⟨opening, still⟩ := stage_still (body := body) rest _ (opensAt_opening (v := v) .element (.multiInstance body) at_ (.job { phase := .staged, dueMs := u.logicalTimeMs, priority := none }) request.element request.scope .staged none)
    exact ⟨opening, (opensAt_still _ _ at_ ..).trans still⟩

/-- Beginning or staging the instances seats none. -/
theorem starting_seats (run : MultiInstanceRun) (requests : List BeginRequest) {u : State} (at_ : Opening v u) (body : OccurrenceId) (y : ScopeOccurrenceId) :
    seatIn (starting ctx run requests u) body y = seatIn u body y := by
  unfold starting
  split
  · have still := (stage_still (body := run.occurrence) requests.reverse u at_).2.slots
    simp only [seatIn, still]
  · exact (batched_queue _).rest (.seat body y) (by simp) u

/-- **Generating instances touches the unit's own cells, the loop's record, and the scans their jobs enter**, and reads what names the place they
are entered in. -/
theorem generate_runs (ordered : ctx.program.options.branchSchedule = .orderInvariant) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) {P : Cell → Prop} (at_ : Sited v s)
    (seats : ∀ y, run.activeIndex y = seatIn s run.occurrence y) (placed : ∀ c, Placed s run.scope c → P c) :
    Runs (Sited v) (fun u => .ok (generate ctx loop items run [] u, ())) (instanceCells v run.occurrence P) s := by
  obtain ⟨grows, site, grown, entering⟩ := grow_runs (ctx := ctx) loop items run (opening loop.mode run) (run, []) s at_
  refine (Runs.next (Then := Sited v) (g := fun made : Entries => andThen (fun u => .ok (starting ctx run made.2 u, ())) fun _ u => .ok (setRun u made.1, ())) instance_covers
    (grows.widen (fun _ => .inl) (fun _ => .inl) instance_covers) at_ (fun t made ran => ?_) fun s' t made at' _ ran => ?_).map id fun u => ?_
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    have started : Runs (Opening v) (fun u => .ok (starting ctx run (growAll ctx loop items run (opening loop.mode run) (run, []) s).2.2 u, ())) (instanceCells v run.occurrence P)
        (growAll ctx loop items run (opening loop.mode run) (run, []) s).1 := by
      by_cases staged : ctx.program.stagesInstances run.element = true
      · simp only [starting, staged, ite_true]
        refine stage_runs _ [] _ site.opening (fun _ inside => by cases inside) fun request inside c there => ?_
        rcases entering.begun request (List.mem_reverse.mp inside) with old | ⟨_, index, new, lies⟩
        · cases old
        · exact (grown.placed at_ new (lies ▸ there)).imp id (placed c)
      · simp only [starting, staged, Bool.false_eq_true, ite_false]
        exact (batched_run (batched_queue _)).widen (fun _ same => .inl (same ▸ .running)) (fun _ same => .inl (same ▸ .running)) instance_covers
    refine (Runs.next (Then := Any) (g := fun _ u => .ok (setRun u (growAll ctx loop items run (opening loop.mode run) (run, []) s).2.1, ())) instance_covers started site.opening (fun t _ ran => ?_)
      fun _ _ _ _ _ _ => trivial).on site (fun _ at_ => at_.opening) fun _ _ => rfl
    cases ran
    refine record_runs _ instance_covers (.inr (.inr (.inl (by rw [entering.keyed])))) (.inr (.inr (.inr (by rw [entering.keyed])))) fun y => ?_
    by_cases new : ∃ index, y = run.scope.child run.element (.fresh v index)
    · obtain ⟨index, rfl⟩ := new; exact .inl (.inl (.seat ⟨index, rfl⟩))
    · refine .inr ((entering.seated y fun index same => new ⟨index, same⟩).trans ((seats y).trans ?_))
      rw [starting_seats _ _ site.opening, entering.keyed]
      simp only [seatIn, grown.slots]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran); exact (grow_runs loop items run _ _ _ at').2.1
  · simp only [andThen, Except.map]; rw [generate_eq ordered]

/-! ## The body behaves -/

/-- A run's openings are journalled as the body's, whose name is read. -/
theorem openingFacts_seen (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) {s' : State} (record : (Cell.record run.occurrence).Agree s s')
    (named : ∀ occurrence, s.occurrenceMap[run.occurrence]? = some occurrence → ∀ c, Chain occurrence.scope c → c.Agree s s') (instance_ : Cell.instanceId.Agree s s') :
    openingFacts ctx loop items run s' = openingFacts ctx loop items run s := by
  unfold openingFacts
  rw [occurrence?_seen record]
  cases found : s.occurrence? run.occurrence with
  | none => rfl
  | some body =>
    dsimp only
    rw [keyOf_seen (named body (Option.filter_eq_some_iff.mp found).1) instance_]

theorem recorded_runs {Holds : State → Prop} {facts : State → List WriteFact} {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c)
    (reads : F.reads .running) (writes : F.writes .running) (seen : ∀ s', (∀ c, F.reads c → c.Agree s s') → facts s' = facts s) :
    Runs Holds (fun u => .ok (u.recordWrites (facts u), ())) F s := by
  refine ⟨LocalAt.step covers fun s' _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ reads
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  cases c
  case running => exact .inl ⟨writes, fun _ => by simp [Cell.Agree, runningOf, State.recordWrites, r1, r2, r3, r4, r5, r6, r7, seen s' agree]⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-- Binding no local leaves a scope occurrence's variables, and binds it. -/
theorem unbound_runs {Holds : State → Prop} {x : ScopeOccurrenceId} {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (writes : F.writes (.bound x)) :
    Runs Holds (fun u => .ok (u.bindLocals x [], ())) F s := by
  refine ⟨LocalAt.step covers fun s' _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  unfold State.bindLocals
  have unset : ∀ {name : String} (found : Option Variables), (found.getD ∅)[name]? = found.bind (·[name]?) := fun found => by cases found <;> simp
  cases c
  case bound y =>
    by_cases same : x = y
    · subst same; exact .inl ⟨writes, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case binding y name =>
    refine .inr ⟨?_, ?_⟩ <;>
    · by_cases same : x = y
      · subst same
        simp only [Cell.Agree, List.foldl_nil, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, Std.ExtTreeMap.getD_eq_getD_getElem?]
        exact unset _
      · simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  all_goals exact .inr ⟨rfl, rfl⟩

/-- The body `occurrence` runs in the scope occurrence `scope` its entry made, and has no run yet. -/
structure Embodied (v : UnitKey) (occurrence : Occurrence) (scope : ScopeOccurrenceId) (s : State) : Prop where
  sited : Sited v s
  recorded : s.occurrenceMap[occurrence.id]? = some occurrence
  within : ∃ element index, scope = occurrence.scope.child element (.fresh v index)
  owned : ∃ entry, s.scopeMap[scope]? = some entry ∧ entry.occurrence = some occurrence.id
  unrun : s.slots.multiInstanceMap[occurrence.id]? = none

/-- What the behaviour reads: what the loop's count and collection evaluate, the body's record, and what names its place. -/
inductive BodyReads (v : UnitKey) (occurrence : Occurrence) (names : NameSet) (s : State) : Cell → Prop where
  | evaluated {c} : EvalAt occurrence.scope names c → BodyReads v occurrence names s c
  | placed {c} : Placed s occurrence.scope c → BodyReads v occurrence names s c
  | record : BodyReads v occurrence names s (.record occurrence.id)
  | own {c} : Owns v c → BodyReads v occurrence names s c

theorem placed_same {t : State} {x : ScopeOccurrenceId} {c : Cell} (scopes : t.scopeMap = s.scopeMap) (records : t.occurrenceMap = s.occurrenceMap) (placed : Placed t x c) : Placed s x c :=
  placed.congr scopes fun _ _ _ _ _ _ found => records ▸ found

/-- What names the body's own scope occurrence is the unit's, the body's record, or names the place it was entered from. -/
theorem Embodied.placed {occurrence : Occurrence} {scope : ScopeOccurrenceId} {names : NameSet} (at_ : Embodied v occurrence scope s) {c : Cell} (placed : Placed s scope c) :
    BodyReads v occurrence names s c := by
  obtain ⟨element, index, rfl⟩ := at_.within
  obtain ⟨own, stood, owned⟩ := at_.owned
  cases placed with
  | instanceId => exact .placed .instanceId
  | scope above => exact (above_child above).elim (fun same => same ▸ .own (.scope ⟨_, rfl⟩)) fun above => .placed (.scope above)
  | calls above => exact (above_child above).elim (fun same => same ▸ .own (.calls ⟨_, rfl⟩)) fun above => .placed (.calls above)
  | owner above found names =>
    rcases above_child above with rfl | above
    · cases stood.symm.trans found; cases owned.symm.trans names; exact .record
    · exact .placed (.owner above found names)
  | home above found names record above' =>
    rcases above_child above with rfl | above
    · cases stood.symm.trans found; cases owned.symm.trans names
      cases at_.recorded.symm.trans record
      exact .placed (.scope above')
    · exact .placed (.home above found names record above')

/-- The run a body begins with: its instances wait. -/
abbrev firstRun (header : Header) (occurrence : Occurrence) (scope : ScopeOccurrenceId) (read : Bool × Array Value × Nat) : MultiInstanceRun :=
  { scope, element := header.id, occurrence := occurrence.id, members := read.2.1, strings := read.1, iterations := Iteration.waitingFor read.2.2 }

/-- What the body reads as it begins: whether its collection is of Strings, its members and their number. -/
def countRead (ctx : Ctx) (loop : MultiInstance) (occurrence : Occurrence) (u : State) : Except Failure (Bool × Array Value × Nat) :=
  match entryRead ctx loop u occurrence.scope with
  | .error e => .error e
  | .ok none => .error (.semanticFailure .invariant "multiInstance-read-unavailable")
  | .ok (some read) => .ok read

/-- What it does with that: an empty body completes at once, any other generates its first instances. -/
def looping (ctx : Ctx) (header : Header) (loop : MultiInstance) (occurrence : Occurrence) (scope : ScopeOccurrenceId) (read : Bool × Array Value × Nat) (u : State) : State :=
  match read.2.2 with
  | 0 => u.signal (.complete occurrence.id .outgoing (.values (written ctx loop read.1 [])) .outward)
  | _ + 1 =>
    let bound := u.bindLocals scope []
    generate ctx loop read.2.1 (firstRun header occurrence scope read) [] (bound.recordWrites (openingFacts ctx loop read.2.1 (firstRun header occurrence scope read) bound))

theorem uncounted (wired : Wired ctx) (counts : List (String × Nat)) : counterLocals ctx counts = [] := by
  have none_ : ctx.program.options.multiInstanceCounters = .none := by
    rw [Laws.AdmissionRegistry.standards_of_admit wired.stage.admitted wired.stage.invariant]; rfl
  simp only [counterLocals, none_]

theorem behaveBody_eq (wired : Wired ctx) (header : Header) (envelope : Envelope) (loop : MultiInstance) (occurrence : Occurrence) (scope : ScopeOccurrenceId) (u : State) :
    behaveBody ctx header envelope loop occurrence scope u = (countRead ctx loop occurrence u).bind fun read => .ok (looping ctx header loop occurrence scope read u) := by
  unfold behaveBody countRead
  cases entryRead ctx loop u occurrence.scope with
  | error => rfl
  | ok found =>
    cases found with
    | none => rfl
    | some read =>
      obtain ⟨strings, items, count⟩ := read
      cases count with
      | zero => rfl
      | succ n =>
        have facts : ∀ source, u.bindingFacts scope [] source = [] := fun _ => by simp [State.bindingFacts, State.entryFacts]
        simp only [bind, Except.bind, uncounted wired, facts, List.nil_append]
        obtain ⟨priorities, ran, free⟩ := instances_unpriced wired loop items (firstRun header occurrence scope (strings, items, n + 1))
          ((u.bindLocals scope []).recordWrites (openingFacts ctx loop items (firstRun header occurrence scope (strings, items, n + 1)) u))
        rw [ran]
        have journalled : openingFacts ctx loop items (firstRun header occurrence scope (strings, items, n + 1)) (u.bindLocals scope []) =
            openingFacts ctx loop items (firstRun header occurrence scope (strings, items, n + 1)) u :=
          openingFacts_seen loop items _ rfl (fun _ _ c seen => by cases seen; rfl) rfl
        simp only [generate_unpriced _ _ _ _ free, looping, journalled]

theorem looping_runs (wired : Wired ctx) (header : Header) (loop : MultiInstance) {occurrence : Occurrence} {scope : ScopeOccurrenceId} {names : NameSet} (read : Bool × Array Value × Nat)
    (at_ : Embodied v occurrence scope s) :
    Runs (Sited v) (lift fun u => .ok (looping ctx header loop occurrence scope read u)) (instanceCells v occurrence.id (BodyReads v occurrence names s)) s := by
  obtain ⟨strings, items, count⟩ := read
  cases count with
  | zero =>
    exact ((batched_run (batched_signal _)).widen (fun _ same => .inl (same ▸ .running)) (fun _ same => .inl (same ▸ .running)) instance_covers)
  | succ n =>
    let run := firstRun header occurrence scope (strings, items, n + 1)
    have bound : Runs (Sited v) (fun u => .ok (u.bindLocals scope [], ())) (instanceCells v occurrence.id (BodyReads v occurrence names s)) s := by
      obtain ⟨element, index, rfl⟩ := at_.within
      exact unbound_runs instance_covers (.inl (.bound ⟨_, rfl⟩))
    refine (Runs.next (Then := Sited v) (g := fun _ => andThen (fun u => .ok (u.recordWrites (openingFacts ctx loop items run u), ())) fun _ u => .ok (generate ctx loop items run [] u, ()))
      instance_covers bound at_.sited (fun t _ ran => ?_) fun s' t _ held _ ran => ?_).map id fun u => rfl
    · cases ran
      have site : Sited v (s.bindLocals scope []) := ⟨⟨at_.sited.opening.issuing, at_.sited.opening.unheld, at_.sited.opening.unwaited, at_.sited.opening.unowning, at_.sited.opening.unissued⟩, at_.sited.unentered⟩
      refine Runs.next (Then := Sited v) instance_covers (recorded_runs instance_covers (.inl .running) (.inl .running) fun s' agree => ?_) site (fun t _ ran => ?_) fun s' t _ held _ ran => ?_
      · refine openingFacts_seen loop items run (agree _ (.inr (.inr (.inl .record)))) (fun body found c seen => ?_) (agree _ (.inr (.inr (.inl (.placed .instanceId)))))
        cases at_.recorded.symm.trans found
        cases seen with | scope above => exact agree _ (.inr (.inr (.inl (.placed (.scope above)))))
      · cases ran
        refine generate_runs wired.stage.invariant loop items run ⟨⟨site.opening.issuing, site.opening.unheld, site.opening.unwaited, site.opening.unowning, site.opening.unissued⟩, site.unentered⟩ (fun y => ?_) fun c placed => ?_
        · have none_ : (s.slots.multiInstanceMap[occurrence.id]?) = none := at_.unrun
          simp only [seatIn, State.recordWrites, State.bindLocals, run, none_, Option.bind_none, activeIndex_def, Std.ExtTreeMap.getD_empty, Std.ExtTreeMap.minKey?_empty]
        · exact at_.placed (placed_same (t := (s.bindLocals scope []).recordWrites (openingFacts ctx loop items run (s.bindLocals scope []))) rfl rfl placed)
      · cases ran; exact ⟨⟨held.opening.issuing, held.opening.unheld, held.opening.unwaited, held.opening.unowning, held.opening.unissued⟩, held.unentered⟩
    · cases ran; exact ⟨⟨held.opening.issuing, held.opening.unheld, held.opening.unwaited, held.opening.unowning, held.opening.unissued⟩, held.unentered⟩

/-- **The second half of Q3 for `behaveBody`.** The body reads what its begin is charged with; the instances it begins and its run are the unit's own. -/
theorem behaveBody_held (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {header : Header} {envelope : Envelope} {loop : MultiInstance} {scope : ScopeOccurrenceId}
    (loops : (owner.envelope?).bind (·.multiInstance) = some loop)
    (at_ : Embodied v occurrence scope s) (stands : occurrence.scope ∈ s.scopeMap) :
    Runs (Sited v) (lift (Registry.hooks.behaveBody ctx header envelope loop occurrence scope)) (instanceCells v occurrence.id (BodyReads v occurrence (beginReads ctx.program owner) s)) s ∧
      (∀ effect, Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect → Mine ctx.program v s effect occurrence.id →
        Told (conditionReads ctx) ctx.program v s effect (instanceCells v occurrence.id (BodyReads v occurrence (beginReads ctx.program owner) s))) ∧
      ∀ bounded unit chain, Kernel.Laws.Flow.Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (enteringEffect ctx owner occurrence false) := by
  refine ⟨?_, fun effect covers mine => ⟨fun c written => ?_, fun c read => ?_⟩, fun _ _ _ walked => entering_sound walked⟩
  · rw [Laws.Registry.hooks_behaveBody]
    refine (runs_picked (pick := countRead ctx loop occurrence) (R := EvalAt occurrence.scope (beginReads ctx.program owner)) at_.sited (fun u _ => behaveBody_eq wired header envelope loop occurrence scope u)
      (fun s' _ agree => ?_) fun read _ => looping_runs (names := beginReads ctx.program owner) wired header loop read at_).widen (fun c read => ?_) (fun c written => ?_) instance_covers
    · unfold countRead
      rw [Laws.MultiInstance.entryRead_congr (context_seen (ctx := ctx) (begins_all (ctx := ctx) loops) agree)]
    · exact read.elim (fun read => .inr (.inr (.inl (.evaluated read)))) fun ⟨_, _, read⟩ => read
    · obtain ⟨_, _, written⟩ := written; exact written
  · rcases written with own | ⟨item, p, own, job, hit, rfl⟩ | rfl | rfl
    · exact .own own
    · exact .stood own job hit
    · exact mine.wrote .body
    · exact mine.wrote .touchedBody
  · rcases read with own | rfl | read | rfl | rfl
    · exact .own own
    · exact .clock
    · cases read with
      | evaluated evaluated =>
        cases evaluated with
        | clock => exact .clock
        | seen seen =>
          cases seen with
          | scope above => exact .placed covers.places stands (.scope above)
          | binding above held => exact .binding covers.places stands above (covers.reads _ held _)
      | placed placed => exact .placed covers.places stands placed
      | record => exact mine.read .record
      | own own => exact .own own
    · exact mine.read .body
    · exact mine.read .touchedBody

end K5bInstances

#print axioms K5bInstances.behaveBody_held
