module

public import Wipes
import Kernel.Proofs.Step.Scopes
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.State.Busy
import all Kernel.State.Slots
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Types.Options
import all Kernel.Registry
import all Kernel.Laws.Admission.Profile
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Delivery
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads

/-! Scratch (K5b Q3, second half): a queued Signal or Conditional firing at a boundary or at the start of an Event Sub-Process, interrupting or
not, and at every site no queued firing resumes. -/

@[expose] public section

namespace K5bBreaks

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bLeaves K5bOpens K5bJobs K5bBegins K5bEnters K5bDisarms K5bInterrupts K5bStarted K5bRaised K5bCuts K5bFires K5bWipes
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Flow (WorkUnit Walked Region)
open Kernel.Feature.Subscriptions (trigger fireBoundary fireEventStart admitFiring afterFiring conditionOf?)
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {item : OpenItem} {fired : Fired} {host : OccurrenceId}

/-! ## What a queued firing does at each site -/

/-- No queued firing resumes a job, a User Task's timeout or a Signal's delivery. -/
theorem trigger_elsewhere (queued : Queued fired) (site : item.site = .job ∨ item.site = .staged ∨ (∃ task listener, item.site = .timeout task listener) ∨ ∃ host, item.site = .delivery host) :
    ∃ e, ∀ u, Registry.hooks.trigger ctx item fired u = .error e := by
  have undue : ∀ ms (u : State), Feature.Subscriptions.jobDue fired ms u = false := fun ms u => by
    cases fired with
    | signal | condition => rfl
    | timer | message => exact queued.elim
  rw [Laws.Registry.hooks_trigger]
  unfold trigger
  cases Feature.Subscriptions.retriesExhausted item.kind.view with
  | true => exact ⟨_, fun _ => rfl⟩
  | false =>
    rcases site with site | site | ⟨_, _, site⟩ | ⟨_, site⟩ <;> rw [site] <;> simp only [Bool.false_eq_true, ite_false, undue]
    all_goals first | exact ⟨_, fun _ => rfl⟩ | (cases item.kind.view.job <;> exact ⟨_, fun _ => rfl⟩)

theorem timed_only {kind : OpenKind} {detail : TimerDetail} (timed : kind.view.timer = some detail) : kind.view.signal = none ∧ kind.view.conditional = none := by
  cases kind <;> simp only [OpenKind.view] at timed ⊢ <;> first | (cases timed; done) | (split <;> exact ⟨rfl, rfl⟩) | (split at timed <;> cases timed)

/-- What a queued firing fires is no Timer, so its item stays open unless the firing interrupts. -/
theorem admitted_untimed (queued : Queued fired) {hooks : Feature.Subscriptions.SubscriptionsHooks} {subscription : Subscription} {r : State × List (String × Value)}
    (ran : admitFiring hooks ctx subscription item fired u = .ok r) (w : State) : afterFiring w item = (w, none) := by
  unfold afterFiring
  cases timed : item.kind.view.timer with
  | none => rfl
  | some detail =>
    obtain ⟨unsignalled, unconditioned⟩ := timed_only timed
    unfold admitFiring at ran
    cases fired with
    | timer | message => exact queued.elim
    | condition => simp [unconditioned] at ran
    | signal => simp [unsignalled] at ran

/-- What an interrupting boundary withdraws at once. -/
def interrupted (item : OpenItem) (host : OccurrenceId) (u : State) : State := ((u.closeItem item.id).withdrawOccurrence host).withdrawHeldOf host

/-- What a boundary's firing does once admitted. -/
def attached (boundary : Boundary) (item : OpenItem) (host : OccurrenceId) (u : State) : Outcome :=
  if boundary.interrupting then
    if (u.occurrence? host).isNone then .error (.semanticFailure .invariant "boundary-host-gone")
    else .ok (((interrupted item host u).signal (.cancel host)).signal (.complete item.id.occurrence (.flows boundary.outgoing) (.values []) .outward))
  else .ok (u.signal (.occur boundary.id item.scope (.flows boundary.outgoing) [] .outward []))

theorem trigger_boundary (wired : Wired ctx) (queued : Queued fired) (site : item.site = .boundary host) :
    (∃ e, ∀ u, Registry.hooks.trigger ctx item fired u = .error e) ∨ ∃ owner boundary, ctx.program.boundary? item.element = some (owner, boundary) ∧
      ∃ check : Except Failure Unit, ∀ u, Registry.hooks.trigger ctx item fired u = check.bind fun _ => attached boundary item host u := by
  rw [Laws.Registry.hooks_trigger]
  unfold trigger
  cases Feature.Subscriptions.retriesExhausted item.kind.view with
  | true => exact .inl ⟨_, fun _ => rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, site]
    cases found : ctx.program.boundary? item.element with
    | none => exact .inl ⟨_, fun _ => rfl⟩
    | some both =>
      obtain ⟨owner, boundary⟩ := both
      obtain ⟨check, admits⟩ := admit_queued wired queued Registry.subscriptionsHooks boundary.subscription item
      obtain ⟨member, envelope, has, inside, _⟩ := Laws.IL.boundary?_declared found
      have unmarked := Laws.AdmissionRegistry.boundaryMarks_of_admit wired.stage.admitted member has _ inside
      refine .inr ⟨owner, boundary, rfl, check, fun u => ?_⟩
      have admitted := admits u
      dsimp only
      unfold fireBoundary
      rw [admitted]
      cases check with
      | error => rfl
      | ok =>
        have stays := admitted_untimed queued admitted
        have free : Feature.Subscriptions.hostLocalFree u host [] = .ok () := rfl
        have bare : Feature.Subscriptions.boundaryTargets ctx boundary host item fired u = .ok u := by
          unfold Feature.Subscriptions.boundaryTargets
          rw [queued.bare]
          simp only [List.isEmpty_nil, ite_true, Ctx.frameWrite]
          split <;> rfl
        simp only [Except.map, bind, Except.bind, free, bare, unmarked, Bool.false_eq_true, ite_false, stays]
        unfold attached interrupted Boundary.fire
        cases boundary.interrupting with
        | false => rfl
        | true => simp only [ite_true]

/-- The Event Sub-Process whose start the item waits at, and whether it interrupts. -/
def Starting (ctx : Ctx) (item : OpenItem) (eventSubProcess : ElementId) (interrupting : Bool) : Prop :=
  ((ctx.program.element? item.element).bind (·.start?)).bind (·.1.parent) = some eventSubProcess ∧
    ∃ subscription, ((ctx.program.element? eventSubProcess).bind (·.scope?)).bind (fun both => ctx.eventStart both.2) = some (subscription, interrupting)

/-- What stands the job an Event Sub-Process marked `asyncBefore` begins behind. -/
def stood (ctx : Ctx) (eventSubProcess : ElementId) (scope : ScopeOccurrenceId) (u : State) : Outcome :=
  Registry.hooks.standBefore ctx eventSubProcess none scope (u.signal (.write scope [] { rule := .outward, source := u.scopeSource scope }))

/-- What an interrupting start withdraws at once. -/
def cleared (item : OpenItem) (u : State) : State := (((u.closeItem item.id).withdrawHost item.scope).withdrawInside item.scope).withdrawHeld item.scope

/-- What a start's firing does once admitted. -/
def started (ctx : Ctx) (eventSubProcess : ElementId) (interrupting : Bool) (item : OpenItem) (u : State) : Outcome :=
  if ctx.program.standsParent eventSubProcess then
    if !u.stands item.scope then .error (.semanticFailure .invariant "event-subprocess-scope-gone")
    else if interrupting then stood ctx eventSubProcess item.scope (ctx.interruptInside item.scope [] none u) else stood ctx eventSubProcess item.scope u
  else if interrupting then
    .ok ((cleared item u).signal (.begin { element := eventSubProcess, scope := item.scope, writes := [], locals := []
                                           inner := if ctx.program.standingScopeStart? eventSubProcess == some item.element then none else some item.id.occurrence }))
  else .ok (u.signal (.begin { element := eventSubProcess, scope := item.scope, writes := [], locals := [] }))

theorem trigger_start (wired : Wired ctx) (queued : Queued fired) (site : item.site = .start) :
    (∃ e, ∀ u, Registry.hooks.trigger ctx item fired u = .error e) ∨ ∃ eventSubProcess interrupting, Starting ctx item eventSubProcess interrupting ∧
      ∃ check : Except Failure Unit, ∀ u, Registry.hooks.trigger ctx item fired u = check.bind fun _ => started ctx eventSubProcess interrupting item u := by
  rw [Laws.Registry.hooks_trigger]
  unfold trigger
  cases Feature.Subscriptions.retriesExhausted item.kind.view with
  | true => exact .inl ⟨_, fun _ => rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, site]
    cases under : ((ctx.program.element? item.element).bind (·.start?)).bind (·.1.parent) with
    | none => exact .inl ⟨_, fun _ => rfl⟩
    | some eventSubProcess =>
      dsimp only
      unfold fireEventStart
      cases start : ((ctx.program.element? eventSubProcess).bind (·.scope?)).bind (fun both => ctx.eventStart both.2) with
      | none => exact .inl ⟨_, fun _ => rfl⟩
      | some both =>
        obtain ⟨subscription, interrupting⟩ := both
        obtain ⟨check, admits⟩ := admit_queued wired queued Registry.subscriptionsHooks subscription item
        refine .inr ⟨eventSubProcess, interrupting, ⟨under, subscription, start⟩, check, fun u => ?_⟩
        have admitted := admits u
        dsimp only
        rw [admitted]
        cases check with
        | error => rfl
        | ok =>
          have stays := admitted_untimed queued admitted
          have bare : Feature.Subscriptions.eventStartTargets ctx eventSubProcess item fired u = .ok u := by
            unfold Feature.Subscriptions.eventStartTargets
            rw [queued.bare]
            simp only [List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
          simp only [Except.map, bind, Except.bind, bare, queued.bare, stays]
          unfold started cleared stood Feature.Subscriptions.standFired
          cases ctx.program.standsParent eventSubProcess with
          | true =>
            simp only [ite_true, stays]
            rfl
          | false =>
            cases interrupting with
            | true => simp only [Bool.false_eq_true, ite_false, ite_true]
            | false =>
              simp only [Bool.false_eq_true, ite_false, Option.elim]
              split <;> rfl

/-! ## An interrupting boundary -/

def boundaryArea (item : OpenItem) (host : OccurrenceId) (s : State) : Area where
  own key := key = item.id ∨ key.occurrence = host
  host := (· = host)
  region x := x ∈ s.owners.getD host ∅
  asks := (· = .owners host)
  plain _ same := by subst same; exact fun h => h

theorem alike_self {a : Area} (formed : WellFormed ctx.program s) (runless : s.slots.compensation.runMap = ∅) : Alike ctx a s s :=
  ⟨formed, runless, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A boundary's host stands wherever its item does. -/
theorem host_stands (formed : WellFormed ctx.program u) (stands : u.openItems[item.id]? = some item) (hangs : item.attachedTo = some host) : (u.occurrence? host).isNone = false := by
  obtain ⟨occurrence, inside, named, _⟩ := formed.owned.attachments _ (mem_itemList.mpr ⟨_, stands⟩) _ hangs
  obtain ⟨key, found⟩ := mem_occurrenceList.mp inside
  have keyed := formed.distinct.occurrencesKeyed _ _ found
  subst keyed named
  unfold State.occurrence?
  rw [found]
  simp

/-- **An interrupting boundary's firing is local.** -/
theorem interrupted_runs (boundary : Boundary) (interrupts : boundary.interrupting = true) (at_ : Alike ctx (boundaryArea item host s) s s) (stands : s.openItems[item.id]? = some item)
    (hangs : item.attachedTo = some host) :
    Runs (Alike ctx (boundaryArea item host s) s) (lift (attached boundary item host)) (wipeCells (boundaryArea item host s) s) s := by
  have one : Step ctx (boundaryArea item host s) s (·.closeItem item.id) s := closeItem_step (.inl (.inl rfl)) stands at_ (.refl s)
  have two := one.next at_ (interrupted_step (host := host) ⟨rfl, fun _ => .inr, fun _ => id, rfl⟩ (one.after at_) one.fewer)
  refine runs_congr ((Runs.next (Then := Any) (g := fun _ u => .ok ((u.signal (.cancel host)).signal (.complete item.id.occurrence (.flows boundary.outgoing) (.values []) .outward), ()))
    wipe_covers two.runs at_ (fun _ _ _ => batched_runs wipe_covers (.own .running fun h => h) .running (batched_queue [.cancel host, .complete item.id.occurrence (.flows boundary.outgoing) (.values []) .outward]) ())
    fun _ _ _ _ _ _ => trivial).map id fun _ => rfl) at_ fun u held => ?_
  have there := host_stands held.formed ((held.items _ (.inl (.inl rfl))).trans stands) hangs
  unfold lift attached interrupted
  rw [ite_eq_left interrupts, there]
  rfl

/-! ## An interrupting start -/

def startArea (item : OpenItem) (s : State) : Area where
  own _ := False
  host h := hostAt s item.scope = some h
  region := (· = item.scope)
  asks := (· = .scope item.scope)
  plain _ same := by subst same; exact fun h => h

theorem started_closes (formed : WellFormed ctx.program s) (stands : s.openItems[item.id]? = some item) : (startArea item s).closes item.id :=
  .inr ⟨_, rfl, by rw [formed.rangeKeyed.itemScopes _ (mem_itemList.mpr ⟨_, stands⟩)]; exact atOrBelow_suffix.mpr (List.suffix_refl _)⟩

/-- **An interrupting start's withdrawal is local.** -/
theorem cleared_runs (begins : Signal) (at_ : Alike ctx (startArea item s) s s) (stands : s.openItems[item.id]? = some item) :
    Runs (Alike ctx (startArea item s) s) (lift fun u => .ok ((cleared item u).signal begins)) (wipeCells (startArea item s) s) s := by
  have one : Step ctx (startArea item s) s (·.closeItem item.id) s := closeItem_step (started_closes at_.formed stands) stands at_ (.refl s)
  have two := one.next at_ (cleared_step (x := item.scope) rfl rfl (fun _ => id) (one.after at_) one.fewer)
  exact (Runs.next (Then := Any) (g := fun _ u => .ok (u.signal begins, ())) wipe_covers two.runs at_
    (fun _ _ _ => batched_runs wipe_covers (.own .running fun h => h) .running (batched_signal begins) ()) fun _ _ _ _ _ _ => trivial).map id fun _ => rfl

/-! ## What withdrawing it all does, told -/

/-- What a firing that interrupts does: it works at `home` and in each scope occurrence it clears, removes what stands inside those, reading
what the conditions there read, and resumes the subscription that hangs with the fired one. -/
def breakingEffect (ctx : Ctx) (home : Place → Prop) (acts : OccurrenceId → Prop) (anchor : ElementId → Prop) (region : ScopeOccurrenceId → Prop) (element : ScopeOccurrenceId → ElementId) (s : State) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads cell := ∃ x, region x ∧ ∃ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item ∧ Above key.occurrence.scope x ∧ conditionReads ctx item.element cell.2
  writes _ := False
  removes removed := ∃ x, region x ∧ removed = Inside s x
  places place := home place ∨ ∃ x, region x ∧ place = ⟨x, element x⟩
  acts := acts
  resumes thing := ∃ id, anchor id ∧ thing = .subscriptions id

section Effect

variable {home : Place → Prop} {acts : OccurrenceId → Prop} {anchor : ElementId → Prop} {region : ScopeOccurrenceId → Prop} {element : ScopeOccurrenceId → ElementId}

theorem breaking_drops {x : ScopeOccurrenceId} (inside : region x) (stands : x ∈ s.scopeMap) (interior : ∀ entry, s.scopeMap[x]? = some entry → Interior ctx.program entry) :
    Reaches ctx.program s (breakingEffect ctx home acts anchor region element s) x ∧ Ends (conditionReads ctx) s (breakingEffect ctx home acts anchor region element s) x := by
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  exact ⟨⟨entry, _, found, interior _ found, ⟨x, inside, rfl⟩, fun place stands' above apart => ⟨stands', above, fun entry' found' => by rw [found] at found'; cases found'; exact apart⟩⟩,
    fun key item found above name reads scope => ⟨x, inside, key, item, found, above, reads⟩⟩

/-- **A firing that interrupts is charged with the regions it clears**: the visit it resumes withdraws them, and what the conditions there
read is their `Lifetime`. What it resumes is the use of the broadcast or the write that queued it. -/
theorem breaking_sound (edge : ctx.program.options.conditionalRetrigger = .edge) {bounded : Region → (Place → Prop) → Prop} {unit : WorkUnit}
    (charged : ∀ x, region x → ∃ visit chain region, Walked ctx.program unit visit chain ∧ Laws.Flow.VisitWithdraws ctx.program unit.walk chain visit region ∧
      bounded region (Inside s x) ∧ ∀ (key : ItemKey) item, s.openItems[key]? = some item → Above key.occurrence.scope x →
        K5bStarted.Removable ctx region item) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (breakingEffect ctx home acts anchor region element s) where
  reads cell held := by
    obtain ⟨x, inside, key, item, found, above, trigger, condition, holds⟩ := held
    obtain ⟨visit, chain, region, walked, withdraws, _, lies⟩ := charged x inside
    exact ⟨_, ⟨_, _, walked, .inr ⟨_, .inl ((lies key item found above).lifetime withdraws condition), rfl⟩⟩, by rw [edge]; exact holds⟩
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws removed same := by
    obtain ⟨x, inside, rfl⟩ := same
    obtain ⟨visit, chain, region, walked, withdraws, within, _⟩ := charged x inside
    exact ⟨region, ⟨visit, chain, walked, withdraws⟩, within⟩

/-- What the unit knows of a host whose boundaries it ends: an earlier unit armed each there. -/
structure Seized (ctx : Ctx) (s : State) (host : OccurrenceId) : Prop where
  record : ∃ occurrence, s.occurrenceMap[host]? = some occurrence
  stands : host.scope ∈ s.scopeMap
  hung : ∀ other, Hung host s other → (Fireable ctx s other ∧ UsedAt ctx.program other host.element) ∨ Riding ctx s other
  /-- What waits for the host itself hangs nowhere. -/
  waits : ∀ other : OpenItem, s.openItems[other.id]? = some other → other.id.occurrence = host → Addressed UsedAt ctx.program other ∧ UsedAt ctx.program other host.element ∧ other.attachedTo = none

theorem hung_placed (formed : WellFormed ctx.program s) {other : OpenItem} (hung : Hung host s other) (record : ∃ occurrence, s.occurrenceMap[other.id.occurrence]? = some occurrence) : host.scope = other.id.occurrence.scope := by
  obtain ⟨_, record⟩ := record
  rw [← hung_scope formed hung record, ← formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩), formed.distinct.occurrencesKeyed _ _ record]

/-- **The firing parts a host from what hangs on it**, where it works in the host's scope occurrence and resumes what anchors there. -/
theorem Seized.parting (seized : Seized ctx s host) (formed : WellFormed ctx.program s) (at_ : ∃ place, home place ∧ place.scope = host.scope) (own : acts host) (anchors : anchor host.element) :
    Parting ctx v s (breakingEffect ctx home acts anchor region element s) host := by
  obtain ⟨place, homes, lies⟩ := at_
  have keyed : ∀ {key : ItemKey} {other}, s.openItems[key]? = some other → s.openItems[other.id]? = some other := fun found => by rw [formed.distinct.items _ _ found]; exact found
  have spends : ∀ other, Hung host s other → Spends (conditionReads ctx) ctx.program (breakingEffect ctx home acts anchor region element s) other := fun other hung =>
    (seized.hung other hung).elim (fun ⟨_, used⟩ => .resumes used ⟨_, anchors, rfl⟩ (by rw [hung.2]; exact own)) fun riding => riding.spends hung.2 own
  refine ⟨.inr ⟨seized.record, ⟨place, .inl homes, lies⟩, fun key other found at_ => spends other ⟨keyed found, at_⟩, .inl ⟨own, fun key other found same => ?_⟩⟩,
    ⟨place, .inl homes, lies ▸ seized.stands, lies⟩, fun other hung => .inr ?_⟩
  rotate_left
  · have there := (seized.hung other hung).elim (·.1.record) (·.record)
    have placed : ∃ place, (breakingEffect ctx home acts anchor region element s).places place ∧ place.scope = other.id.occurrence.scope := ⟨place, .inl homes, lies.trans (hung_placed formed hung there)⟩
    rcases seized.hung other hung with ⟨fires, _⟩ | riding
    · exact fires.taken hung.1 (spends other hung) (by rw [hung.2]; exact own) placed
    · exact riding.taken hung own placed
  have name : other.id.occurrence = host := by rw [formed.distinct.items _ _ found]; exact same
  obtain ⟨_, used, free⟩ := seized.waits other (keyed found) name
  exact .resumes used ⟨_, anchors, rfl⟩ (by rw [free, Option.getD_none, name]; exact own)

end Effect

/-- What an interrupting boundary's firing does. -/
def boundaryEffect (ctx : Ctx) (item : OpenItem) (host : OccurrenceId) (element : ScopeOccurrenceId → ElementId) (s : State) : Effect :=
  breakingEffect ctx (· = ⟨host.scope, item.element⟩) (· = host) (· = host.element) (· ∈ s.owners.getD host ∅) element s

theorem boundary_wiping (formed : WellFormed ctx.program s) (stands : s.openItems[item.id]? = some item) (hangs : item.attachedTo = some host) (seized : Seized ctx s host)
    (interior : ∀ x ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[x]? = some entry → Interior ctx.program entry) (element : ScopeOccurrenceId → ElementId) :
    Wiping ctx v s (boundaryEffect ctx item host element s) (boundaryArea item host s) := by
  have parts : Parting ctx v s (boundaryEffect ctx item host element s) host := seized.parting formed ⟨_, rfl, rfl⟩ rfl rfl
  have ends : Unhosts (conditionReads ctx) ctx.program s (boundaryEffect ctx item host element s) host := by
    obtain ⟨own, _⟩ := parts
    exact ⟨seized.record, ⟨_, .inl rfl, rfl⟩, fun key other found at_ => (seized.hung other ⟨by rw [formed.distinct.items _ _ found]; exact found, at_⟩).elim (fun ⟨_, used⟩ => .resumes used ⟨_, rfl, rfl⟩ (by rw [at_]; rfl)) fun riding => riding.spends at_ rfl,
      .inr ⟨_, _, stands, hangs⟩⟩
  refine ⟨fun key other found own => ?_, fun h same => same ▸ parts, fun x inside => breaking_drops inside ?_ (interior x inside), fun c same => same ▸ .unhosting ends .owners⟩
  · have named := formed.distinct.items _ _ found
    subst named
    rcases own with same | same
    · rw [same, stands] at found
      cases found
      refine ⟨?_, fun h at_ => by rw [hangs] at at_; exact (Option.some.inj at_).symm⟩
      rcases seized.hung item ⟨stands, hangs⟩ with ⟨fires, used⟩ | riding
      · exact ⟨stands, fires.addressed, .resumes used ⟨_, rfl, rfl⟩ (by rw [hangs]; rfl), ⟨_, .inl rfl, hung_placed formed ⟨stands, hangs⟩ fires.record⟩⟩
      · exact (riding.taken (effect := boundaryEffect ctx item host element s) ⟨stands, hangs⟩ rfl ⟨⟨host.scope, item.element⟩, .inl rfl, hung_placed formed ⟨stands, hangs⟩ riding.record⟩).choose_spec.ended
    · obtain ⟨addressed, used, free⟩ := seized.waits other found same
      exact ⟨⟨found, addressed, .resumes used ⟨_, rfl, rfl⟩ (by rw [free]; exact same), ⟨_, .inl rfl, by rw [same]⟩⟩, fun h at_ => by rw [free] at at_; cases at_⟩
  · have owned := (formed.owners.members _ _).mp inside
    unfold ownerIn at owned
    obtain ⟨entry, found, _⟩ := Option.bind_eq_some_iff.mp owned
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)

/-- What a signal alone touches. -/
def queueCells : Kernel.Proofs.Concurrency.Equal.Footprint := ⟨(· = .running), (· = .running)⟩

theorem queue_told {effect : Effect} : Told (conditionReads ctx) ctx.program v s effect queueCells := ⟨fun _ same => same ▸ .own .running, fun _ same => same ▸ .own .running⟩

theorem signal_runs {Holds : State → Prop} (signal : Signal) : Runs Holds (lift fun u => .ok (u.signal signal)) queueCells s :=
  batched_runs (F := queueCells) (fun _ written _ => written) rfl rfl (batched_signal signal) ()

/-- **The second half of Q3 for `trigger` at a boundary.** -/
theorem boundary_held (wired : Wired ctx) (queued : Queued fired) (site : item.site = .boundary host) (formed : WellFormed ctx.program s) (runless : s.slots.compensation.runMap = ∅)
    (stands : s.openItems[item.id]? = some item) (hangs : item.attachedTo = some host) (issuing : s.issuing = v) :
    ∃ cells, Runs (Alike ctx (boundaryArea item host s) s) (lift (Registry.hooks.trigger ctx item fired)) cells s ∧
      ∀ effect, (∀ owner boundary, ctx.program.boundary? item.element = some (owner, boundary) → boundary.interrupting = true → Wiping ctx v s effect (boundaryArea item host s)) →
        Told (conditionReads ctx) ctx.program v s effect cells := by
  rcases trigger_boundary wired queued site with ⟨e, fails⟩ | ⟨owner, boundary, found, check, same⟩
  · exact ⟨queueCells, runs_checked (check := .error e) fails (signal_runs (.cancel host)), fun _ _ => queue_told⟩
  · cases interrupts : boundary.interrupting with
    | false =>
      refine ⟨queueCells, runs_checked same ?_, fun _ _ => queue_told⟩
      unfold attached
      simp only [interrupts, Bool.false_eq_true, ite_false]
      exact signal_runs _
    | true => exact ⟨_, runs_checked same (interrupted_runs boundary interrupts (alike_self formed runless) stands hangs), fun effect does => wipe_told formed issuing (does _ _ found interrupts)⟩

/-! ## An Event Sub-Process that stands its job where it fires -/

/-- Who writes for a scope occurrence is named by what stands around it. -/
theorem scopeSource_seen {scope : ScopeOccurrenceId} (agree : ∀ c, Placed t scope c → c.Agree t u) : u.scopeSource scope = t.scopeSource scope := by
  unfold State.scopeSource
  rw [parentKey_seen agree, instanceOf_seen (fun c chain => by cases chain with | scope above => exact agree _ (.scope above)) (agree _ .instanceId)]

theorem opening_signal (at_ : Opening v t) (signal : Signal) : Opening v (t.signal signal) := by
  rw [signal_eq]
  exact ⟨at_.issuing, at_.unheld, at_.unwaited, at_.unowning, at_.unissued⟩

/-- The write a marked Event Sub-Process's firing queues, of no value. -/
def nothing (scope : ScopeOccurrenceId) (t : State) : Signal := .write scope [] { rule := .outward, source := t.scopeSource scope }

def stoodJob (ctx : Ctx) (eventSubProcess : ElementId) (scope : ScopeOccurrenceId) : List Opened := [jobOne ctx scope none (eventSubProcess, .before none)]

def stoodCells (ctx : Ctx) (v : UnitKey) (eventSubProcess : ElementId) (scope : ScopeOccurrenceId) (t : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := c = .running ∨ Placed t scope c ∨ RunReads v (JobReads scope) (stoodJob ctx eventSubProcess scope) (t.signal (nothing scope t)) c
  writes c := c = .running ∨ RunWrites v (stoodJob ctx eventSubProcess scope) (t.signal (nothing scope t)) c

theorem stood_covers {eventSubProcess : ElementId} {scope : ScopeOccurrenceId} (c : Cell) (written : (stoodCells ctx v eventSubProcess scope t).writes c) (keyed : ¬ c.Scan) :
    (stoodCells ctx v eventSubProcess scope t).reads c := written.imp id fun written => .inr (run_covers c written keyed)

/-- The unit that fires runs in a well-formed state. -/
def Issuing (ctx : Ctx) (v : UnitKey) (u : State) : Prop := WellFormed ctx.program u ∧ u.issuing = v

theorem stood_runs (wired : Wired ctx) (eventSubProcess : ElementId) (scope : ScopeOccurrenceId) (at_ : Issuing ctx v t) (stands : scope ∈ t.scopeMap) :
    Runs (Issuing ctx v) (lift (stood ctx eventSubProcess scope)) (stoodCells ctx v eventSubProcess scope t) t := by
  have numbered : ∀ {u} (signal : Signal), Issuing ctx v u → Numbered v none (u.signal signal) := fun signal held =>
    ⟨opening_signal (held.2 ▸ Opening.of held.1) signal, fun _ no => by cases no⟩
  refine (Runs.next (Then := Issuing ctx v) (g := fun source => andThen (fun u => .ok (u.signal (.write scope [] { rule := .outward, source }), ()))
    fun _ => lift (Registry.hooks.standBefore ctx eventSubProcess none scope)) stood_covers
    (runs_question (pick := fun u => .ok (u.scopeSource scope)) stood_covers fun u _ agree => by rw [scopeSource_seen fun c placed => agree c (.inr (.inl placed))]) at_ (fun w source ran => ?_)
    fun u w source held _ ran => by cases ran; exact held).map id fun u => ?_
  · cases ran
    refine Runs.next (Then := Numbered v none) stood_covers (batched_runs stood_covers (.inl rfl) (.inl rfl) (batched_signal _) ()) at_ (fun w _ ran => ?_) fun u w _ held _ ran => by cases ran; exact numbered _ held
    cases ran
    exact (standBefore_held wired eventSubProcess none scope (numbered _ at_) (by rw [signal_eq]; exact stands)).1.widen (fun c read => .inr (.inr read)) (fun c written => .inr written) stood_covers
  · show _ = (lift (Registry.hooks.standBefore ctx eventSubProcess none scope) (u.signal (nothing scope u))).map _
    unfold lift stood nothing
    cases Registry.hooks.standBefore ctx eventSubProcess none scope _ <;> rfl

theorem stood_told {eventSubProcess : ElementId} {effect : Effect} {place : Place} (places : effect.places place) (stands : place.scope ∈ s.scopeMap)
    (less : ∀ c, Placed t place.scope c → Placed s place.scope c) : Told (conditionReads ctx) ctx.program v s effect (stoodCells ctx v eventSubProcess place.scope t) := by
  have jobs := jobs_told (ctx := ctx) (v := v) (s := s) (t := t.signal (nothing place.scope t)) (source := none) (jobs := [(eventSubProcess, .before none)]) places rfl stands (jobReads_told places stands)
    fun c placed => less c (Placed.congr (by rw [signal_eq]) (fun _ _ _ _ _ _ found => by rw [signal_eq] at found; exact found) placed)
  exact ⟨fun c written => written.elim (fun same => same ▸ .own .running) (jobs.writes c), fun c read => read.elim (fun same => same ▸ .own .running) fun read =>
    read.elim (fun placed => .placed places stands (less c placed)) (jobs.reads c)⟩

/-- What an interruption leaves was there. -/
theorem interruptInside_fewer (formed : WellFormed ctx.program s) (base : ScopeOccurrenceId) (keep : List OccurrenceId) (handled : Option InstanceFailure) :
    (∀ (x : ScopeOccurrenceId) entry, (ctx.interruptInside base keep handled s).scopeMap[x]? = some entry → s.scopeMap[x]? = some entry) ∧
      (∀ (id : OccurrenceId) o, (ctx.interruptInside base keep handled s).occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o) ∧ (ctx.interruptInside base keep handled s).issuing = s.issuing := by
  obtain ⟨scopes, _, _, issuing, _, _, records⟩ := hostless_fewer (base := base) formed
  obtain ⟨_, made⟩ := clearInside_eq (le := ctx.positionLe) (s.withdrawHost base) base keep
  have less : (∀ (x : ScopeOccurrenceId) entry, ((s.withdrawHost base).clearInside ctx.positionLe base keep).scopeMap[x]? = some entry → s.scopeMap[x]? = some entry) ∧
      (∀ (id : OccurrenceId) o, ((s.withdrawHost base).clearInside ctx.positionLe base keep).occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o) ∧
      ((s.withdrawHost base).clearInside ctx.positionLe base keep).issuing = s.issuing := by
    rw [made]
    refine ⟨fun x entry found => ?_, fun id o found => ?_, issuing⟩
    · simp only [Std.ExtTreeMap.getElem?_filter'] at found
      rw [← scopes]; exact (Option.filter_eq_some_iff.mp found).1
    · simp only [Std.ExtTreeMap.getElem?_filter'] at found
      exact records _ _ (Option.filter_eq_some_iff.mp found).1
  rw [Laws.Hooks.interruptInside_eq]
  dsimp only
  split <;> split <;> exact less

theorem placed_fewer {base : ScopeOccurrenceId} (scopes : ∀ (x : ScopeOccurrenceId) entry, t.scopeMap[x]? = some entry → s.scopeMap[x]? = some entry)
    (records : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o) (c : Cell) (placed : Placed t base c) : Placed s base c := by
  cases placed with
  | scope above => exact .scope above
  | owner above found owned => exact .owner above (scopes _ _ found) owned
  | home above found owned stands at_ => exact .home above (scopes _ _ found) owned (records _ _ stands) at_
  | instanceId => exact .instanceId
  | calls above => exact .calls above

/-! ## The start of an Event Sub-Process -/

/-- What a state in which a start fires holds. -/
structure Startable (ctx : Ctx) (v : UnitKey) (item : OpenItem) (s u : State) : Prop where
  alike : Alike ctx (startArea item s) s u
  stands : u.openItems[item.id]? = some item
  same : SameInside item.scope s u
  issuing : u.issuing = v

theorem Startable.scope (at_ : Startable ctx v item s u) : u.scopeMap[item.scope]?.isSome = true :=
  Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids at_.alike.formed.distinct (at_.alike.formed.owned.itemScopes _ (mem_itemList.mpr ⟨_, at_.stands⟩)))

theorem Startable.interruptible (at_ : Startable ctx v item s u) : Interruptible ctx item.scope s u := ⟨at_.alike.formed, at_.scope, at_.same⟩

/-- What a state in which a start fires holds, where the unit starts and where it is replayed. Only a start that interrupts asks for the scope
occurrence as the unit found it: another unit may complete work or queue a token there beside one that does not. -/
structure Firing (ctx : Ctx) (v : UnitKey) (item : OpenItem) (s u : State) : Prop where
  issuing : Issuing ctx v u
  scope : item.scope ∈ u.scopeMap
  whole : (∃ eventSubProcess, Starting ctx item eventSubProcess true) → Startable ctx v item s u

theorem Startable.firing (at_ : Startable ctx v item s u) : Firing ctx v item s u :=
  ⟨⟨at_.alike.formed, at_.issuing⟩, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr at_.scope, fun _ => at_⟩

theorem Firing.scoped (at_ : Firing ctx v item s u) : u.stands item.scope = true := by
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp at_.scope)
  unfold State.stands State.scopeOf?
  rw [found]
  simp [Option.filter, at_.issuing.1.distinct.scopesKeyed _ _ found]

/-- What an interrupting start that stands its job touches: the interruption, and the job where it left off. -/
def interruptedCells (ctx : Ctx) (v : UnitKey) (eventSubProcess : ElementId) (base : ScopeOccurrenceId) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := (interruptCells base s (ctx.interruptionEndsInstance base)).reads c ∨ (stoodCells ctx v eventSubProcess base (ctx.interruptInside base [] none s)).reads c
  writes c := (interruptCells base s (ctx.interruptionEndsInstance base)).writes c ∨ (stoodCells ctx v eventSubProcess base (ctx.interruptInside base [] none s)).writes c

theorem interruptedStood_runs (wired : Wired ctx) (eventSubProcess : ElementId) (at_ : Startable ctx v item s s) :
    Runs (Startable ctx v item s) (lift fun u => stood ctx eventSubProcess item.scope (ctx.interruptInside item.scope [] none u)) (interruptedCells ctx v eventSubProcess item.scope s) s := by
  have covers : ∀ c, (interruptedCells ctx v eventSubProcess item.scope s).writes c → ¬ c.Scan → (interruptedCells ctx v eventSubProcess item.scope s).reads c := fun c written keyed =>
    written.imp (interrupt_covers c · keyed) (stood_covers c · keyed)
  have kept : ∀ {u}, Startable ctx v item s u → Issuing ctx v (ctx.interruptInside item.scope [] none u) ∧ item.scope ∈ (ctx.interruptInside item.scope [] none u).scopeMap := fun {u} held => by
    obtain ⟨formed, stays⟩ := Laws.Scopes.interruptInside_keeps (ctx := ctx) (handled := none) Kernel.Proofs.Step.scopesOps held.alike.formed
      (held.alike.formed.owned.itemScopes _ (mem_itemList.mpr ⟨_, held.stands⟩))
    exact ⟨⟨formed, (interruptInside_fewer held.alike.formed item.scope [] none).2.2.trans held.issuing⟩, scopeMap_of_ids formed.distinct stays⟩
  refine (Runs.next (Then := Issuing ctx v) (g := fun _ => lift (stood ctx eventSubProcess item.scope)) covers
    (((interrupt_runs at_.interruptible [] none).on at_ (fun _ held => held.interruptible) fun _ _ => rfl).widen (fun _ => .inl) (fun _ => .inl) covers) at_ (fun w _ ran => ?_)
    fun u w _ held _ ran => by cases ran; exact (kept held).1).map id fun u => ?_
  · cases ran
    exact (stood_runs wired eventSubProcess item.scope (kept at_).1 (kept at_).2).widen (fun _ => .inr) (fun _ => .inr) covers
  · show _ = (lift (stood ctx eventSubProcess item.scope) (ctx.interruptInside item.scope [] none u)).map _
    unfold lift
    dsimp only
    cases stood ctx eventSubProcess item.scope (ctx.interruptInside item.scope [] none u) <;> rfl

/-- What the firing of a start asks of its unit. -/
structure StartDoes (ctx : Ctx) (v : UnitKey) (item : OpenItem) (eventSubProcess : ElementId) (interrupting : Bool) (s : State) (effect : Effect) : Prop where
  wipes : interrupting = true → ctx.program.standsParent eventSubProcess = false → Wiping ctx v s effect (startArea item s)
  interrupts : interrupting = true → ctx.program.standsParent eventSubProcess = true → Interrupting ctx v s effect item.scope
  stands : ctx.program.standsParent eventSubProcess = true → ∃ place, effect.places place ∧ place.scope = item.scope

/-- **The second half of Q3 for `trigger` at the start of an Event Sub-Process.** -/
theorem start_held (wired : Wired ctx) (queued : Queued fired) (site : item.site = .start) (at_ : Firing ctx v item s s) :
    ∃ cells, Runs (Firing ctx v item s) (lift (Registry.hooks.trigger ctx item fired)) cells s ∧
      ∀ effect, (∀ eventSubProcess interrupting, Starting ctx item eventSubProcess interrupting → StartDoes ctx v item eventSubProcess interrupting s effect) →
        Told (conditionReads ctx) ctx.program v s effect cells := by
  have there := at_.scope
  rcases trigger_start wired queued site with ⟨e, fails⟩ | ⟨eventSubProcess, interrupting, starting, check, same⟩
  · exact ⟨queueCells, runs_checked (check := .error e) fails (signal_runs (.write item.scope [] { rule := .outward, source := s.scopeSource item.scope })), fun _ _ => queue_told⟩
  · have shape : ∀ u, Firing ctx v item s u → lift (started ctx eventSubProcess interrupting item) u = lift (fun u => if ctx.program.standsParent eventSubProcess then
        if interrupting then stood ctx eventSubProcess item.scope (ctx.interruptInside item.scope [] none u) else stood ctx eventSubProcess item.scope u
      else started ctx eventSubProcess interrupting item u) u := fun u held => by
      unfold lift started
      rw [held.scoped]
      cases ctx.program.standsParent eventSubProcess <;> rfl
    cases marked : ctx.program.standsParent eventSubProcess with
    | true =>
      cases interrupting with
      | true =>
        have whole := at_.whole ⟨_, starting⟩
        refine ⟨_, runs_checked same (runs_congr ((interruptedStood_runs wired eventSubProcess whole).on at_ (fun _ held => held.whole ⟨_, starting⟩) fun _ _ => rfl) at_ fun u held => by rw [shape u held]; simp only [marked, ite_true]), fun effect does => ?_⟩
        have own := does _ _ starting
        obtain ⟨place, places, lies⟩ := own.stands marked
        obtain ⟨scopes, records, _⟩ := interruptInside_fewer whole.alike.formed item.scope [] none
        have one := interrupt_told whole.alike.formed whole.issuing there (own.interrupts rfl marked)
        have two : Told (conditionReads ctx) ctx.program v s effect (stoodCells ctx v eventSubProcess item.scope (ctx.interruptInside item.scope [] none s)) := by
          rw [← lies] at there ⊢
          exact stood_told places there (placed_fewer (by rw [lies]; exact scopes) (by rw [lies]; exact records))
        exact ⟨fun c written => written.elim (one.writes c) (two.writes c), fun c read => read.elim (one.reads c) (two.reads c)⟩
      | false =>
        refine ⟨_, runs_checked same (runs_congr ((stood_runs wired eventSubProcess item.scope at_.issuing there).on at_ (fun _ held => held.issuing) fun _ _ => rfl) at_
          fun u held => by rw [shape u held]; simp only [marked, ite_true, Bool.false_eq_true, ite_false]), fun effect does => ?_⟩
        obtain ⟨place, places, lies⟩ := (does _ _ starting).stands marked
        rw [← lies] at there ⊢
        exact stood_told places there fun _ => id
    | false =>
      cases interrupting with
      | true =>
        have whole := at_.whole ⟨_, starting⟩
        refine ⟨_, runs_checked same ?_, fun effect does => wipe_told whole.alike.formed whole.issuing ((does _ _ starting).wipes rfl marked)⟩
        unfold started
        simp only [marked, Bool.false_eq_true, ite_false, ite_true]
        exact (cleared_runs _ whole.alike whole.stands).on at_ (fun _ held => (held.whole ⟨_, starting⟩).alike) fun _ _ => rfl
      | false =>
        refine ⟨queueCells, runs_checked same ?_, fun _ _ => queue_told⟩
        unfold started
        simp only [marked, Bool.false_eq_true, ite_false]
        exact signal_runs _

/-- What an interrupting start's firing does: it works where it fires and where the Sub-Process around stands, whose boundaries go. -/
def startEffect (ctx : Ctx) (item : OpenItem) (eventSubProcess : ElementId) (s : State) : Effect :=
  breakingEffect ctx (fun place => ∃ h, hostAt s item.scope = some h ∧ place = ⟨h.scope, h.element⟩) (fun id => id = item.id.occurrence ∨ hostAt s item.scope = some id) (UsedAt ctx.program item)
    (· = item.scope) (fun _ => eventSubProcess) s

/-- What stands around an interrupting start. -/
structure Interrupts (ctx : Ctx) (v : UnitKey) (item : OpenItem) (s : State) : Prop where
  /-- The root holds no element (`Kernel.Laws.State.ScopePlaced.root`). -/
  bare : ∀ entry, s.scopeMap[State.root]? = some entry → entry.element = none
  interior : ∀ entry, s.scopeMap[item.scope]? = some entry → Interior ctx.program entry
  /-- The Sub-Process around it, where one is: the start is used at it, as its boundaries are. -/
  seized : ∀ h, hostAt s item.scope = some h → Seized ctx s h ∧ UsedAt ctx.program item h.element

theorem start_does (eventSubProcess : ElementId) (interrupting : Bool) (at_ : Startable ctx v item s s) (around : Interrupts ctx v item s) :
    StartDoes ctx v item eventSubProcess interrupting s (startEffect ctx item eventSubProcess s) := by
  have there := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr at_.scope
  have parts : ∀ h, hostAt s item.scope = some h → Parting ctx v s (startEffect ctx item eventSubProcess s) h := fun h found =>
    (around.seized h found).1.parting at_.alike.formed ⟨_, ⟨h, found, rfl⟩, rfl⟩ (.inr found) (around.seized h found).2
  have drops : Reaches ctx.program s (startEffect ctx item eventSubProcess s) item.scope ∧ Ends (conditionReads ctx) s (startEffect ctx item eventSubProcess s) item.scope := breaking_drops rfl there around.interior
  have placed : ∃ place, (startEffect ctx item eventSubProcess s).places place ∧ place.scope = item.scope := ⟨_, .inr ⟨_, rfl, rfl⟩, rfl⟩
  refine ⟨fun _ _ => ⟨fun _ _ _ no => no.elim, parts, fun x same => same ▸ drops, fun c same => same ▸ .placed (.inr ⟨_, rfl, rfl⟩) there (.scope (List.suffix_refl _))⟩,
    fun _ _ => ⟨placed, drops.1, drops.2, parts, fun ends => ⟨_, ⟨_, rfl, rfl⟩, fun _ stands => whole_inside ends around.bare stands⟩⟩, fun _ => placed⟩

/-- What a firing that interrupts nothing does: it works where it fires. Its subscription stays open. -/
theorem standing_does (eventSubProcess : ElementId) : StartDoes ctx v item eventSubProcess false s (choosingEffect ⟨item.scope, eventSubProcess⟩ {}) :=
  ⟨fun no => (by cases no), fun no => (by cases no), fun _ => ⟨_, rfl, rfl⟩⟩

end K5bBreaks

#print axioms K5bBreaks.trigger_elsewhere
#print axioms K5bBreaks.trigger_start
#print axioms K5bBreaks.boundary_held
#print axioms K5bBreaks.cleared_runs
#print axioms K5bBreaks.boundary_wiping
#print axioms K5bBreaks.breaking_sound
#print axioms K5bBreaks.start_held
#print axioms K5bBreaks.start_does
