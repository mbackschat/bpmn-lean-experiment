module

public import Fired
public import Taken
public import Stretch
import all Fired
import all Signalled
import all Stays
import all Mixed
import all Lineage
import all Breaks
import all Kernel.State
import all Kernel.State.Removal
import all Kernel.State.Items
import all Kernel.Laws.Step

/-! # Spike (K5b, repricing): two interrupting firings exchange at any state between two stretches

One stretch's firing withdraws a region while the other stretch's is pending. Where neither host lies in what the other's region holds
(`Separate`), the pending one keeps its signal, its item and its region, the reverse order succeeds, and both orders end alike. -/

@[expose] public section

namespace K5bFired

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bWaking K5bWipes K5bBreaks K5bFires K5bDisarms K5bStarted
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open K5bMixed (Mixed MixedStep)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {item item' : OpenItem} {fired fired' : Fired} {host host' : OccurrenceId} {owner owner' : Element} {boundary boundary' : Boundary}
  {element : ScopeOccurrenceId → ElementId}

/-- The firing as the model and the queue entry give it. -/
structure Firing (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) : Prop where
  unseeded : v ≠ .ofRoot .seed
  queued : Queued fired
  site : item.site = .boundary host
  hangs : item.attachedTo = some host
  found : ∃ owner boundary, ctx.program.boundary? item.element = some (owner, boundary) ∧ boundary.interrupting = true
  evented : ((ctx.program.element? item.element).bind (·.activity?)) = none

/-- What it needs of the state it runs from. -/
structure Ready (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (s : State) : Prop where
  start : Start ctx v item fired host s s
  seized : Seized ctx s host
  interior : ∀ x ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[x]? = some entry → Interior ctx.program entry
  untokened : s.queuedTokens[v]? = none

/-- **The separation**: the hosts differ, and neither lies, nor owns a scope occurrence that lies, in a region the other's firing withdraws. -/
structure Separate (s : State) (host host' : OccurrenceId) : Prop where
  hosts : host ≠ host'
  outside : ∀ x ∈ s.owners.getD host ∅, ¬ Above host'.scope x ∧ ∀ y ∈ s.owners.getD host' ∅, ¬ Above y x
  outside' : ∀ y ∈ s.owners.getD host' ∅, ¬ Above host.scope y ∧ ∀ x ∈ s.owners.getD host ∅, ¬ Above x y

theorem Separate.symm (apart : Separate s host host') : Separate s host' host := ⟨apart.hosts.symm, apart.outside', apart.outside⟩

theorem owned_stands (formed : WellFormed ctx.program s) {x : ScopeOccurrenceId} (inside : x ∈ s.owners.getD host ∅) : x ∈ s.scopeMap := by
  have owned := (formed.owners.members _ _).mp inside
  unfold ownerIn at owned
  obtain ⟨entry, found, _⟩ := Option.bind_eq_some_iff.mp owned
  exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)

theorem seized_taken (seized : Seized ctx s host) : Seized ctx (taken v s) host :=
  ⟨seized.record, seized.stands, fun other hung => (seized.hung other ⟨hung.1, hung.2⟩).imp
      (fun ⟨fires, used⟩ => ⟨⟨fires.record, fires.addressed, fires.alone, fun key o found at_ => (fires.bare key o found at_).imp_right fun r => ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7⟩, fires.unowning⟩, used⟩)
      fun r => ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7⟩, seized.waits⟩

/-- **The whole unit tells its cells** at the state it starts from. -/
theorem fire_told (firing : Firing ctx v item fired host) (ready : Ready ctx v item fired host s) :
    Told (conditionReads ctx) ctx.program v s (boundaryEffect ctx item host element s) (fireCells v item host s) :=
  around_told (wipe_told (taken_formed ready.start.site) rfl
    (boundary_wiping (taken_formed ready.start.site) ready.start.stands firing.hangs (seized_taken ready.seized) ready.interior element))

theorem reaches_region (_formed : WellFormed ctx.program s) {base : ScopeOccurrenceId} (reaches : Reaches ctx.program s (boundaryEffect ctx item host element s) base) :
    ∃ x ∈ s.owners.getD host ∅, Above base x := by
  obtain ⟨entry, _, found, _, ⟨x, inside, rfl⟩, all⟩ := reaches
  have stands : base ∈ s.scopeMap := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  have other : ∃ e : ElementId, entry.element ≠ some e := by
    cases entry.element with
    | none => exact ⟨host.element, by simp⟩
    | some e => exact ⟨⟨e.value ++ "x"⟩, fun same => by
        have := congrArg String.length (congrArg ElementId.value (Option.some.inj same)); simp at this⟩
  obtain ⟨e, apart⟩ := other
  exact ⟨x, inside, (all ⟨base, e⟩ stands (List.suffix_refl _) apart).2.1⟩

theorem fire_rooted (formed : WellFormed ctx.program s) (interior : ∀ x ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[x]? = some entry → Interior ctx.program entry) :
    RootedRemoval ctx.program s (boundaryEffect ctx item host element s) := fun base reaches => by
  obtain ⟨x, inside, above⟩ := reaches_region formed reaches
  exact ⟨⟨x, element x⟩, .inr ⟨x, inside, rfl⟩, (breaking_drops inside (owned_stands formed inside) (interior x inside)).1, above⟩

/-- No work of the other firing lies in a region this one withdraws. -/
theorem Separate.unplaced (apart : Separate s host host') {x : ScopeOccurrenceId} (inside : x ∈ s.owners.getD host ∅) {place : Place}
    (places : (boundaryEffect ctx item' host' element s).places place) : ¬ Above place.scope x := by
  rcases places with rfl | ⟨y, within, rfl⟩
  · exact (apart.outside x inside).1
  · exact (apart.outside x inside).2 y within

theorem Separate.apart (apart : Separate s host host') : Apart' (boundaryEffect ctx item host element s) (boundaryEffect ctx item' host' element s) where
  footprint _ := ⟨fun no => no.1, fun no => no.1⟩
  handling := ⟨fun _ no => no.elim, fun _ no => no.elim⟩
  withdraws _ _ := ⟨fun ⟨⟨_, inside, same⟩, places, removed⟩ => by subst same; exact apart.unplaced inside places removed.2.1,
    fun ⟨⟨_, inside, same⟩, places, removed⟩ => by subst same; exact apart.symm.unplaced inside places removed.2.1⟩

theorem fire_beside (apart : Separate s host host') (ready : Ready ctx v item fired host s) (formed : WellFormed ctx.program s) :
    Beside (conditionReads ctx) ctx.program v s (boundaryEffect ctx item' host' element s) (boundaryEffect ctx item host element s) (fireCells v item host s) where
  stands place places := by
    rcases places with rfl | ⟨x, inside, rfl⟩
    · exact ready.seized.stands
    · exact owned_stands formed inside
  seat token found := by rw [ready.untokened] at found; cases found
  named scope name _ reads := by
    rcases reads with (rim | read) | written
    · cases rim
    · cases read with
      | own written => cases written with
        | hosted _ written => cases written
        | held _ written => cases written
      | hosted _ read => cases read with | own written => cases written
      | asks asked => cases asked
    · exact written.elim
  seen p _ _ reads := by
    rcases reads with rim | read
    · cases rim
    · exact absurd trivial (wipe_plain read)
  outside place places x _ reaches above _ _ := by
    obtain ⟨y, inside, within⟩ := reaches_region formed reaches
    exact absurd (List.IsSuffix.trans within above) (apart.symm.unplaced inside places)
  rooted := fire_rooted formed ready.interior

theorem vacates_region (formed : WellFormed ctx.program s) {id : OccurrenceId} {x : ScopeOccurrenceId}
    (vacates : Vacates (conditionReads ctx) ctx.program v s (boundaryEffect ctx item host element s) id x) : x ∈ s.owners.getD host ∅ := by
  have ending := vacates.ending
  obtain rfl : id = host := ending.acts
  obtain ⟨entry, found, owns⟩ := ending.owned
  exact (formed.owners.members _ _).mpr (by unfold ownerIn; rw [found]; exact owns)

/-- **Their cells lie apart**, at the state both are offered at. -/
theorem fires_apart (firing : Firing ctx v item fired host) (firing' : Firing ctx w item' fired' host') (ready : Ready ctx v item fired host s) (ready' : Ready ctx w item' fired' host' s)
    (apart : Separate s host host') (unrelated : Unrelated v w) (called : CalledOnce s) :
    (∀ c, (fireCells v item host s).writes c → c ≠ .running → ¬ (fireCells w item' host' s).reads c ∧ (¬ c.Scan → ¬ (fireCells w item' host' s).writes c)) ∧
      ∀ c, (fireCells w item' host' s).writes c → c ≠ .running → ¬ (fireCells v item host s).reads c := by
  have formed := ready.start.site.rest.formed
  have run := ready.start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  let named : ScopeOccurrenceId → ElementId := fun _ => host.element
  exact told_apart formed run.1 unrelated ⟨ready.start.site.unrun, firing.unseeded⟩ ⟨ready'.start.site.unrun, firing'.unseeded⟩ (apart.apart (element := named))
    (fire_told firing ready) (fire_told firing' ready') (fun _ => fire_beside apart ready formed) (fun _ => fire_beside apart.symm ready' formed) (fun _ _ => called)
    ⟨fun _ no => no.elim, fun _ no => no.elim⟩ (fun _ both => apart.hosts (both.1.symm.trans both.2)) (fun _ _ => ⟨fun no => no.elim, fun no => no.elim⟩)
    (fun _ _ vacates _ places => apart.unplaced (vacates_region formed vacates) places) (fun _ _ vacates _ places => apart.symm.unplaced (vacates_region formed vacates) places)
    (fire_rooted formed ready.interior) (fire_rooted formed ready'.interior)

/-! ## What one leaves for the other -/

theorem interrupted_compact (at_ : Compact s) (item : OpenItem) (host : OccurrenceId) : Compact (interrupted item host s) := by
  have folds : ∀ {β : Type} {f : State → β → State}, (∀ t b, Compact t → Compact (f t b)) → ∀ (l : List β) (t : State), Compact t → Compact (l.foldl f t) := fun {β f} each l => by
    induction l with
    | nil => exact fun _ => id
    | cons b rest ih => exact fun t at_ => ih _ (each t b at_)
  have closed : Compact (s.closeItem item.id) := by unfold State.closeItem; compacts at_
  have own : Compact ((s.closeItem item.id).closeOwnItems host) := by unfold State.closeOwnItems; compacts closed
  have disarmed : Compact (((s.closeItem item.id).closeOwnItems host).disarm host) := by unfold State.disarm; compacts own
  unfold interrupted State.withdrawHeldOf State.withdrawOccurrence
  refine folds (fun t _ at_ => ?_) _ _ (folds (f := fun t (scope : ScopeOccurrence) => t.withdrawInside scope.id) (fun t _ at_ => ?_) _ _ disarmed)
  · unfold State.withdrawHeld State.dropHeld; compacts at_
  · unfold State.withdrawInside; compacts at_

/-- The two signals a firing queues touch the running batch alone. -/
theorem left_eq (item : OpenItem) (host : OccurrenceId) (boundary : Boundary) (u : State) : ∃ batch, left item host boundary u = { interrupted item host u with batchSignals := batch } := by
  simp only [left, signal_eq]; exact ⟨_, rfl⟩

/-- One firing leaves what stood but its region: no item, no record and no held occurrence is new, every scope occurrence stands, and the
indices stay compact. -/
theorem fire_leaves (wired : Wired ctx) (firing : Firing ctx v item fired host) (start : Start ctx v item fired host s s) (seized : Seized ctx s host)
    (ran : act ctx v (.fire item.id fired) s = .ok t) :
    Fewer s t ∧ (Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})) ∧ t.slots.compensation.runMap = ∅ ∧ t.slots.multiInstanceMap = s.slots.multiInstanceMap ∧ t.queuedTokens = s.queuedTokens := by
  obtain ⟨owner, boundary, found, interrupts⟩ := firing.found
  have works := fire_works (v := v) wired firing.queued firing.site firing.hangs found interrupts firing.evented (taken v s)
  obtain ⟨made, dispatched, -, rfl⟩ := act_ended wired firing.unseeded works start.site start.body ran
  obtain rfl := fire_left wired firing.queued firing.site firing.hangs found interrupts firing.evented start.body dispatched
  have at_ := start.body.alike
  have one : Step ctx (boundaryArea item host (taken v s)) (taken v s) (·.closeItem item.id) (taken v s) := closeItem_step (.inl (.inl rfl)) start.stands at_ (.refl _)
  have two := one.next at_ (interrupted_step (host := host) ⟨rfl, fun _ => .inr, fun _ => id, rfl⟩ (one.after at_) one.fewer)
  have fewer : Fewer (taken v s) (interrupted item host (taken v s)) := two.fewer
  have quiet := interrupted_quiet item host (taken v s)
  have rest := start.site.rest
  have run := rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have began : Compact (taken v s) := ⟨rest.compact.busyCount, rest.compact.calledIn, rest.compact.offerRounds, rest.compact.tokensIn, rest.compact.reachIn, rest.compact.registry⟩
  have before := interrupted_compact began item host
  obtain ⟨batch, same⟩ := left_eq item host boundary (taken v s)
  rw [same]
  generalize interrupted item host (taken v s) = after at fewer quiet before
  have small : Compact { after with batchSignals := batch } := ⟨before.busyCount, before.calledIn, before.offerRounds, before.tokensIn, before.reachIn, before.registry⟩
  obtain ⟨scopes, owners, instance_, items, records, slots, issuing⟩ := K5bSignalled.ended_same (v := v) (next := .fire item.id fired) (s := { after with batchSignals := batch })
  refine ⟨⟨scopes.trans fewer.scopes, owners.trans fewer.owners, issuing.trans run.1.symm, instance_.trans fewer.instance_, fun key o found => fewer.items key o (by rw [items] at found; exact found),
      fun id o found => fewer.records id o (by rw [records] at found; exact found), fun id o found => fewer.held id o (by rw [slots] at found; exact found)⟩,
    ⟨ended_compact small, rfl, ended_running⟩, ?_, ?_, ?_⟩
  · rw [slots]; exact (congrArg _ quiet.registry).trans start.alike.runless
  · rw [slots]; exact quiet.loops
  · refine (ended_tokens ?_).trans quiet.queue
    exact quiet.tokens.trans start.body.batches.tokens

end K5bFired
