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

theorem reaches_region (formed : WellFormed ctx.program s) {base : ScopeOccurrenceId} (reaches : Reaches ctx.program s (boundaryEffect ctx item host element s) base) :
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

end K5bFired
