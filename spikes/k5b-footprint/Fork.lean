module

public import Twins
public import Bounded
public import Owned
import all Twins
import all Bounded
import all Owned
import all Broods
import all Growing
import all Heirs
import all Batch
import all Survive
import all Kinds
import all Tells
import all Crosses
import all Cancels
import all Breaks
import all Fired
import all Fires
import all Signalled
import all Mixed
import all Lineage
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Step

/-! # Spike (K5b, second pilot): where the first fork's units stand apart

Several boundaries of one write fire together. `uncontested_separate`: two of them stand apart as the exchange asks as soon as neither's visit
withdraws what the other hangs on, which is what the runtime refuses as `conditions-simultaneous`. `forked` then gives the invariant of the case. -/

@[expose] public section

namespace K5bTwins

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal
open K5bGeneral K5bSignalled K5bDue
open K5bFired (Separate owned_stands)
open K5bAccuracy (Wired)
open Kernel.Laws.Flow (Visit Contested AnchorOf Interruption FirstWithdrawal Region Removes)

local instance waitsFork : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey}

/-- A boundary's host in the program is the element its item hangs on. -/
theorem owner_host (wired : Wired ctx) (formed : WellFormed ctx.program s) {item : OpenItem} {host : OccurrenceId} (stands : s.openItems[item.id]? = some item) (site : item.site = .boundary host)
    {owner : Element} {boundary : Boundary} (bounded : ctx.program.boundary? item.element = some (owner, boundary)) :
    owner.header.id = host.element ∧ ctx.program.element? host.element = some owner ∧ boundary.id = item.element := by
  obtain ⟨hosted, envelope, has, inside, same⟩ := Laws.IL.boundary?_declared bounded
  obtain ⟨-, -, -, fits⟩ := formed.sited _ (mem_itemList.mpr ⟨_, stands⟩)
  rw [site] at fits
  obtain ⟨-, -, envelope', enveloped, boundary', inside', same'⟩ := fits
  obtain ⟨host', located, has'⟩ := Option.bind_eq_some_iff.mp enveloped
  have one := (Laws.Admission.Flow.boundaryIds_of_references (Laws.AdmissionRegistry.references_of_admit wired.stage.admitted) _ (Laws.IL.element?_mem located) _ hosted _ _ has' has _ inside' _ inside (same'.trans same.symm)).1
  subst one
  exact ⟨Laws.IL.element?_header located, located, same⟩

/-- **A host that stands in what another owns is one the other's visit withdraws.** -/
theorem inside_contested (il : Laws.IL.ILNested ctx.program) (formed : WellFormed ctx.program s) (nests : Nests ctx.program s) (own : K5bOwned.EntersOwn ctx.program s)
    {host host' : OccurrenceId} {o o' : Occurrence} (record : s.occurrenceMap[host]? = some o) (record' : s.occurrenceMap[host']? = some o')
    {owner owner' : Element} (declared : ctx.program.element? host.element = some owner) (declared' : ctx.program.element? host'.element = some owner')
    {x : ScopeOccurrenceId} (inside : x ∈ s.owners.getD host ∅) (above : Above host'.scope x) :
    Removes ctx.program { source := owner.header.id, root := some owner.header.id, inclusive := true } owner'.header.id := by
  have owned := (formed.owners.members _ _).mp inside
  unfold ownerIn at owned
  obtain ⟨entry, found, owns⟩ := Option.bind_eq_some_iff.mp owned
  have member : entry ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  have keyed := Laws.IL.element?_header declared
  have keyed' := Laws.IL.element?_header declared'
  have lies := mem_occurrenceList.mpr ⟨_, record⟩
  have lies' := mem_occurrenceList.mpr ⟨_, record'⟩
  have named' := formed.distinct.occurrencesKeyed _ _ record'
  have scope' := formed.owned.occurrenceKeys _ lies'
  have element' := formed.owned.occurrenceElements _ lies'
  rw [named'] at scope' element'
  have stands : host'.scope ∈ s.scopeMap := by rw [scope']; exact scopeMap_of_ids formed.distinct (formed.owned.occurrenceScopes _ lies')
  obtain ⟨holder, held⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  have holds : holder ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, held⟩
  have at_ := formed.distinct.scopesKeyed _ _ held
  have bounded := K5bBounded.beneath_removes formed found (region := { source := owner.header.id, root := some owner.header.id, inclusive := true })
    (.root rfl (by rw [own.element _ member host owns, keyed]) (keyed.symm ▸ declared) (fun no => nomatch no)) rfl
  rw [keyed']
  exact Proofs.Concurrency.Removal.removes_of_run il nests.1 formed.distinct bounded (place := ⟨host'.scope, host'.element⟩) holds at_
    (element' ▸ nests.2.occurrences _ lies' holder holds (at_.trans scope')) (by rw [declared']; rfl) ⟨stands, above⟩

/-- **Two hosts stand apart where neither firing's visit withdraws what the other hangs on.** -/
theorem uncontested_separate (il : Laws.IL.ILNested ctx.program) (formed : WellFormed ctx.program s) (nests : Nests ctx.program s) (own : K5bOwned.EntersOwn ctx.program s)
    {host host' : OccurrenceId} {o o' : Occurrence} (record : s.occurrenceMap[host]? = some o) (record' : s.occurrenceMap[host']? = some o')
    {owner owner' : Element} (declared : ctx.program.element? host.element = some owner) (declared' : ctx.program.element? host'.element = some owner')
    {boundary boundary' : Boundary} (hangs : ctx.program.boundary? boundary.id = some (owner, boundary)) (hangs' : ctx.program.boundary? boundary'.id = some (owner', boundary'))
    (interrupts : boundary.interrupting = true) (interrupts' : boundary'.interrupting = true) (apart : ¬ Contested ctx.program (.fires boundary) (.fires boundary')) : Separate s host host' := by
  have region : ∀ {b : Boundary} {h : Element}, ctx.program.boundary? b.id = some (h, b) → b.interrupting = true → FirstWithdrawal ctx.program (.fires b) { source := h.header.id, root := some h.header.id, inclusive := true } :=
    fun hangs interrupts => ⟨interrupts, _, _, hangs, rfl⟩
  have left : ¬ Removes ctx.program { source := owner.header.id, root := some owner.header.id, inclusive := true } owner'.header.id := fun gone => apart (.inl ⟨_, owner', region hangs interrupts, ⟨_, hangs'⟩, gone⟩)
  have right : ¬ Removes ctx.program { source := owner'.header.id, root := some owner'.header.id, inclusive := true } owner.header.id := fun gone => apart (.inr (.inl ⟨_, owner, region hangs' interrupts', ⟨_, hangs⟩, gone⟩))
  have hosts : host ≠ host' := fun same => by
    subst same
    rw [declared] at declared'; cases declared'
    exact left (.host rfl rfl ((Laws.IL.element?_header declared).symm ▸ declared))
  have out : ∀ x ∈ s.owners.getD host ∅, ¬ Above host'.scope x := fun x inside above => left (inside_contested il formed nests own record record' declared declared' inside above)
  have out' : ∀ y ∈ s.owners.getD host' ∅, ¬ Above host.scope y := fun y inside above => right (inside_contested il formed nests own record' record declared' declared inside above)
  -- What a host owns lies directly below it, so it lies in another's only with the host.
  have step : ∀ {h h' : OccurrenceId} {x y}, h ≠ h' → x ∈ s.owners.getD h ∅ → y ∈ s.owners.getD h' ∅ → Above y x → Above h'.scope x := fun {h h' x y} other inside inside' above => by
    have owned := fun {h : OccurrenceId} {x} (inside : x ∈ s.owners.getD h ∅) => (formed.owners.members _ _).mp inside
    have one := owned inside
    have two := owned inside'
    unfold ownerIn at one two
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp two
    refine (above_or_eq above (owned_parent formed found named)).resolve_right fun same => other ?_
    subst same
    obtain ⟨entry', found', named'⟩ := Option.bind_eq_some_iff.mp one
    rw [found] at found'; cases found'
    exact Option.some.inj (named'.symm.trans named)
  exact ⟨hosts, fun x inside => ⟨out x inside, fun y inside' above => out x inside (step hosts inside inside' above)⟩,
    fun y inside => ⟨out' y inside, fun x inside' above => out' y inside (step hosts.symm inside inside' above)⟩⟩

/-! ## The state the write leaves -/

/-- One firing the write queued, with all it owes. -/
structure Strike where
  key : UnitKey
  item : OpenItem
  fired : Fired
  host : OccurrenceId
  kind : Kind
  o : Occurrence
  bear : Occurrence
  flows : List FlowId
  type_ : String

namespace Strike

def jobs (strike : Strike) : List Job := units strike.key strike.item strike.fired strike.host strike.kind strike.o strike.bear strike.flows strike.type_

/-- It is what it says, and its boundary leads to plain User Tasks. -/
structure Stands (ctx : Ctx) (s : State) (strike : Strike) : Prop where
  brood : Brood ctx strike.key strike.item strike.fired strike.host strike.kind strike.o strike.bear strike.flows strike.type_ s
  leads : ∀ flow ∈ strike.flows, Leads ctx flow

theorem mem_jobs {strike : Strike} {b : Job} (inside : b ∈ strike.jobs) : b = (strike.key, .fire strike.item strike.fired strike.host) ∨ b = (strike.key.signalUnit 0, strike.kind) ∨ b = (strike.key.signalUnit 1, .pass strike.bear strike.flows strike.type_) := by
  simpa [jobs, units] using inside

theorem Stands.post {strike : Strike} (stands : strike.Stands ctx s) {b : Job} (inside : b ∈ strike.jobs) : Bred strike.key b.1 ∧ Post strike.host strike.bear b.2.own := by
  rcases mem_jobs inside with rfl | rfl | rfl
  · exact ⟨.inl rfl, .host⟩
  · exact ⟨.inr ⟨0, rfl⟩, by dsimp only; rw [stands.brood.heir.own.1]; exact .host⟩
  · exact ⟨.inr ⟨1, rfl⟩, .bear⟩

end Strike

/-- **What the write leaves**: firings of boundaries that lead to plain User Tasks, no token, no arrival parked at a join, and no two of the firings in one
contest. `nests` and `own` are kept by every hook (`Kernel.Proofs.Former.LevelLane.nests`, `K5bOwned.own_contract`). -/
structure Forked (ctx : Ctx) (s : State) : Prop where
  whole : Whole ctx s
  nests : Nests ctx.program s
  own : K5bOwned.EntersOwn ctx.program s
  struck : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → ∃ strike : Strike, strike.key = k ∧ strike.Stands ctx s
  tokenless : ∀ k : UnitKey, s.queuedTokens[k]? = none
  parkless : ∀ i : OccurrenceId, s.slots.parkedMap[i]? = none
  uncontested : ∀ (k k' : UnitKey) (one two : OpenItem) (fired fired' : Fired) owner owner' boundary boundary', k ≠ k' → s.queuedSignals[k]? = some (.fire one.id fired) → s.queuedSignals[k']? = some (.fire two.id fired') →
    s.openItems[one.id]? = some one → s.openItems[two.id]? = some two → ctx.program.boundary? one.element = some (owner, boundary) → ctx.program.boundary? two.element = some (owner', boundary') → ¬ Contested ctx.program (.fires boundary) (.fires boundary')

theorem Forked.apart (forked : Forked ctx s) (wired : Wired ctx) {a b : Strike} (one : a.Stands ctx s) (two : b.Stands ctx s) (other : a.key ≠ b.key) {x y : Job} (inX : x ∈ a.jobs) (inY : y ∈ b.jobs) : Apart s x y := by
  have formed := forked.whole.mixed.placed.1
  obtain ⟨owner, boundary, found, interrupts⟩ := one.brood.known.1.found
  obtain ⟨owner', boundary', found', interrupts'⟩ := two.brood.known.1.found
  obtain ⟨-, declared, named⟩ := owner_host wired formed one.brood.known.2.start.stands one.brood.known.1.site found
  obtain ⟨-, declared', named'⟩ := owner_host wired formed two.brood.known.2.start.stands two.brood.known.1.site found'
  have il := Laws.AdmissionRegistry.ilNested_of_admit wired.stage.admitted fun _ typed => Laws.Step.activity?_scope? typed
  have separate := uncontested_separate il formed forked.nests forked.own one.brood.heir.record two.brood.heir.record declared declared' (named ▸ found) (named' ▸ found') interrupts interrupts'
    (forked.uncontested _ _ _ _ _ _ _ _ _ _ other one.brood.known.site.queued two.brood.known.site.queued one.brood.known.2.start.stands two.brood.known.2.start.stands found found')
  exact ⟨one.brood.apart two.brood formed separate (one.post inX).2 (two.post inY).2,
    bred_unrelated forked.whole.mixed one.brood.known.site.queued two.brood.known.site.queued one.brood.known.site.unrun two.brood.known.site.unrun one.brood.known.unseeded two.brood.known.unseeded other (one.post inX).1 (two.post inY).1⟩

/-- One strike a key. -/
theorem listed {P : Strike → Prop} : ∀ {keys : List UnitKey}, (∀ k ∈ keys, ∃ strike : Strike, strike.key = k ∧ P strike) → ∃ strikes : List Strike, strikes.map (·.key) = keys ∧ ∀ strike ∈ strikes, P strike
  | [], _ => ⟨[], rfl, fun _ no => nomatch no⟩
  | k :: _, each => by
    obtain ⟨strike, named, holds⟩ := each k (.head _)
    obtain ⟨strikes, keys, all⟩ := listed fun k inside => each k (.tail _ inside)
    refine ⟨strike :: strikes, by rw [List.map_cons, named, keys], fun x inside => ?_⟩
    rcases List.mem_cons.mp inside with rfl | inside
    · exact holds
    · exact all x inside

/-- **The state after the write is the invariant's**: the firings with what each owes are all that waits. -/
theorem Forked.inv (forked : Forked ctx s) (wired : Wired ctx) : ∃ jobs, Inv ctx jobs s := by
  have formed := forked.whole.mixed.placed.1
  obtain ⟨strikes, keys, stand⟩ := listed (P := Strike.Stands ctx s) (keys := s.queuedSignals.keys) fun k inside => by
    obtain ⟨sig, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (Std.ExtTreeMap.mem_keys.mp inside))
    exact forked.struck k sig found
  have once : (strikes.map (·.key)).Nodup := keys ▸ Std.ExtTreeMap.nodup_keys
  have bred : ∀ {strike : Strike}, strike ∈ strikes → ∀ {b : Job}, b ∈ strike.jobs → b ∈ strikes.flatMap Strike.jobs := fun {_} inside {_} at_ => List.mem_flatMap.mpr ⟨_, inside, at_⟩
  refine ⟨strikes.flatMap Strike.jobs, forked.whole, ⟨fun b inside => ?_, ?_⟩, fun b inside => ?_, fun k sig found => ?_, fun k token found => ?_, forked.parkless⟩
  · obtain ⟨strike, there, at_⟩ := List.mem_flatMap.mp inside
    exact ((stand strike there).brood.row formed).status b at_ |>.imp id fun ⟨a, one, child⟩ => ⟨a, bred there one, child⟩
  · refine List.pairwise_flatMap.mpr ⟨fun strike there => ((stand strike there).brood.row formed).apart, ?_⟩
    refine (List.pairwise_map.mp once).imp_of_mem fun {a b} inA inB other x inX y inY => .inl (forked.apart wired (stand a inA) (stand b inB) other inX inY)
  · obtain ⟨strike, there, at_⟩ := List.mem_flatMap.mp inside
    have stands := stand strike there
    rcases Strike.mem_jobs at_ with rfl | rfl | rfl
    · exact .fire stands.brood.heir (bred there (by simp [Strike.jobs, units])) (bred there (by simp [Strike.jobs, units]))
    · rcases stands.brood.heir.cancels with ⟨_, same, _⟩ | ⟨same, _⟩ <;> rw [same]
      · exact .cancel
      · exact .bare
    · exact .pass stands.leads
  · have inside : k ∈ strikes.map (·.key) := keys ▸ Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
    obtain ⟨strike, there, rfl⟩ := List.mem_map.mp inside
    have queued := (stand strike there).brood.known.site.queued
    exact ⟨_, bred there (.head _), congrArg _ (Option.some.inj (queued.symm.trans found))⟩
  · rw [forked.tokenless] at found; cases found

end K5bTwins
