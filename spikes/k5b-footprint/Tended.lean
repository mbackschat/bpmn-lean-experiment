module

public import Closes
public import Lines
import all Closes
import all Lines
import all Twins
import all Queued
import all Exchange
import all Growing
import all Born
import all Due
import all Heirs
import all Batch
import all Survive
import all Kinds
import all Tells
import all Bared
import all Cancels
import all Crosses
import all Fired
import all Fires
import all Breaks
import all Disarms
import all Wipes
import all Passes
import all Strangers
import all Signalled
import all Stages
import all Unit
import all Arrived
import all Begun
import all Solo
import all Mixed
import all Broods
import all Lineage
import all Raised
import all EqualInside
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Step
import all Kernel.Step.Order

/-! # Spike (K5b, second pilot): no scope occurrence is left idle

An idle check is due only where no signal is queued. In the case none ever is: a unit that takes the last work of a scope occurrence is a firing or a
cancellation, and the completion queued beside it puts a token there. Asked of the program: every boundary leads somewhere. -/

@[expose] public section

namespace K5bTwins

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal
open K5bGeneral K5bSignalled K5bDue K5bLines
open K5bAccuracy (Wired)
open K5bMixed (Mixed)

local instance waitsTended : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {jobs : List Job}

/-! ## What keeps a scope occurrence busy, by cells -/

/-- A cell whose entry keeps `y` busy. -/
inductive Busies (s : State) (y : ScopeOccurrenceId) : Cell → Prop where
  | token {k : UnitKey} {token : Token} : s.queuedTokens[k]? = some token → token.busyScope = y → Busies s y (.token k)
  | item {key : ItemKey} {item : OpenItem} : s.openItems[key]? = some item → item.passive = false → item.scope = y → Busies s y (.item key)
  | record {id : OccurrenceId} {o : Occurrence} : s.occurrenceMap[id]? = some o → o.begun = true → o.scope = y → Busies s y (.record id)
  | scope {x : ScopeOccurrenceId} {entry : ScopeOccurrence} : s.scopeMap[x]? = some entry → entry.parent = some y → Busies s y (.scope x)
  | parked {id : OccurrenceId} {flow} : s.slots.parkedMap[id]? = some flow → id.scope = y → Busies s y (.parked id)
  | held {id : OccurrenceId} {entry} : s.slots.heldMap[id]? = some entry → entry.scope = y → Busies s y (.held id)

theorem Busies.stays {y : ScopeOccurrenceId} {c : Cell} (busy : Busies s y c) (agree : c.Agree s t) : Busies t y c := by
  cases busy <;> simp only [Cell.Agree] at agree
  case token found at_ => exact .token (agree.trans found) at_
  case item found waits at_ => exact .item (agree.trans found) waits at_
  case record found begun at_ => exact .record (agree.trans found) begun at_
  case scope found at_ => exact .scope (agree.trans found) at_
  case parked found at_ => exact .parked (agree.trans found) at_
  case held found at_ => exact .held (agree.trans found) at_

/-- At rest a scope occurrence is busy exactly if a cell keeps it so. -/
theorem busy_iff (rest : s.batchTokens = []) {y : ScopeOccurrenceId} : y ∈ s.busyScopes ↔ ∃ c, Busies s y c := by
  rw [Laws.State.busyScopes_eq]
  unfold Laws.State.allQueuedTokens FeatureSlots.keptAlive
  rw [rest, List.append_nil]
  simp only [List.mem_append, List.mem_map, List.mem_filterMap, List.mem_filter]
  constructor
  · rintro ((((⟨token, inside, same⟩ | ⟨item, ⟨inside, waits⟩, same⟩) | ⟨o, ⟨inside, begun⟩, same⟩) | ⟨entry, inside, same⟩) | (⟨p, inside, same⟩ | ⟨h, inside, same⟩))
    · obtain ⟨⟨k, _⟩, inside, rfl⟩ := inside; have found := mem_of_toList inside; exact ⟨_, .token found same⟩
    · obtain ⟨k, found⟩ := mem_itemList.mp inside; exact ⟨_, .item found (by simpa using waits) same⟩
    · obtain ⟨k, found⟩ := mem_occurrenceList.mp inside; exact ⟨_, .record found begun same⟩
    · rw [scopes_eq] at inside; obtain ⟨k, found⟩ := mem_scopeList.mp inside; exact ⟨_, .scope found same⟩
    · rw [parked_eq] at inside; exact ⟨_, .parked (mem_parkedList.mp inside) same⟩
    · rw [held_eq] at inside
      obtain ⟨entry, found, seat⟩ := Option.map_eq_some_iff.mp (mem_heldList.mp inside)
      exact ⟨_, .held found (seat.trans same)⟩
  · rintro ⟨c, busy⟩
    cases busy with
    | token found same => exact .inl (.inl (.inl (.inl ⟨_, ⟨(_, _), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩, same⟩)))
    | item found waits same => exact .inl (.inl (.inl (.inr ⟨_, ⟨mem_itemList.mpr ⟨_, found⟩, by simp [waits]⟩, same⟩)))
    | record found begun same => exact .inl (.inl (.inr ⟨_, ⟨mem_occurrenceList.mpr ⟨_, found⟩, begun⟩, same⟩))
    | scope found same => exact .inl (.inr ⟨_, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, same⟩)
    | @parked id flow found same => exact .inr (.inl ⟨⟨id, flow⟩, by rw [parked_eq]; exact mem_parkedList.mpr found, same⟩)
    | @held id entry found same => exact .inr (.inr ⟨⟨id, entry.scope⟩, by rw [held_eq]; exact mem_heldList.mpr (by rw [found]; rfl), same⟩)

/-- A scope occurrence offers its idle check exactly if it stands, is not the root or a frame, and no cell keeps it busy. -/
theorem idle_iff (formed : WellFormed ctx.program s) (rest : s.batchTokens = []) {y : ScopeOccurrenceId} :
    (∃ entry ∈ idleChecks s, entry.id = y) ↔ ∃ entry, s.scopeMap[y]? = some entry ∧ (y != State.root && !entry.frame) = true ∧ ∀ c, ¬ Busies s y c := by
  have free : ∀ y, s.idle y = true ↔ ∀ c, ¬ Busies s y c := fun y => by
    rw [Laws.State.idle_busyScopes formed.busy, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, busy_iff rest, not_exists]
  rw [Laws.Step.idleChecks_eq]
  constructor
  · rintro ⟨entry, inside, rfl⟩
    obtain ⟨member, holds⟩ := List.mem_filter.mp inside
    simp only [Bool.and_eq_true] at holds ⊢
    rw [scopes_eq] at member
    obtain ⟨k, found⟩ := mem_scopeList.mp member
    have keyed := formed.distinct.scopesKeyed _ _ found
    subst keyed
    exact ⟨entry, found, ⟨holds.1.1, holds.2⟩, (free _).mp holds.1.2⟩
  · rintro ⟨entry, found, holds, none_⟩
    have keyed := formed.distinct.scopesKeyed _ _ found
    subst keyed
    simp only [Bool.and_eq_true] at holds
    refine ⟨entry, List.mem_filter.mpr ⟨by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨holds.1, (free _).mpr none_⟩, holds.2⟩

/-! ## The invariant -/

/-- What will still put work into `y`, or remove it. -/
inductive Awaited (s : State) (y : ScopeOccurrenceId) : Prop where
  | pass {k : UnitKey} {o flows writes rule} : s.queuedSignals[k]? = some (.complete o (.flows flows) writes rule) → o.scope = y → Awaited s y
  | ends {k : UnitKey} {id : OccurrenceId} {x : ScopeOccurrenceId} : s.queuedSignals[k]? = some (.cancel id) → x ∈ s.owners.getD id ∅ → Above y x → Awaited s y

/-- **Whatever is idle is awaited.** -/
def Tended (s : State) : Prop := ∀ entry ∈ idleChecks s, Awaited s entry.id

/-- Where no signal is queued nothing is awaited. -/
theorem Tended.quiet (tended : Tended s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) : idleChecks s = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun entry inside => ?_
  cases tended entry inside with
  | pass queued _ => exact nomatch (silent _).symm.trans queued
  | ends queued _ _ => exact nomatch (silent _).symm.trans queued

/-- Every boundary leads somewhere. -/
def Onward (program : Program) : Prop := ∀ (id : ElementId) owner boundary, program.boundary? id = some (owner, boundary) → boundary.outgoing ≠ []

/-! ## What a firing and a cancellation take lies at their host or in what it owns -/

/-- Where the work a unit may end lies. -/
def Within (s : State) (own : Own) (y : ScopeOccurrenceId) : Prop := y = own.home ∨ ∃ x, own.region s x ∧ Above y x

/-- Entries lie where their keys say. -/
theorem item_seat (formed : WellFormed ctx.program s) {key : ItemKey} {item : OpenItem} (found : s.openItems[key]? = some item) : item.id = key ∧ item.scope = key.occurrence.scope := by
  have keyed := formed.distinct.items _ _ found
  subst keyed
  have member := mem_itemList.mpr ⟨_, found⟩
  obtain ⟨waited, inside, named, _, seat⟩ := formed.owned.itemOccurrences _ member
  refine ⟨rfl, ?_⟩
  rw [← named, formed.owned.occurrenceKeys _ inside, seat]

theorem hung_seat (formed : WellFormed ctx.program s) {item : OpenItem} {host : OccurrenceId} (hung : K5bDisarms.Hung host s item) : item.scope = host.scope := by
  have member := mem_itemList.mpr ⟨_, hung.1⟩
  obtain ⟨owner, inside, named, _, seat⟩ := formed.owned.attachments _ member _ hung.2
  rw [← seat, ← formed.owned.occurrenceKeys _ inside, named]

/-- What a withdrawal at one host takes. -/
theorem wipe_within {a : K5bWipes.Area} {host : OccurrenceId} (formed : WellFormed ctx.program s) (keys : ∀ key, a.own key → ∀ item, s.openItems[key]? = some item → item.scope = host.scope) (hosts : ∀ h, a.host h → h = host)
    (regions : ∀ x, a.region x → x ∈ s.owners.getD host ∅) {y : ScopeOccurrenceId} {c : Cell} (busy : Busies s y c) (written : K5bWipes.WipeWrites a (taken v s) c) : y = host.scope ∨ ∃ x ∈ s.owners.getD host ∅, Above y x := by
  cases written with
  | running => cases busy
  | idled => cases busy
  | item there closes =>
    cases busy with
    | item found _ same =>
      rcases closes with own | ⟨x, inside, below⟩
      · exact .inl (same.symm.trans (keys _ own _ found))
      · exact .inr ⟨x, regions _ inside, same ▸ (item_seat formed found).2 ▸ (atOrBelow_suffix.mp below)⟩
  | itemsWhere => cases busy
  | attached => cases busy
  | hosted at_ wrote =>
    obtain rfl := hosts _ at_
    cases wrote with
    | idled => cases busy
    | attached => cases busy
    | item hung =>
      cases busy with
      | item found _ same => cases hung.1.symm.trans found; exact .inl (same.symm.trans (hung_seat formed hung))
    | itemsWhere => cases busy
    | record hung =>
      cases busy with
      | record found _ same => exact .inl (same.symm.trans (K5bDisarms.hung_scope formed hung found))
    | itemOrdinal => cases busy
    | ref => cases busy
  | held at_ wrote =>
    cases wrote with
    | held below there =>
      cases busy with
      | held found same => exact .inr ⟨_, regions _ at_, same ▸ (formed.covered.held _ _ found).1.symm ▸ (atOrBelow_suffix.mp below)⟩
    | scanned => cases busy
    | idled => cases busy

/-! ## Each kind -/

/-- A scope occurrence that turns idle had work, and the unit took it. -/
theorem turned {k : Kind} (wired : Wired ctx) (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) {y : ScopeOccurrenceId} (busy : ∃ c, Busies s y c) (now : ∀ c, ¬ Busies t y c) :
    ∃ c, Busies s y c ∧ (k.foot ctx v s).writes c := by
  obtain ⟨c, busy⟩ := busy
  exact ⟨c, busy, Classical.byContradiction fun unwritten => now c (busy.stays (known.still wired ran unwritten))⟩

theorem keeps_signal {k : UnitKey} {sig : Signal} (found : s.queuedSignals[k]? = some sig) (other : k ≠ v) : (s.queuedSignals.erase v)[k]? = some sig := by
  rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm]; exact found

theorem batchless {k : Kind} (known : k.Known ctx v s) : s.batchTokens = [] := by
  have run := known.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact run.2.2.1

theorem batchless' (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) {k : Kind} (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) : t.batchTokens = [] := by
  have run := (known.rested wired asked whole ran).running
  simp only [runningOf, Prod.mk.injEq] at run
  exact run.2.2.1

theorem tends_fire (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (tended : Tended s) {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String}
    (known : (Kind.fire item fired host).Known ctx v s) (heir : Heir ctx item host k o b flows type_ s) (ran : (Kind.fire item fired host).next.run ctx v s = .ok t) : Tended t := fun entry inside => by
  have formed := whole.mixed.placed.1
  have signals := fire_signals wired known heir ran
  have fewer := (K5bFired.fire_leaves wired known.1 known.2.start ran).1
  have kept : ∀ {k' : UnitKey} {sig : Signal}, s.queuedSignals[k']? = some sig → k' ≠ v → k' ≠ v.signalUnit 0 → k' ≠ v.signalUnit 1 → t.queuedSignals[k']? = some sig := fun found one two three => by
    rw [signals, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => three (Std.LawfulEqCmp.eq_of_compare same).symm, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => two (Std.LawfulEqCmp.eq_of_compare same).symm]
    exact keeps_signal found one
  have fresh : ∀ {k' : UnitKey} {sig : Signal}, s.queuedSignals[k']? = some sig → ∀ i, k' ≠ v.signalUnit i := fun found i same => by
    subst same; exact nomatch (childless whole.mixed known.unseeded known.site.unrun i).2.2.symm.trans found
  have own : ∀ {k' : UnitKey} {sig : Signal}, s.queuedSignals[k']? = some sig → (∀ i f, sig ≠ .fire i f) → k' ≠ v := fun found other same => by
    subst same; cases known.site.queued.symm.trans found; exact other _ _ rfl
  obtain ⟨entry', there, plain, now⟩ := (idle_iff (whole.next wired asked known ran).mixed.placed.1 (batchless' wired asked whole known ran)).mp ⟨entry, inside, rfl⟩
  rw [fewer.scopes] at there
  by_cases busy : ∃ c, Busies s entry.id c
  · obtain ⟨c, busy, written⟩ := turned wired known ran busy now
    have hung : K5bDisarms.Hung host s item := ⟨known.2.start.stands, known.1.hangs⟩
    have named : host.scope = b.id.scope := by
      rw [← hung_seat formed hung, (item_seat formed hung.1).2, ← heir.named]
    have keys : ∀ key, (K5bBreaks.boundaryArea item host (taken v s)).own key → ∀ item, s.openItems[key]? = some item → item.scope = host.scope := by
      rintro key (rfl | same) item' found
      · cases hung.1.symm.trans found; exact hung_seat formed hung
      · exact (item_seat formed found).2.trans (by rw [same])
    rcases written with rim | written
    · cases rim <;> cases busy
    · rcases wipe_within (host := host) formed keys (fun _ => id) (fun _ => id) (s := s) (v := v) (a := K5bBreaks.boundaryArea item host (taken v s)) busy written with home | ⟨x, owned, above⟩
      · exact .pass (k := v.signalUnit 1) (by rw [signals, Std.ExtTreeMap.getElem?_insert_self]) (named.symm.trans home.symm)
      · refine .ends (k := v.signalUnit 0) (id := host) ?_ (by rw [fewer.owners]; exact owned) above
        rw [signals, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => ?_, Std.ExtTreeMap.getElem?_insert_self]
        exact nomatch (Laws.State.UnitKey.signalUnit_inj.mp (Std.LawfulEqCmp.eq_of_compare same)).2
  · obtain ⟨old, inside', same⟩ := (idle_iff formed (batchless known)).mpr ⟨entry', there, plain, fun c held => busy ⟨c, held⟩⟩
    cases tended old inside' with
    | pass queued seat => exact .pass (kept queued (own queued fun _ _ => nofun) (fresh queued 0) (fresh queued 1)) (seat.trans same)
    | ends queued owned above => exact .ends (kept queued (own queued fun _ _ => nofun) (fresh queued 0) (fresh queued 1)) (by rw [fewer.owners]; exact owned) (same ▸ above)

/-! ### The removals -/

/-- What stands after a cancellation stood before it, and not at or below what the host owned. -/
theorem cancel_scopes (wired : Wired ctx) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (known : (Kind.cancel id x o).Known ctx v s) (ran : (Kind.cancel id x o).next.run ctx v s = .ok t) {y : ScopeOccurrenceId} {entry : ScopeOccurrence}
    (found : t.scopeMap[y]? = some entry) : s.scopeMap[y]? = some entry ∧ ¬ Above y x := by
  obtain ⟨unseeded, site, ending, _, _⟩ := known
  have start : K5bCancels.CancelStart ctx v id x o s s := ⟨site, ending.cancelable⟩
  obtain ⟨left, dispatched, batched, rfl⟩ := act_ended wired unseeded (K5bCancels.cancel_works ending.keyed (taken v s)) site start.body ran
  have body := start.body.held
  rw [K5bCancels.dispatch_cancel body.record ending.keyed, K5bCancels.cancel_eq body.record ending.keyed body.alike.formed body.owned, leave_erased] at dispatched
  have scopes := (K5bCancels.withdrawn_leaves body.alike.formed body.owned).1
  obtain ⟨_, made⟩ := Kernel.Laws.State.clearInside_eq (le := ctx.positionLe) (((taken v s).withdrawOccurrence id).withoutRecord id) x []
  rw [made] at dispatched
  cases dispatched
  rw [ended_same.1] at found
  dsimp only [K5bCancels.noted, Kernel.Proofs.Concurrency.Equal.erased] at found
  rw [Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · rename_i other
    rw [Std.ExtTreeMap.getElem?_filter'] at found
    obtain ⟨found, outside⟩ := Option.filter_eq_some_iff.mp found
    have same : ((taken v s).withdrawOccurrence id |>.withoutRecord id).scopeMap = s.scopeMap := scopes
    rw [same] at found
    refine ⟨found, fun above => ?_⟩
    have within := atOrBelow_suffix.mpr above
    rw [atOrBelow_def, Bool.or_eq_true, beq_iff_eq] at within
    rcases within with rfl | below
    · exact other Std.ReflCmp.compare_self
    · rw [below] at outside; cases outside

/-- What leaving `x` takes lies at or below it, or is `x` itself, a child of what lies above. -/
theorem leave_within (formed : WellFormed ctx.program s) {x y : ScopeOccurrenceId} {c : Cell} (busy : Busies s y c) (leaves : Leaves x (taken v s) c) : Above y x ∨ x.parent? = some y := by
  have child : ∀ {z : ScopeOccurrenceId} {entry : ScopeOccurrence}, s.scopeMap[z]? = some entry → entry.parent = some y → z.parent? = some y := fun found linked => by
    rw [← linked, ScopeOccurrence.parent_eq, formed.distinct.scopesKeyed _ _ found]
  cases leaves with
  | cleared clears =>
    cases clears with
    | scope below => cases busy with | scope found linked =>
      obtain ⟨inside, strict⟩ := (Laws.State.RangeScopes.below_iff _ _).mp below
      exact .inl ((above_or_eq inside (child found linked)).resolve_right fun same => absurd strict (by rw [same]; exact Nat.lt_irrefl _))
    | record below => cases busy with | record found _ same =>
      have keyed := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, found⟩)
      rw [formed.distinct.occurrencesKeyed _ _ found, same] at keyed
      exact .inl (keyed ▸ atOrBelow_suffix.mp below)
    | item below => cases busy with | item found _ same => exact .inl (same.symm.trans (item_seat formed found).2 ▸ atOrBelow_suffix.mp below)
    | token below there => cases busy with | token found same => cases there.symm.trans found; exact .inl (same ▸ atOrBelow_suffix.mp below)
    | parked below => cases busy with | parked found same => exact .inl (same ▸ atOrBelow_suffix.mp below)
    | held below => cases busy with | held found same => exact .inl (same.symm.trans (formed.covered.held _ _ found).1 ▸ atOrBelow_suffix.mp below)
    | _ => cases busy
  | scope => cases busy with | scope found linked => exact .inr (child found linked)
  | _ => cases busy

/-- A completion waits beside every cancellation, at the host's place. -/
theorem beside (strung : Strung ctx.program s) {id : OccurrenceId} (queued : s.queuedSignals[v]? = some (.cancel id)) (erases : t.queuedSignals = s.queuedSignals.erase v) : Awaited t id.scope := by
  obtain ⟨p, rfl, o, flows, writes, rule, after, bears⟩ := strung.followed _ _ queued
  have still : t.queuedSignals[p.signalUnit 1]? = some (.complete o (.flows flows) writes rule) := by
    rw [erases]
    exact keeps_signal after fun same => by have := (Laws.State.UnitKey.signalUnit_inj.mp same).2; cases this
  exact .pass still bears.beside

/-- An occurrence whose own work is wiped. -/
theorem own_keys (formed : WellFormed ctx.program s) {id : OccurrenceId} : ∀ key, (K5bCancels.cancelArea id (taken v s)).own key → ∀ item, s.openItems[key]? = some item → item.scope = id.scope :=
  fun key same item found => (item_seat formed found).2.trans (by rw [show key.occurrence = id from same])

theorem record_home (formed : WellFormed ctx.program s) {id : OccurrenceId} {o : Occurrence} (found : s.occurrenceMap[id]? = some o) {y : ScopeOccurrenceId} (same : o.scope = y) : id.scope = y := by
  rw [← same, ← formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, found⟩), formed.distinct.occurrencesKeyed _ _ found]

theorem tends_cancel (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (tended : Tended s) (strung : Strung ctx.program s) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (known : (Kind.cancel id x o).Known ctx v s)
    (ran : (Kind.cancel id x o).next.run ctx v s = .ok t) : Tended t := fun entry inside => by
  have formed := whole.mixed.placed.1
  have signals := cancel_signals wired known ran
  have formedT := (whole.next wired asked known ran).mixed.placed.1
  obtain ⟨entry', there, plain, now⟩ := (idle_iff formedT (batchless' wired asked whole known ran)).mp ⟨entry, inside, rfl⟩
  obtain ⟨stood, outside⟩ := cancel_scopes wired known ran there
  have ending := known.ending
  -- the host owns one scope occurrence
  have only : ∀ y ∈ s.owners.getD id ∅, y = x := fun y owned => by
    have held := ending.cancelable.owned
    rw [K5bWipes.owned_ids formed] at held
    exact List.mem_singleton.mp (held ▸ Std.ExtTreeMap.mem_keys.mpr owned)
  by_cases busy : ∃ c, Busies s entry.id c
  · obtain ⟨c, busy, written⟩ := turned wired known ran busy now
    rcases written with rim | written
    · cases rim <;> cases busy
    · cases written with
      | withdrawn written =>
        rcases wipe_within (host := id) formed (own_keys formed) (fun _ => _root_.id) (fun _ => _root_.id) busy written with home | ⟨y, owned, above⟩
        · exact home ▸ beside strung known.site.queued signals
        · exact (outside (only _ owned ▸ above)).elim
      | gone gone =>
        cases gone with
        | record => cases busy with | record found _ same =>
          exact record_home formed found same ▸ beside strung known.site.queued signals
        | _ => cases busy
      | leaves leaves =>
        rcases leave_within (v := v) formed busy leaves with above | parent
        · exact (outside above).elim
        · obtain ⟨owned, found, named⟩ := Option.bind_eq_some_iff.mp ((formed.owners.members _ _).mp ending.region)
          exact Option.some.inj (parent.symm.trans (owned_parent formed found named)) ▸ beside strung known.site.queued signals
  · obtain ⟨old, inside', same⟩ := (idle_iff formed (batchless known)).mpr ⟨entry', stood, plain, fun c held => busy ⟨c, held⟩⟩
    cases tended old inside' with
    | pass queued seat => exact .pass (by rw [signals]; exact keeps_signal queued fun same => by subst same; exact nomatch known.site.queued.symm.trans queued) (seat.trans same)
    | @ends k' id' z queued owned above =>
      have other : k' ≠ v := fun same_ => by
        subst same_; cases known.site.queued.symm.trans queued
        exact outside (only _ owned ▸ same ▸ above)
      have stands : z ∈ t.scopeMap := around_stands formedT (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl)) (same ▸ above)
      obtain ⟨root, at_⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
      refine .ends (k := k') (by rw [signals]; exact keeps_signal queued other) ((formedT.owners.members _ _).mpr ?_) (same ▸ above)
      have named := (formed.owners.members _ _).mp owned
      unfold ownerIn at named ⊢
      rw [(cancel_scopes wired known ran at_).1] at named
      rw [at_]; exact named

theorem tends_bare (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (tended : Tended s) (strung : Strung ctx.program s) {id : OccurrenceId} {o : Occurrence} (known : (Kind.bare id o).Known ctx v s)
    (ran : (Kind.bare id o).next.run ctx v s = .ok t) : Tended t := fun entry inside => by
  have formed := whole.mixed.placed.1
  have signals := bare_signals wired known ran
  have fewer := (K5bBared.bare_leaves wired known.unseeded known.baring (Kind.BareKnown.site known) ran).1
  obtain ⟨entry', there, plain, now⟩ := (idle_iff (whole.next wired asked known ran).mixed.placed.1 (batchless' wired asked whole known ran)).mp ⟨entry, inside, rfl⟩
  have scopes : t.scopeMap = s.scopeMap := fewer.scopes
  have owners : t.owners = s.owners := fewer.owners
  rw [scopes] at there
  have empty : ∀ y, y ∉ s.owners.getD id ∅ := fun y owned => by
    have held : (s.ownedBy id).map (·.id) = [] := known.baring.bareable.owned
    rw [K5bWipes.owned_ids formed] at held
    exact nomatch held ▸ Std.ExtTreeMap.mem_keys.mpr owned
  by_cases busy : ∃ c, Busies s entry.id c
  · obtain ⟨c, busy, written⟩ := turned wired known ran busy now
    rcases written with rim | written
    · cases rim <;> cases busy
    · cases written with
      | withdrawn written =>
        rcases wipe_within (host := id) formed (own_keys formed) (fun _ => _root_.id) (fun _ => _root_.id) busy written with home | ⟨y, owned, _⟩
        · exact home ▸ beside strung known.site.queued signals
        · exact (empty _ owned).elim
      | gone gone =>
        cases gone with
        | record => cases busy with | record found _ same => exact record_home formed found same ▸ beside strung known.site.queued signals
        | _ => cases busy
  · obtain ⟨old, inside', same⟩ := (idle_iff formed (batchless known)).mpr ⟨entry', there, plain, fun c held => busy ⟨c, held⟩⟩
    cases tended old inside' with
    | pass queued seat => exact .pass (by rw [signals]; exact keeps_signal queued fun same => by subst same; exact nomatch known.site.queued.symm.trans queued) (seat.trans same)
    | @ends k' id' z queued owned above =>
      have other : k' ≠ v := fun same_ => by
        subst same_; cases known.site.queued.symm.trans queued
        exact empty _ owned
      exact .ends (k := k') (by rw [signals]; exact keeps_signal queued other) (owners ▸ owned) (same ▸ above)

theorem tends_pass (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (tended : Tended s) (strung : Strung ctx.program s) (onward : Onward ctx.program) {o : Occurrence} {flows : List FlowId} {type_ : String} (known : (Kind.pass o flows type_).Known ctx v s)
    (ran : (Kind.pass o flows type_).next.run ctx v s = .ok t) : Tended t := fun entry inside => by
  have formed := whole.mixed.placed.1
  obtain ⟨tokens, signals, _⟩ := K5bSolo.pass_shape wired known.unseeded known.passer known.start ran
  have owners := (K5bPasses.pass_leaves wired known.unseeded known.passer known.start ran).2.2.2.1
  have wholeT := whole.next wired asked known ran
  obtain ⟨_, _, _, now⟩ := (idle_iff wholeT.mixed.placed.1 (batchless' wired asked whole known ran)).mp ⟨entry, inside, rfl⟩
  obtain ⟨old, inside', same⟩ := K5bBorn.pass_idles wired whole wholeT known ran ⟨entry, inside, rfl⟩
  have queued_ := known.start.site.queued
  cases tended old inside' with
  | @pass k' o' _ _ _ queued seat =>
    by_cases own : k' = v
    · -- it was this one's place, and a token waits there now
      subst own
      cases queued_.symm.trans queued
      obtain ⟨owner, boundary, declared, leads⟩ := strung.drawn _ _ _ _ _ queued_
      obtain ⟨_, _, _, stand⟩ := K5bBorn.pass_waits wired whole known ran
      obtain ⟨flow, at_⟩ : ∃ flow, flows[0]? = some flow := by
        cases flows with
        | nil => exact (onward _ _ _ declared leads).elim
        | cons flow _ => exact ⟨flow, rfl⟩
      have ordered : Feature.Flow.queued ctx false flows = flows := by unfold Feature.Flow.queued; rw [asked.ordered]
      rw [ordered] at stand
      obtain ⟨token, there⟩ := stand 0 _ at_
      obtain ⟨waits, -, -, -⟩ := K5bBorn.pass_waits wired whole known ran
      rcases waits _ _ there with ⟨_, _, _, _, rfl⟩ | ⟨_, no⟩
      · refine (now _ (.token there ?_)).elim
        rw [← same, ← seat]
        exact (formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, known.start.record⟩)).symm ▸ rfl
      · exact (no 0 rfl).elim
    · exact .pass (by rw [signals]; exact keeps_signal queued own) (seat.trans same)
  | ends queued owned above =>
    exact .ends (by rw [signals]; exact keeps_signal queued fun same_ => by subst same_; exact nomatch queued_.symm.trans queued) (owners ▸ owned) (same ▸ above)

theorem tends_enter (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (tended : Tended s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String}
    (known : (Kind.enter flow scope source task header payload work type_).Known ctx v s) (ran : (Kind.enter flow scope source task header payload work type_).next.run ctx v s = .ok t) : Tended t := fun entry inside => by
  have formed := whole.mixed.placed.1
  have signals := enter_signals wired known ran
  have wholeT := whole.next wired asked known ran
  obtain ⟨scopes, slots, _, tokens, ⟨item, waits, _, items⟩, records, _⟩ := K5bArrived.arrive_leaves wired known.plain known.typed known.target known.unmarked known.unseeded known.start ran
  obtain ⟨entry', there, plain, now⟩ := (idle_iff wholeT.mixed.placed.1 (batchless' wired asked whole known ran)).mp ⟨entry, inside, rfl⟩
  rw [scopes] at there
  have untabled : s.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none := known.start.absent known.unseeded
  have begun : Busies t scope (.record ⟨scope, task, .fresh v 0⟩) := .record (by rw [records, Std.ExtTreeMap.getElem?_insert_self]) rfl rfl
  have quiet : ∀ c, ¬ Busies s entry.id c := fun c busy => by
    cases busy with
    | @token k token found same =>
      by_cases own : k = v
      · subst own
        cases known.start.site.queued.symm.trans found
        exact now _ ((show scope = entry.id from same) ▸ begun)
      · exact now _ (.token (by rw [tokens, Std.ExtTreeMap.getElem?_erase, ite_eq_right fun same => own (Std.LawfulEqCmp.eq_of_compare same).symm]; exact found) same)
    | @item key got found waits' same =>
      have other : ¬ compare item.id key = .eq := fun is_ => by
        cases Std.LawfulEqCmp.eq_of_compare is_
        obtain ⟨keyed, _⟩ := item_seat formed found
        obtain ⟨waited, inside, named, _⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, found⟩)
        obtain ⟨key, stands⟩ := mem_occurrenceList.mp inside
        have := formed.distinct.occurrencesKeyed _ _ stands
        subst this
        rw [named, keyed, waits] at stands; rw [untabled] at stands; cases stands
      exact now _ (.item (by rw [items, Std.ExtTreeMap.getElem?_insert, ite_eq_right other]; exact found) waits' same)
    | @record id' _ found begun_ same =>
      have other : ¬ compare (⟨scope, task, .fresh v 0⟩ : OccurrenceId) id' = .eq := fun is_ => by
        cases Std.LawfulEqCmp.eq_of_compare is_
        exact nomatch untabled.symm.trans found
      exact now _ (.record (by rw [records, Std.ExtTreeMap.getElem?_insert, ite_eq_right other]; exact found) begun_ same)
    | scope found same => exact now _ (.scope (scopes ▸ found) same)
    | parked found same => exact now _ (.parked (slots ▸ found) same)
    | held found same => exact now _ (.held (slots ▸ found) same)
  obtain ⟨old, inside', same⟩ := (idle_iff formed (batchless known)).mpr ⟨entry', there, plain, quiet⟩
  have owners : ∀ {id : OccurrenceId} {z}, z ∈ s.owners.getD id ∅ → z ∈ t.owners.getD id ∅ := fun {id z} owned => by
    have named := (formed.owners.members _ _).mp owned
    refine (wholeT.mixed.placed.1.owners.members _ _).mpr ?_
    unfold ownerIn at named ⊢; rw [scopes]; exact named
  cases tended old inside' with
  | pass queued seat => exact .pass (signals ▸ queued) (seat.trans same)
  | ends queued owned above => exact .ends (signals ▸ queued) (owners owned) (same ▸ above)

/-- **Whatever runs leaves only awaited places idle.** -/
theorem Tended.next (wired : Wired ctx) (asked : Asked ctx.program) (onward : Onward ctx.program) (inv : Inv ctx jobs s) (strung : Strung ctx.program s) (tended : Tended s) {c : Job} (inside : c ∈ jobs) (known : c.2.Known ctx c.1 s) (ran : c.2.next.run ctx c.1 s = .ok t) : Tended t := by
  cases inv.shaped c inside with
  | fire heir => exact tends_fire wired asked inv.whole tended known heir ran
  | cancel => exact tends_cancel wired asked inv.whole tended strung known ran
  | bare => exact tends_bare wired asked inv.whole tended strung known ran
  | pass => exact tends_pass wired asked inv.whole tended strung onward known ran
  | enter => exact tends_enter wired asked inv.whole tended known ran

end K5bTwins
