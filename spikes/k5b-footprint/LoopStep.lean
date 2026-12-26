module

public import Lasting
public import Spans
public import Paths
import all Accounts
import all Accuracy
import all AccuracyLaws
import all Acting
import all Allots
import all Alone
import all Always
import all Arrived
import all Arriving
import all Bared
import all Batch
import all Batches
import all Begins
import all Begun
import all Besieging
import all Blending
import all Born
import all Bound
import all Bounded
import all Breaks
import all Broods
import all Cancels
import all Casting
import all Casts
import all Caught
import all Claiming
import all Closers
import all Closes
import all Completed
import all Counts
import all Crosses
import all Crossing
import all Disarms
import all Drained
import all Due
import all Ends
import all Enters
import all EqualBegin
import all EqualBound
import all EqualCompact
import all EqualEffect
import all EqualHook
import all EqualIndex
import all EqualLeave
import all EqualNames
import all EqualScan
import all EqualSettled
import all EqualTask
import all EqualWrite
import all Exchange
import all Exits
import all Extra
import all Family
import all Finishing
import all Fired
import all Fires
import all Forced
import all Fork
import all Framing
import all Freely
import all Grid
import all Growing
import all Guarded
import all Hearing
import all Hears
import all Heirs
import all Homing
import all Hosted
import all Hosts
import all Inner
import all Interrupting
import all Jobs
import all Joining
import all Kernel.Feature.Compensation
import all Kernel.Feature.Data
import all Kernel.Feature.Flow
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Starts
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Work
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Hooks
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.State
import all Kernel.Laws.State.Issue
import all Kernel.Laws.Step
import all Kernel.Laws.Step.Finish
import all Kernel.Proofs.Concurrency.Absence
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.MultiInstanceRun
import all Kernel.State.ParkedOrder
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Jobs
import all Kernel.Step.Offer
import all Kernel.Step.Order
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Kinds
import all Lanes
import all Lasting
import all Leads
import all Leaves
import all Leaving
import all Lineage
import all Lines
import all Looping
import all Meeting
import all Mingling
import all Mixed
import all Mixing
import all Moves
import all Needs
import all Neighbours
import all Offer
import all Offered
import all Opens
import all Overheard
import all Own
import all Owned
import all Pair
import all Parking
import all Parks
import all Passages
import all Passers
import all Passes
import all Paths
import all Placing
import all Queued
import all Queues
import all Raised
import all Removes
import all Removing
import all Scoped
import all Scribes
import all Settles
import all Shifting
import all Siblings
import all Signalled
import all Solo
import all Spans
import all Squares
import all Stages
import all Standing
import all Stands
import all Stays
import all Stilled
import all Strands
import all Strangers
import all Stretch
import all Survive
import all Swaps
import all Taken
import all Tallied
import all Tells
import all Tended
import all Threw
import all Throughs
import all Thrown
import all Ties
import all Told
import all Turns
import all Twins
import all Tying
import all Unit
import all Waking
import all Withdrawing
import all Works
import all Writes

/-!
# Spike (K5b, seventeenth pilot): the unit that finishes a loop, as a step

The last instance of a parallel loop ends: its Sub-Process and the instance's scope occurrence go, the loop's record counts it, and the body's completion is queued
under the body's group root. The unit holds the Sub-Process and the body, all that lies in the instance's scope occurrence, and its key; what it queues is keyed by a
group root of a scope occurrence that the body owns, the second alternative of what a step says of a key.
-/

@[expose] public section

namespace K5bFrame

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal
open K5bClosers K5bTallied K5bFinishing K5bSiblings K5bSignalled K5bWipes K5bOffered
open K5bAccuracy (Wired)

variable {ctx : Ctx} {v : UnitKey} {y : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {body : OccurrenceId} {loop : MultiInstance} {index : Nat} {record : MultiInstanceRecord} {s t : State}
  {header : Header} {payload : ScopePayload} {type_ : String}

/-- What the unit holds that ends an instance's Sub-Process and the instance. -/
def closing_ (o : Occurrence) (body : OccurrenceId) (v : UnitKey) : Hold := ⟨fun id => id = o.id ∨ id = body, fun _ => False, (· = o.scope), (· = v)⟩

/-- The tally queues nothing itself. -/
theorem tallied_signals (rest : Rested ctx.program s) : (tallied ctx v y entry o body index record s).queuedSignals = s.queuedSignals := by
  have quiet : s.batchSignals = [] := by have := rest.running; simp only [runningOf, Prod.mk.injEq] at this; exact this.2.2.2.1
  have left : ∀ (u : State) z, (u.leaveScope ctx.positionLe z).queuedSignals = u.queuedSignals ∧ (u.leaveScope ctx.positionLe z).batchSignals = u.batchSignals := fun u z => by
    rw [leave_erased]
    obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := ctx.positionLe) u z []
    rw [made]; exact ⟨rfl, rfl⟩
  have one : (leftFor ctx v y o s).queuedSignals = s.queuedSignals ∧ (leftFor ctx v y o s).batchSignals = [] :=
    ⟨(left _ y).1.trans (by rw [Laws.State.withoutRecord_eq]; rfl), (left _ y).2.trans ((by rw [Laws.State.withoutRecord_eq]; rfl : _ = s.batchSignals).trans quiet)⟩
  have two := left (leftFor ctx v y o s) o.scope
  unfold tallied
  generalize (leftFor ctx v y o s).leaveScope ctx.positionLe o.scope = u at two ⊢
  have none_ : (put body ((Ending.completed none).on index record) (some ()) u).batchSignals = [] := two.2.trans one.2
  simp only [K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, recordEnd_eq, none_]
  exact two.1.trans one.1

section mine
variable {id : OccurrenceId} {ref : OccurrenceKey} {x : ScopeOccurrenceId}

theorem mine_apart : (∀ {k}, ¬ K5bTallied.Mine v id ref y x body (.token k)) ∧ (∀ {k}, ¬ K5bTallied.Mine v id ref y x body (.item k)) ∧ (∀ {i}, ¬ K5bTallied.Mine v id ref y x body (.parked i)) ∧ ∀ {i}, ¬ K5bTallied.Mine v id ref y x body (.held i) := by
  refine ⟨fun own => ?_, fun own => ?_, fun own => ?_, fun own => ?_⟩ <;> cases own <;> rename_i inside <;> cases inside

theorem mine_ran {k : UnitKey} (own : K5bTallied.Mine v id ref y x body (.transition k)) : k = v := by
  cases own with
  | rim rim => cases rim; rfl
  | inner kept => cases kept
  | outer kept => cases kept
  | loop of => cases of

theorem mine_record {i : OccurrenceId} (own : K5bTallied.Mine v id ref y x body (.record i)) : i = id := by
  cases own with
  | rim rim => cases rim
  | inner kept => cases kept
  | outer kept => cases kept
  | loop of => cases of
  | record => rfl

theorem mine_room {z : ScopeOccurrenceId} (own : K5bTallied.Mine v id ref y x body (.scope z)) : z = y ∨ z = x := by
  cases own with
  | rim rim => cases rim
  | inner kept => cases kept; exact .inl rfl
  | outer kept => cases kept; exact .inr rfl
  | loop of => cases of

theorem mine_mark {z : ScopeOccurrenceId} (own : K5bTallied.Mine v id ref y x body (.interrupted z)) : z = y ∨ z = x := by
  cases own with
  | rim rim => cases rim
  | inner kept => cases kept; exact .inl rfl
  | outer kept => cases kept; exact .inr rfl
  | loop of => cases of

theorem mine_loop {i : OccurrenceId} (own : K5bTallied.Mine v id ref y x body (.body i)) : i = body := by
  cases own with
  | rim rim => cases rim
  | inner kept => cases kept
  | outer kept => cases kept
  | loop of => cases of; rfl

end mine

/-- What the last count leaves: it changed cells of its own, no scope occurrence is new, and one signal waits, which completes the body, under a finish root of the body's scope occurrence. -/
structure Finished (o : Occurrence) (body : OccurrenceId) (v : UnitKey) (y : ScopeOccurrenceId) (record : MultiInstanceRecord) (s t : State) : Prop where
  mine : ∀ c : Cell, ¬ c.Agree s t → K5bTallied.Mine v o.id (key s o) y o.scope body c ∨ ∃ k, Rooted body record k ∧ c = .signal k
  rooms : ∀ (z : ScopeOccurrenceId) r, t.scopeMap[z]? = some r → s.scopeMap[z]? = some r
  waits : ∀ (k : UnitKey) one, t.queuedSignals[k]? = some one → Rooted body record k ∧ K5bAlways.names one = some body ∧ K5bAlways.home one = some body.scope

theorem last_finished (wired : Wired ctx) (rest : Rested ctx.program s) (counted : K5bTallied.Counted ctx o loop body header payload type_) (last : Last ctx body o.scope loop index record) (a : Ends' ctx v y entry o body loop index record s)
    (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) (ran : tally ctx v y entry s = .ok t) : Finished o body v y record s t := by
  have at_ := a.tallying
  have lone := a.alone.lone a.idles rest.formed
  have less := at_.less
  have kept := tallied_signals (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) (record := record) rest
  have writes : ∀ c : Cell, ¬ c.Agree s t → (lastCells ctx v y o body record s).writes c := fun c changed =>
    Classical.byContradiction fun no => changed ((((last_held wired counted a.around last at_).located s at_ (fun c _ => Cell.Agree.refl c s) t () (lift_ok.mpr ran)).elim fun _ made => And.left ((made.2 c).2 no)))
  have first := fun c changed => (writes c changed).imp_left lone.writes
  obtain ⟨place, ends⟩ := tally_finishes wired counted a.idles last a.stands a.outside
  have stood := K5bFinishing.tallied_stands (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) record s
  rw [ends] at ran
  generalize tallied ctx v y entry o body index record s = z at *
  cases finished : K5bFinishing.finishes ctx (ending ctx body loop ((Ending.completed none).on index record)) z with
  | error _ => rw [finished] at ran; cases ran
  | ok made =>
  rw [finished] at ran; cases ran
  obtain ⟨root, rooted, _, same⟩ := finishes_root wired stood finished
  refine ⟨first, fun z r found => less.scopes z r (by rw [same] at found; exact found), fun k one found => ?_⟩
  rw [same] at found
  by_cases is : k = root
  · cases is
    simp only [Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at found
    cases found; exact ⟨rooted, rfl, rfl⟩
  · dsimp only at found
    rw [Std.ExtTreeMap.getElem?_insert, if_neg fun no => is (Std.LawfulEqCmp.eq_of_compare no).symm, kept] at found
    exact nomatch (silent k).symm.trans found

/-- **The finish of a loop is a step.** -/
theorem finish_step (wired : Wired ctx) (rest : Rested ctx.program s) (counted : K5bTallied.Counted ctx o loop body header payload type_) (last : Last ctx body o.scope loop index record) (a : Ends' ctx v y entry o body loop index record s)
    (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) (ran : tally ctx v y entry s = .ok t) : Step_ (closing_ o body v) v o.scope s t := by
  have formed := rest.formed
  obtain ⟨mine, rooms, waits⟩ := last_finished wired rest counted last a silent ran
  have inner : Above y o.scope := a.around
  have works : (closing_ o body v).Reaches s o.scope o.scope := .inl fun _ _ above => above
  have bodily : (closing_ o body v).Reaches s o.scope body.scope := .inr (.inl ⟨body, .inr rfl, fun _ _ above => above⟩)
  refine ⟨fun f changed => ?_, fun z stands => .inl ?_⟩
  rotate_left
  · obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨r, rooms z r found⟩)
  cases f with
  | token k one =>
    rcases mine (.token k) fun same => changed (by simp only [Fact.In]; rw [show t.queuedTokens[k]? = s.queuedTokens[k]? from same]) with own | ⟨_, _, no⟩
    · exact (mine_apart.1 own).elim
    · cases no
  | signal k one =>
    have there : t.queuedSignals[k]? = some one := Classical.byContradiction fun no => changed ⟨fun yes => (nomatch (silent k).symm.trans yes), fun yes => (no yes).elim⟩
    obtain ⟨⟨n, named⟩, named', at'⟩ := waits k one there
    refine ⟨fun id is => .inl (.inr (Option.some.inj (is.symm.trans named'))), fun _ no => (nomatch no), fun z is => ?_, fun k' is => ?_⟩
    · obtain rfl : body.scope = z := Option.some.inj (at'.symm.trans is); exact bodily
    · cases is
      obtain ⟨stands, owned⟩ := formed.covered.bodies _ _ a.stands
      obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct stands))
      exact .inr (.inr ⟨record.scope, record.element, n, ⟨e, found, .inl ⟨body, (owned e (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) (formed.distinct.scopesKeyed _ _ found)).2, .inr rfl⟩⟩, named⟩)
  | ran k =>
    rcases mine (.transition k) fun same => changed (by simp only [Fact.In]; rw [show t.transitions[k]? = s.transitions[k]? from same]) with own | ⟨_, _, no⟩
    · refine ⟨fun _ no => no.elim, fun _ no => (nomatch no), fun _ no => (nomatch no), fun k' is => ?_⟩
      cases is
      obtain rfl := mine_ran own; exact .inl (.refl _)
    · cases no
  | record id one =>
    rcases mine (.record id) fun same => changed (by simp only [Fact.In]; rw [show t.occurrenceMap[id]? = s.occurrenceMap[id]? from same]) with own | ⟨_, _, no⟩
    · refine ⟨fun id' is => ?_, fun _ no => (nomatch no), fun z is => ?_, fun _ no => (nomatch no)⟩ <;> cases is <;> obtain rfl := mine_record own
      · exact .inl (.inl rfl)
      · rw [a.alone.stands.scope]; exact works
    · cases no
  | room z r =>
    have old : s.scopeMap[z]? = some r := Classical.byContradiction fun no => changed ⟨fun yes => (no yes).elim, fun yes => (no (rooms z r yes)).elim⟩
    rcases mine (.scope z) fun same => changed (by simp only [Fact.In]; rw [show t.scopeMap[z]? = s.scopeMap[z]? from same]) with own | ⟨_, _, no⟩
    · have which : z = y ∨ z = o.scope := mine_room own
      have in_ : Above z o.scope := which.elim (fun is => is ▸ inner) fun is => is ▸ List.suffix_refl _
      refine ⟨fun id is => ?_, fun z' is => ?_, fun z' is => ?_, fun _ no => (nomatch no)⟩
      · rcases which with rfl | rfl
        · obtain ⟨e, found, owns, _⟩ := a.alone.stands.inner
          cases found.symm.trans old; exact .inl (.inl (Option.some.inj (owns.symm.trans is)).symm)
        · obtain ⟨e, found, bare, _⟩ := a.alone.stands.outer
          cases found.symm.trans old; exact nomatch bare.symm.trans is
      · cases is; exact .inr ⟨o.scope, rfl, in_⟩
      · cases is; exact .inr (.inr ⟨o.scope, rfl, in_⟩)
    · cases no
  | item k one =>
    rcases mine (.item k) fun same => changed (by simp only [Fact.In]; rw [show t.openItems[k]? = s.openItems[k]? from same]) with own | ⟨_, _, no⟩
    · exact (mine_apart.2.1 own).elim
    · cases no
  | parked id flow =>
    rcases mine (.parked id) fun same => changed (by simp only [Fact.In]; rw [show t.slots.parkedMap[id]? = s.slots.parkedMap[id]? from same]) with own | ⟨_, _, no⟩
    · exact (mine_apart.2.2.1 own).elim
    · cases no
  | held id r =>
    rcases mine (.held id) fun same => changed (by simp only [Fact.In]; rw [show t.slots.heldMap[id]? = s.slots.heldMap[id]? from same]) with own | ⟨_, _, no⟩
    · exact (mine_apart.2.2.2 own).elim
    · cases no
  | loop id =>
    rcases mine (.body id) fun same => changed (by simp only [Fact.In]; rw [show t.slots.multiInstanceMap[id]? = s.slots.multiInstanceMap[id]? from same]) with own | ⟨_, _, no⟩
    · obtain rfl := mine_loop own
      exact ⟨fun _ is => .inl (.inr is.symm), fun _ no => (nomatch no), fun _ is => by cases is; exact bodily, fun _ no => (nomatch no)⟩
    · cases no
  | mark z =>
    rcases mine (.interrupted z) fun same => changed (by simp only [Fact.In]; rw [show t.interrupted[z]? = s.interrupted[z]? from same]) with own | ⟨_, _, no⟩
    · refine ⟨fun _ no => no.elim, fun z' is => ?_, fun _ no => (nomatch no), fun _ no => (nomatch no)⟩
      cases is
      exact .inr ((mine_mark own).elim (fun is => ⟨o.scope, rfl, is ▸ inner⟩) fun is => ⟨o.scope, rfl, is ▸ List.suffix_refl _⟩)
    · cases no

/-! ## What waits under another loop's finish root -/

/-- A finish root names the scope occurrence that its idle check names. -/
theorem finish_idle {z : ScopeOccurrenceId} {e : ElementId} {n : Nat} {k : UnitKey} (keyed : UnitKey.finishUnit? z e n = some k) :
    (∃ (p : UnitKey) (i : Nat), k = p.push (.finish i n) ∧ UnitKey.idleUnit? z = some (p.push (.idle i))) ∨ ∃ path, k = .ofRoot (.finish path e n) ∧ UnitKey.idleUnit? z = some (.ofRoot (.idle path)) := by
  unfold UnitKey.finishUnit? at keyed
  split at keyed
  · cases keyed
  · rename_i segment rest same
    split at keyed
    · rename_i fresh; cases keyed; exact .inl ⟨_, _, rfl, by simp only [UnitKey.idleUnit?, same, fresh]⟩
    · rename_i fresh; obtain ⟨path, made, rfl⟩ := Option.map_eq_some_iff.mp keyed
      exact .inr ⟨path, rfl, by simp only [UnitKey.idleUnit?, same, fresh, made]; rfl⟩

/-- Two scope occurrences that stand have no finish root in common. -/
theorem finishUnit_inj (formed : WellFormed ctx.program s) {x z : ScopeOccurrenceId} (stands : x ∈ scopeIds s) (stands' : z ∈ scopeIds s) {e e' : ElementId} {n n' : Nat} {k : UnitKey} (one : UnitKey.finishUnit? x e n = some k) (two : UnitKey.finishUnit? z e' n' = some k) : x = z := by
  rcases finish_idle one with ⟨_, _, rfl, idle⟩ | ⟨_, rfl, idle⟩ <;> rcases finish_idle two with ⟨_, _, same, idle'⟩ | ⟨_, same, idle'⟩
  · obtain ⟨rfl, step⟩ := UnitKey.push_inj.mp same
    cases step; exact K5bLanes.idleUnit_inj formed stands stands' idle idle'
  · exact (UnitKey.push_ne_ofRoot _ _ _ same).elim
  · exact (UnitKey.push_ne_ofRoot _ _ _ same.symm).elim
  · have paths := congrArg UnitKey.root same
    simp [UnitKey.ofRoot] at paths
    exact K5bLanes.idleUnit_inj formed stands stands' idle (paths.1 ▸ idle')

/-- **A finish that waits is apart from a loop's finish** in every scope occurrence that stands, belongs to no occurrence the unit holds and lies outside the instance. -/
theorem finish_aside (formed : WellFormed ctx.program s) {z : ScopeOccurrenceId} {r : ScopeOccurrence} {e : ElementId} {n : Nat} {k : UnitKey} (found : s.scopeMap[z]? = some r) (other : r.occurrence ≠ some o.id ∧ r.occurrence ≠ some body) (outside : ¬ Above z o.scope)
    (keyed : UnitKey.finishUnit? z e n = some k) : ¬ Grouped s (closing_ o body v) k := fun ⟨z', _, _, belongs, keyed'⟩ => by
  have ids : ∀ {x : ScopeOccurrenceId} {r}, s.scopeMap[x]? = some r → x ∈ scopeIds s := fun {x r} found => List.mem_map.mpr ⟨r, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨x, found⟩, formed.distinct.scopesKeyed _ _ found⟩
  obtain ⟨r', found', holds⟩ := belongs
  obtain rfl := finishUnit_inj formed (ids found) (ids found') keyed keyed'
  cases found.symm.trans found'
  rcases holds with ⟨id, owns, rfl | rfl⟩ | ⟨x, is, inside⟩
  · exact other.1 owns
  · exact other.2 owns
  · cases is; exact outside inside

end K5bFrame

#print axioms K5bFrame.finish_step
#print axioms K5bFrame.finish_aside
