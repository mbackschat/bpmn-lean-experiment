module

public import Neighbours
public import Finishing
import all Neighbours
import all Finishing
import all Raised
import all Queues
import all Kinds
import all Taken
import all Kernel.Feature.Propagation
import all Blending
import all Hearing
import all Overheard
import all Crossing
import all Mixing
import all Waking
import all Offered
import all Offer
import all Bounded
import all Ends
import all Accuracy
import all AccuracyLaws
import all Stands
import all Kernel.Feature.Subscriptions.Conditions
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Tells
import all Stretch
import all EqualLeave
import all EqualBound
import all EqualIndex
import all Kernel.Proofs.Concurrency.Absence
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
import all Pair
import all Batches
import all Grid
import all Begun
import all Stays
import all Exchange
import all Kernel.State.MultiInstanceRun
import all Kernel.Feature.MultiInstance
import all Kernel.Laws.Step.Finish
import all Kernel.Laws.State.Issue

/-! # Spike (K5b, sixth pilot): the end of a loop's instance beside a unit outside the loop

The unit completes the instance's Sub-Process, which `mixed_apart` tells apart as a completion that writes nothing, and counts the instance, which the
vocabulary of effects names (`Counting`). It goes on with two occurrences, the Sub-Process's and the loop's body, so it is no `Neighbour`; it is told apart
once as each. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bWaking (conditionReads)
open K5bTallied (tally Bare Tallying Alone Lone Kept tallyCells tally_held Idles Fits)
open K5bSiblings (OfLoop)
open K5bSignalled (Rim Brim)
open K5bAccuracy (Wired)

local instance waitsLooping : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {y : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {body : OccurrenceId} {loop : MultiInstance} {index : Nat} {record : MultiInstanceRecord} {header : Header} {payload : ScopePayload}
  {type_ : String} {q : Own} {e' : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop}

/-- **What is known of the pending end of an instance** that is not the loop's last. -/
structure Ends' (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (body : OccurrenceId) (loop : MultiInstance) (index : Nat) (record : MultiInstanceRecord) (s : State) : Prop where
  idles : Idles ctx v y entry o s
  outside : ¬ atOrBelow y record.scope = true
  stands : s.slots.multiInstanceMap[body]? = some record
  alone : Alone y o s
  found : s.scopeMap[y]? = some entry
  unit : UnitKey.idleUnit? y = some v
  untokened : s.queuedTokens[v]? = none
  unheld : s.slots.heldMap[o.id]? = none
  around : Above y o.scope
  other : o.id ≠ body
  /-- The instance runs directly in the loop's scope occurrence, which the body owns. -/
  parent : o.scope.parent? = some record.scope

/-- **What a unit outside the loop owes it**: it goes on with neither the instance's Sub-Process nor the loop, works not in the instance's scope occurrence, and touches no place in the loop's order. -/
structure Outside (s : State) (o : Occurrence) (body : OccurrenceId) (q : Own) (W : Foot) : Prop where
  sep : Sep s (closerOwn o) q
  loop : q.acts ≠ some body
  elsewhere : q.home ≠ o.scope
  unseated : ∀ z, ¬ W.reads (.seat body z) ∧ ¬ W.writes (.seat body z)

theorem Ends'.closes (a : Ends' ctx v y entry o body loop index record s) (rest : Rested ctx.program s) (bound : VarsBound s) : Closes ctx v y entry o s :=
  ⟨rest, a.idles, a.alone.sole.inner a.alone.stands a.alone.indexed, bound⟩

theorem Ends'.tallying (a : Ends' ctx v y entry o body loop index record s) : Tallying ctx v y entry o body loop index record s s :=
  have clears := a.alone.clears (ctx := ctx) (v := v) a.alone rfl rfl
  ⟨a.idles, a.outside, a.stands, clears.1, clears.2⟩

/-- What the count alone does: it goes on with the loop from the instance's scope occurrence, alone there. -/
def countEffect (o : Occurrence) (body : OccurrenceId) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads _ := False
  writes _ := False
  removes _ := False
  places := (· = ⟨o.scope, o.element⟩)
  acts := (· = body)
  sole := (· = o.scope)

/-- What it touches of its own. -/
def countFoot (o : Occurrence) (body : OccurrenceId) : Foot := ⟨fun c => Kept o.scope c ∨ c = .body body ∨ c = .touchedBody body, fun c => Kept o.scope c ∨ c = .body body ∨ c = .touchedBody body⟩

theorem count_reaches {base : ScopeOccurrenceId} : ¬ Reaches ctx.program s (countEffect o body) base := fun ⟨_, _, _, _, removes, _⟩ => removes

theorem Ends'.counting (a : Ends' ctx v y entry o body loop index record s) : Counting (conditionReads ctx) ctx.program s (countEffect o body) body o.scope where
  acts := rfl
  sole := rfl
  placed := ⟨_, rfl, rfl⟩
  bare := let ⟨e, found, bare, _⟩ := a.alone.stands.outer; ⟨e, found, bare⟩
  within := ⟨record, a.stands, a.parent⟩
  ends := fun key item found above => ((a.alone.sole.items key item found).1 (atOrBelow_suffix.mpr above)).elim

theorem Ends'.count_told (a : Ends' ctx v y entry o body loop index record s) : Told (conditionReads ctx) ctx.program v s (countEffect o body) (countFoot o body) := by
  have counted : ∀ {c}, (Kept o.scope c ∨ c = .body body ∨ c = .touchedBody body) → Counted s body o.scope c := fun {c} touched => by
    rcases touched with kept | rfl | rfl
    · cases kept with
      | scope => exact .scope
      | binding name => exact .binding name
      | bound => exact .bound
      | interrupted => exact .interrupted
      | calls => exact .calls
      | scopeOrdinal lies => exact .scopeOrdinal lies
      | occurrenceOrdinal lies => exact .occurrenceOrdinal lies
    · exact .body
    · exact .touchedBody
  exact ⟨fun _ touched => .counting a.counting (counted touched), fun _ touched => .counting a.counting (counted touched)⟩

/-- Nothing a unit apart from the completion works on lies in the instance's scope occurrence. -/
theorem Outside.unplaced (a : Ends' ctx v y entry o body loop index record s) (rest : Rested ctx.program s) (outside : Outside s o body q W) (b : Tells (conditionReads ctx) ctx.program w q e' W s) {place : Place} (places : e'.places place) : ¬ Above place.scope o.scope := fun above => by
  have region : (closerOwn o).region s y := by obtain ⟨e, found, owns, _⟩ := a.alone.stands.inner; exact region_of rest.formed rfl found owns
  have only : ∀ z, z ∈ s.scopeMap → Above z o.scope → z = o.scope ∨ z = y := fun z stands above => by
    obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    exact a.alone.sole.scopes z e found (atOrBelow_suffix.mpr above)
  rcases b.calm.places _ places with same | inside
  · rcases only _ (same ▸ b.calm.homes) above with one | one
    · exact outside.elsewhere (same.symm.trans one)
    · exact (outside.sep.clear y region).1 (by rw [← same, one]; exact List.suffix_refl _)
  · obtain ⟨stands, id, e, acts, found, owns⟩ := region_stands rest.formed inside
    rcases only _ stands above with one | one
    · obtain ⟨e2, found2, bare, _⟩ := a.alone.stands.outer
      rw [one] at found; cases found.symm.trans found2; rw [bare] at owns; cases owns
    · exact (outside.sep.clear y region).2 _ inside (one ▸ List.suffix_refl _)

/-- The cells another unit leaves by are none of the count's. -/
theorem extra_uncounted (sep : Sep s (closerOwn o) q) {c : Cell} (extra : Extra q s c) : ¬ (Kept o.scope c ∨ c = .body body ∨ c = .touchedBody body) := fun touched => by
  have off : ∀ {x}, q.region s x → x ≠ o.scope := fun {x} inside same => (sep.clear' x inside).1 (same ▸ List.suffix_refl _)
  have gone_ : ∀ {id r c}, K5bCancels.Gone id r s c → ¬ (Kept o.scope c ∨ c = .body body ∨ c = .touchedBody body) := fun {_ _ _} gone touched => by
    cases gone <;> rcases touched with kept | no | no <;> first | cases kept | cases no
  cases extra with
  | gone _ _ _ gone => exact gone_ gone touched
  | departed _ _ inside _ departed =>
    cases departed with
    | gone gone => exact gone_ gone touched
    | calls => rcases touched with kept | no | no <;> first | (cases kept; exact off inside rfl) | cases no
    | scopeOrdinal lies => rcases touched with kept | no | no <;> first | (cases kept; rename_i lies'; exact off inside (lies.symm.trans lies')) | cases no
    | occurrenceOrdinal lies => rcases touched with kept | no | no <;> first | (cases kept; rename_i lies'; exact off inside (lies.symm.trans lies')) | cases no
    | left _ _ => rcases touched with kept | no | no <;> first | cases kept | cases no
  | @binding x z name _ stands inside above =>
    rcases touched with kept | no | no
    · cases kept; exact (sep.clear' x inside).1 above
    · cases no
    · cases no

/-- **The count and a unit outside the loop touch no cell the other writes.** -/
theorem count_apart (rest : Rested ctx.program s) (a : Ends' ctx v y entry o body loop index record s) (outside : Outside s o body q W) (b : Tells (conditionReads ctx) ctx.program w q e' W s) (unrelated : Unrelated v w) :
    (∀ c, (countFoot o body).writes c → c ≠ .running → ¬ W.reads c ∧ (¬ c.Scan → ¬ W.writes c)) ∧ ∀ c, W.writes c → c ≠ .running → ¬ (countFoot o body).reads c := by
  have formed := rest.formed
  have unended : ∀ {id x}, ¬ Ending s (countEffect o body) id x := fun {id x} ending => by
    -- the count works in the instance's scope occurrence, two levels below the body's own
    obtain rfl : id = body := ending.acts
    obtain ⟨place, rfl, at_⟩ := ending.placed
    obtain ⟨stands, owned⟩ := formed.covered.bodies _ _ a.stands
    obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct stands))
    have outer := owned_parent formed found (owned e (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) (formed.distinct.scopesKeyed _ _ found)).2
    obtain ⟨_, longer⟩ := ScopeOccurrenceId.parent?_eq_some.mp a.parent
    obtain ⟨_, longer'⟩ := ScopeOccurrenceId.parent?_eq_some.mp outer
    have same := congrArg (·.segments.length) at_
    simp only [longer, longer', List.length_cons] at same
    omega
  have clear : ∀ {removed place}, e'.removes removed → (countEffect o body).places place → ¬ removed place := fun {removed place} removes places reached => by
    obtain ⟨x, inside, lies⟩ := b.calm.removes _ removes
    cases places; exact (outside.sep.clear' x inside).1 (lies _ reached)
  obtain ⟨one, two⟩ := told_apart formed (congrArg Prod.fst rest.running) unrelated ⟨a.idles.unrun, a.idles.unseeded⟩ ⟨b.unrun, b.unseeded⟩ (own := countEffect o body) (other := e')
    ⟨fun _ => ⟨fun no => no.1, fun no => b.calm.writes _ no.1⟩, ⟨fun _ no => no.elim, fun _ no => (b.calm.uses _ no).elim⟩, fun removed place => ⟨fun no => no.1, fun ⟨removes, places, reached⟩ => clear removes places reached⟩⟩
    a.count_told b.told
    (fun _ => {
      stands := fun place places => by cases places; obtain ⟨e, found, _⟩ := a.alone.stands.outer; exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
      seat := fun token found => by rw [a.untokened] at found; cases found
      named := fun scope name _ reads => by
        rcases reads with (kept | no | no) | no
        · cases kept; exact .inl ⟨⟨o.scope, o.element⟩, rfl, .inl (List.suffix_refl _)⟩
        · cases no
        · cases no
        · exact no.elim
      seen := fun p key item reads _ _ => by
        rcases reads with kept | no | no
        · cases kept
        · cases no
        · cases no
      outside := fun place places x _ reaches above _ _ => by cases places; exact (outside.sep.outside b.calm reaches above).elim
      rooted := fun _ reaches => absurd reaches count_reaches })
    (fun ⟨_, reaches⟩ => absurd reaches count_reaches) (fun ⟨_, reaches⟩ => absurd reaches count_reaches) ⟨fun _ no => no.elim, fun _ no => (b.calm.uses _ no).elim⟩
    (fun id both => outside.loop ((b.calm.acts id both.2).trans (congrArg some both.1)))
    (fun x place => ⟨fun sole places => by cases sole; exact outside.unplaced a rest b places, fun sole => (b.calm.sole x sole).elim⟩)
    (fun _ _ vacates => absurd vacates.ending unended)
    (fun id x vacates place places => by
      obtain ⟨e, found, owns⟩ := vacates.ending.owned
      cases places; exact (outside.sep.clear' x (region_of formed (b.calm.acts _ vacates.ending.acts) found owns)).1)
    (fun _ reaches => absurd reaches count_reaches) b.calm.rooted
  refine ⟨fun c written own => ?_, fun c written own read => ?_⟩
  · have mine : ¬ Extra q s c := fun extra => extra_uncounted outside.sep extra written
    exact ⟨fun read => (one c written own).1 ⟨read, mine⟩, fun keyed written' => (one c written own).2 keyed ⟨written', mine⟩⟩
  · exact two c ⟨written, fun extra => extra_uncounted outside.sep extra read⟩ own read

/-- A completion that writes nothing lies apart from any unit that writes nothing. -/
theorem closer_calm (b : Tells (conditionReads ctx) ctx.program w q e' W s) (sep : Sep s (closerOwn o) q) : Apart' (closerEffect o []) e' := by
  refine ⟨fun _ => ⟨fun no => ?_, fun no => b.calm.writes _ no.1⟩, ⟨fun _ no => no.elim, fun _ no => (b.calm.uses _ no).elim⟩, fun removed place => ⟨fun no => no.1.elim, fun ⟨removes, places, reached⟩ => ?_⟩⟩
  · obtain ⟨_, inside⟩ := no.1; simp at inside
  · obtain ⟨x, inside, lies⟩ := b.calm.removes _ removes
    cases places; exact (sep.clear' x inside).1 (lies _ reached)

/-- **The end of an instance and a unit outside the loop touch no cell the other writes.** -/
theorem tally_apart (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (rest : Rested ctx.program s) (a : Ends' ctx v y entry o body loop index record s) (outside : Outside s o body q W) (b : Tells (conditionReads ctx) ctx.program w q e' W s) (unrelated : Unrelated v w) :
    (∀ c, (tallyCells ctx v y o body s).writes c → c ≠ .running → ¬ W.reads c ∧ (¬ c.Scan → ¬ W.writes c)) ∧ ∀ c, W.writes c → c ≠ .running → ¬ (tallyCells ctx v y o body s).reads c := by
  have formed := rest.formed
  have closes := a.closes rest whole.bound
  have lone := a.alone.lone a.idles formed
  have apart : Apart' (closerEffect o []) e' := closer_calm b outside.sep
  obtain ⟨one, two⟩ := mixed_apart closes b outside.sep unrelated whole.called (free_of asked whole) a.unheld a.untokened apart
  obtain ⟨one', two'⟩ := count_apart rest a outside b unrelated
  have split : ∀ {c}, K5bTallied.Mine v o.id (key s o) y o.scope body c → (closerCells v o y [] s).writes c ∨ (countFoot o body).writes c ∨ ∃ z, c = .seat body z := fun {c} mine => by
    cases mine with
    | rim rim => exact .inl (.inl (.brim (.rim rim)))
    | reported => exact .inl (.inl .reported)
    | record => exact .inl (.inl .record)
    | itemOrdinal => exact .inl (.inl .itemOrdinal)
    | endRaised => exact .inl (.inl .endRaised)
    | ref => exact .inl (.inl .ref)
    | attached => exact .inl (.inl .attached)
    | owners => exact .inl (.inl .owners)
    | inner kept => exact .inl (.inl (.inner kept))
    | outer kept => exact .inr (.inl (.inl kept))
    | loop loop =>
      cases loop with
      | body => exact .inr (.inl (.inr (.inl rfl)))
      | touched => exact .inr (.inl (.inr (.inr rfl)))
      | seat z => exact .inr (.inr ⟨z, rfl⟩)
  refine ⟨fun c written own => ?_, fun c written own read => ?_⟩
  · rcases split (lone.writes written) with inner | outer | ⟨z, rfl⟩
    · exact one c inner own
    · exact one' c outer own
    · exact ⟨(outside.unseated z).1, fun _ => (outside.unseated z).2⟩
  · rcases lone.reads a.around read with mine | rfl | ⟨x, above, rfl⟩
    · rcases split mine with inner | outer | ⟨z, rfl⟩
      · exact two c written own (.inl (inner.imp id fun written => .inr written.read))
      · exact two' c written own outer
      · exact (outside.unseated z).2 written
    · exact two _ written own (.inl (.inr (.inl .instanceId)))
    · exact two _ written own (.inl (.inr (.inl (.scope above))))

/-! ## What each leaves the other -/

theorem Ends'.pends (a : Ends' ctx v y entry o body loop index record s) (rest : Rested ctx.program s) (bound : VarsBound s) : Pends ctx v y entry o s := ⟨a.closes rest bound, a.found, a.unit, a.unheld⟩

/-- The state it leaves is trimmed as the one it started in was. -/
theorem tallied_compact (at_ : Compact s) : Compact (K5bTallied.tallied ctx v y entry o body index record s) := by
  have c1 : Compact (K5bTallied.begins v s) := ⟨at_.1, at_.2, at_.3, at_.4, at_.5, at_.6⟩
  have c2 : Compact (((K5bTallied.begins v s).withoutRecord o.id).leaveScope ctx.positionLe y) := by rw [leave_erased]; exact K5bCancels.erased_compact (K5bCancels.clear_compact (withoutRecord_compact c1 o.id) y)
  have c3 : Compact (K5bTallied.leftFor ctx v y o s) := ⟨c2.1, c2.2, c2.3, c2.4, c2.5, c2.6⟩
  have c4 : Compact ((K5bTallied.leftFor ctx v y o s).leaveScope ctx.positionLe o.scope) := by rw [leave_erased]; exact K5bCancels.erased_compact (K5bCancels.clear_compact c3 o.scope)
  unfold K5bTallied.tallied
  generalize (K5bTallied.leftFor ctx v y o s).leaveScope ctx.positionLe o.scope = r at c4
  have c5 : Compact (K5bSiblings.put body ((K5bSiblings.Ending.completed none).on index record) (some ()) r) := ⟨c4.1, c4.2, c4.3, c4.4, c4.5, c4.6⟩
  have ends := queueBatch_compact (journalDraft_compact (recordEnd_compact c5 ((K5bTallied.begins v s).keyOf o) .completed) v (.idle y) entry.element y) v fun _ => none
  exact ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩

/-- And each scope occurrence it leaves standing still has its variables. -/
theorem tallied_bound (bound : VarsBound s) (keyed : ScopesKeyed s.scopeMap) : VarsBound (K5bTallied.tallied ctx v y entry o body index record s) := by
  have b2 : VarsBound ((K5bTallied.begins v s).withoutRecord o.id) := bound.frame (by rw [withoutRecord_eq]) (by rw [withoutRecord_eq])
  have k2 : ScopesKeyed ((K5bTallied.begins v s).withoutRecord o.id).scopeMap := by rw [withoutRecord_eq]; exact keyed
  have b3 : VarsBound (K5bTallied.leftFor ctx v y o s) := (leaveScope_bound (le := ctx.positionLe) b2 k2 y).frame rfl rfl
  have k3 : ScopesKeyed (K5bTallied.leftFor ctx v y o s).scopeMap := fun z e found => k2 z e ((K5bTallied.left_less (ctx := ctx) (v := v) (y := y) (o := o) (s := s)).scopes z e found)
  refine (leaveScope_bound (le := ctx.positionLe) b3 k3 o.scope).frame ?_ ?_ <;>
    simp [K5bTallied.tallied, K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, recordEnd_eq, K5bSiblings.put]

/-- **What the end of an instance leaves**: nothing that did not stand, at rest. -/
theorem tally_leaves (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (counted : K5bTallied.Counted ctx o loop body header payload type_) (fits : Fits ctx body o y loop index record) (whole : Whole ctx s) (pends : Pends ctx v y entry o s) (untokened : s.queuedTokens[v]? = none)
    (at_ : Tallying ctx v y entry o body loop index record s s) (ran : tally ctx v y entry s = .ok t) : Adds (closerOwn o) s t ∧ Whole ctx t ∧ Rested ctx.program t := by
  have less := at_.shrinks wired counted fits ran
  have made := ran
  rw [K5bTallied.tally_eq wired counted at_.idles fits.counting at_.stands at_.outside] at made
  have formed := whole.mixed.placed.1
  cases made
  have compact := tallied_compact (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) (record := record) pends.closes.rest.compact
  have bound := tallied_bound (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) (record := record) whole.bound formed.distinct.scopesKeyed
  have quiet : (K5bTallied.tallied ctx v y entry o body index record s).reporting = [] := rfl
  have running := K5bFinishing.tallied_running (ctx := ctx) (v := v) (y := y) (entry := entry) (o := o) (body := body) (index := index) record s
  have whole' := closer_whole wired asked whole pends untokened bound ran
  generalize K5bTallied.tallied ctx v y entry o body index record s = t at *
  exact ⟨{
    compact, quiet, running, bound := fun _ => bound
    runless := fun none_ => Std.ExtTreeMap.ext_getElem? fun key => by
      cases found : t.slots.compensation.runMap[key]? with
      | none => simp
      | some run => have := less.runs key run found; rw [none_] at this; simp at this
    items := fun key item found => .inl ⟨_, less.items _ _ found, rfl⟩
    records := fun id r found => .inl ⟨r, less.records _ _ found⟩
    scopes := fun y e found => .inl (less.scopes _ _ found)
    steady := fun y e found => .inl (less.scopes _ _ found)
    held := fun id e found => .inl ⟨e, less.held _ _ found⟩
    parked := fun id flow found => .inl ⟨flow, less.parked _ _ found⟩
    tokens := fun unit token found => .inl (less.tokens _ _ found)
    retained := fun issue r found => .inl ⟨r, less.retained _ _ found, rfl⟩
    bodies := fun id run found => .inl (less.bodies id run found) }, whole', ⟨whole'.mixed.placed.1, compact, quiet, running⟩⟩

/-- **The end of an instance waits as it did after a unit outside the loop.** -/
theorem Ends'.lasts (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (rest : Rested ctx.program s) (a : Ends' ctx v y entry o body loop index record s) (outside : Outside s o body q W) (b : Tells (conditionReads ctx) ctx.program w q e' W s)
    (adds : Adds q s t) (whole' : Whole ctx t) (rest' : Rested ctx.program t)
    (kept : ∀ {c}, ((closerCells v o y [] s).reads c ∨ c = .token v) → c ≠ .running → c.Agree s t) (counts : ∀ {c}, (countFoot o body).reads c → c.Agree s t) :
    Pends ctx v y entry o t ∧ t.queuedTokens[v]? = none ∧ Tallying ctx v y entry o body loop index record s t ∧ Tallying ctx v y entry o body loop index record t t := by
  obtain ⟨pends, untokened⟩ := closer_lasts asked whole (a.pends rest whole.bound) a.untokened outside.sep adds rest' kept
  have foreign : ∀ {z}, atOrBelow o.scope z = true → ¬ Lies q s z := fun {z} inside lies => by
    obtain ⟨place, places, same⟩ := b.calm.homed
    obtain ⟨e, found, _⟩ := a.alone.stands.outer
    exact outside.unplaced a rest b places (same ▸ lies o.scope (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) (atOrBelow_suffix.mp inside))
  have mine : ¬ Mine' q s o.id := fun new => new.elim (fun no => by rw [a.idles.record] at no; cases no) (outside.sep.acts o.id rfl)
  have inner : t.scopeMap[y]? = s.scopeMap[y]? := kept (.inl (.inl (.inner .scope))) nofun
  have outer : t.scopeMap[o.scope]? = s.scopeMap[o.scope]? := counts (.inl .scope)
  have body_ : t.slots.multiInstanceMap[body]? = s.slots.multiInstanceMap[body]? := counts (.inr (.inl rfl))
  have old := a.alone
  have none_ : ∀ key : RunKey, t.slots.compensation.runMap[key]? = none := Kernel.Proofs.Concurrency.Absence.no_run (whole'.mixed.absent.2 asked.plain)
  have alone : Alone y o t := {
    sole := {
      scopes := fun z e found inside => (adds.scopes z e found).elim (fun was => old.sole.scopes z e was inside) fun new => (foreign inside new.1).elim
      records := fun id r found inside => (adds.records id r found).elim (fun ⟨r', was⟩ => old.sole.records id r' was inside) fun new => (foreign inside new).elim
      items := fun key item found => by
        rcases adds.items key item found with ⟨item', was, same⟩ | ⟨lies, _, hosts⟩
        · exact ⟨(old.sole.items key item' was).1, same ▸ (old.sole.items key item' was).2⟩
        · exact ⟨fun inside => foreign inside lies, fun hangs => mine (hosts _ hangs)⟩
      tokens := fun unit token found inside => (adds.tokens unit token found).elim (fun was => old.sole.tokens unit token was inside) fun new => foreign inside new
      parked := fun id flow found inside => (adds.parked id flow found).elim (fun ⟨_, was⟩ => old.sole.parked id _ was inside) fun new => foreign inside new
      held := fun id e found inside => (adds.held id e found).elim (fun ⟨_, was⟩ => old.sole.held id _ was inside) fun new => foreign inside new.1
      retained := fun issue r found inside => (adds.retained issue r found).elim (fun ⟨r', was, same⟩ => old.sole.retained issue r' was (same ▸ inside)) fun new => foreign inside new
      runs := fun key r found => by rw [none_ key] at found; cases found
      bodies := fun id run found inside => (adds.bodies id run found).elim (fun ⟨run', was, same⟩ => old.sole.bodies id run' was (same ▸ inside)) fun new => foreign inside new.1 }
    stands := ⟨inner ▸ old.stands.inner, outer ▸ old.stands.outer, old.stands.scope, old.stands.strict⟩
    indexed := .of rest'.formed }
  have clears := old.clears (ctx := ctx) (v := v) alone inner outer
  have clears' := alone.clears (ctx := ctx) (v := v) alone rfl rfl
  exact ⟨pends, untokened, ⟨pends.closes.idles, a.outside, body_.trans a.stands, clears.1, clears.2⟩, ⟨pends.closes.idles, a.outside, body_.trans a.stands, clears'.1, clears'.2⟩⟩

/-! ## The exchange -/

section
variable (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (rest : Rested ctx.program s) (counted : K5bTallied.Counted ctx o loop body header payload type_) (fits : Fits ctx body o y loop index record) (a : Ends' ctx v y entry o body loop index record s) (b : Neighbour ctx w q e' F W run Holds s)
  (outside : Outside s o body q W) (unrelated : Unrelated v w)
include wired asked whole rest counted fits a b outside unrelated

/-- All the exchange asks, both ways: the cells, the unit after the instance's end and the end after the unit. -/
theorem looping_parts : ((∀ c, (tallyCells ctx v y o body s).writes c → c ≠ .running → ¬ W.reads c ∧ (¬ c.Scan → ¬ W.writes c)) ∧ ∀ c, W.writes c → c ≠ .running → ¬ (tallyCells ctx v y o body s).reads c) ∧
    (∀ t, tally ctx v y entry s = .ok t → Rested ctx.program t ∧ Holds t ∧ ∀ z, run t = .ok z → Rested ctx.program z) ∧
      ∀ u, run s = .ok u → Rested ctx.program u ∧ Tallying ctx v y entry o body loop index record s u ∧ ∀ z, tally ctx v y entry u = .ok z → Rested ctx.program z := by
  have cells := tally_apart asked whole rest a outside b.tells unrelated
  have closes := a.closes rest whole.bound
  have waits : ∀ item : OpenItem, s.openItems[item.id]? = some item → (closerOwn o).acts = some item.id.occurrence → item.attachedTo = none := fun item stood acts => absurd (Option.some.inj acts).symm (closes.waits _ item stood).1
  refine ⟨cells, fun t ran => ?_, fun u ran => ?_⟩
  · obtain ⟨adds, whole', rest'⟩ := tally_leaves wired asked counted fits whole (a.pends rest whole.bound) a.untokened a.tallying ran
    obtain ⟨_, _, agree⟩ := (tally_held wired counted a.around fits a.tallying).located s a.tallying (fun c _ => .refl c s) t () (lift_ok.mpr ran)
    have lasts := b.lasts (closerOwn o) t outside.sep waits adds whole' fun c read own => ((agree c).2 fun written => (cells.1 c written own).1 read).1
    exact ⟨rest', lasts⟩
  · have rest' := b.rested ran
    have apart : Apart' (closerEffect o []) e' := closer_calm b.tells outside.sep
    obtain ⟨_, two⟩ := mixed_apart closes b.tells outside.sep unrelated whole.called (free_of asked whole) a.unheld a.untokened apart
    obtain ⟨_, two'⟩ := count_apart rest a outside b.tells unrelated
    obtain ⟨pends, untokened, held, own⟩ := a.lasts asked whole rest outside b.tells (b.adds u ran) (b.whole u ran) rest'
      (fun {c} read own => b.still ran fun written => two c (b.writes c written) own read)
      (fun {c} read => b.still ran fun written => two' c (b.writes c written) (fun no => by subst no; rcases read with kept | no | no <;> first | cases kept | cases no) read)
    exact ⟨rest', held, fun z ran' => (tally_leaves wired asked counted fits (b.whole u ran) pends untokened own ran').2.2⟩

/-- **The end of an instance, then a unit outside the loop.** -/
theorem loop_neighbour_meet {z : State} (ran : tally ctx v y entry s = .ok t) (ran' : run t = .ok z) : ∃ u, run s = .ok u ∧ tally ctx v y entry u = .ok z := by
  obtain ⟨⟨cells, cells'⟩, afterA, afterB⟩ := looping_parts wired asked whole rest counted fits a b outside unrelated
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (tally_held wired counted a.around fits a.tallying) b.runs a.tallying b.holds (afterA t ran).2.1 (fun u _ made => (afterB u (lift_ok.mp made)).2.1)
    rest (afterA t ran).1 (fun u _ made => (afterB u (lift_ok.mp made)).1) (fun z _ made => (afterA t ran).2.2 z (lift_ok.mp made)) (fun u _ z _ made then_ => (afterB u (lift_ok.mp made)).2.2 z (lift_ok.mp then_))
    (fun c written own => ⟨fun read => (cells c written own).1 (b.reads c read), fun keyed written' => (cells c written own).2 keyed (b.writes c written')⟩) fun c written own => cells' c (b.writes c written) own
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩

/-- **The unit, then the end of the instance.** -/
theorem neighbour_loop_meet {z : State} (ran : run s = .ok t) (ran' : tally ctx v y entry t = .ok z) : ∃ u, tally ctx v y entry s = .ok u ∧ run u = .ok z := by
  obtain ⟨⟨cells, cells'⟩, afterA, afterB⟩ := looping_parts wired asked whole rest counted fits a b outside unrelated
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') b.runs (tally_held wired counted a.around fits a.tallying) b.holds a.tallying (afterB t ran).2.1 (fun u _ made => (afterA u (lift_ok.mp made)).2.1)
    rest (afterB t ran).1 (fun u _ made => (afterA u (lift_ok.mp made)).1) (fun z _ made => (afterB t ran).2.2 z (lift_ok.mp made)) (fun u _ z _ made then_ => (afterA u (lift_ok.mp made)).2.2 z (lift_ok.mp then_))
    (fun c written own => ⟨cells' c (b.writes c written) own, fun keyed written' => (cells c written' own).2 keyed (b.writes c written)⟩) fun c written own read => (cells c written own).1 (b.reads c read)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two⟩
end

end K5bClosers

#print axioms K5bClosers.tally_apart
#print axioms K5bClosers.loop_neighbour_meet
#print axioms K5bClosers.neighbour_loop_meet
