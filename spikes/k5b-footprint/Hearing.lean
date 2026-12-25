module

public import Crossing
public import Overheard
import all Overheard
import all Crossing
public import Waking
public import Mixing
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
import all Crossing
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Kinds
import all Raised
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

/-! # Spike (K5b, sixth pilot): two completions whose writes conditions hear run in either order

What the one leaves differs from what it met in one way more than the third pilot's: an item's kind says what its condition was last seen as. Nothing the
other starts from reads that, and every condition is again as its variables stand (`Attuned`), so the other starts as it did.

One premise is new, `Draftless`: the unit's offer drops no firing. The conclusion offers after it journalled, so a firing it drops stays in the draft
and goes to the journal with the next unit, whichever that is. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Feature.Flow Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bTallied
open Kernel.Laws.State hiding ordered HangsOn Fired Within
open Kernel.Laws.Step (journalDraft_eq)
open K5bSignalled (Rim Brim)
open Kernel.Feature.Subscriptions (itemCondition? homeScope offer)
open K5bWaking (conditionReads)
open K5bAccuracy (Wired Accurate Sorts Minds)
open K5bGeneral (Whole)

local instance waitsHearing : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u m : State} {v w : UnitKey} {x x' : ScopeOccurrenceId} {entry entry' : ScopeOccurrence} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String}
  {writes writes' : List (String × Value)} {flows flows' : List FlowId} {ref : OccurrenceKey}

/-- The parts of a completion that ran. -/
theorem heard_ran (wired : Wired ctx) (frame : Frame ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (ran : tally ctx v x entry s = .ok t) :
    ∃ m u, wrote ctx o writes (key s o) (begins v s) = .ok m ∧
      Registry.hooks.written ctx ((parted ctx x o flows (key s o) m).writes.drop (parted ctx x o flows (key s o) m).draft.offered) (journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m)) = .ok u ∧ t = queues v u := by
  have steps := closer_steps (v := v) wired frame closes.idles
  cases made : wrote ctx o writes (key s o) (begins v s) with
  | error e => obtain ⟨_, failed⟩ := steps.fails e made; rw [failed] at ran; cases ran
  | ok m =>
    obtain ⟨-, h, same⟩ := steps.done m made
    rw [same, closes_heard (v := v) (K5bSilent.silent wired.stage.admitted) frame.unreleased (parted_quiet closes.rest.running made)] at ran
    cases offered : Registry.hooks.written ctx ((parted ctx x o flows (key s o) m).writes.drop (parted ctx x o flows (key s o) m).draft.offered) (journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m)) with
    | error e => rw [offered] at ran; cases ran
    | ok u => rw [offered] at ran; cases ran; exact ⟨m, u, rfl, offered, rfl⟩

/-- **After it every open condition is as its variables stand**, what it was last seen as written into its item. -/
theorem heard_attuned (wired : Wired ctx) (frame : Frame ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (found : s.scopeMap[x]? = some entry) (attuned : Attuned ctx s) (sorts : Sorts ctx s)
    (ran : tally ctx v x entry s = .ok t) : Attuned ctx t ∧ ∀ (key : ItemKey) item, t.openItems[key]? = some item → ∃ kind, s.openItems[key]? = some { item with kind } := by
  obtain ⟨m, u, made, offered, rfl⟩ := heard_ran wired frame closes ran
  have there := before_journalled wired frame closes found attuned sorts (by rw [before_eq, made]; rfl)
  rw [Laws.Registry.hooks_written] at offered
  unfold Feature.Subscriptions.offerWrites at offered
  obtain ⟨⟨after, fired⟩, beside, same⟩ := Laws.ok_bind offered
  cases same
  obtain ⟨-, moved, settles⟩ := K5bAccuracy.offerBeside_settles wired.edge (skip := fun _ => false) (fun _ _ => rfl) _ there.offering.formed beside
  have keyed := there.offering.formed.distinct.items
  have stands : ∀ (key : ItemKey) item, u.openItems[key]? = some item → ∃ kind, s.openItems[key]? = some { item with kind } := fun key item found => by
    obtain ⟨kind, same⟩ := moved.items key
    rw [found, there.items] at same
    obtain ⟨old, stored, rfl⟩ := Option.map_eq_some_iff.mp same.symm
    exact ⟨old.kind, stored⟩
  have queuedItems : (queues v u).openItems = u.openItems := by unfold queues; rw [queueBatch_grouped_eq]
  refine ⟨fun later inside trigger condition => ?_, fun key item found => stands key item (queuedItems ▸ found)⟩
  rw [queuedItems] at inside
  obtain ⟨item, kind, stored, rfl⟩ := moved.back keyed inside
  have base : itemCondition? ctx item = some trigger := condition
  obtain ⟨key, at_⟩ := mem_itemList.mp inside
  have quiet := settles item trigger stored base ((there.settling item (mem_itemList.mpr ⟨_, stored⟩) trigger base).imp id fun ⟨write, waits, _, to⟩ => ⟨rfl, write, waits, to⟩)
  obtain rfl := quiet.1 _ _ at_
  have fine : Accurate ctx u { item with kind } trigger := quiet.2 item.id _ trigger (decide_eq_true rfl) at_ condition
  exact fine.reads (by unfold queues; rw [queueBatch_grouped_eq]) (by unfold queues; rw [queueBatch_grouped_eq]) (by unfold queues; rw [queueBatch_grouped_eq]) (by unfold queues; rw [queueBatch_grouped_eq])

/-- What is left once its offer dropped nothing. -/
theorem heard_left (wired : Wired ctx) (frame : Frame ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (found : s.scopeMap[x]? = some entry) (attuned : Attuned ctx s) (sorts : Sorts ctx s)
    (ran : tally ctx v x entry s = .ok t) (draftless : t.draft = {}) : Left o s t := by
  have stands := (heard_attuned wired frame closes found attuned sorts ran).2
  obtain ⟨m, u, made, offered, rfl⟩ := heard_ran wired frame closes ran
  have sound := wrote_sound (opened_sound (v := v) closes.rest closes.bound) made
  have dry : Dry v x o s m := Wet.dry (ctx := ctx) (entry := entry) (writes := writes) (ref := key s o) ⟨s, ⟨closes, rfl⟩, made⟩
  have shape := (wrote_penned made).same
  have lessM : Less s m := by obtain ⟨_, _, _, rfl⟩ := shape; have at_ := begins_less (v := v) (s := s); exact ⟨at_.1, at_.2, at_.3, at_.4, at_.5, at_.6, at_.7, at_.8, at_.9⟩
  have compactM : Compact m := by
    obtain ⟨_, _, _, rfl⟩ := shape
    have at_ := closes.rest.compact
    exact ⟨at_.busyCount, at_.calledIn, at_.offerRounds, at_.tokensIn, at_.reachIn, at_.registry⟩
  have keyed : ScopesKeyed (m.withoutRecord o.id).scopeMap := by rw [withoutRecord_eq]; exact sound.keyed
  have boundR : VarsBound ((m.withoutRecord o.id).leaveScope ctx.positionLe x) := leaveScope_bound (sound.bound.frame (by rw [withoutRecord_eq]) (by rw [withoutRecord_eq])) keyed x
  have compactR : Compact ((m.withoutRecord o.id).leaveScope ctx.positionLe x) := by
    rw [leave_erased]; exact K5bCancels.erased_compact (K5bCancels.clear_compact (withoutRecord_compact compactM o.id) x)
  have tokens := (dry.quieted ctx.positionLe).tokens
  have less := (lessM.trans (without_less m o.id)).trans (leave_less (le := ctx.positionLe) (m.withoutRecord o.id) x)
  have compactJ : Compact (journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m)) :=
    journalDraft_compact (recordEnd_compact (emit_compact compactR (queued ctx false flows) o.scope (leaveSource o)) (key s o) .completed) v (.idle x) entry.element x
  have itemsP : (parted ctx x o flows (key s o) m).openItems = ((m.withoutRecord o.id).leaveScope ctx.positionLe x).openItems := by unfold parted; rw [recordEnd_eq, emit_eq]
  have itemsM : (parted ctx x o flows (key s o) m).openItems = s.openItems := by
    obtain ⟨_, _, _, same⟩ := shape
    exact (dry.parts (ctx := ctx) (flows := flows) (ref := key s o)).1.items.trans (by rw [same])
  have left := written_offers offered
  have full := left.reached compactJ.reachIn
  have batch := left.tokens
  obtain ⟨openItems, reachIn, reporting, batchSignals, draft, rfl⟩ := left.rest
  generalize same : (m.withoutRecord o.id).leaveScope ctx.positionLe x = r at *
  have compactU : Compact { journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m) with openItems, reachIn, reporting, batchSignals, draft } :=
    ⟨compactJ.busyCount, compactJ.calledIn, compactJ.offerRounds, compactJ.tokensIn, full, compactJ.registry⟩
  have ends := queueBatch_compact compactU v fun _ => none
  refine ⟨?_, ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩, rfl, ?_, r, less, ?_, ?_, fun key item there => ?_, ?_, fun unit token there => ?_⟩
  · refine boundR.frame ?_ ?_ <;> simp only [queues, queueBatch_grouped_eq, journalDraft_eq, parted, recordEnd_eq, emit_eq, same]
  · have := draftless
    simp only [queues, queueBatch_grouped_eq, journalDraft_eq] at this
    simp only [runningOf, queues, queueBatch_grouped_eq, journalDraft_eq, this]
  · simp only [queues, queueBatch_grouped_eq, journalDraft_eq, parted, recordEnd_eq, emit_eq, same]
  · simp only [queues, queueBatch_grouped_eq, journalDraft_eq, parted, recordEnd_eq, emit_eq, same]
  · rw [← itemsP, itemsM]; exact stands key item there
  · simp only [queues, queueBatch_grouped_eq, journalDraft_eq, parted, recordEnd_eq, emit_eq, same]
  · simp only [queues, queueBatch_grouped_eq, journalDraft_eq, parted, recordEnd_eq, emit_eq, same, tokens, List.nil_append] at there
    rcases K5bGeneral.inserted_tokens _ there with old | ⟨index, inside⟩
    · exact .inl old
    · have listed := (List.mem_zipIdx inside).2.2
      have among : token ∈ (queued ctx false flows).map (Token.flow · o.scope (leaveSource o)) := by rw [listed]; exact List.getElem_mem _
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact .inr rfl

/-! ## Its effect -/

/-- The items the completion's writes concern. -/
abbrev Hears (ctx : Ctx) (writes : List (String × Value)) (s : State) : OpenItem → Prop := Woken (wakes ctx (writes.map (·.1))) s

/-- **What a completion whose writes are heard does**: it writes, reads every name a condition that hears it reads, and resumes the visits that wait so. -/
def heardEffect (ctx : Ctx) (o : Occurrence) (writes : List (String × Value)) (s : State) : Effect :=
  hearing o writes (fun cell => ∃ item, Hears ctx writes s item ∧ conditionReads ctx item.element cell.2)
    fun used => ∃ events : List WriteEvent, events.map (·.name) = writes.map (·.1) ∧ (K5bWaking.wakingEffect ctx events s).uses used

theorem heard_told (wired : Wired ctx) (formed : WellFormed ctx.program s) : Told (conditionReads ctx) ctx.program v s (heardEffect ctx o writes s) (offerCells ctx (wakes ctx (writes.map (·.1))) True s) := by
  have named : (writes.map fun write => (⟨o.scope, write.1, .create⟩ : WriteEvent)).map (·.name) = writes.map (·.1) := by simp
  refine K5bWaking.offer_told formed (fun name inside => ⟨o.scope, List.suffix_refl _, inside⟩) fun item woken => ?_
  have wakened := K5bWaking.waking_wakes wired formed (writes := writes.map fun write => (⟨o.scope, write.1, .create⟩ : WriteEvent)) (item := item) (by rw [named]; exact woken)
  refine ⟨woken.1, fun id used => (wakened.hangs id used).imp fun takes uses => ⟨_, named, uses⟩, fun name reads scope => ⟨item, woken, reads⟩, ?_⟩
  obtain ⟨name, inside, reads⟩ := K5bWaking.Woken.meets woken.2
  exact .inl ⟨name, o.scope, reads, List.suffix_refl _, inside⟩

/-! ## The pair -/

/-- **What is known of a pending completion that conditions hear.** -/
structure Listened (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (s : State) : Prop where
  pends : Pends ctx v x entry o s
  untokened : s.queuedTokens[v]? = none
  attuned : Attuned ctx s

theorem Listened.tuned (at_ : Listened ctx v x entry o s) (whole : Whole ctx s) : Tuned ctx v x entry o s s :=
  ⟨⟨at_.pends.closes, rfl⟩, at_.pends.found, at_.attuned, whole.mixed.rests.sorts⟩

/-- **What a unit leaves in its draft is the same wherever its footprint agrees.** -/
theorem draftless_there {Holds : State → Prop} {f : State → Outcome} {F : Foot} (runs : Runs Holds (lift f) F s) (writes : F.writes .running) (holds : Holds u) (agree : ∀ c, F.reads c → c.Agree s u)
    (here : ∀ r, f s = .ok r → r.draft = {}) (ran : f u = .ok t) : t.draft = {} := by
  cases made : f s with
  | error e => obtain ⟨_, failed⟩ := runs.fails u holds agree e (by unfold lift; rw [made]; rfl); rw [lift_ok (a := ()) |>.mpr ran] at failed; cases failed
  | ok r =>
    obtain ⟨t', ran', cells⟩ := runs.located u holds agree r () (lift_ok.mpr made)
    cases (lift_ok.mp ran').symm.trans ran
    have same := (cells .running).1 writes nofun
    simp only [Cell.Agree, runningOf, Prod.mk.injEq] at same
    exact same.2.2.2.2.2.2.trans (here r made)

/-- The state after it: whole, at rest, and the other completion waits as it did. -/
theorem heard_after [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows) (a : Listened ctx v x entry o s) (b : Listened ctx w x' entry' o' s)
    (pair : Pair v w o o') (ran : tally ctx v x entry s = .ok t) (draftless : t.draft = {}) : Whole ctx t ∧ Rested ctx.program t ∧ Listened ctx w x' entry' o' t := by
  have sorts := whole.mixed.rests.sorts
  have left := heard_left wired frame a.pends.closes a.pends.found a.attuned sorts ran draftless
  have wholeT := closer_whole wired asked whole a.pends a.untokened left.bound ran
  have formed := wholeT.mixed.placed.1
  obtain ⟨_, _, cells⟩ := (heard_held wired frame (a.tuned whole)).located s (a.tuned whole) (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have still : ∀ c, ¬ (closerCells v o x writes s).writes c → ¬ Itemed c → c ≠ .running → c.Agree s t := fun c unwritten unitemed own => ((cells c).2 fun written => by
    rcases written with mine | offered
    · exact unwritten mine
    · cases offered with
      | running => exact own rfl
      | entry => exact unitemed trivial
      | scan => exact unitemed trivial).1
  have pends : Pends ctx w x' entry' o' t := a.pends.outlasts (writes := writes) b.pends pair formed left fun c unwritten unitemed => still c unwritten unitemed fun own => unwritten (own ▸ .inl (.brim (.rim .running)))
  refine ⟨wholeT, ⟨formed, left.compact, left.quiet, left.running⟩, pends, ?_, (heard_attuned wired frame a.pends.closes a.pends.found a.attuned sorts ran).1⟩
  refine (show t.queuedTokens[w]? = s.queuedTokens[w]? from still (.token w) (fun written => ?_) id nofun).trans b.untokened
  rcases written with mine | written
  · generalize at_ : Cell.token w = c at mine
    cases mine with
    | brim brim => cases brim with
      | rim rim => cases rim <;> cases at_
      | token index => exact (pair.unrelated.2 index).2.2.1 (Cell.token.inj at_)
    | inner kept => cases kept <;> cases at_
    | _ => cases at_
  · cases written

/-- **Two completions run in either order, whichever conditions hear what they write**: the pair's effects lie apart, the reads and the wakings of those
conditions among them, and neither offer drops a firing. -/
theorem heard_meet [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows) (frame' : Frame ctx o' header' payload' type' writes' flows')
    (a : Listened ctx v x entry o s) (b : Listened ctx w x' entry' o' s) (pair : Pair v w o o') (apart : Apart' (heardEffect ctx o writes s) (heardEffect ctx o' writes' s))
    (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {}) (draftless' : ∀ r, tally ctx w x' entry' s = .ok r → r.draft = {})
    {y : State} (ran : tally ctx v x entry s = .ok t) (ran' : tally ctx w x' entry' t = .ok y) :
    ∃ u, tally ctx w x' entry' s = .ok u ∧ tally ctx v x entry u = .ok y := by
  have formed := whole.mixed.placed.1
  obtain ⟨cells, cells'⟩ := hearings_apart a.pends.closes b.pends.closes pair whole.called (free_of asked whole) a.pends.unheld b.pends.unheld apart (heard_told (v := v) wired formed) (heard_told (v := w) wired formed)
  have runs := heard_held wired frame (a.tuned whole)
  have runs' := heard_held wired frame' (b.tuned whole)
  obtain ⟨wholeT, restT, atT⟩ := heard_after wired asked whole frame a b pair ran (draftless t ran)
  -- Whichever ran first, the second leaves its draft as it would have at once.
  have across : ∀ {F G : Foot} {HoldsF : State → Prop} {f : State → Outcome} {r : State}, Runs HoldsF (lift f) F s → HoldsF s → f s = .ok r → Rested ctx.program r → (∀ c, F.writes c → c ≠ .running → ¬ G.reads c) → ∀ c, G.reads c → c.Agree s r :=
    fun runs holds ran rest clear c read => by
      by_cases own : c = .running
      · subst own; exact rest.running.trans a.pends.closes.rest.running.symm
      · obtain ⟨_, _, kept⟩ := runs.located s holds (fun c _ => .refl c s) _ () (lift_ok.mpr ran)
        exact ((kept c).2 fun written => clear c written own read).1
  have moved : ∀ {k : UnitKey} {z : ScopeOccurrenceId} {e : ScopeOccurrence} {p : Occurrence} {r : State}, Whole ctx r → Listened ctx k z e p s → Listened ctx k z e p r → Tuned ctx k z e p s r := fun whole old at_ =>
    ⟨⟨at_.pends.closes, at_.pends.found.trans old.pends.found.symm⟩, at_.pends.found, at_.attuned, whole.mixed.rests.sorts⟩
  have rests : ∀ {k : UnitKey} {z : ScopeOccurrenceId} {e : ScopeOccurrence} {p : Occurrence} {h : Header} {l : ScopePayload} {i : String} {ws : List (String × Value)} {fs : List FlowId} {r r' : State}, Whole ctx r → Frame ctx p h l i ws fs →
      Listened ctx k z e p r → tally ctx k z e r = .ok r' → r'.draft = {} → Rested ctx.program r' := fun whole frame at_ ran draft =>
    have left := heard_left wired frame at_.pends.closes at_.pends.found at_.attuned whole.mixed.rests.sorts ran draft
    ⟨(closer_whole wired asked whole at_.pends at_.untokened left.bound ran).mixed.placed.1, left.compact, left.quiet, left.running⟩
  have atU : ∀ u, tally ctx w x' entry' s = .ok u → Whole ctx u ∧ Rested ctx.program u ∧ Listened ctx v x entry o u := fun u made => heard_after wired asked whole frame' b a pair.symm made (draftless' u made)
  have first : (heardCells ctx v o x writes s).writes .running := .inl (.inl (.brim (.rim .running)))
  have first' : (heardCells ctx w o' x' writes' s).writes .running := .inl (.inl (.brim (.rim .running)))
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') runs runs' (a.tuned whole) (b.tuned whole) (moved wholeT b atT) (fun u _ made => have ⟨wholeU, _, at_⟩ := atU u (lift_ok.mp made); moved wholeU a at_)
    a.pends.closes.rest restT (fun u _ made => (atU u (lift_ok.mp made)).2.1)
    (fun z _ made => rests wholeT frame' atT (lift_ok.mp made) (draftless_there runs' first' (moved wholeT b atT) (across runs (a.tuned whole) ran restT fun c written own => (cells c written own).1) draftless' (lift_ok.mp made)))
    (fun u _ z _ made then_ => have ⟨wholeU, restU, at_⟩ := atU u (lift_ok.mp made); rests wholeU frame at_ (lift_ok.mp then_) (draftless_there runs first (moved wholeU a at_) (across runs' (b.tuned whole) (lift_ok.mp made) restU cells') draftless (lift_ok.mp then_)))
    cells cells'
  exact ⟨u, lift_ok.mp one, lift_ok.mp two⟩

end K5bClosers

#print axioms K5bClosers.heard_meet
