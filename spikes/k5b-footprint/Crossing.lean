module

public import Exits
public import Batch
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

/-! # Spike (K5b, third pilot): two completions that write run in either order

Each still starts as it did once the other ran, and what holds of the whole state is kept; so `units_meet` exchanges them, `Apart'` being all that is
asked of the pair beside that they are two. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Feature.Flow Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bTallied
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bSignalled (Rim Brim)
open K5bAccuracy (Wired)
open K5bGeneral (Whole)

local instance waitsCrossing : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u m : State} {v w : UnitKey} {x x' : ScopeOccurrenceId} {entry entry' : ScopeOccurrence} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String}
  {writes writes' : List (String × Value)} {flows flows' : List FlowId}

/-- **What is known of a pending completion**: what it starts from, and that it is the idle check of the scope occurrence it ends. -/
structure Pends (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (s : State) : Prop where
  closes : Closes ctx v x entry o s
  found : s.scopeMap[x]? = some entry
  unit : UnitKey.idleUnit? x = some v
  unheld : s.slots.heldMap[o.id]? = none

/-- No run of a compensation stands, so none holds a scope occurrence. -/
theorem free_of (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (y : ScopeOccurrenceId) : s.slots.compensation.holders.getD y ∅ = ∅ := by
  have none_ : ∀ key, s.slots.compensation.runMap[key]? = none := Kernel.Proofs.Concurrency.Absence.no_run (whole.mixed.absent.2 asked.plain)
  exact K5bRaised.unheld_none whole.mixed.placed.1 (Std.ExtTreeMap.ext_getElem? fun key => (none_ key).trans Std.ExtTreeMap.getElem?_empty.symm) y

/-- **The unit in the step relation**, reports emptied. -/
theorem tally_step (pends : Pends ctx v x entry o s) (ran : tally ctx v x entry s = .ok t) :
    ∃ raw, Kernel.Laws.Step.FireStep .free Registry.hooks ctx v s raw ∧ t = { raw with reporting := [] } := by
  unfold tally at ran
  cases stepped : microStep Registry.hooks ctx v (.idle x) entry.element x (completeIdleScope Registry.hooks ctx entry) s with
  | error e => rw [stepped] at ran; cases ran
  | ok raw =>
    rw [stepped] at ran; cases ran
    have named := pends.closes.idles.named
    exact ⟨raw, .idle (mem_scopeList.mpr ⟨x, pends.found⟩) (named ▸ pends.unit) (named ▸ stepped), rfl⟩

/-- **What holds of the whole state is kept.** -/
theorem closer_whole (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (pends : Pends ctx v x entry o s) (untokened : s.queuedTokens[v]? = none) (bound : VarsBound t)
    (ran : tally ctx v x entry s = .ok t) : Whole ctx t := by
  obtain ⟨raw, step, rfl⟩ := tally_step pends ran
  exact ⟨K5bFired.Mixed.unreport wired (whole.mixed.step wired asked (fun _ _ _ _ found => by rw [untokened] at found; cases found) (.fired step)),
    K5bGeneral.unreported_calls (K5bGeneral.calls_mixed ⟨whole.mixed.placed.1, whole.calls⟩ whole.mixed.between (.fired step)), whole.references, whole.apart, bound⟩

/-- What the unit leaves, named. -/
theorem closer_leaves (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (ran : tally ctx v x entry s = .ok t) :
    ∃ m, wrote ctx o writes (key s o) (begins v s) = .ok m ∧ t = closed ctx v x entry o flows (key s o) m := by
  obtain ⟨h, same⟩ := closer_eq (v := v) wired model closes.idles
  rw [same] at ran
  cases made : wrote ctx o writes (key s o) (begins v s) with
  | error e => rw [made] at ran; cases ran
  | ok m => rw [made] at ran; cases ran; exact ⟨m, rfl, rfl⟩

/-- The end changes only what is queued and the draft. -/
theorem finishes_same {ref : OccurrenceKey} (r : State) (tokens : r.batchTokens = []) : let t := finishes ctx v x entry o flows ref r
    (t.scopeMap = r.scopeMap ∧ t.occurrenceMap = r.occurrenceMap ∧ t.openItems = r.openItems ∧ t.slots = r.slots ∧ t.variables = r.variables) ∧
      ∀ (unit : UnitKey) (token : Token), t.queuedTokens[unit]? = some token → r.queuedTokens[unit]? = some token ∨ token.busyScope = o.scope := by
  simp only [finishes, recordEnd_eq, emit_eq, K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, tokens, List.nil_append]
  refine ⟨by simp, fun unit token found => ?_⟩
  rcases K5bGeneral.inserted_tokens _ found with old | ⟨index, inside⟩
  · exact .inl old
  · have listed := (List.mem_zipIdx inside).2.2
    have among : token ∈ (queued ctx false flows).map (Token.flow · o.scope (leaveSource o)) := by rw [listed]; exact List.getElem_mem _
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact .inr rfl

theorem finishes_compact {ref : OccurrenceKey} {r : State} (at_ : Compact r) : Compact (finishes ctx v x entry o flows ref r) := by
  have ends := queueBatch_compact (journalDraft_compact (recordEnd_compact (emit_compact at_ (queued ctx false flows) o.scope (leaveSource o)) ref .completed) v (.idle x) entry.element x) v fun _ => none
  exact ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩

theorem wrote_sound {ref : OccurrenceKey} (sound : Proofs.Concurrency.Equal.Sound s) (ran : wrote ctx o writes ref s = .ok t) : Proofs.Concurrency.Equal.Sound t := by
  unfold wrote at ran
  rw [Laws.Registry.hooks_writeOutputs] at ran
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing s with
  | nil => cases ran; exact sound
  | cons first rest ih =>
    rw [List.foldlM_cons] at ran
    cases one : Feature.Data.write ctx (penned ref) o.scope s first with
    | error e => rw [one] at ran; cases ran
    | ok m => rw [one] at ran; exact ih (write_sound (penned_plain ref) sound one) ran

/-- What stands after the unit stood before it, but the tokens it leaves by and what a condition was last seen as. -/
structure Left (o : Occurrence) (s t : State) : Prop where
  bound : VarsBound t
  compact : Compact t
  quiet : t.reporting = []
  running : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})
  less : ∃ r, Less s r ∧ t.scopeMap = r.scopeMap ∧ t.occurrenceMap = r.occurrenceMap ∧ (∀ (key : ItemKey) item, t.openItems[key]? = some item → ∃ kind, r.openItems[key]? = some { item with kind }) ∧ t.slots = r.slots ∧
    ∀ (unit : UnitKey) (token : Token), t.queuedTokens[unit]? = some token → r.queuedTokens[unit]? = some token ∨ token.busyScope = o.scope

theorem closer_left (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (ran : tally ctx v x entry s = .ok t) : Left o s t := by
  obtain ⟨m, made, rfl⟩ := closer_leaves wired model closes ran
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
  obtain ⟨⟨scopes, records, items, slots, variables⟩, queue⟩ := finishes_same (ctx := ctx) (v := v) (x := x) (entry := entry) (o := o) (flows := flows) (ref := key s o) _ tokens
  exact ⟨boundR.frame scopes variables, finishes_compact compactR, rfl, by
    have quiet := dry.quieted ctx.positionLe
    unfold closed finishes
    simp only [runningOf, K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq],
    _, (lessM.trans (without_less m o.id)).trans (leave_less _ _), scopes, records, fun _ item there => ⟨item.kind, items ▸ there⟩, slots, queue⟩

/-- Whether a cell speaks of open items: all that an offer writes. -/
def Itemed : Cell → Prop
  | .item _ | .itemsWhere _ => True
  | _ => False

/-- What the other completion starts from is none of the cells this one writes. -/
theorem closer_untouched (unrelated : Unrelated v w) (acts : o.id ≠ o'.id) (apartX : x ≠ x') : ¬ (closerCells v o x writes s).writes (.scope x') ∧ ¬ (closerCells v o x writes s).writes (.record o'.id) ∧ ¬ (closerCells v o x writes s).writes (.owners o'.id) ∧
    ¬ (closerCells v o x writes s).writes (.interrupted x') ∧ ¬ (closerCells v o x writes s).writes (.transition w) ∧ ¬ (closerCells v o x writes s).writes (.body o'.id) ∧ ¬ (closerCells v o x writes s).writes (.held o'.id) := by
  refine ⟨fun written => ?_, fun written => ?_, fun written => ?_, fun written => ?_, fun written => ?_, fun written => ?_, fun written => ?_⟩
  · rcases written with mine | written
    · cases mine with
      | brim brim => cases brim with | rim rim => cases rim
      | inner kept => cases kept; exact apartX rfl
    · cases written
  · rcases written with mine | written
    · generalize at_ : Cell.record o'.id = c at mine
      cases mine with
      | brim brim => cases brim with | rim rim => cases rim <;> cases at_ | token => cases at_
      | record => exact acts (Cell.record.inj at_).symm
      | inner kept => cases kept <;> cases at_
      | _ => cases at_
    · cases written
  · rcases written with mine | written
    · generalize at_ : Cell.owners o'.id = c at mine
      cases mine with
      | brim brim => cases brim with | rim rim => cases rim <;> cases at_ | token => cases at_
      | owners => exact acts (Cell.owners.inj at_).symm
      | inner kept => cases kept <;> cases at_
      | _ => cases at_
    · cases written
  · rcases written with mine | written
    · cases mine with
      | brim brim => cases brim with | rim rim => cases rim
      | inner kept => cases kept; exact apartX rfl
    · cases written
  · rcases written with mine | written
    · cases mine with
      | brim brim => cases brim with | rim rim => cases rim; exact unrelated.1 rfl
      | inner kept => cases kept
    · cases written
  · rcases written with mine | written
    · cases mine with
      | brim brim => cases brim with | rim rim => cases rim
      | inner kept => cases kept
    · cases written
  · rcases written with mine | written
    · cases mine with
      | brim brim => cases brim with | rim rim => cases rim
      | inner kept => cases kept
    · cases written

/-- **The other completion still starts as it did**, after any end that leaves what `Left` says and touches the completion's cells and items. -/
theorem Pends.outlasts (pends : Pends ctx v x entry o s) (other : Pends ctx w x' entry' o' s) (pair : Pair v w o o') (formed : WellFormed ctx.program t) (left : Left o s t)
    (still : ∀ c, ¬ (closerCells v o x writes s).writes c → ¬ Itemed c → c.Agree s t) : Pends ctx w x' entry' o' t := by
  have closes := pends.closes
  have closes' := other.closes
  obtain ⟨r, less, scopes, records, items, slots, queue⟩ := left.less
  have rest : Rested ctx.program t := ⟨formed, left.compact, left.quiet, left.running⟩
  have keys : key s o ≠ key s o' := fun same => pair.acts (Option.some.inj (((closes.rest.formed.refs (key s o) o.id).mpr ⟨o, closes.idles.record, rfl⟩).symm.trans ((closes.rest.formed.refs (key s o) o'.id).mpr ⟨o', closes'.idles.record, same.symm⟩)))
  obtain ⟨e, found, owns, uncalled⟩ := closes'.bare.entry
  have apartX : x ≠ x' := fun same => by
    subst same
    obtain ⟨e', found', owns', _⟩ := closes.bare.entry
    cases found.symm.trans found'; exact pair.acts (Option.some.inj (owns'.symm.trans owns))
  have untouched := closer_untouched (writes := writes) (s := s) (v := v) pair.unrelated pair.acts apartX
  have scopeT : t.scopeMap[x']? = s.scopeMap[x']? := still (.scope x') untouched.1 id
  have recordT : t.occurrenceMap[o'.id]? = s.occurrenceMap[o'.id]? := still (.record o'.id) untouched.2.1 id
  have ownersT : t.owners[o'.id]? = s.owners[o'.id]? := still (.owners o'.id) untouched.2.2.1 id
  have markT : t.interrupted[x']? = s.interrupted[x']? := still (.interrupted x') untouched.2.2.2.1 id
  have ranT : t.transitions[w]? = s.transitions[w]? := still (.transition w) untouched.2.2.2.2.1 id
  have bodyT : t.slots.multiInstanceMap[o'.id]? = s.slots.multiInstanceMap[o'.id]? := still (.body o'.id) untouched.2.2.2.2.2.1 id
  have heldT : t.slots.heldMap[o'.id]? = s.slots.heldMap[o'.id]? := still (.held o'.id) untouched.2.2.2.2.2.2 id
  have bare := closes'.bare
  have bareT : Bare x' (some o'.id) t := ⟨⟨e, scopeT.trans found, owns, uncalled⟩, fun z e h => bare.nested z e (less.scopes z e (scopes ▸ h)), fun z e h => bare.records z e (less.records z e (records ▸ h)),
    fun z e h => (items z e h).elim fun _ there => bare.items z _ (less.items z _ there), fun unit token h inside => by
      rcases queue unit token h with old | new
      · exact bare.tokens unit token (less.tokens _ _ old) inside
      · rw [new] at inside; exact closes'.beside closes (atOrBelow_suffix.mp inside),
    fun z e h => bare.parked z e (less.parked z e (slots ▸ h)), fun z e h => bare.held z e (less.held z e (slots ▸ h)), fun z e h => by
      obtain ⟨run, old, same⟩ := less.bodies z e (slots ▸ h); exact same ▸ bare.bodies z run old,
    fun z e h => bare.retained z e (less.retained z e (slots ▸ h)), fun z e h => bare.runs z e (less.runs z e (slots ▸ h)),
    fun context key member inside => by obtain ⟨run, old, _⟩ := (formed.holders context key).mp member; exact bare.runs key run (less.runs key run (slots ▸ old)) inside⟩
  have idles := closes'.idles
  refine ⟨⟨rest, ⟨⟨t, rest, rfl, rfl, rfl⟩, ?_, idles.unseeded, idles.unoffered, idles.named, idles.owner, idles.element, recordT.trans idles.record, fun item inside => ?_, ?_, ?_, ?_, bodyT.trans idles.unlooped⟩, bareT, left.bound⟩,
    scopeT.trans other.found, other.unit, heldT.trans other.unheld⟩
  · have := idles.unrun
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at this ⊢
    rw [ranT]; exact this
  · obtain ⟨key, there⟩ := mem_itemList.mp inside
    obtain ⟨kind, there⟩ := items key item there
    exact idles.bare { item with kind } (mem_itemList.mpr ⟨key, less.items key _ there⟩)
  · have owned := idles.owned
    rw [K5bWipes.owned_ids closes.rest.formed] at owned
    refine (K5bWipes.owned_ids formed o'.id).trans (.trans ?_ owned)
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, ownersT]
  · have := idles.uninterrupted
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at this ⊢
    rw [markT]; exact this
  · rw [Laws.State.retainedWithin_eq (Indexed.of formed).records]
    refine List.filter_eq_nil_iff.mpr fun r inside hit => ?_
    rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values] at inside
    obtain ⟨⟨issue, _⟩, listed, rfl⟩ := List.mem_map.mp inside
    have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    exact (bareT.retained issue _ found).1 (by simpa using hit)

theorem Pends.survives (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (pends : Pends ctx v x entry o s) (other : Pends ctx w x' entry' o' s) (pair : Pair v w o o')
    (formed : WellFormed ctx.program t) (ran : tally ctx v x entry s = .ok t) : Pends ctx w x' entry' o' t := by
  obtain ⟨_, _, cells⟩ := (closer_held wired model pends.closes).located s ⟨pends.closes, rfl⟩ (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  exact pends.outlasts (writes := writes) other pair formed (closer_left wired model pends.closes ran) fun c unwritten _ => ((cells c).2 unwritten).1

/-- **Two completions that write run in either order**: the pair's effects lie apart (`Apart'`), and nothing else is asked of what the two write. -/
theorem closers_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (model : Model ctx o header payload type_ writes flows) (model' : Model ctx o' header' payload' type' writes' flows')
    (a : Pends ctx v x entry o s) (b : Pends ctx w x' entry' o' s) (pair : Pair v w o o') (untokened : s.queuedTokens[v]? = none) (untokened' : s.queuedTokens[w]? = none)
    (apart : Apart' (closerEffect o writes) (closerEffect o' writes')) {y : State} (ran : tally ctx v x entry s = .ok t) (ran' : tally ctx w x' entry' t = .ok y) :
    ∃ u, tally ctx w x' entry' s = .ok u ∧ tally ctx v x entry u = .ok y := by
  have formed := whole.mixed.placed.1
  have rested : ∀ {r r' : State} {k : UnitKey} {z : ScopeOccurrenceId} {e : ScopeOccurrence} {p : Occurrence} {h : Header} {l : ScopePayload} {i : String} {ws : List (String × Value)} {fs : List FlowId}, Whole ctx r → Model ctx p h l i ws fs →
      Pends ctx k z e p r → r.queuedTokens[k]? = none → tally ctx k z e r = .ok r' → Whole ctx r' ∧ Rested ctx.program r' := fun whole model pends bare ran =>
    have left := closer_left wired model pends.closes ran
    have whole' := closer_whole wired asked whole pends bare left.bound ran
    ⟨whole', whole'.mixed.placed.1, left.compact, left.quiet, left.running⟩
  -- A token under the other's key is none of those the one leaves.
  have bare : ∀ {r r' : State} {k l : UnitKey} {z : ScopeOccurrenceId} {e : ScopeOccurrence} {p : Occurrence} {h : Header} {q : ScopePayload} {i : String} {ws : List (String × Value)} {fs : List FlowId}, Model ctx p h q i ws fs →
      Closes ctx k z e p r → Unrelated k l → r.queuedTokens[l]? = none → tally ctx k z e r = .ok r' → r'.queuedTokens[l]? = none := fun {r r' k l z e p h q i ws fs} model closes unrelated none_ ran => by
    obtain ⟨_, _, cells⟩ := (closer_held wired model closes).located r ⟨closes, rfl⟩ (fun c _ => .refl c r) r' () (lift_ok.mpr ran)
    have same : r'.queuedTokens[l]? = r.queuedTokens[l]? := ((cells (.token l)).2 fun written => ?_).1
    · exact same.trans none_
    rcases written with mine | written
    · generalize at_ : Cell.token l = c at mine
      cases mine with
      | brim brim => cases brim with
        | rim rim => cases rim <;> cases at_
        | token index => exact (unrelated.2 index).2.2.1 (Cell.token.inj at_)
      | inner kept => cases kept <;> cases at_
      | _ => cases at_
    · cases written
  obtain ⟨wholeT, restT⟩ := rested whole model a untokened ran
  have atT := b |> a.survives wired model (pair := pair) (formed := wholeT.mixed.placed.1) (ran := ran)
  have atU : ∀ u, tally ctx w x' entry' s = .ok u → Whole ctx u ∧ Rested ctx.program u ∧ Pends ctx v x entry o u ∧ u.queuedTokens[v]? = none := fun u made =>
    have ⟨wholeU, restU⟩ := rested whole model' b untokened' made
    ⟨wholeU, restU, b.survives wired model' a pair.symm wholeU.mixed.placed.1 made, bare model' b.closes pair.symm.unrelated untokened made⟩
  obtain ⟨cells, cells'⟩ := closers_apart a.closes b.closes pair whole.called (free_of asked whole) a.unheld b.unheld apart
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (closer_held wired model a.closes) (closer_held wired model' b.closes) ⟨a.closes, rfl⟩ ⟨b.closes, rfl⟩
    ⟨atT.closes, atT.found.trans b.found.symm⟩ (fun u _ made => have at_ := (atU u (lift_ok.mp made)).2.2.1; ⟨at_.closes, at_.found.trans a.found.symm⟩) a.closes.rest restT (fun u _ made => (atU u (lift_ok.mp made)).2.1)
    (fun z _ made => (rested wholeT model' atT (bare model a.closes pair.unrelated untokened' ran) (lift_ok.mp made)).2)
    (fun u _ z _ made then_ => have ⟨wholeU, _, at_, none_⟩ := atU u (lift_ok.mp made); (rested wholeU model at_ none_ (lift_ok.mp then_)).2) cells cells'
  exact ⟨u, lift_ok.mp one, lift_ok.mp two⟩

end K5bClosers

#print axioms K5bClosers.closers_meet
