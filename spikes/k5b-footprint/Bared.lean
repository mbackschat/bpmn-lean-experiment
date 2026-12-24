module

public import Batches
import all Batches
import all Grid
import all Strangers
import all Removes
import all Cancels
import all Crosses
import all Fired
import all Taken
import all Signalled
import all Wipes
import all Breaks
import all Disarms
import all Mixed
import all Kernel.State
import all Kernel.State.Removal
import all Kernel.State.Items
import all Kernel.Step.Stale
import all Kernel.Step
import all Kernel.Laws.Step

/-! # Spike (K5b, second trial): the unit that cancels a host which owns no scope occurrence

A User Task, or a host still held for its InputSet, owns none, so its cancellation withdraws what waits and removes the record alone
(`Cancels` has the other, with the one scope occurrence a Sub-Process owns). -/

@[expose] public section

namespace K5bBared

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bWaking K5bWipes K5bBegins K5bInterrupts K5bDisarms K5bFires K5bBreaks K5bFired K5bCancels
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {id : OccurrenceId} {o : Occurrence} {e : ElementId} {element : ScopeOccurrenceId → ElementId}

/-- What a state the cancellation runs in holds: the host, which owns nothing, and what waits there as in `s`. -/
structure Bareable (ctx : Ctx) (id : OccurrenceId) (o : Occurrence) (s u : State) : Prop where
  alike : Alike ctx (cancelArea id s) s u
  record : u.occurrenceMap[id]? = some o
  owned : (u.ownedBy id).map (·.id) = []

theorem unowned (formed : WellFormed ctx.program u) (owned : (u.ownedBy id).map (·.id) = []) (y : ScopeOccurrenceId) : y ∉ u.owners.getD id ∅ := fun inside => by
  rw [owned_ids formed] at owned
  have := Std.ExtTreeMap.mem_keys.mpr inside
  rw [owned] at this; cases this

/-- The withdrawal leaves the scope occurrences and the host's record. -/
theorem withdrawn_leaves (formed : WellFormed ctx.program u) (owned : (u.ownedBy id).map (·.id) = []) :
    u.withdrawOccurrence id = (u.closeOwnItems id).disarm id ∧ (u.withdrawOccurrence id).occurrenceMap[id]? = u.occurrenceMap[id]? := by
  have made : u.withdrawOccurrence id = (u.closeOwnItems id).disarm id := by rw [withdrawOccurrence_def, List.map_eq_nil_iff.mp owned]; rfl
  refine ⟨made, ?_⟩
  have closed := closeOwnItems_wellFormed formed id
  rw [made]
  rcases disarm_record closed.rangeKeyed closed.attached id id with same | ⟨_, item, hung, waits⟩
  · rw [same, closeOwnItems_def]
  · have stood := hung.1
    rw [closeOwnItems_eq u id formed.distinct.items] at stood
    simp only [Std.ExtTreeMap.getElem?_filter'] at stood
    obtain ⟨_, other⟩ := Option.filter_eq_some_iff.mp stood
    exact absurd waits (by simpa using other)

/-! ## What it touches -/

inductive BareWrites (id : OccurrenceId) (o : Occurrence) (s : State) : Cell → Prop where
  | withdrawn {c} : WipeWrites (cancelArea id s) s c → BareWrites id o s c
  | gone {c} : Gone id o s c → BareWrites id o s c

inductive BareReads (id : OccurrenceId) (o : Occurrence) (s : State) : Cell → Prop where
  | withdrawn {c} : WipeReads (cancelArea id s) s c → BareReads id o s c
  | gone {c} : Gone id o s c → BareReads id o s c
  | above {y} : Above o.scope y → BareReads id o s (.scope y)
  | instanceId : BareReads id o s .instanceId

def bareCells (id : OccurrenceId) (o : Occurrence) (s : State) : Foot := ⟨BareReads id o s, BareWrites id o s⟩

theorem bare_covers (c : Cell) (written : (bareCells id o s).writes c) (keyed : ¬ c.Scan) : (bareCells id o s).reads c := by
  cases written with
  | withdrawn written => exact .withdrawn (.own written keyed)
  | gone gone => exact .gone gone

theorem named_same {t u : State} (agree : ∀ c, (bareCells id o s).reads c → c.Agree t u) : key u o = key t o :=
  key_congr (instanceOf_seen (base := o.scope) (s := t) (s' := u) (fun c chain => by cases chain with | scope above => exact agree _ (.above above)) (agree _ .instanceId))

theorem without_runs (stands : t.occurrenceMap[id]? = some o) (issuing : t.issuing = s.issuing) (named : key t o = key s o) :
    Runs (fun u => u.occurrenceMap[id]? = some o) (fun u => .ok (u.withoutRecord id, ())) (bareCells id o s) t := by
  refine ⟨LocalAt.step bare_covers fun u at_ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ (.withdrawn (.own .running fun h => h))
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  have keys := named_same agree
  have erases : ∀ u : State, u.occurrenceMap[id]? = some o → u.refsErase u.refs id = u.refs.erase (key u o) := fun u at_ => by simp [State.refsErase, at_, keyOf_eq]
  simp only [withoutRecord_eq, erases t stands, erases u at_, keys, stands, at_]
  cases c
  case record i =>
    by_cases same : id = i
    · subst same; exact .inl ⟨.gone .record, fun _ => by simp [Cell.Agree]⟩
    · exact .inr ⟨by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same], by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]⟩
  case itemOrdinal i =>
    by_cases same : id = i
    · subst same; exact .inl ⟨.gone .itemOrdinal, fun _ => by simp [Cell.Agree]⟩
    · exact .inr ⟨by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same], by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]⟩
  case endRaised i =>
    by_cases same : id = i
    · subst same; exact .inl ⟨.gone .endRaised, fun _ => by simp [Cell.Agree]⟩
    · exact .inr ⟨by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same], by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]⟩
  case ref ref =>
    by_cases same : key t o = ref
    · subst same; exact .inl ⟨named ▸ .gone .ref, fun _ => by simp [Cell.Agree]⟩
    · exact .inr ⟨by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same], by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]⟩
  case idled unit =>
    by_cases own : t.issuing = unit
    · subst own
      have w : (bareCells id o s).writes (.idled t.issuing) := issuing ▸ .withdrawn .idled
      refine .inl ⟨w, fun _ => ?_⟩
      simp only [Cell.Agree]; rw [run.1]
      exact idleReport_congr _ (agree _ (bare_covers _ w fun h => h))
    · refine .inr ⟨idleReport_other _ _ own, ?_⟩
      simp only [Cell.Agree]; rw [run.1]; exact idleReport_other _ _ own
  case running => exact .inl ⟨.withdrawn .running, fun _ => by simp [Cell.Agree, runningOf, run]⟩
  all_goals exact .inr ⟨rfl, rfl⟩

theorem noted_runs (marked : Bool) : Runs Any (fun u => .ok (noted o marked u, ())) (bareCells id o s) t := by
  refine ⟨LocalAt.step bare_covers fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ (.withdrawn (.own .running fun h => h))
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  have keys := named_same agree
  cases c
  case running => exact .inl ⟨.withdrawn .running, fun _ => by simp [Cell.Agree, runningOf, noted, run, keyOf_eq, keys]⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-! ## The whole of it -/

theorem cancel_eq (record : u.occurrenceMap[id]? = some o) (keyed : o.id = id) (formed : WellFormed ctx.program u) (owned : (u.ownedBy id).map (·.id) = []) (le : Issue → Issue → Bool) :
    u.cancelOccurrence le id = noted o (u.endRaised.contains id) ((u.withdrawOccurrence id).withoutRecord id) := by
  have made := (withdrawn_leaves formed owned).1
  have still : ((u.withdrawOccurrence id).withoutRecord id).ownedBy id = u.ownedBy id := by
    simp only [State.ownedBy, withoutRecord_eq, made, disarm_def, closeOwnItems_def]
  have found : u.occurrence? id = some o := by simp [State.occurrence?, record, Option.filter, keyed]
  have shape : (u.withdrawOccurrence id).removeOccurrence le id = (u.withdrawOccurrence id).withoutRecord id := by
    unfold State.removeOccurrence
    simp only [still, List.map_eq_nil_iff.mp owned, List.mergeSort_nil, List.foldl_nil]
  unfold State.cancelOccurrence
  rw [found]
  simp only [shape]
  simp only [State.recordCancelled, noted]
  cases begun : o.begun <;> simp [List.filter_cons, keyed, begun]

/-- **The cancellation is local**: it touches what it withdraws and its record. -/
theorem bare_runs (at_ : Bareable ctx id o s s) (keyed : o.id = id) (le : Issue → Issue → Bool) :
    Runs (Bareable ctx id o s) (fun u => .ok (u.cancelOccurrence le id, ())) (bareCells id o s) s := by
  have formed := at_.alike.formed
  have step := withdrawOccurrence_step (a := cancelArea id s) (host := id) ⟨rfl, fun _ => _root_.id, fun _ => _root_.id, rfl⟩ at_.alike (.refl s)
  have left : ∀ {u}, Bareable ctx id o s u → (u.withdrawOccurrence id).occurrenceMap[id]? = some o := fun held => (withdrawn_leaves held.alike.formed held.owned).2.trans held.record
  have named : key (s.withdrawOccurrence id) o = key s o := by rw [key_in, key_in, step.fewer.scopes, step.fewer.instance_]
  have marks := runs_answer (Holds := Bareable ctx id o s) (t := s) (bare_covers (id := id) (o := o) (s := s)) (q := fun u => u.endRaised.contains id) fun u _ agree => by
    have := agree _ (.gone .endRaised)
    simp only [Cell.Agree] at this
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, this]
  refine (Runs.next (Then := Bareable ctx id o s) (g := fun marked => andThen (fun u => .ok (u.withdrawOccurrence id, ())) fun _ => andThen (fun u => .ok (u.withoutRecord id, ())) fun _ u => .ok (noted o marked u, ()))
    bare_covers marks at_ (fun t marked ran => ?_) fun u t _ held _ ran => by cases ran; exact held).on at_ (fun _ held => held) ?_
  · cases ran
    refine Runs.next (Then := fun u => u.occurrenceMap[id]? = some o) bare_covers ((weaken step.runs at_ fun u held => held.alike).widen (fun _ => .withdrawn) (fun _ => .withdrawn) bare_covers) at_ (fun t _ ran => ?_)
      fun u t _ held _ ran => by cases ran; exact left held
    cases ran
    exact Runs.next (Then := Any) bare_covers (without_runs (left at_) step.fewer.issuing named) (left at_) (fun t _ _ => noted_runs _) fun _ _ _ _ _ _ => trivial
  · intro u held
    rw [cancel_eq held.record keyed held.alike.formed held.owned]; rfl

/-! ## The whole unit -/

/-- What the cancellation's unit starts from. `s` is the state its cells are named at. -/
structure BareStart (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (o : Occurrence) (s u : State) : Prop where
  site : Site ctx v (.cancel id) u
  held : Bareable ctx id o s u

structure BareBody (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (o : Occurrence) (s u : State) : Prop where
  held : Bareable ctx id o s u
  issuing : u.issuing = v
  batches : Batched [] u

theorem BareStart.body (start : BareStart ctx v id o s u) : BareBody ctx v id o (taken v s) (taken v u) := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have held := start.held
  exact ⟨⟨⟨taken_formed start.site, held.alike.runless, held.alike.items, held.alike.held⟩, held.record, held.owned⟩, rfl, ⟨run.2.2.2.1, run.2.2.1, run.2.2.2.2.1, run.2.2.2.2.2.1⟩⟩

theorem BareStart.self (at_ : BareStart ctx v id o s u) : BareStart ctx v id o u u :=
  ⟨at_.site, alike_self at_.held.alike.formed at_.held.alike.runless, at_.held.record, at_.held.owned⟩

theorem bare_batches (held : BareBody ctx v id o s u) (keyed : o.id = id) : Batched [] (u.cancelOccurrence ctx.positionLe id) ∧ (u.cancelOccurrence ctx.positionLe id).issuing = v := by
  rw [cancel_eq held.held.record keyed held.held.alike.formed held.held.owned, (withdrawn_leaves held.held.alike.formed held.held.owned).1]
  exact ⟨⟨held.batches.signals, held.batches.tokens, held.batches.intents, held.batches.unwritten⟩, held.issuing⟩

theorem bare_works (keyed : o.id = id) (s : State) : Works ctx v (.cancel id) (BareBody ctx v id o s) (fun _ => True) [] where
  leaves u t held ran := by
    rw [dispatch_cancel held.held.record keyed] at ran
    cases ran
    exact ⟨(bare_batches held keyed).1, (bare_batches held keyed).2, trivial⟩
  lone t left := by unfold absorb; rw [left.signals]; rfl
  journals _ _ _ _ _ _ := trivial
  ungrouped := ⟨fun _ _ _ inside => (by cases inside), fun _ => rfl⟩

def bareUnit (v : UnitKey) (id : OccurrenceId) (o : Occurrence) (s : State) : Foot := around v (bareCells id o (taken v s))

/-- **The queued cancellation of a host that owns nothing, end to end.** -/
theorem bare_held (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (keyed : o.id = id) (start : BareStart ctx v id o s s) :
    Runs (BareStart ctx v id o s) (lift (act ctx v (.cancel id))) (bareUnit v id o s) s := by
  have at_ := start.body
  refine signal_unit wired unseeded bare_covers (fun u start => ⟨start.site, start.body⟩) start ?_ (bare_works keyed (taken v s))
  exact (bare_runs at_.held keyed ctx.positionLe).on at_ (fun _ held => held.held) fun u held => by
    unfold lift; rw [dispatch_cancel held.held.record keyed]; rfl

/-! ## What it does, told -/

/-- What is known of a host that owns nothing as its cancellation starts. -/
structure Baring (ctx : Ctx) (id : OccurrenceId) (o : Occurrence) (s : State) : Prop where
  bareable : Bareable ctx id o s s
  keyed : o.id = id
  seized : Seized ctx s id

theorem Baring.wiping (baring : Baring ctx id o s) : Wiping ctx v s (hostEffect ctx e id element s) (cancelArea id s) := by
  have formed := baring.bareable.alike.formed
  have seized := baring.seized
  have none_ := unowned formed baring.bareable.owned
  have parts : Parting ctx v s (hostEffect ctx e id element s) id := seized.parting formed ⟨_, rfl, rfl⟩ rfl rfl
  have ends : Unhosts (conditionReads ctx) ctx.program s (hostEffect ctx e id element s) id := by
    refine ⟨seized.record, ⟨_, .inl rfl, rfl⟩, fun key other found at_ => (seized.hung other ⟨by rw [formed.distinct.items _ _ found]; exact found, at_⟩).elim (fun ⟨_, used⟩ => .resumes used ⟨_, rfl, rfl⟩ (by rw [at_]; rfl)) fun riding => riding.spends at_ rfl,
      .inl ⟨rfl, fun key other found same => ?_⟩⟩
    have named := formed.distinct.items _ _ found
    subst named
    obtain ⟨_, used, free⟩ := seized.waits other found same
    exact .resumes used ⟨_, rfl, rfl⟩ (by rw [free]; exact same)
  refine ⟨fun key other found same => ?_, fun h same => same ▸ parts, fun y inside => (none_ y inside).elim, fun c same => same ▸ .unhosting ends .owners⟩
  have named := formed.distinct.items _ _ found
  subst named
  obtain ⟨addressed, used, free⟩ := seized.waits other found same
  exact ⟨⟨found, addressed, .resumes used ⟨_, rfl, rfl⟩ (by rw [free]; exact same), ⟨_, .inl rfl, by rw [show other.id.occurrence = id from same]⟩⟩, fun h at_ => by rw [free] at at_; cases at_⟩

/-- **The unit tells its cells**, all but those the host's record leaves by. -/
theorem Baring.told (baring : Baring ctx id o s) (site : Site ctx v (.cancel id) s) :
    Told (conditionReads ctx) ctx.program v s (hostEffect ctx e id element s) (around v ⟨fun c => BareReads id o (taken v s) c ∧ ¬ Gone id o (taken v s) c, fun c => BareWrites id o (taken v s) c ∧ ¬ Gone id o (taken v s) c⟩) := by
  have at_ : Baring ctx id o (taken v s) := ⟨(BareStart.body ⟨site, baring.bareable⟩).held, baring.keyed, seized_taken baring.seized⟩
  have told := wipe_told at_.bareable.alike.formed rfl (at_.wiping (v := v) (e := e) (element := element))
  have seat := at_.bareable.alike.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, at_.bareable.record⟩)
  rw [at_.keyed] at seat
  refine around_told ⟨fun c written => ?_, fun c read => ?_⟩
  · rcases written with ⟨written, kept⟩
    cases written with
    | withdrawn written => exact told.writes c written
    | gone gone => exact absurd gone kept
  · rcases read with ⟨read, kept⟩
    cases read with
    | withdrawn read => exact told.reads c read
    | gone gone => exact absurd gone kept
    | above above => exact .placed (place := ⟨id.scope, e⟩) (.inl rfl) at_.seized.stands (.scope (by rw [seat]; exact above))
    | instanceId => exact .instanceId

/-! ## What it leaves -/

/-- The cancellation of a host that owns no scope occurrence leaves the counts compact. -/
theorem bare_compact {u : State} (rest : Compact u) (made : u.withdrawOccurrence id = (u.closeOwnItems id).disarm id) (marked : Bool) : Compact (noted o marked ((u.withdrawOccurrence id).withoutRecord id)) := by
  have own : Compact (u.closeOwnItems id) := by unfold State.closeOwnItems; compacts rest
  have disarmed : Compact ((u.closeOwnItems id).disarm id) := by unfold State.disarm; compacts own
  have gone := withoutRecord_compact (made ▸ disarmed : Compact (u.withdrawOccurrence id)) id
  exact ⟨gone.busyCount, gone.calledIn, gone.offerRounds, gone.tokensIn, gone.reachIn, gone.registry⟩

/-- And everything but its own items and record as it was. -/
theorem bare_shape {u : State} (made : u.withdrawOccurrence id = (u.closeOwnItems id).disarm id) (marked : Bool) :
    let left := noted o marked ((u.withdrawOccurrence id).withoutRecord id)
    left.scopeMap = u.scopeMap ∧ left.owners = u.owners ∧ left.instanceId = u.instanceId ∧ left.slots = u.slots ∧ left.queuedTokens = u.queuedTokens ∧ left.variables = u.variables ∧
      left.openItems = (u.withdrawOccurrence id).openItems ∧ left.occurrenceMap = (u.withdrawOccurrence id).occurrenceMap.erase id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [noted, withoutRecord_eq, made, disarm_def, closeOwnItems_def]

theorem bare_leaves (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (baring : Baring ctx id o s) (site : Site ctx v (.cancel id) s) (ran : act ctx v (.cancel id) s = .ok t) :
    K5bWipes.Fewer s { t with issuing := s.issuing } ∧ t.slots = s.slots ∧ t.queuedTokens = s.queuedTokens ∧ t.variables = s.variables ∧ Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  have start : BareStart ctx v id o s s := ⟨site, baring.bareable⟩
  obtain ⟨left, dispatched, batched, rfl⟩ := act_ended wired unseeded (bare_works baring.keyed (taken v s)) site start.body ran
  have body := start.body.held
  have formed := body.alike.formed
  rw [dispatch_cancel body.record baring.keyed, cancel_eq body.record baring.keyed formed body.owned] at dispatched
  have step := withdrawOccurrence_step (a := cancelArea id (taken v s)) (host := id) ⟨rfl, fun _ => _root_.id, fun _ => _root_.id, rfl⟩ body.alike (.refl (taken v s))
  have made := (withdrawn_leaves formed body.owned).1
  have rest := site.rest.compact
  have at_ : Compact (taken v s) := ⟨rest.busyCount, rest.calledIn, rest.offerRounds, rest.tokensIn, rest.reachIn, rest.registry⟩
  have compact : Compact left := by cases dispatched; exact bare_compact at_ made _
  obtain ⟨scopes, owners, instance_, items, records, slots, _⟩ := ended_same (v := v) (next := .cancel id) (s := left)
  have shape : left.scopeMap = s.scopeMap ∧ left.owners = s.owners ∧ left.instanceId = s.instanceId ∧ left.slots = s.slots ∧ left.queuedTokens = s.queuedTokens ∧ left.variables = s.variables ∧
      left.openItems = ((taken v s).withdrawOccurrence id).openItems ∧ left.occurrenceMap = ((taken v s).withdrawOccurrence id).occurrenceMap.erase id := by
    cases dispatched; exact bare_shape made _
  obtain ⟨scopes', owners', instance_', slots', tokens', variables', items', records'⟩ := shape
  refine ⟨⟨scopes.trans scopes', owners.trans owners', rfl, instance_.trans instance_', fun key item found => ?_, fun i r found => ?_, fun i entry found => ?_⟩, slots.trans slots', (ended_tokens batched.tokens).trans tokens',
    ?_, ended_compact compact, rfl, ended_running⟩
  · have found : (ended v (.cancel id) left).openItems[key]? = some item := found
    rw [items, items'] at found; exact step.fewer.items key item found
  · have found : (ended v (.cancel id) left).occurrenceMap[i]? = some r := found
    rw [records, records', Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact step.fewer.records i r found
  · have found : (ended v (.cancel id) left).slots.heldMap[i]? = some entry := found
    rw [slots, slots'] at found; exact found
  · rw [← variables']; simp [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq]

end K5bBared
