module

public import Crosses
public import EqualLeave
import all Fired
import all Signalled
import all Wipes
import all Kernel.State
import all Kernel.State.Removal
import all Kernel.State.Items
import all Kernel.Step.Stale
import all Kernel.Step

/-! # Spike (K5b, repricing): the unit that cancels a host and removes the region it owns

An interrupting firing withdraws what waits; the host's own cancellation, a later signal of the same batch, removes its record and the scope
occurrence it owns with all that stands there. It is the signal that removes a region. -/

@[expose] public section

namespace K5bCancels

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bWaking K5bWipes K5bBegins K5bInterrupts K5bDisarms K5bFires K5bBreaks K5bFired
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} {item : OpenItem} {fired : Fired} {host : OccurrenceId} {e : ElementId} {element : ScopeOccurrenceId → ElementId}

/-! ## What it withdraws -/

def cancelArea (id : OccurrenceId) (s : State) : Area where
  own key := key.occurrence = id
  host := (· = id)
  region y := y ∈ s.owners.getD id ∅
  asks := (· = .owners id)
  plain _ same := by subst same; exact fun h => h

/-- What a state the cancellation runs in holds: the host with the one scope occurrence it owns, and within that what `s` holds. -/
structure Cancelable (ctx : Ctx) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s u : State) : Prop where
  alike : Alike ctx (cancelArea id s) s u
  record : u.occurrenceMap[id]? = some o
  owned : (u.ownedBy id).map (·.id) = [x]
  same : SameInside x s u

theorem weaken {Holds Fewer : State → Prop} {f : State → Except Failure (State × Unit)} {F : Foot} (runs : Runs Holds f F s) (at_ : Fewer s) (implies : ∀ u, Fewer u → Holds u) : Runs Fewer f F s :=
  runs.on at_ implies fun _ _ => rfl

theorem owned_entry (formed : WellFormed ctx.program u) (owned : (u.ownedBy id).map (·.id) = [x]) : ∃ entry, u.scopeMap[x]? = some entry ∧ entry.occurrence = some id := by
  rw [owned_ids formed] at owned
  have inside : x ∈ u.owners.getD id ∅ := Std.ExtTreeMap.mem_keys.mp (by rw [owned]; exact .head _)
  have at_ := (formed.owners.members _ _).mp inside
  unfold ownerIn at at_
  exact Option.bind_eq_some_iff.mp at_

theorem outside_host {program : Program} (formed : WellFormed program u) {entry : ScopeOccurrence} (found : u.scopeMap[x]? = some entry) (named : entry.occurrence = some id) : atOrBelow x id.scope = false := by
  have around := owned_parent formed found named
  cases inside_ : atOrBelow x id.scope with
  | false => rfl
  | true =>
    have long := (atOrBelow_suffix.mp inside_).length_le
    obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp around
    rw [segments] at long
    simp at long; omega

/-- The withdrawal leaves all but open items and the reservations that hung on the host. -/
theorem withdrawn_leaves (formed : WellFormed ctx.program u) (owned : (u.ownedBy id).map (·.id) = [x]) :
    (u.withdrawOccurrence id).scopeMap = u.scopeMap ∧ (u.withdrawOccurrence id).slots = u.slots ∧ (u.withdrawOccurrence id).queuedTokens = u.queuedTokens ∧
      (u.withdrawOccurrence id).issuing = u.issuing ∧ (u.withdrawOccurrence id).instanceId = u.instanceId ∧ (u.withdrawOccurrence id).owners = u.owners ∧
      (∀ (key : ItemKey), atOrBelow x key.occurrence.scope = true → (u.withdrawOccurrence id).openItems[key]? = none) ∧
      (∀ (i : OccurrenceId), i = id ∨ atOrBelow x i.scope = true → (u.withdrawOccurrence id).occurrenceMap[i]? = u.occurrenceMap[i]?) := by
  obtain ⟨entry, found, named⟩ := owned_entry formed owned
  have closedFormed : WellFormed ctx.program (u.closeOwnItems id) := closeOwnItems_wellFormed formed id
  have disarmed : WellFormed ctx.program ((u.closeOwnItems id).disarm id) := disarm_wellFormed closedFormed id
  have made : u.withdrawOccurrence id = ((u.closeOwnItems id).disarm id).withdrawInside x := by
    obtain ⟨e, listed, rfl⟩ := List.map_eq_singleton_iff.mp owned
    rw [withdrawOccurrence_def, listed]; rfl
  have records : (u.withdrawOccurrence id).occurrenceMap = ((u.closeOwnItems id).disarm id).occurrenceMap := by rw [made, withdrawInside_eq]
  refine ⟨by rw [made, withdrawInside_eq, disarm_def, closeOwnItems_def], by rw [made, withdrawInside_eq, disarm_def, closeOwnItems_def], by rw [made, withdrawInside_eq, disarm_def, closeOwnItems_def],
    by rw [made, withdrawInside_eq, disarm_def, closeOwnItems_def], by rw [made, withdrawInside_eq, disarm_def, closeOwnItems_def], by rw [made, withdrawInside_eq, disarm_def, closeOwnItems_def], fun key inside => ?_, fun i which => ?_⟩
  · have picks := withdrawInside_picks (ctx := ctx) x
    obtain ⟨_, _, _, _, cut⟩ := (picks.closes disarmed).made
    rw [made, show ((u.closeOwnItems id).disarm id).withdrawInside x = _ from cut]
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases stood : ((u.closeOwnItems id).disarm id).openItems[key]? with
    | none => rfl
    | some item =>
      have keyed := disarmed.distinct.items _ _ stood
      subst keyed
      have gone := (picks.mem disarmed item).mpr ⟨stood, inside⟩
      simp only [Option.filter]
      rw [ite_eq_right]
      simpa using ⟨item, gone, rfl⟩
  · rw [records]
    rcases disarm_record closedFormed.rangeKeyed closedFormed.attached id i with same | ⟨_, item, hung, waits⟩
    · rw [same, closeOwnItems_def]
    · have stood := hung.1
      have before : u.openItems[item.id]? = some item ∧ item.id.occurrence ≠ id := by
        rw [closeOwnItems_eq u id formed.distinct.items] at stood
        simp only [Std.ExtTreeMap.getElem?_filter'] at stood
        obtain ⟨at_, other⟩ := Option.filter_eq_some_iff.mp stood
        exact ⟨at_, by simpa using other⟩
      rcases which with rfl | inside
      · exact absurd waits before.2
      · have record : ∃ occurrence, u.occurrenceMap[item.id.occurrence]? = some occurrence := by
          obtain ⟨occurrence, stands, same, _⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, before.1⟩)
          obtain ⟨_, found⟩ := mem_occurrenceList.mp stands
          exact ⟨occurrence, by rw [← same, formed.distinct.occurrencesKeyed _ _ found]; exact found⟩
        have placed := K5bBreaks.hung_placed formed ⟨before.1, hung.2⟩ record
        rw [← waits, ← placed, outside_host formed found named] at inside; cases inside

/-! ## Its record goes -/

/-- What the host's record is known by. -/
inductive Gone (id : OccurrenceId) (o : Occurrence) (s : State) : Cell → Prop where
  | record : Gone id o s (.record id)
  | itemOrdinal : Gone id o s (.itemOrdinal id)
  | endRaised : Gone id o s (.endRaised id)
  | ref : Gone id o s (.ref (key s o))

inductive CancelWrites (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s : State) : Cell → Prop where
  | withdrawn {c} : WipeWrites (cancelArea id s) s c → CancelWrites id x o s c
  | gone {c} : Gone id o s c → CancelWrites id x o s c
  | leaves {c} : Leaves x s c → CancelWrites id x o s c

inductive CancelReads (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s : State) : Cell → Prop where
  | withdrawn {c} : WipeReads (cancelArea id s) s c → CancelReads id x o s c
  | gone {c} : Gone id o s c → CancelReads id x o s c
  | leaves {c} : LeaveReads x s c → CancelReads id x o s c

def cancelCells (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s : State) : Foot := ⟨CancelReads id x o s, CancelWrites id x o s⟩

theorem cancel_covers (c : Cell) (written : (cancelCells id x o s).writes c) (keyed : ¬ c.Scan) : (cancelCells id x o s).reads c := by
  cases written with
  | withdrawn written => exact .withdrawn (.own written keyed)
  | gone gone => exact .gone gone
  | leaves leaves => exact .leaves (.left leaves keyed)

/-- What names the host's record reads. -/
theorem named_same (around : Above x o.scope) {t u : State} (agree : ∀ c, (cancelCells id x o s).reads c → c.Agree t u) : key u o = key t o := by
  have same := instanceOf_seen (base := o.scope) (s := t) (s' := u) (fun c chain => by cases chain with | scope above => exact agree _ (.leaves (.above (List.IsSuffix.trans above around)))) (agree _ (.leaves .instanceId))
  exact key_congr same

theorem without_runs (around : Above x o.scope) (stands : t.occurrenceMap[id]? = some o) (issuing : t.issuing = s.issuing) (named : key t o = key s o) :
    Runs (fun u => u.occurrenceMap[id]? = some o) (fun u => .ok (u.withoutRecord id, ())) (cancelCells id x o s) t := by
  refine ⟨LocalAt.step cancel_covers fun u at_ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ (.withdrawn (.own .running fun h => h))
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  have keys := named_same around agree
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
      have w : (cancelCells id x o s).writes (.idled t.issuing) := issuing ▸ .withdrawn .idled
      refine .inl ⟨w, fun _ => ?_⟩
      simp only [Cell.Agree]; rw [run.1]
      exact idleReport_congr _ (agree _ (cancel_covers _ w fun h => h))
    · refine .inr ⟨idleReport_other _ _ own, ?_⟩
      simp only [Cell.Agree]; rw [run.1]; exact idleReport_other _ _ own
  case running => exact .inl ⟨.withdrawn .running, fun _ => by simp [Cell.Agree, runningOf, run]⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-! ## Its scope occurrence goes, and the cancellation is noted -/

/-- The host's own end, noted where it had begun: told to listeners unless its end was raised already (`marked`). -/
def noted (o : Occurrence) (marked : Bool) (u : State) : State := { u with draft := { u.draft with
  ended := u.draft.ended ++ ([o].filter (·.begun)).map fun o => (u.keyOf o, Terminal.cancelled)
  cancelled := u.draft.cancelled ++ ([o].filter (·.begun)).filter fun _ => !marked } }

theorem noted_runs (around : Above x o.scope) (marked : Bool) : Runs Any (fun u => .ok (noted o marked u, ())) (cancelCells id x o s) t := by
  refine ⟨LocalAt.step cancel_covers fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ (.withdrawn (.own .running fun h => h))
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  have keys := named_same around agree
  cases c
  case running => exact .inl ⟨.withdrawn .running, fun _ => by simp [Cell.Agree, runningOf, noted, run, keyOf_eq, keys]⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-! ## The whole of it -/

theorem cancel_eq (record : u.occurrenceMap[id]? = some o) (keyed : o.id = id) (formed : WellFormed ctx.program u) (owned : (u.ownedBy id).map (·.id) = [x]) (le : Issue → Issue → Bool) :
    u.cancelOccurrence le id = noted o (u.endRaised.contains id) (((u.withdrawOccurrence id).withoutRecord id).leaveScope le x) := by
  obtain ⟨scopes, _, _, _, _, owners, _, _⟩ := withdrawn_leaves formed owned
  have still : ((u.withdrawOccurrence id).withoutRecord id).ownedBy id = u.ownedBy id := by
    simp only [State.ownedBy, withoutRecord_eq, scopes, owners]
  obtain ⟨e, listed, rfl⟩ := List.map_eq_singleton_iff.mp owned
  have found : u.occurrence? id = some o := by simp [State.occurrence?, record, Option.filter, keyed]
  have shape : (u.withdrawOccurrence id).removeOccurrence le id = ((u.withdrawOccurrence id).withoutRecord id).leaveScope le e.id := by
    unfold State.removeOccurrence
    simp only [still, listed, List.mergeSort_singleton, List.foldl_cons, List.foldl_nil]
  unfold State.cancelOccurrence
  rw [found]
  simp only [shape]
  simp only [State.recordCancelled, noted, State.endRaised, keyed]
  cases begun : o.begun <;> simp [List.filter_cons, keyed, begun]

theorem withdrawn_formed (formed : WellFormed ctx.program u) (runless : u.slots.compensation.runMap = ∅) : WellFormed ctx.program (u.withdrawOccurrence id) :=
  have at_ : Alike ctx (cancelArea id u) u u := K5bBreaks.alike_self formed runless
  ((withdrawOccurrence_step (a := cancelArea id u) (host := id) ⟨rfl, fun _ => _root_.id, fun _ => _root_.id, rfl⟩ at_ (.refl u)).after at_).formed

/-- What stands when the record is gone still lets the scope occurrence go. -/
theorem Cancelable.clearable (at_ : Cancelable ctx id x o s s) (held : Cancelable ctx id x o s u) :
    Clearable x ((s.withdrawOccurrence id).withoutRecord id) ((u.withdrawOccurrence id).withoutRecord id) := by
  have after : WellFormed ctx.program (u.withdrawOccurrence id) := withdrawn_formed held.alike.formed held.alike.runless
  obtain ⟨scopes, slots, queued, _, _, _, items, records⟩ := withdrawn_leaves at_.alike.formed at_.owned
  obtain ⟨scopes', slots', queued', _, _, _, items', records'⟩ := withdrawn_leaves held.alike.formed held.owned
  obtain ⟨entry, found, _⟩ := owned_entry held.alike.formed held.owned
  have same := held.same
  refine ⟨withoutRecord_rangeKeyed after.rangeKeyed id, by rw [withoutRecord_eq]; exact after.tokensIn, by rw [withoutRecord_eq]; exact after.retainedIn,
    by rw [withoutRecord_eq]; dsimp only; rw [scopes', found]; rfl, ?_, by rw [withoutRecord_eq]; exact after.holders⟩
  simp only [withoutRecord_eq]
  constructor <;> dsimp only
  · intro y inside; rw [scopes, scopes']; exact same.scopes y inside
  · intro i inside
    simp only [Std.ExtTreeMap.getElem?_erase, records i (.inr inside), records' i (.inr inside), same.records i inside]
  · intro key inside; rw [items key inside, items' key inside]
  · intro unit token inside; rw [queued, queued']; exact same.tokens unit token inside
  · intro i inside; rw [slots, slots']; exact same.parked i inside
  · intro i inside; rw [slots, slots']; exact same.held i inside
  · intro key inside; rw [slots, slots']; exact same.runs key inside
  · intro issue record inside; rw [slots, slots']; exact same.retained issue record inside
  · intro i run inside; rw [slots, slots']; exact same.bodies i run inside

/-- **The cancellation is local**: it touches what it withdraws, its record, and what stands in the scope occurrence it owned. -/
theorem cancel_runs (at_ : Cancelable ctx id x o s s) (keyed : o.id = id) (around : Above x o.scope) (le : Issue → Issue → Bool) :
    Runs (Cancelable ctx id x o s) (fun u => .ok (u.cancelOccurrence le id, ())) (cancelCells id x o s) s := by
  have formed := at_.alike.formed
  obtain ⟨scopes, slots, queued, issuing, instance_, owners, items, records⟩ := withdrawn_leaves formed at_.owned
  have step := withdrawOccurrence_step (a := cancelArea id s) (host := id) ⟨rfl, fun _ => _root_.id, fun _ => _root_.id, rfl⟩ at_.alike (.refl s)
  have named : key (s.withdrawOccurrence id) o = key s o := by rw [key_in, key_in, scopes, instance_]
  have clearable := at_.clearable at_
  have leaves : ∀ c, Leaves x ((s.withdrawOccurrence id).withoutRecord id) c → Leaves x s c := fun c leaves => by
    have less := step.fewer
    have scopes2 : ((s.withdrawOccurrence id).withoutRecord id).scopeMap = s.scopeMap := by rw [withoutRecord_eq]; exact scopes
    have slots2 : ((s.withdrawOccurrence id).withoutRecord id).slots = s.slots := by rw [withoutRecord_eq]; exact slots
    cases leaves with
    | cleared clears =>
      refine .cleared (clears_fewer scopes2 slots2 (by rw [withoutRecord_eq]; exact queued) (by rw [withoutRecord_eq]; exact issuing) (by rw [withoutRecord_eq]; exact instance_)
        (fun key item found => less.items key item (by rw [withoutRecord_eq] at found; exact found)) (fun i r found => less.records i r ?_) clears)
      rw [withoutRecord_eq] at found
      simp only [Std.ExtTreeMap.getElem?_erase] at found
      split at found
      · cases found
      · exact found
    | scope => exact .scope
    | binding name => exact .binding name
    | bound => exact .bound
    | interrupted => exact .interrupted
    | calls => exact .calls
    | scopeOrdinal lies => exact .scopeOrdinal lies
    | occurrenceOrdinal lies => exact .occurrenceOrdinal lies
    | retained found lies => exact .retained (by rw [slots2] at found; exact found) lies
    | owners found named => exact .owners (by rw [scopes2] at found; exact found) named
    | left found named => exact .left (by rw [scopes2] at found; exact found) named
  have marks := runs_answer (Holds := Cancelable ctx id x o s) (t := s) (cancel_covers (id := id) (x := x) (o := o) (s := s)) (q := fun u => u.endRaised.contains id) fun u _ agree => by
    have := agree _ (.gone .endRaised)
    simp only [Cell.Agree] at this
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, this]
  refine (Runs.next (Then := Cancelable ctx id x o s) (g := fun marked => andThen (fun u => .ok (u.withdrawOccurrence id, ())) fun _ => andThen (fun u => .ok (u.withoutRecord id, ())) fun _ =>
    andThen (fun u => .ok (u.leaveScope le x, ())) fun _ u => .ok (noted o marked u, ())) cancel_covers marks at_ (fun t marked ran => ?_) fun u t _ held _ ran => by cases ran; exact held).on at_ (fun _ held => held) ?_
  · cases ran
    refine Runs.next (Then := fun u => u.occurrenceMap[id]? = some o ∧ Clearable x ((s.withdrawOccurrence id).withoutRecord id) (u.withoutRecord id)) cancel_covers
      ((weaken step.runs at_ fun u held => held.alike).widen (fun _ => .withdrawn) (fun _ => .withdrawn) cancel_covers) at_ (fun t _ ran => ?_)
      fun u t _ held _ ran => by cases ran; exact ⟨((withdrawn_leaves held.alike.formed held.owned).2.2.2.2.2.2.2 id (.inl rfl)).trans held.record, at_.clearable held⟩
    cases ran
    refine Runs.next (Then := Clearable x ((s.withdrawOccurrence id).withoutRecord id)) cancel_covers (weaken (without_runs around ((records id (.inl rfl)).trans at_.record) issuing named) ⟨(records id (.inl rfl)).trans at_.record, clearable⟩ fun u held => held.1)
      ⟨(records id (.inl rfl)).trans at_.record, clearable⟩ (fun t _ ran => ?_) fun u t _ held _ ran => by cases ran; exact held.2
    cases ran
    exact Runs.next (Then := Any) cancel_covers ⟨leaveScope_local clearable cancel_covers (fun c read => .leaves (by cases read with
      | left left_ keyed => exact .left (leaves _ left_) keyed
      | above above => exact .above above
      | instanceId => exact .instanceId)) fun c written => .leaves (leaves c written), fun _ _ _ _ failed => by cases failed⟩ clearable (fun t _ _ => noted_runs around _) fun _ _ _ _ _ _ => trivial
  · intro u held
    rw [cancel_eq held.record keyed held.alike.formed held.owned]; rfl

/-! ## What it does, told -/

/-- The cells of the host's end that no kind of write the effects tell of names yet (`Equal.Wrote`): its record, and what its scope occurrence
counts by. -/
inductive Departed (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s : State) : Cell → Prop where
  | gone {c} : Gone id o s c → Departed id x o s c
  | calls : Departed id x o s (.calls x)
  | scopeOrdinal {slot : ScopeSlot} : slot.parent = x → Departed id x o s (.scopeOrdinal slot)
  | occurrenceOrdinal {slot : ScopeSlot} : slot.parent = x → Departed id x o s (.occurrenceOrdinal slot)
  | left {entry : ScopeOccurrence} {name} : s.scopeMap[x]? = some entry → entry.calledInstance = some name → Departed id x o s (.left name)

/-- What is known of a host as its cancellation starts. -/
structure Ending (ctx : Ctx) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s : State) : Prop where
  cancelable : Cancelable ctx id x o s s
  keyed : o.id = id
  seized : Seized ctx s id
  interior : ∀ y ∈ s.owners.getD id ∅, ∀ entry, s.scopeMap[y]? = some entry → Interior ctx.program entry

theorem Ending.region (ending : Ending ctx id x o s) : x ∈ s.owners.getD id ∅ := by
  have owned := ending.cancelable.owned
  rw [owned_ids ending.cancelable.alike.formed] at owned
  exact Std.ExtTreeMap.mem_keys.mp (by rw [owned]; exact .head _)

theorem Ending.around (ending : Ending ctx id x o s) : Above x o.scope := by
  have formed := ending.cancelable.alike.formed
  obtain ⟨entry, found, named⟩ := owned_entry formed ending.cancelable.owned
  have at_ := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, ending.cancelable.record⟩)
  obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp (owned_parent formed found named)
  rw [← at_, ending.keyed]
  exact ⟨[_], by rw [segments]; rfl⟩

theorem Ending.wiping (ending : Ending ctx id x o s) : Wiping ctx v s (hostEffect ctx e id element s) (cancelArea id s) := by
  have formed := ending.cancelable.alike.formed
  have seized := ending.seized
  have parts : Parting ctx v s (hostEffect ctx e id element s) id := seized.parting formed ⟨_, rfl, rfl⟩ rfl rfl
  have ends : Unhosts (conditionReads ctx) ctx.program s (hostEffect ctx e id element s) id := by
    refine ⟨seized.record, ⟨_, .inl rfl, rfl⟩, fun key other found at_ => (seized.hung other ⟨by rw [formed.distinct.items _ _ found]; exact found, at_⟩).elim (fun ⟨_, used⟩ => .resumes used ⟨_, rfl, rfl⟩ (by rw [at_]; rfl)) fun riding => riding.spends at_ rfl,
      .inl ⟨rfl, fun key other found same => ?_⟩⟩
    have named := formed.distinct.items _ _ found
    subst named
    obtain ⟨_, used, free⟩ := seized.waits other found same
    exact .resumes used ⟨_, rfl, rfl⟩ (by rw [free]; exact same)
  refine ⟨fun key other found same => ?_, fun h same => same ▸ parts, fun y inside => breaking_drops inside (owned_stands formed inside) (ending.interior y inside), fun c same => same ▸ .unhosting ends .owners⟩
  have named := formed.distinct.items _ _ found
  subst named
  obtain ⟨addressed, used, free⟩ := seized.waits other found same
  exact ⟨⟨found, addressed, .resumes used ⟨_, rfl, rfl⟩ (by rw [free]; exact same), ⟨_, .inl rfl, by rw [show other.id.occurrence = id from same]⟩⟩, fun h at_ => by rw [free] at at_; cases at_⟩

/-- **The cancellation tells its cells**, all but those its host's end leaves by. -/
theorem Ending.tells (ending : Ending ctx id x o s) (issuing : s.issuing = v) :
    (∀ c, CancelWrites id x o s c → Departed id x o s c ∨ Wrote (conditionReads ctx) ctx.program v s (hostEffect ctx e id element s) c) ∧
      ∀ c, CancelReads id x o s c → Departed id x o s c ∨ Kernel.Proofs.Concurrency.Equal.Read (conditionReads ctx) ctx.program v s (hostEffect ctx e id element s) c := by
  have formed := ending.cancelable.alike.formed
  have wiping := ending.wiping (v := v) (e := e) (element := element)
  have told := wipe_told formed issuing wiping
  obtain ⟨reaches, ends⟩ := wiping.regions x ending.region
  have stands := owned_stands formed ending.region
  obtain ⟨entry, found, named⟩ := owned_entry formed ending.cancelable.owned
  have closing : Closing (conditionReads ctx) ctx.program s (hostEffect ctx e id element s) id x := by
    refine ⟨⟨rfl, ending.seized.record, ⟨_, .inl rfl, rfl⟩, ⟨entry, found, named⟩⟩, fun other stood hung => ?_, ends⟩
    cases at_ : other.attachedTo with
    | some h =>
      rw [at_] at hung
      cases (show h = id from hung)
      exact (ending.seized.hung other ⟨stood, at_⟩).elim (fun ⟨_, used⟩ => .resumes used ⟨_, rfl, rfl⟩ (by rw [at_]; rfl)) fun riding => riding.spends at_ rfl
    | none =>
      rw [at_] at hung
      obtain ⟨_, used, free⟩ := ending.seized.waits other stood hung
      exact .resumes used ⟨_, rfl, rfl⟩ (by rw [free]; exact hung)
  have own : ∀ {c}, c = .idled s.issuing ∨ c = .parkedBy s.issuing → Owns v c := fun which => by
    rcases which with rfl | rfl <;> rw [issuing]
    · exact .idled
    · exact .reported
  have leaves : ∀ c, Leaves x s c → Departed id x o s c ∨ (∃ c', Closed s id x c' ∧ c' = c) ∨ Owns v c ∨ (c ≠ .idled s.issuing ∧ c ≠ .parkedBy s.issuing ∧ Clears x s c) := fun c leaves => by
    cases leaves with
    | cleared clears =>
      by_cases idled : c = .idled s.issuing
      · exact .inr (.inr (.inl (own (.inl idled))))
      by_cases parked : c = .parkedBy s.issuing
      · exact .inr (.inr (.inl (own (.inr parked))))
      exact .inr (.inr (.inr ⟨idled, parked, clears⟩))
    | scope => exact .inr (.inl ⟨_, .scope, rfl⟩)
    | binding name => exact .inr (.inl ⟨_, .binding name, rfl⟩)
    | bound => exact .inr (.inl ⟨_, .bound, rfl⟩)
    | interrupted => exact .inr (.inl ⟨_, .interrupted, rfl⟩)
    | calls => exact .inl .calls
    | scopeOrdinal lies => exact .inl (.scopeOrdinal lies)
    | occurrenceOrdinal lies => exact .inl (.occurrenceOrdinal lies)
    | retained at_ lies => exact .inr (.inl ⟨_, .retained at_ lies, rfl⟩)
    | owners at_ owned => cases found.symm.trans at_; cases named.symm.trans owned; exact .inr (.inl ⟨_, .owners, rfl⟩)
    | left found called => exact .inl (.left found called)
  have wrote : ∀ c, Leaves x s c → Departed id x o s c ∨ Wrote (conditionReads ctx) ctx.program v s (hostEffect ctx e id element s) c := fun c left => by
    rcases leaves c left with gone | ⟨_, closed, rfl⟩ | own | ⟨idled, parked, clears⟩
    · exact .inl gone
    · exact .inr (.closing closing closed)
    · exact .inr (.own own)
    · exact .inr (.removed reaches ends idled parked clears)
  have reads : ∀ c, Leaves x s c → ¬ c.Scan → Departed id x o s c ∨ Kernel.Proofs.Concurrency.Equal.Read (conditionReads ctx) ctx.program v s (hostEffect ctx e id element s) c := fun c left keyed => by
    rcases leaves c left with gone | ⟨_, closed, rfl⟩ | own | ⟨idled, parked, clears⟩
    · exact .inl gone
    · exact .inr (.closing closing closed)
    · exact .inr (.own own)
    · exact .inr (.removing reaches ends keyed idled parked clears)
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · cases written with
    | withdrawn written => exact .inr (told.writes c written)
    | gone gone => exact .inl (.gone gone)
    | leaves left => exact wrote c left
  · cases read with
    | withdrawn read => exact .inr (told.reads c read)
    | gone gone => exact .inl (.gone gone)
    | leaves read =>
      cases read with
      | left left keyed => exact reads c left keyed
      | above above => exact .inr (.placed (place := ⟨x, element x⟩) (.inr ⟨x, ending.region, rfl⟩) stands (.scope above))
      | instanceId => exact .inr .instanceId

/-! ## The whole unit -/

/-- What the cancellation's unit starts from. `s` is the state its cells are named at. -/
structure CancelStart (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s u : State) : Prop where
  site : Site ctx v (.cancel id) u
  held : Cancelable ctx id x o s u

/-- What its body runs in. -/
structure CancelBody (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s u : State) : Prop where
  held : Cancelable ctx id x o s u
  issuing : u.issuing = v
  batches : Batched [] u

theorem CancelStart.body (start : CancelStart ctx v id x o s u) : CancelBody ctx v id x o (taken v s) (taken v u) := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have held := start.held
  have same := held.same
  exact ⟨⟨⟨taken_formed start.site, held.alike.runless, held.alike.items, held.alike.held⟩, held.record, held.owned,
    ⟨same.scopes, same.records, same.items, same.tokens, same.parked, same.held, same.runs, same.retained, same.bodies⟩⟩, rfl, ⟨run.2.2.2.1, run.2.2.1, run.2.2.2.2.1, run.2.2.2.2.2.1⟩⟩

theorem dispatch_cancel (record : u.occurrenceMap[id]? = some o) (keyed : o.id = id) :
    dispatchSignal Registry.hooks ctx (.cancel id) u = .ok (u.cancelOccurrence ctx.positionLe id) := by
  have found : u.occurrence? id = some o := by simp [State.occurrence?, record, Option.filter, keyed]
  simp [dispatchSignal, signalWork, SignalWork.perform, stale, gone, SignalWork.occurrences, found, Except.mapError]

theorem clear_batches (le : Issue → Issue → Bool) (t : State) : (t.clearInside le x).batchSignals = t.batchSignals ∧ (t.batchTokens = [] → (t.clearInside le x).batchTokens = []) ∧
    (t.clearInside le x).batchIntents = t.batchIntents ∧ (t.clearInside le x).writes = t.writes ∧ (t.clearInside le x).issuing = t.issuing := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) t x []
  rw [made]
  exact ⟨rfl, fun none_ => by dsimp only; rw [none_]; rfl, rfl, rfl, rfl⟩

theorem erased_batches (t : State) : (erased x t).batchSignals = t.batchSignals ∧ (erased x t).batchTokens = t.batchTokens ∧ (erased x t).batchIntents = t.batchIntents ∧ (erased x t).writes = t.writes ∧
    (erased x t).issuing = t.issuing := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem noted_batches (o : Occurrence) (marked : Bool) (t : State) : (noted o marked t).batchSignals = t.batchSignals ∧ (noted o marked t).batchTokens = t.batchTokens ∧ (noted o marked t).batchIntents = t.batchIntents ∧
    (noted o marked t).writes = t.writes ∧ (noted o marked t).issuing = t.issuing := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cancel_batches (held : CancelBody ctx v id x o s u) (keyed : o.id = id) : Batched [] (u.cancelOccurrence ctx.positionLe id) ∧ (u.cancelOccurrence ctx.positionLe id).issuing = v := by
  rw [cancel_eq held.held.record keyed held.held.alike.formed held.held.owned, leave_erased]
  have withdrawn : (u.withdrawOccurrence id).batchSignals = u.batchSignals ∧ (u.withdrawOccurrence id).batchTokens = u.batchTokens ∧ (u.withdrawOccurrence id).batchIntents = u.batchIntents ∧ (u.withdrawOccurrence id).writes = u.writes ∧
      (u.withdrawOccurrence id).issuing = u.issuing := by
    unfold State.withdrawOccurrence
    have quiet := quiet_fold (f := fun t (scope : ScopeOccurrence) => t.withdrawInside scope.id) (fun t _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (((u.closeOwnItems id).disarm id).ownedBy id) ((u.closeOwnItems id).disarm id)
    exact ⟨quiet.signals, quiet.tokens, quiet.intents, quiet.writes, quiet.issuing⟩
  have without : ∀ t : State, (t.withoutRecord id).batchSignals = t.batchSignals ∧ (t.withoutRecord id).batchTokens = t.batchTokens ∧ (t.withoutRecord id).batchIntents = t.batchIntents ∧ (t.withoutRecord id).writes = t.writes ∧
      (t.withoutRecord id).issuing = t.issuing := fun t => ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨signals, tokens, intents, writes, issuing⟩ := withdrawn
  obtain ⟨signals1, tokens1, intents1, writes1, issuing1⟩ := without (u.withdrawOccurrence id)
  generalize (u.withdrawOccurrence id).withoutRecord id = t at *
  obtain ⟨signals2, tokens2, intents2, writes2, issuing2⟩ := clear_batches (x := x) ctx.positionLe t
  generalize t.clearInside ctx.positionLe x = t2 at *
  obtain ⟨signals3, tokens3, intents3, writes3, issuing3⟩ := erased_batches (x := x) t2
  generalize erased x t2 = t3 at *
  obtain ⟨signals4, tokens4, intents4, writes4, issuing4⟩ := noted_batches o (u.endRaised.contains id) t3
  exact ⟨⟨signals4.trans (signals3.trans (signals2.trans (signals1.trans (signals.trans held.batches.signals)))), tokens4.trans (tokens3.trans (tokens2 (tokens1.trans (tokens.trans held.batches.tokens)))),
    intents4.trans (intents3.trans (intents2.trans (intents1.trans (intents.trans held.batches.intents)))), writes4.trans (writes3.trans (writes2.trans (writes1.trans (writes.trans held.batches.unwritten))))⟩,
    issuing4.trans (issuing3.trans (issuing2.trans (issuing1.trans (issuing.trans held.issuing))))⟩

theorem cancel_works (keyed : o.id = id) (s : State) : Works ctx v (.cancel id) (CancelBody ctx v id x o s) (fun _ => True) [] where
  leaves u t held ran := by
    rw [dispatch_cancel held.held.record keyed] at ran
    cases ran
    exact ⟨(cancel_batches held keyed).1, (cancel_batches held keyed).2, trivial⟩
  lone t left := by unfold absorb; rw [left.signals]; rfl
  journals _ _ _ _ _ _ := trivial
  ungrouped := ⟨fun _ _ _ inside => (by cases inside), fun _ => rfl⟩

/-- The cells the cancellation's unit touches. -/
def cancelUnit (v : UnitKey) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (s : State) : Foot := around v (cancelCells id x o (taken v s))

/-- **A host's queued cancellation, end to end**, the notices of what it removed included. -/
theorem cancel_held (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (keyed : o.id = id) (around : Above x o.scope) (start : CancelStart ctx v id x o s s) :
    Runs (CancelStart ctx v id x o s) (lift (act ctx v (.cancel id))) (cancelUnit v id x o s) s := by
  have at_ := start.body
  refine signal_unit wired unseeded cancel_covers (fun u start => ⟨start.site, start.body⟩) start ?_ (cancel_works keyed (taken v s))
  exact (cancel_runs at_.held keyed around ctx.positionLe).on at_ (fun _ held => held.held) fun u held => by
    unfold lift; rw [dispatch_cancel held.held.record keyed]; rfl

end K5bCancels
