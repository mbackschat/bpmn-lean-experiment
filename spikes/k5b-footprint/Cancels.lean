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

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bWaking K5bWipes K5bBegins K5bInterrupts K5bDisarms K5bFires
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence}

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

end K5bCancels
