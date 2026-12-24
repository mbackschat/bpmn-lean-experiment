module

public import Raised
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Busy

/-! Scratch (K5b Q3, second half): what closes a set of open items or drops a set of held entries, once for every operation that does
(`closeItem`, `closeOwnItems`, `withdrawInside`, `withdrawHeld`), and a run of them over a list. -/

@[expose] public section

namespace K5bCuts

open Kernel Kernel.Proofs.Concurrency.Equal K5bOffered K5bBegins K5bInterrupts K5bRaised
open Kernel.Laws.State hiding ordered HangsOn

variable {s t u : State} {F : Kernel.Proofs.Concurrency.Equal.Footprint} {Holds : State → Prop}

/-- `op` closes the open items `gone` and changes nothing else a cell names. -/
structure Closes (op : State → State) (gone : State → List OpenItem) (u : State) : Prop where
  made : ∃ elements busyCount reachIn reporting, op u = { u with
    openItems := u.openItems.filter fun key _ => !(gone u).any (·.id == key)
    attached := (gone u).foldl (fun index item => itemsDrop index item.id item.attachedTo) u.attached
    elements, busyCount, reachIn, reporting
    idled := idleReport u.idled u.issuing ((gone u).flatMap OpenItem.busy) }
  stands : ∀ item ∈ gone u, u.openItems[item.id]? = some item

theorem withdrawInside_closes (ready : RangeKeyed u) (scope : ScopeOccurrenceId) : Closes (·.withdrawInside scope) (·.itemsInside scope) u where
  made := ⟨_, _, _, _, withdrawInside_eq u scope⟩
  stands item inside := by
    rw [itemsInside_eq ready] at inside
    exact (mem_itemList_keyed ready.items).mp (List.mem_filter.mp inside).1

theorem closeOwnItems_closes (keyed : KeyedBy u.openItems) (id : OccurrenceId) :
    Closes (·.closeOwnItems id) (fun u => (itemList u.openItems).filter (·.id.occurrence == id)) u where
  made := by
    refine ⟨(u.closeOwnItems id).elements, (u.closeOwnItems id).busyCount, (u.closeOwnItems id).reachIn, (u.closeOwnItems id).reporting, ?_⟩
    rw [openItems_cut_eq keyed, closeOwnItems_eq u id keyed]; rfl
  stands item inside := (mem_itemList_keyed keyed).mp (List.mem_filter.mp inside).1

theorem closeItem_closes (keyed : KeyedBy u.openItems) (id : ItemKey) : Closes (·.closeItem id) (fun u => (u.openItems[id]?).toList) u := by
  have own : ∀ item ∈ (u.openItems[id]?).toList, u.openItems[id]? = some item ∧ item.id = id := fun item inside => by
    have found := Option.mem_toList.mp inside
    exact ⟨found, keyed _ _ found⟩
  refine ⟨⟨u.closeItem id |>.elements, u.closeItem id |>.busyCount, u.closeItem id |>.reachIn, u.closeItem id |>.reporting, ?_⟩, fun item inside => (own item inside).2 ▸ (own item inside).1⟩
  have cut : u.openItems.erase id = u.openItems.filter fun key _ => !((u.openItems[id]?).toList).any (·.id == key) := Std.ExtTreeMap.ext_getElem? fun key => by
    rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
    cases found : u.openItems[id]? with
    | none =>
      by_cases same : id = key
      · subst same; simp [found]
      · cases at_ : u.openItems[key]? <;> simp [same, at_, Option.filter]
    | some item =>
      have := keyed _ _ found
      by_cases same : id = key
      · subst same; simp [found, this]
      · cases at_ : u.openItems[key]? <;> simp [same, at_, this, Option.filter]
  have index : itemsDrop u.attached id ((u.openItems[id]?).bind (·.attachedTo)) =
      ((u.openItems[id]?).toList).foldl (fun index item => itemsDrop index item.id item.attachedTo) u.attached := by
    cases found : u.openItems[id]? with
    | none => rfl
    | some item => rw [Option.toList_some, List.foldl_cons, List.foldl_nil, keyed _ _ found]; rfl
  rw [← cut, ← index]
  rfl

/-- **Closing a set of items is local**, whichever operation closes them, where the two states pick the same ones. -/
theorem closes_runs {op : State → State} {gone : State → List OpenItem} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (at_ : Holds t)
    (closes : ∀ u, Holds u → Closes op gone u) (seen : ∀ t', Holds t' → (∀ c, F.reads c → c.Agree t t') → gone t' = gone t)
    (running : F.reads .running) (idled : F.reads (.idled t.issuing) ∧ F.writes (.idled t.issuing))
    (told : ∀ item ∈ gone t, F.writes (.item item.id) ∧ (∀ p, p item = true → F.writes (.itemsWhere p)) ∧ ∀ host, item.attachedTo = some host → F.writes (.attached host)) :
    Runs Holds (fun u => .ok (op u, ())) F t := by
  refine ⟨LocalAt.step (w := fun u : State => (op u, ())) covers fun t' at' agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨issuing, -⟩ := run
  have same := seen t' at' agree
  obtain ⟨⟨e, b, r, p, one⟩, stands⟩ := closes t at_
  obtain ⟨⟨e', b', r', p', two⟩, stands'⟩ := closes t' at'
  dsimp only
  rw [one, two, same]
  rw [same] at stands'
  generalize gone t = away at told stands stands' ⊢
  cases c
  case item key =>
    simp only [Cell.Agree, Std.ExtTreeMap.getElem?_filter']
    cases hit : away.any (·.id == key) with
    | true =>
      obtain ⟨item, inside, named⟩ := List.any_eq_true.mp hit
      obtain rfl := eq_of_beq named
      exact .inl ⟨(told item inside).1, fun _ => by rw [stands item inside, stands' item inside]⟩
    | false => exact .inr ⟨by cases t.openItems[key]? <;> rfl, by cases t'.openItems[key]? <;> rfl⟩
  case itemsWhere q =>
    simp only [Cell.Agree]
    by_cases hit : ∃ item ∈ away, q item = true
    · obtain ⟨item, inside, picked⟩ := hit
      exact .inl ⟨(told item inside).2.1 q picked, fun scan => by rw [filter_comm t'.openItems, filter_comm t.openItems, scan trivial]⟩
    · have kept : ∀ (u : State), (∀ item ∈ away, u.openItems[item.id]? = some item) → ∀ (key : ItemKey) (item : OpenItem), u.openItems[key]? = some item → q item = true →
          (!away.any (·.id == key)) = true := fun u stands key item found picked => by
        cases gone : away.any (·.id == key) with
        | false => rfl
        | true =>
          obtain ⟨other, inside, named⟩ := List.any_eq_true.mp gone
          obtain rfl := eq_of_beq named
          obtain rfl := Option.some.inj ((stands other inside).symm.trans found)
          exact absurd ⟨_, inside, picked⟩ hit
      exact .inr ⟨filter_whole (kept t stands), filter_whole (kept t' stands')⟩
  case attached host =>
    have entry_ := fold_entry (k := host) (f := fun (index : ItemIndex OccurrenceId) (item : OpenItem) => itemsDrop index item.id item.attachedTo)
      (touches := fun item => item.attachedTo = some host) (fun _ _ _ same => itemsDrop_congr same) (fun _ _ apart => itemsDrop_other apart) away
    by_cases hit : ∃ item ∈ away, item.attachedTo = some host
    · obtain ⟨item, inside, named⟩ := hit
      have w := (told item inside).2.2 host named
      exact .inl ⟨w, fun _ => (entry_ t.attached t'.attached).1 (agree _ (covers _ w fun h => h))⟩
    · have apart : ∀ item ∈ away, ¬ item.attachedTo = some host := fun item inside named => hit ⟨item, inside, named⟩
      exact .inr ⟨(entry_ t.attached t.attached).2 apart, (entry_ t'.attached t'.attached).2 apart⟩
  case idled unit =>
    by_cases own : t.issuing = unit
    · subst own
      refine .inl ⟨idled.2, fun _ => ?_⟩
      simp only [Cell.Agree]
      rw [issuing]
      exact idleReport_congr _ (agree _ idled.1)
    · exact .inr ⟨idleReport_other _ _ own, by simp only [Cell.Agree]; rw [issuing]; exact idleReport_other _ _ own⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-- A run whose premise the agreeing state owes only where it agrees. -/
theorem runs_where {α : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)} (runs : Runs Then f F t)
    (owes : ∀ t', Holds t' → (∀ c, F.reads c → c.Agree t t') → Then t') : Runs Holds f F t :=
  ⟨fun t' held agree => runs.located t' (owes t' held agree) agree, fun t' held agree => runs.fails t' (owes t' held agree) agree⟩

/-- A run of operations over a list, each local from every state the run may be in. `Own` is what the run knows of its own state. -/
theorem fold_runs {β : Type} {op : β → State → State} {Own : State → Prop} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) :
    ∀ {l : List β} {t : State}, Own t → Holds t → (∀ b ∈ l, ∀ u, Own u → Own (op b u)) → (∀ b ∈ l, ∀ u, Holds u → Holds (op b u)) →
      (∀ b ∈ l, ∀ u, Own u → Holds u → Runs Holds (fun u => .ok (op b u, ())) F u) → Runs Holds (fun u => .ok (l.foldl (fun u b => op b u) u, ())) F t
  | [], _, _, _, _, _, _ => runs_answer covers (q := fun _ => ()) fun _ _ _ => rfl
  | b :: rest, t, own, at_, owns, keeps, each => by
    refine (Runs.next (Then := Holds) (g := fun _ u => .ok (rest.foldl (fun u b => op b u) u, ())) covers (each b (.head _) t own at_) at_ (fun u _ ran => ?_) fun t' u _ held _ ran => ?_).map id fun u => ?_
    · cases ran
      exact fold_runs covers (owns b (.head _) t own) (keeps b (.head _) t at_) (fun b inside => owns b (.tail _ inside)) (fun b inside => keeps b (.tail _ inside)) fun b inside => each b (.tail _ inside)
    · cases ran; exact keeps b (.head _) t' held
    · rfl

end K5bCuts

#print axioms K5bCuts.closes_runs
#print axioms K5bCuts.fold_runs
