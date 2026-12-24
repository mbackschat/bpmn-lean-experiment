module

public import EqualClear
import all Kernel.State
import all Kernel.State.Tree
import all Kernel.State.Map
import all Kernel.State.Busy
import all Kernel.State.Slots
import all Kernel.State.Removal

/-! # Spike: leaving a scope occurrence is local

It clears the scope occurrence and erases it with what it holds itself. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State
open Kernel.State (atOrBelow below)

variable {le : Issue → Issue → Bool} {s : State} {base : ScopeOccurrenceId}

/-- The cells leaving `base` writes at `s`: those clearing it writes, and what `base` itself holds. -/
inductive Leaves (base : ScopeOccurrenceId) (s : State) : Cell → Prop where
  | cleared {c} : Clears base s c → Leaves base s c
  | scope : Leaves base s (.scope base)
  | binding (name) : Leaves base s (.binding base name)
  | bound : Leaves base s (.bound base)
  | interrupted : Leaves base s (.interrupted base)
  | calls : Leaves base s (.calls base)
  | scopeOrdinal {slot : ScopeSlot} : slot.parent = base → Leaves base s (.scopeOrdinal slot)
  | occurrenceOrdinal {slot : ScopeSlot} : slot.parent = base → Leaves base s (.occurrenceOrdinal slot)
  | retained {issue : Issue} {record : Compensable} : s.slots.compensation.retained[issue]? = some record → record.scope = base → Leaves base s (.retained issue)
  | owners {entry : ScopeOccurrence} {owner} : s.scopeMap[base]? = some entry → entry.occurrence = some owner → Leaves base s (.owners owner)
  | left {entry : ScopeOccurrence} {name} : s.scopeMap[base]? = some entry → entry.calledInstance = some name → Leaves base s (.left name)

/-- What it reads besides: the scope occurrences at and above it, which name what it journals. -/
inductive LeaveReads (base : ScopeOccurrenceId) (s : State) : Cell → Prop where
  | left {c} : Leaves base s c → ¬ c.Scan → LeaveReads base s c
  | above {x} : Above base x → LeaveReads base s (.scope x)
  | instanceId : LeaveReads base s .instanceId

/-- The scope occurrence erased, with what it holds itself. -/
def erased (base : ScopeOccurrenceId) (u : State) : State := { u with
  scopeMap := u.scopeMap.erase base
  owners := ownersDrop u.owners base (ownerIn u.scopeMap base)
  scopeOrdinals := u.scopeOrdinals.filter fun slot _ => slot.parent != base
  occurrenceOrdinals := u.occurrenceOrdinals.filter fun slot _ => slot.parent != base
  variables := u.variables.erase base
  interrupted := u.interrupted.erase base
  draft := { u.draft with frames := u.draft.frames ++ u.framesOf [base] }
  slots := { u.slots with
    compensation := u.slots.compensation.dropRetainedIn [base]
    instances := u.slots.instances.erase base }
  busyCount := busyUnmark u.busyCount ((u.scopeMap[base]?).toList.filterMap (·.parent))
  reachIn := reachUnmark u.reachIn ((u.scopeMap[base]?).toList.flatMap ScopeOccurrence.elementReach)
  reporting := u.reachReported (((u.scopeMap[base]?).toList.flatMap ScopeOccurrence.elementReach).map (·.1))
  idled := idleReport u.idled u.issuing ((u.scopeMap[base]?).toList.filterMap (·.parent))
  calledIn := countUnmark u.calledIn (u.calledAt base)
  leftInstances := leftRecord u.leftInstances (u.calledAt base) }

theorem leave_erased (u : State) : u.leaveScope le base = erased base (u.clearInside le base) := (leaveScope_eq (le := le) u base).1

/-- A state the erasure runs in: what the clearing left of `s`. -/
structure Emptied (base : ScopeOccurrenceId) (s u : State) : Prop where
  scope : u.scopeMap[base]? = s.scopeMap[base]?
  issuing : u.issuing = s.issuing
  records : RetainedIndexed u.slots.compensation
  retained : ∀ (issue : Issue) (record : Compensable), u.slots.compensation.retained[issue]? = some record → record.scope = base → s.slots.compensation.retained[issue]? = some record

theorem self_within : atOrBelow base base = true := by simp [State.atOrBelow]

theorem clear_emptied {t : State} (at_ : Clearable base s t) (issuing : t.issuing = s.issuing) : Emptied base s (t.clearInside le base) where
  scope := by
    rw [clearInside_scopeMap_keys, Std.ExtTreeMap.getElem?_filter', at_.same.scopes base self_within]
    have outside : below base.segments base.segments = false := by
      cases inside : below base.segments base.segments with
      | false => rfl
      | true => exact absurd ((RangeScopes.below_iff _ _).mp inside).2 (Nat.lt_irrefl _)
    cases s.scopeMap[base]? <;> simp [Option.filter, outside]
  issuing := by obtain ⟨_, made⟩ := clearInside_eq (le := le) t base []; rw [made]; exact issuing
  records := clearInside_retainedIn at_.records base []
  retained issue record found lies := by
    obtain ⟨_, made⟩ := clearInside_eq (le := le) t base []
    rw [made] at found
    exact (at_.same.retained issue record (lies ▸ self_within)).mp (dropRetainedIn_sub _ _ _ _ found)

theorem erase_local {F : Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (writes : ∀ c, Leaves base s c → F.writes c) {t : State} (at_ : Emptied base s t) :
    LocalAt (Emptied base s) (fun u => .ok (erased base u, ())) F t := by
  refine LocalAt.step covers fun u at' agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ (covers _ (writes _ (.cleared .running)) (fun h => h))
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have scopes : u.scopeMap[base]? = t.scopeMap[base]? := at'.scope.trans at_.scope.symm
  have frames : u.framesOf [base] = t.framesOf [base] := framesOf_congr (fun x inside => by cases List.mem_singleton.mp inside; exact scopes) fun x inside => by
    cases List.mem_singleton.mp inside
    exact frame_seen (fun name => agree _ (covers _ (writes _ (.binding name)) (fun h => h))) (agree _ (covers _ (writes _ .bound) (fun h => h)))
  unfold erased
  rw [show u.calledAt base = t.calledAt base by unfold State.calledAt; rw [scopes], show ownerIn u.scopeMap base = ownerIn t.scopeMap base by unfold ownerIn; rw [scopes], frames, scopes]
  cases c
  case running => exact .inl ⟨writes _ (.cleared .running), fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7]⟩
  case scope x =>
    by_cases same : base = x
    · subst same; exact .inl ⟨writes _ .scope, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case binding x name =>
    by_cases same : base = x
    · subst same; exact .inl ⟨writes _ (.binding name), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case bound x =>
    by_cases same : base = x
    · subst same; exact .inl ⟨writes _ .bound, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case interrupted x =>
    by_cases same : base = x
    · subst same; exact .inl ⟨writes _ .interrupted, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case calls x =>
    by_cases same : base = x
    · subst same; exact .inl ⟨writes _ .calls, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case scopeOrdinal slot =>
    refine (cut_cell (W := F.writes (.scopeOrdinal slot)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (covers _ w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    exact writes _ (.scopeOrdinal (by simpa using cut))
  case occurrenceOrdinal slot =>
    refine (cut_cell (W := F.writes (.occurrenceOrdinal slot)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (covers _ w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    exact writes _ (.occurrenceOrdinal (by simpa using cut))
  case retained issue =>
    simp only [Cell.Agree, dropRetainedIn_retained at_.records, dropRetainedIn_retained at'.records]
    refine (cut_cell (W := F.writes (.retained issue)) (fun _ => rfl) (fun v found cut => ?_) fun w => agree _ (covers _ w (fun h => h))).imp (fun h => ⟨h.1, fun _ => h.2⟩) fun h => h
    have lies : v.scope = base := by simpa using cut
    exact writes _ (.retained (found.elim (at_.retained _ _ · lies) (at'.retained _ _ · lies)) lies)
  case owners owner =>
    by_cases named : ownerIn t.scopeMap base = some owner
    · obtain ⟨entry, found, owned⟩ := Option.bind_eq_some_iff.mp (show (t.scopeMap[base]?).bind (·.occurrence) = some owner from named)
      have w := writes _ (.owners (at_.scope ▸ found) owned)
      exact .inl ⟨w, fun _ => ownersDrop_congr (agree _ (covers _ w (fun h => h)))⟩
    · exact .inr ⟨ownersDrop_other named, ownersDrop_other named⟩
  case left name =>
    have entry_ := fold_entry (k := name) (f := fun (left : LeftInstances) (name : InstanceName) => left.insert name ()) (touches := fun a => a = name)
      (fun m m' a same => by simp only [Std.ExtTreeMap.getElem?_insert, same]) (fun m a apart => by simp [Std.ExtTreeMap.getElem?_insert, apart]) (t.calledAt base)
    by_cases hit : name ∈ t.calledAt base
    · obtain ⟨entry, inside, named⟩ := List.mem_filterMap.mp hit
      have w := writes _ (.left (at_.scope ▸ Option.mem_toList.mp inside) named)
      exact .inl ⟨w, fun _ => (entry_ t.leftInstances u.leftInstances).1 (agree _ (covers _ w (fun h => h)))⟩
    · have apart : ∀ a ∈ t.calledAt base, ¬ a = name := fun a inside named => hit (named ▸ inside)
      exact .inr ⟨(entry_ t.leftInstances t.leftInstances).2 apart, (entry_ u.leftInstances u.leftInstances).2 apart⟩
  case idled unit =>
    by_cases own : t.issuing = unit
    · subst own
      have w : F.writes (.idled t.issuing) := writes _ (.cleared (by rw [at_.issuing]; exact .idled))
      refine .inl ⟨w, fun _ => ?_⟩
      simp only [Cell.Agree]
      rw [r1]
      exact idleReport_congr _ (agree _ (covers _ w (fun h => h)))
    · refine .inr ⟨idleReport_other _ _ own, ?_⟩
      simp only [Cell.Agree]
      rw [r1]
      exact idleReport_other _ _ own
  all_goals exact .inr ⟨rfl, rfl⟩

/-- **Leaving a scope occurrence is local**: it reads and writes what clearing it does, and what it holds itself. -/
theorem leaveScope_local (at_ : Clearable base s s) {F : Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (reads : ∀ c, LeaveReads base s c → F.reads c)
    (writes : ∀ c, Leaves base s c → F.writes c) : LocalAt (Clearable base s) (fun t => .ok (t.leaveScope le base, ())) F s := by
  have clears := (clear_local (le := le) (keep := []) at_).widen (G := F) (fun c read => reads c (by
      cases read with
      | cleared written keyed => exact .left (.cleared written) keyed
      | above above => exact .above above
      | instanceId => exact .instanceId)) (fun c written => writes c (.cleared written)) fun c written keyed => .inr (covers c written keyed)
  refine (LocalAt.next (Then := Emptied base s) (g := fun _ u => .ok (erased base u, ())) covers clears at_ (fun t _ ran => ?_) fun s' t _ at' agree ran => ?_).congr at_ fun u _ _ => ?_
  · cases ran; exact erase_local covers writes (clear_emptied at_ rfl)
  · cases ran
    have run := agree _ (reads _ (.left (.cleared .running) (fun h => h)))
    simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
    exact clear_emptied at' run.1
  · simp only [andThen, leave_erased]

end Kernel.Proofs.Concurrency.Equal

#print axioms Kernel.Proofs.Concurrency.Equal.leaveScope_local
