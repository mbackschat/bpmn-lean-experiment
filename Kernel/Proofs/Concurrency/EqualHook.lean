module

public import Kernel.Proofs.Concurrency.EqualPair
public import Kernel.Proofs.Concurrency.EqualLocal
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.Hooks
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call

/-! # Spike: the registered Activity entry is a local step -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State

/-! ## The keyed writers -/

theorem idleReport_other (reports : IdleReports) {issuer unit : UnitKey} (scopes : List ScopeOccurrenceId) (apart : issuer ≠ unit) :
    (idleReport reports issuer scopes)[unit]? = reports[unit]? := by
  simp only [idleReport_def, idleInsert]
  split <;> simp [Std.ExtTreeMap.getElem?_insert, apart]

theorem idleReport_congr {reports reports' : IdleReports} {issuer : UnitKey} (scopes : List ScopeOccurrenceId)
    (same : reports'[issuer]? = reports[issuer]?) :
    (idleReport reports' issuer scopes)[issuer]? = (idleReport reports issuer scopes)[issuer]? := by
  simp only [idleReport_def, idleInsert, Std.ExtTreeMap.getD_eq_getD_getElem?, same]
  split
  · exact same
  · simp

/-- The owners a writer of one scope occurrence's entry moves. -/
def Moved (old new : Option OccurrenceId) (owner : OccurrenceId) : Prop := old = some owner ∨ new = some owner

theorem owners_congr {index index' : OwnerIndex} (scope : ScopeOccurrenceId) (old new : Option OccurrenceId) {owner : OccurrenceId}
    (same : ∀ o, Moved old new o → index'[o]? = index[o]?) (moved : Moved old new owner) :
    (ownersPut (ownersDrop index' scope old) scope new)[owner]? = (ownersPut (ownersDrop index scope old) scope new)[owner]? := by
  have put : ∀ (i : OwnerIndex) a, ownersPut i scope (some a) = settled i a ((i.getD a ∅).insert scope ()) := fun i a => by
    simp only [ownersPut, insert_settled]
  have drop : ∀ (i : OwnerIndex) a, ownersDrop i scope (some a) = settled i a ((i.getD a ∅).erase scope) := fun i a => rfl
  have atOwner := same owner moved
  cases old with
  | none =>
    cases new with
    | none => rcases moved with h | h <;> cases h
    | some b =>
      have atB := same b (.inr rfl)
      simp only [put, ownersDrop, settled_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, atOwner, atB]
  | some a =>
    have atA := same a (.inl rfl)
    cases new with
    | none => simp only [ownersPut, drop, settled_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, atOwner, atA]
    | some b =>
      have atB := same b (.inr rfl)
      simp only [put, drop, settled_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, atOwner, atA, atB]

theorem owners_other (index : OwnerIndex) (scope : ScopeOccurrenceId) (old new : Option OccurrenceId) {owner : OccurrenceId}
    (unmoved : ¬ Moved old new owner) : (ownersPut (ownersDrop index scope old) scope new)[owner]? = index[owner]? := by
  have put : ∀ (i : OwnerIndex) a, ownersPut i scope (some a) = settled i a ((i.getD a ∅).insert scope ()) := fun i a => by
    simp only [ownersPut, insert_settled]
  have drop : ∀ (i : OwnerIndex) a, ownersDrop i scope (some a) = settled i a ((i.getD a ∅).erase scope) := fun i a => rfl
  have apart : ∀ a, a ≠ owner → ¬ compare a owner = .eq := fun a h same => h (Std.LawfulEqCmp.eq_of_compare same)
  cases old with
  | none =>
    cases new with
    | none => rfl
    | some b => simp only [put, ownersDrop, settled_getElem?, apart b fun h => unmoved (.inr (by rw [h])), ite_false]
  | some a =>
    cases new with
    | none => simp only [ownersPut, drop, settled_getElem?, apart a fun h => unmoved (.inl (by rw [h])), ite_false]
    | some b =>
      simp only [put, drop, settled_getElem?, apart a fun h => unmoved (.inl (by rw [h])),
        apart b fun h => unmoved (.inr (by rw [h])), ite_false]

theorem leftRecord_cell (left : LeftInstances) (names : List InstanceName) (name : InstanceName) :
    (leftRecord left names)[name]? = if name ∈ names then some () else left[name]? := by
  unfold leftRecord
  induction names generalizing left with
  | nil => simp
  | cons first rest ih =>
    simp only [List.foldl_cons, ih, Std.ExtTreeMap.getElem?_insert, List.mem_cons]
    by_cases a : name ∈ rest
    · simp [a]
    · by_cases b : first = name
      · subst b; simp [a]
      · have : ¬ name = first := fun h => b h.symm
        simp [a, b, this]

/-! ## Two state primitives -/

/-- The key `State.enterScope` enters under. -/
abbrev entered (element : ElementId) (parent : ScopeOccurrenceId) (s : State) : ScopeOccurrenceId :=
  parent.child element (.fresh s.issuing s.issueNext)

/-- What `State.enterScope` writes: the entry, its variables, its owner's index entry, its two issues and its reports. -/
inductive EnterWrites (element : ElementId) (parent : ScopeOccurrenceId) (occurrence : Option OccurrenceId) (s : State) : Cell → Prop where
  | running : EnterWrites element parent occurrence s .running
  | scope : EnterWrites element parent occurrence s (.scope (entered element parent s))
  | binding (name) : EnterWrites element parent occurrence s (.binding (entered element parent s) name)
  | bound : EnterWrites element parent occurrence s (.bound (entered element parent s))
  | issue : EnterWrites element parent occurrence s (.issued (.fresh s.issuing s.issueNext))
  | position : EnterWrites element parent occurrence s (.issued (.fresh s.issuing (s.issueNext + 1)))
  | idled : EnterWrites element parent occurrence s (.idled s.issuing)
  | owners {owner} : Moved (ownerIn s.scopeMap (entered element parent s)) occurrence owner →
      EnterWrites element parent occurrence s (.owners owner)
  | left {name} : name ∈ s.calledAt (entered element parent s) → EnterWrites element parent occurrence s (.left name)

theorem enterScope_local {Holds : State → Prop} (element : ElementId) (parent : ScopeOccurrenceId) (locals : List (String × Value))
    (occurrence : Option OccurrenceId) :
    Local Holds (fun s => .ok (s.enterScope element parent locals occurrence))
      fun s => ⟨EnterWrites element parent occurrence s, EnterWrites element parent occurrence s⟩ := by
  refine Local.write fun s s' _ _ agree => ?_
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨issuing, next, r3, r4, r5, r6, r7⟩ := run
  have at_ := agree _ .scope
  simp only [Cell.Agree] at at_
  have report := agree _ .idled
  simp only [Cell.Agree] at report
  have moved : ∀ o, Moved (ownerIn s.scopeMap (entered element parent s)) occurrence o → s'.owners[o]? = s.owners[o]? :=
    fun o h => agree _ (.owners h)
  have owner : ownerIn s'.scopeMap (entered element parent s) = ownerIn s.scopeMap (entered element parent s) := by
    simp only [ownerIn, at_]
  have called : s'.calledAt (entered element parent s) = s.calledAt (entered element parent s) := by
    simp only [State.calledAt, at_]
  rw [enterScope_eq, enterScope_eq]
  simp only [issuing, next]
  refine ⟨trivial, fun c => ?_⟩
  cases c
  case running =>
    exact ⟨fun _ => by simp [Cell.Agree, runningOf, issuing, r3, r4, r5, r6, r7], fun h => absurd .running h⟩
  case scope id =>
    by_cases same : entered element parent s = id
    · subst same; exact ⟨fun _ => by simp [Cell.Agree], fun h => absurd .scope h⟩
    · refine ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case binding id name =>
    by_cases same : entered element parent s = id
    · subst same; exact ⟨fun _ => by simp [Cell.Agree], fun h => absurd (.binding name) h⟩
    · refine ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case bound id =>
    by_cases same : entered element parent s = id
    · subst same; exact ⟨fun _ => by simp [Cell.Agree], fun h => absurd .bound h⟩
    · refine ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case issued issue =>
    by_cases one : Issue.fresh s.issuing s.issueNext = issue
    · subst one; exact ⟨fun _ => by simp only [Cell.Agree, Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ite_true], fun h => absurd .issue h⟩
    · by_cases two : Issue.fresh s.issuing (s.issueNext + 1) = issue
      · subst two; exact ⟨fun _ => by simp only [Cell.Agree, Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ite_true], fun h => absurd .position h⟩
      · refine ⟨fun h => (by cases h <;> contradiction), fun _ => ⟨?_, ?_⟩⟩ <;>
          simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, one, two]
  case idled unit =>
    by_cases same : s.issuing = unit
    · subst same
      exact ⟨fun _ => by simp only [Cell.Agree, at_]; exact idleReport_congr _ report, fun h => absurd .idled h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same),
        fun _ => ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  case owners owner' =>
    by_cases inside : Moved (ownerIn s.scopeMap (entered element parent s)) occurrence owner'
    · exact ⟨fun _ => by simp only [Cell.Agree, owner]; exact owners_congr _ _ _ moved inside, fun h => absurd (.owners inside) h⟩
    · exact ⟨fun h => (by cases h; contradiction),
        fun _ => ⟨owners_other _ _ _ _ inside, by simp only [Cell.Agree, owner]; exact owners_other _ _ _ _ inside⟩⟩
  case left name =>
    by_cases inside : name ∈ s.calledAt (entered element parent s)
    · exact ⟨fun _ => by simp only [Cell.Agree, called, leftRecord_cell, inside, ite_true], fun h => absurd (.left inside) h⟩
    · exact ⟨fun h => (by cases h; contradiction),
        fun _ => ⟨by simp only [Cell.Agree, leftRecord_cell, inside, ite_false],
          by simp only [Cell.Agree, called, leftRecord_cell, inside, ite_false]⟩⟩
  all_goals exact ⟨fun h => (nomatch h), fun _ => ⟨rfl, rfl⟩⟩

theorem filter_insert_same {κ β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m m' : TreeMap κ β compare} {p : κ → β → Bool}
    (k : κ) (v : β) (same : m'.filter p = m.filter p) : (m'.insert k v).filter p = (m.insert k v).filter p :=
  Std.ExtTreeMap.ext_getElem? fun x => by
    have at_ := congrArg (·[x]?) same
    simp only [Std.ExtTreeMap.getElem?_filter, Std.ExtTreeMap.getKey_eq] at at_ ⊢
    simp only [Std.ExtTreeMap.getElem?_insert]
    split
    · rfl
    · exact at_

theorem filter_insert_out {κ β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ β compare} {p : κ → β → Bool}
    (k : κ) (v : β) (out : p k v = false) (old : ∀ o, m[k]? = some o → p k o = false) : (m.insert k v).filter p = m.filter p :=
  Std.ExtTreeMap.ext_getElem? fun x => by
    simp only [Std.ExtTreeMap.getElem?_filter, Std.ExtTreeMap.getKey_eq, Std.ExtTreeMap.getElem?_insert]
    by_cases same : k = x
    · subst same
      cases found : m[k]? with
      | none => simp [out]
      | some o => simp [Option.filter, out, old o found]
    · simp [same]

/-- What holding an occurrence writes. -/
inductive HoldWrites (occurrence : OccurrenceId) (scope : ScopeOccurrenceId) (s : State) : Cell → Prop where
  | running : HoldWrites occurrence scope s .running
  | held : HoldWrites occurrence scope s (.held occurrence)
  | heldWhere {p} : (p occurrence { scope } = true ∨ ∃ old, s.slots.heldMap[occurrence]? = some old ∧ p occurrence old = true) →
      HoldWrites occurrence scope s (.heldWhere p)
  | idled : HoldWrites occurrence scope s (.idled s.issuing)

/-- What holding an occurrence reads: what it writes, and the chain that names its process instance. -/
inductive HoldReads (occurrence : Occurrence) (s : State) : Cell → Prop where
  | own {c} : HoldWrites occurrence.id occurrence.scope s c → HoldReads occurrence s c
  | seen {c} : Chain occurrence.scope c → HoldReads occurrence s c
  | instanceId : HoldReads occurrence s .instanceId

theorem hold_local {Holds : State → Prop} (occurrence : Occurrence) :
    Local Holds (fun s => .ok (s.hold occurrence, ())) fun s => ⟨HoldReads occurrence s, HoldWrites occurrence.id occurrence.scope s⟩ := by
  refine Local.write fun s s' _ _ agree => ?_
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨issuing, next, r3, r4, r5, r6, r7⟩ := run
  have at_ := agree _ (.own .held)
  simp only [Cell.Agree] at at_
  have report := agree _ (.own .idled)
  simp only [Cell.Agree] at report
  have key : s'.keyOf occurrence = s.keyOf occurrence := by
    simp only [State.keyOf, instanceOf_seen (fun c seen => agree c (.seen seen)) (agree _ .instanceId)]
  rw [Laws.Hooks.hold_eq, Laws.Hooks.hold_eq, putHeld_eq, putHeld_eq]
  simp only [issuing]
  refine ⟨trivial, fun c => ?_⟩
  cases c
  case running =>
    exact ⟨fun _ => by simp [Cell.Agree, runningOf, issuing, next, r3, r4, r5, r6, r7, key], fun h => absurd .running h⟩
  case held id =>
    by_cases same : occurrence.id = id
    · subst same; exact ⟨fun _ => by simp [Cell.Agree], fun h => absurd .held h⟩
    · refine ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case heldWhere p =>
    refine ⟨fun written => filter_insert_same _ _ (agree _ (.own written)), fun unwritten => ?_⟩
    have out : p occurrence.id { scope := occurrence.scope } = false := by
      cases h : p occurrence.id { scope := occurrence.scope } with
      | false => rfl
      | true => exact absurd (.heldWhere (.inl h)) unwritten
    have old : ∀ o, s.slots.heldMap[occurrence.id]? = some o → p occurrence.id o = false := fun o found => by
      cases h : p occurrence.id o with
      | false => rfl
      | true => exact absurd (.heldWhere (.inr ⟨o, found, h⟩)) unwritten
    exact ⟨filter_insert_out _ _ out old, filter_insert_out _ _ out fun o found => old o (at_ ▸ found)⟩
  case idled unit =>
    by_cases same : s.issuing = unit
    · subst same
      exact ⟨fun _ => by simp only [Cell.Agree, at_]; exact idleReport_congr _ report, fun h => absurd .idled h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same),
        fun _ => ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  all_goals exact ⟨fun h => (nomatch h), fun _ => ⟨rfl, rfl⟩⟩

/-! ## The hook -/

/-- What an evaluation from `scope` reads. -/
inductive EvalReads (scope : ScopeOccurrenceId) : Cell → Prop where
  | seen {c} : Seen scope c → EvalReads scope c
  | clock : EvalReads scope .clock

theorem evalContext_seen {program : Program} {scope : ScopeOccurrenceId} {s s' : State}
    (agree : ∀ c, EvalReads scope c → c.Agree s s') : s'.evalContext program scope = s.evalContext program scope := by
  have clock := agree _ .clock
  simp only [Cell.Agree] at clock
  simp only [State.evalContext, visible_seen fun c seen => agree c (.seen seen), clock]

end Kernel.Proofs.Concurrency.Equal
