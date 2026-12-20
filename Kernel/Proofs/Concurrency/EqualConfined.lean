module

public import Kernel.Proofs.Concurrency.EqualInside
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Slots

/-! # Spike: what an operation leaves of a scope occurrence its work lies outside of

One fact per State operation (`SameInside`), whichever unit runs it. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

variable {source source' : Option FlowSource}

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.State (atOrBelow below)

theorem outside_of {base x : ScopeOccurrenceId} (outside : ¬ Above x base) : atOrBelow base x = false := by
  cases inside : atOrBelow base x with
  | false => rfl
  | true => exact absurd (atOrBelow_suffix.mp inside) outside

/-- A change of none of the maps within a scope occurrence. -/
theorem SameInside.of {base : ScopeOccurrenceId} {s t : State} (scopes : t.scopeMap = s.scopeMap) (records : t.occurrenceMap = s.occurrenceMap)
    (items : t.openItems = s.openItems) (tokens : t.queuedTokens = s.queuedTokens) (slots : t.slots = s.slots) : SameInside base s t :=
  ⟨fun _ _ => by rw [scopes], fun _ _ => by rw [records], fun _ _ => by rw [items], fun _ _ _ => by rw [tokens], fun _ _ => by rw [slots], fun _ _ => by rw [slots],
    fun _ _ => by rw [slots], fun _ _ _ => by rw [slots], fun _ _ _ => by rw [slots]⟩

section Begin

variable {u : UnitKey} {f : FlowId} {d : ElementId} {σ base : ScopeOccurrenceId} {type_ : String}

theorem openedTask_maps (s : State) : (openedTask u f d σ type_ s).1.occurrenceMap = s.occurrenceMap.insert ⟨σ, d, .fresh u 0⟩ (begunTask u f d σ) ∧
    (openedTask u f d σ type_ s).1.queuedTokens = s.queuedTokens.erase u ∧ (openedTask u f d σ type_ s).1.batchTokens = s.batchTokens ∧
    (openedTask u f d σ type_ s).1.instanceId = s.instanceId ∧ (openedTask u f d σ type_ s).1.queuedSignals = s.queuedSignals := by
  simp [openedTask, beginOccurrence_eq, takeToken_eq]

/-- A token's begin leaves alone what every scope occurrence the token lies outside of holds. -/
theorem openedTask_confined {s : State} (queued : s.queuedTokens[u]? = some (.flow f σ source)) (outside : ¬ Above σ base) :
    SameInside base s (openedTask u f d σ type_ s).1 := by
  obtain ⟨scopes, _, _, _, items, _, _, _, _, _, _, slots, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  obtain ⟨records, tokens, _⟩ := openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  refine ⟨fun _ _ => by rw [scopes], fun id inside => ?_, fun _ _ => by rw [items], fun unit token inside => ?_, fun _ _ => by rw [slots], fun _ _ => by rw [slots],
    fun _ _ => by rw [slots], fun _ _ _ => by rw [slots], fun _ _ _ => by rw [slots]⟩
  · have other : (⟨σ, d, .fresh u 0⟩ : OccurrenceId) ≠ id := fun same => outside (atOrBelow_suffix.mp (by rw [← same] at inside; exact inside))
    rw [records]
    simp [Std.ExtTreeMap.getElem?_insert, other]
  · rw [tokens, Std.ExtTreeMap.getElem?_erase]
    by_cases same : u = unit
    · subst same
      simp only [Std.compare_self, ite_true, queued, Option.some.injEq]
      exact ⟨fun h => (nomatch h), fun h => absurd (atOrBelow_suffix.mp (by rw [← h, busyScope_flow] at inside; exact inside)) outside⟩
    · simp [same]

/-- Two states that hold the same within a scope occurrence do after the same begin. -/
theorem openedTask_inside {s s' : State} (same : SameInside base s s') :
    SameInside base (openedTask u f d σ type_ s).1 (openedTask u f d σ type_ s').1 := by
  obtain ⟨scopes, _, _, _, items, _, _, _, _, _, _, slots, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  obtain ⟨scopes', _, _, _, items', _, _, _, _, _, _, slots', _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s'
  obtain ⟨records, tokens, _⟩ := openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  obtain ⟨records', tokens', _⟩ := openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s'
  refine ⟨fun x h => by rw [scopes, scopes', same.scopes x h], fun id h => ?_, fun k h => by rw [items, items', same.items k h], fun unit token h => ?_,
    fun id h => by rw [slots, slots', same.parked id h], fun id h => by rw [slots, slots', same.held id h], fun k h => by rw [slots, slots', same.runs k h],
    fun k v h => by rw [slots, slots']; exact same.retained k v h, fun k v h => by rw [slots, slots']; exact same.bodies k v h⟩
  · rw [records, records', Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert, same.records id h]
  · rw [tokens, tokens', Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_erase]
    split
    · exact .rfl
    · exact same.tokens unit token h

end Begin

theorem openItem_confined {s : State} (kind : OpenKind) {occurrence : Occurrence} {base : ScopeOccurrenceId} (outside : ¬ Above occurrence.id.scope base) :
    SameInside base s (s.openItem kind occurrence) := by
  rw [openItem_eq, putItem_eq]
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun k inside => ?_, fun _ _ _ => .rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩
  have other : (⟨occurrence.id, .wait, .fresh s.issuing (s.issueNext + 1)⟩ : ItemKey) ≠ k := fun same =>
    outside (atOrBelow_suffix.mp (by rw [← same] at inside; exact inside))
  simp [Std.ExtTreeMap.getElem?_insert, other]

/-- A micro-step that queued no token and wrote no name ends with what it held. -/
theorem writeEnded_confined {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner base : ScopeOccurrenceId} {s : State}
    (tokens : s.batchTokens = []) : SameInside base s (writeEnded ctx unit cause element owner s) :=
  .of (by simp [writeEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [writeEnded, queueBatch_grouped_eq, journalDraft_eq])
    (by simp [writeEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [writeEnded, queueBatch_grouped_eq, journalDraft_eq, tokens])
    (by simp [writeEnded, queueBatch_grouped_eq, journalDraft_eq])

end Kernel.Proofs.Concurrency.Equal
