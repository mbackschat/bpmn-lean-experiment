module

public import Kernel.Laws.State.CalledKept

/-! # Laws of the kernel state: the token index

`State.tokensIn` holds under each scope occurrence the keys of exactly the queued tokens that keep it busy
(`TokensIndexed`, DC21, DC29). Its writers are the State layer's queue writers and the commit, so the law is kept once
per writer, from the index-level laws of `Kernel.Laws.State.TokenIndex`: `queueBatch` and `takeToken` move it by the
token they queue or take, `clearInside` takes the scope occurrences it clears (`tokensTake`), and a writer of neither
the queue nor the index leaves both alone (`Narrows.tokensIn`). The readers of a scope occurrence's tokens read the
index as the content it summarizes (`tokensOf_mem`, `tokensBusy_eq`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

theorem queueBatch_tokensIn {s : State} (indexed : TokensIndexed s) (unit : UnitKey) (grouped : Nat → Option UnitKey) :
    TokensIndexed (s.queueBatch unit grouped) := by
  rw [queueBatch_grouped_eq]
  refine TokensIndexedBy.queue _ _ _ indexed (fun _ _ => rfl) ?_
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

theorem takeToken_tokensIn {s : State} (indexed : TokensIndexed s) (unit : UnitKey) : TokensIndexed (s.takeToken unit) := by
  rw [takeToken_eq]
  exact indexed.take unit

/-! ## The queues' keys and their multiplicity (K0.14)

`State.queueBatch` keys its batches under the running unit, which `Step.conclude` journalled first, so it keeps the
queues' keys (`QueuesKeyed`); at keys the queues do not hold, which `QueuesKeyed.absent` gives for a unit the closure
had not run, each queue grows by exactly its batch. -/

/-- A batch entry's index is below the batch's length. -/
private theorem index_lt {α : Type} {l : List α} {entry : α × Nat} (inside : entry ∈ l.zipIdx) : entry.2 < l.length :=
  (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp inside)).1

/-- `State.queueBatch` under a unit that holds a transition, or the seed's, with group roots that are no unit's signal
step (`Step.groupKey?`), keeps the queues' keys. -/
theorem queueBatch_queuesKeyed {s : State} (keyed : QueuesKeyed s) {unit : UnitKey} {grouped : Nat → Option UnitKey}
    (journalled : Journalled s unit)
    (roots : ∀ index root, grouped index = some root → ∀ (other : UnitKey) step, root ≠ other.signalUnit step) :
    QueuesKeyed (s.queueBatch unit grouped) := by
  rw [queueBatch_grouped_eq]
  refine ⟨fun other index inside => ?_, fun other index inside => ?_, fun other inside => ?_⟩
  · rcases (mem_foldl_insert_key unit.tokenUnit _ _ _).mp inside with old | ⟨entry, -, same⟩
    · exact keyed.1 other index old
    · exact (UnitKey.tokenUnit_inj.mp same).1 ▸ journalled
  · rcases (mem_foldl_insert_key (fun index => (grouped index).getD (unit.signalUnit index)) _ _ _).mp inside with
      old | ⟨entry, -, same⟩
    · exact keyed.2.1 other index old
    · cases found : grouped entry.2 with
      | none =>
        rw [found, Option.getD_none] at same
        exact (UnitKey.signalUnit_inj.mp same).1 ▸ journalled
      | some root =>
        rw [found, Option.getD_some] at same
        exact absurd same.symm (roots _ root found other index)
  · dsimp only at inside
    split at inside
    · exact keyed.2.2 other inside
    · rcases Std.ExtTreeMap.mem_insert.mp inside with same | old
      · exact (Std.LawfulEqOrd.eq_of_compare same) ▸ journalled
      · exact keyed.2.2 other old

/-- Taking a token keeps the queues' keys. -/
theorem takeToken_queuesKeyed {s : State} (keyed : QueuesKeyed s) (unit : UnitKey) : QueuesKeyed (s.takeToken unit) := by
  rw [takeToken_eq]
  exact keyed.kept (fun _ inside => Std.ExtTreeMap.mem_of_mem_erase inside) (fun _ => id) (fun _ => id) fun _ => id

/-- **Multiplicity of the token queue** (K0.14): `State.queueBatch` under a unit with no queued token grows the queue
by exactly its batch. -/
theorem queueBatch_tokens_size {s : State} {unit : UnitKey} (grouped : Nat → Option UnitKey)
    (fresh : ∀ index, unit.tokenUnit index ∉ s.queuedTokens) :
    (s.queueBatch unit grouped).queuedTokens.size = s.queuedTokens.size + s.batchTokens.length := by
  rw [queueBatch_grouped_eq]
  dsimp only
  rw [foldl_insert_size unit.tokenUnit _ _ (fun entry _ => fresh entry.2)
    (fun _ _ _ _ same => (UnitKey.tokenUnit_inj.mp same).2) (by rw [List.zipIdx_map_snd]; exact List.nodup_range'),
    List.length_zipIdx]

/-- **Multiplicity of the signal queue** (K0.14): `State.queueBatch` grows the signal queue by exactly its batch when
each signal's key, its group root or the unit's signal step, is absent from the queue and no two of the batch's keys
meet. -/
theorem queueBatch_signals_size {s : State} {unit : UnitKey} {grouped : Nat → Option UnitKey}
    (fresh : ∀ index < s.batchSignals.length, (grouped index).getD (unit.signalUnit index) ∉ s.queuedSignals)
    (apart : ∀ i < s.batchSignals.length, ∀ j < s.batchSignals.length,
      (grouped i).getD (unit.signalUnit i) = (grouped j).getD (unit.signalUnit j) → i = j) :
    (s.queueBatch unit grouped).queuedSignals.size = s.queuedSignals.size + s.batchSignals.length := by
  rw [queueBatch_grouped_eq]
  dsimp only
  rw [foldl_insert_size (fun index => (grouped index).getD (unit.signalUnit index)) _ _
    (fun _ inside => fresh _ (index_lt inside)) (fun _ inA _ inB same => apart _ (index_lt inA) _ (index_lt inB) same)
    (by rw [List.zipIdx_map_snd]; exact List.nodup_range'), List.length_zipIdx]

/-- **Multiplicity of the signal queue**, ungrouped: a batch keyed under a unit with no queued signal grows the queue
by exactly its batch. -/
theorem queueBatch_signals_size_unit {s : State} {unit : UnitKey}
    (fresh : ∀ index, unit.signalUnit index ∉ s.queuedSignals) :
    (s.queueBatch unit).queuedSignals.size = s.queuedSignals.size + s.batchSignals.length :=
  queueBatch_signals_size (fun index _ => fresh index) fun _ _ _ _ same => (UnitKey.signalUnit_inj.mp same).2

/-- **Multiplicity of the outboxes** (K0.14): a unit with no outbox gains one when its micro-step made an intent. -/
theorem queueBatch_outboxes_size {s : State} {unit : UnitKey} (grouped : Nat → Option UnitKey) (fresh : unit ∉ s.outboxes) :
    (s.queueBatch unit grouped).outboxes.size = s.outboxes.size + if s.batchIntents.isEmpty then 0 else 1 := by
  rw [queueBatch_grouped_eq]
  dsimp only
  split
  · rfl
  · rw [Std.ExtTreeMap.size_insert, ite_eq_right fun found => absurd (Std.ExtTreeMap.mem_iff_contains.mpr found) fresh]

/-- **The queues' keys give the multiplicity** (K0.14): under a unit the closure has not run, other than the seed's,
`State.queueBatch` of an ungrouped batch grows the token queue, the signal queue and the outboxes by exactly what the
micro-step queued. -/
theorem queueBatch_grows {s : State} (keyed : QueuesKeyed s) {unit : UnitKey}
    (unrun : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed) :
    (s.queueBatch unit).queuedTokens.size = s.queuedTokens.size + s.batchTokens.length ∧
      (s.queueBatch unit).queuedSignals.size = s.queuedSignals.size + s.batchSignals.length ∧
      (s.queueBatch unit).outboxes.size = s.outboxes.size + if s.batchIntents.isEmpty then 0 else 1 :=
  have absent := keyed.absent unrun unseeded
  ⟨queueBatch_tokens_size _ absent.1, queueBatch_signals_size_unit absent.2.1, queueBatch_outboxes_size _ absent.2.2⟩

/-! ## The readers of one scope occurrence's tokens -/

/-- `State.tokensOf` holds, as a set, the tokens of `State.allTokens` that keep `scope` busy (`Feature.Flow.positions`). -/
theorem tokensOf_mem {s : State} (indexed : TokensIndexed s) (scope : ScopeOccurrenceId) (token : Token) :
    token ∈ s.tokensOf scope ↔ token ∈ s.allTokens ∧ token.busyScope = scope := by
  rw [tokensOf_eq, allTokens_eq]
  simp only [allQueuedTokens, List.mem_append, List.mem_filterMap, mem_keys_getD, List.mem_filter,
    List.mem_map, beq_iff_eq, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Prod.exists, exists_eq_right]
  constructor
  · rintro (⟨unit, inside, at'⟩ | ⟨batch, rfl⟩)
    · obtain ⟨other, at'', busy⟩ := (indexed scope unit).mp inside
      rw [at'] at at''
      cases at''
      exact ⟨.inl ⟨unit, at'⟩, busy⟩
    · exact ⟨.inr batch, rfl⟩
  · rintro ⟨⟨unit, at'⟩ | batch, rfl⟩
    · exact .inl ⟨unit, (indexed _ unit).mpr ⟨token, at', rfl⟩, at'⟩
    · exact .inr ⟨batch, rfl⟩

/-- `State.tokensBusy` answers whether a token of `State.allTokens` keeps `scope` busy
(`Feature.Propagation.busyCalledRoot`). -/
theorem tokensBusy_eq {s : State} (indexed : TokensIndexed s) (scope : ScopeOccurrenceId) :
    s.tokensBusy scope = s.allTokens.any (·.busyScope == scope) := by
  rw [Bool.eq_iff_iff, tokensBusy_def, allTokens_eq]
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq, allQueuedTokens,
    List.mem_append, List.mem_map, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Prod.exists]
  constructor
  · rintro (nonempty | ⟨token, batch, busy⟩)
    · rw [Std.ExtTreeMap.isEmpty_eq_false_iff] at nonempty
      obtain ⟨unit, listed⟩ := List.exists_mem_of_ne_nil _ (mt Std.ExtTreeMap.keys_eq_nil_iff.mp nonempty)
      have inside := Std.ExtTreeMap.mem_keys.mp listed
      obtain ⟨token, at', busy⟩ := (indexed scope unit).mp inside
      exact ⟨token, .inl ⟨unit, token, at', rfl⟩, busy⟩
    · exact ⟨token, .inr batch, busy⟩
  · rintro ⟨token, ⟨unit, other, at', rfl⟩ | batch, busy⟩
    · refine .inl (Std.ExtTreeMap.isEmpty_eq_false_iff.mpr fun empty => ?_)
      have inside := (indexed scope unit).mpr ⟨other, at', busy⟩
      rw [empty] at inside
      simp at inside
    · exact .inr ⟨token, batch, busy⟩

end Kernel.Laws.State
