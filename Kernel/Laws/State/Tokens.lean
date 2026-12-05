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
