import Kernel.Proofs.Concurrency

/-! # Spike (K5b gate 2c): RootY, a measured slice

RootY is the square of A's finish root `r` (the `.complete` of A's Multi-Instance body, queued under a `.finish` group
root) against a unit `y` that B still holds after `r`: B's instance idle check, whose micro-step queues B's instance
completion (`Scopes.completeScope`) and absorbs it in place (`Step.absorb`), so it runs B's whole completion pipeline and
B's count (`MultiInstance.instanceCompleted`), or B's queued token. `Monitor.lean` evaluates it by full state.

What is proved here is the first link of `y`'s side against the last state operation of `r`'s side: the idle check's
body appends one signal, which commutes with `State.leaveScope` and so with `State.removeOccurrence` of A, and the
reads of the idle check that `leaveScope` touches are framed outside the scope it leaves. -/

namespace K5bInd3

open Kernel Kernel.Step Kernel.Laws.State

/-- The reads `leaveScope` and `withoutRecord` make through the instance root, which is defined by well-founded
recursion and so not unfolded by `rfl`, do not read the signal batch. -/
theorem instanceOf_signal (s : State) (signal : Signal) : (s.signal signal).instanceOf = s.instanceOf :=
  funext (instanceOf_congr (s := s) (t := s.signal signal) rfl rfl)

theorem keyOf_signal (s : State) (signal : Signal) : (s.signal signal).keyOf = s.keyOf :=
  funext fun _ => by simp only [State.keyOf, instanceOf_signal]

theorem subtree_signal (s : State) (signal : Signal) : (s.signal signal).subtree = s.subtree :=
  funext fun le => funext fun x => subtree_congr_of (s := s) (t := s.signal signal) rfl (fun _ => rfl) le x

theorem clearedOccurrences_signal (s : State) (signal : Signal) :
    (s.signal signal).clearedOccurrences = s.clearedOccurrences := by
  funext le sc keep
  unfold State.clearedOccurrences
  rw [subtree_signal]
  rfl

theorem refsErase_signal (s : State) (signal : Signal) : (s.signal signal).refsErase = s.refsErase :=
  refsErase_congr (s := s) (t := s.signal signal) rfl rfl rfl

theorem signal_withoutRecord (s : State) (id : OccurrenceId) (signal : Signal) :
    (s.signal signal).withoutRecord id = (s.withoutRecord id).signal signal := by
  unfold State.withoutRecord
  rw [refsErase_signal]
  rfl

/-- Appending a signal to the batch commutes with leaving a scope occurrence: `leaveScope` neither reads nor writes
the signal batch. -/
theorem signal_leaveScope (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) (signal : Signal) :
    (s.signal signal).leaveScope le scope = (s.leaveScope le scope).signal signal := by
  unfold State.leaveScope State.clearInside State.recordCancelled
  simp only [keyOf_signal, refsErase_signal, subtree_signal, clearedOccurrences_signal]
  rfl

/-- Appending a signal commutes with removing an occurrence. -/
theorem signal_removeOccurrence (s : State) (le : Issue → Issue → Bool) (id : OccurrenceId) (signal : Signal) :
    (s.signal signal).removeOccurrence le id = (s.removeOccurrence le id).signal signal := by
  unfold State.removeOccurrence
  simp only []
  rw [signal_withoutRecord]
  have owned : ((s.withoutRecord id).signal signal).ownedBy id = (s.withoutRecord id).ownedBy id := rfl
  rw [owned]
  generalize ((s.withoutRecord id).ownedBy id).mergeSort _ = scopes
  generalize s.withoutRecord id = t
  induction scopes generalizing t with
  | nil => rfl
  | cons scope rest ih =>
    simp only [List.foldl_cons]
    rw [signal_leaveScope]
    exact ih _

/-- Leaving a scope occurrence keeps the handled Error the idle check of an interrupting Event Sub-Process reads. -/
theorem leaveScope_handledError (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).handledError = s.handledError := rfl

theorem foldl_erase_contains (ks : List ScopeOccurrenceId) (t : TreeMap ScopeOccurrenceId Unit compare)
    (x : ScopeOccurrenceId) (absent : x ∉ ks) : (ks.foldl (·.erase ·) t).contains x = t.contains x := by
  induction ks generalizing t with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ fun inside => absent (List.mem_cons_of_mem _ inside), Std.ExtTreeMap.contains_erase]
    have apart : compare k x ≠ .eq := fun same => absent (Std.LawfulEqOrd.eq_of_compare same ▸ List.mem_cons_self ..)
    simp [apart]

/-- Leaving a scope occurrence keeps the interruption mark of a scope occurrence outside the scope it leaves. -/
theorem leaveScope_interrupted_apart (s : State) (le : Issue → Issue → Bool) (scope other : ScopeOccurrenceId)
    (apart : other ∉ s.subtree le scope) :
    (s.leaveScope le scope).interrupted.contains other = s.interrupted.contains other := by
  have ne : scope ≠ other := fun same => apart (same ▸ by unfold State.subtree; exact List.mem_cons_self ..)
  show (((s.clearInside le scope).interrupted.erase scope).contains other) = _
  rw [Std.ExtTreeMap.contains_erase]
  cases h : compare scope other with
  | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare h) ne
  | lt | gt =>
    show (true && (((s.subtree le scope).filter (· != scope)).foldl (·.erase ·) s.interrupted).contains other) = _
    rw [Bool.true_and]
    exact foldl_erase_contains _ _ _ fun inside => apart (List.mem_filter.mp inside).1

end K5bInd3

#print axioms K5bInd3.signal_removeOccurrence
#print axioms K5bInd3.leaveScope_interrupted_apart
