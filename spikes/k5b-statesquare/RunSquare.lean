module

public import Kernel.Feature.Compensation
public import Kernel.Laws.Compensation
public import Kernel.Laws.State
import all Kernel.Feature.Compensation
import all Kernel.State.Slots

/-! # Spike (K5b StateSquare calibration): `ready`'s store against `release`'s advance on one `CompensationRun`

Gate 3's B8 pair runs two units on one compensation run: `x` completes the handler running in context `X`, whose
`release` leaves `X` and `advance`s the run, and `y` is the readiness of the readied join `c`, which begins `c`'s handler
in a fresh context `Y` and stores the run with `c` moved from `pending` and `readied` to `running` under `Y`. This file
proves the run-record half of that square in general, under the premises the reached pair satisfies:

- `advance_quiet`: an `advance` that finds a run where every pending handler is a readied join or blocked
  (`Quiet`), with something pending or running, begins nothing, queues nothing and stores the run as it found it.
- `ready_release_square`: from any state holding the run at its key, `release`'s advance after `X` is unheld,
  then `ready`'s store of `c` into `Y`, gives the state the other order gives, given `X ≠ Y`, `Y` not running, `c`
  pending and readied, the run's pending records keyed by their completion, and `Quiet` after `X` leaves.

What is not here: the other parts of the two micro-steps (the handler's begin and completion pipeline, `leaveScope`,
`beginHandler`'s `enterScope`, `retain` and `signal`, `conclude`). -/

@[expose] public section

namespace K5bStateSquare.RunSquare

open Kernel

/-! ## Map algebra at one key -/

section MapAlgebra
variable {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]

theorem erase_insert_same (m : TreeMap κ ν compare) (k : κ) (v : ν) : (m.insert k v).erase k = m.erase k := by
  apply Std.ExtTreeMap.ext_getElem?; intro a
  simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
  split <;> simp_all

theorem insert_erase_same (m : TreeMap κ ν compare) (k : κ) (v : ν) : (m.erase k).insert k v = m.insert k v := by
  apply Std.ExtTreeMap.ext_getElem?; intro a
  simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
  split <;> simp_all

theorem insert_insert_same (m : TreeMap κ ν compare) (k : κ) (v w : ν) : (m.insert k v).insert k w = m.insert k w := by
  apply Std.ExtTreeMap.ext_getElem?; intro a
  simp only [Std.ExtTreeMap.getElem?_insert]
  split <;> simp_all

theorem erase_erase_same (m : TreeMap κ ν compare) (k : κ) : (m.erase k).erase k = m.erase k := by
  apply Std.ExtTreeMap.ext_getElem?; intro a
  simp only [Std.ExtTreeMap.getElem?_erase]
  split <;> simp_all

theorem erase_insert_comm (m : TreeMap κ ν compare) {k j : κ} (v : ν) (apart : j ≠ k) :
    (m.insert j v).erase k = (m.erase k).insert j v := by
  apply Std.ExtTreeMap.ext_getElem?; intro a
  simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
  by_cases hk : compare k a = .eq <;> by_cases hj : compare j a = .eq <;> simp_all

end MapAlgebra

/-! ## The running-context index, pointwise -/

/-- The bucket `holdersUnmark` leaves where it unmarks `key`: erased once empty. -/
def unmarked (bucket : TreeMap RunKey Unit compare) (key : RunKey) : Option (TreeMap RunKey Unit compare) :=
  if (bucket.erase key).isEmpty then none else some (bucket.erase key)

theorem getD_of_unmarked (bucket : TreeMap RunKey Unit compare) (key : RunKey) :
    (unmarked bucket key).getD ∅ = bucket.erase key := by
  unfold unmarked
  split
  · rename_i empty; exact (Std.ExtTreeMap.isEmpty_iff.mp empty).symm
  · rfl

theorem unmarked_erase (bucket : TreeMap RunKey Unit compare) (key : RunKey) :
    unmarked (bucket.erase key) key = unmarked bucket key := by
  unfold unmarked; rw [erase_erase_same]

theorem unmarked_insert (bucket : TreeMap RunKey Unit compare) (key : RunKey) :
    unmarked (bucket.insert key ()) key = unmarked bucket key := by
  unfold unmarked; rw [erase_insert_same]

theorem getElem?_holdersMark (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId)
    (context : ScopeOccurrenceId) :
    (holdersMark holders key contexts)[context]? =
      if context ∈ contexts then some ((holders.getD context ∅).insert key ()) else holders[context]? := by
  induction contexts generalizing holders with
  | nil => simp [holdersMark]
  | cons head rest ih =>
    have step : holdersMark holders key (head :: rest) =
        holdersMark (holders.insert head ((holders.getD head ∅).insert key ())) key rest := rfl
    rw [step, ih]
    by_cases same : context = head
    · subst same
      simp only [List.mem_cons, true_or, ite_true, Std.ExtTreeMap.getD_insert_self, Std.ExtTreeMap.getElem?_insert_self]
      split <;> simp [insert_insert_same]
    · have apart : ¬compare head context = .eq := fun h => same (Std.LawfulEqOrd.eq_of_compare h).symm
      simp only [List.mem_cons, same, false_or, Std.ExtTreeMap.getD_insert, Std.ExtTreeMap.getElem?_insert, apart,
        ite_false]

theorem getElem?_holdersUnmark (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId)
    (context : ScopeOccurrenceId) :
    (holdersUnmark holders key contexts)[context]? =
      if context ∈ contexts then unmarked (holders.getD context ∅) key else holders[context]? := by
  induction contexts generalizing holders with
  | nil => simp [holdersUnmark]
  | cons head rest ih =>
    have step : holdersUnmark holders key (head :: rest) =
        holdersUnmark (let left := (holders.getD head ∅).erase key
          if left.isEmpty then holders.erase head else holders.insert head left) key rest := rfl
    rw [step, ih]
    by_cases same : context = head
    · subst same
      simp only [List.mem_cons, true_or, ite_true]
      have at_ : (let left := (holders.getD context ∅).erase key
          if left.isEmpty then holders.erase context else holders.insert context left)[context]? =
          unmarked (holders.getD context ∅) key := by
        simp only [unmarked]; split <;> simp
      have atD : (let left := (holders.getD context ∅).erase key
          if left.isEmpty then holders.erase context else holders.insert context left).getD context ∅ =
          (holders.getD context ∅).erase key := by
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, at_, getD_of_unmarked]
      split
      · rw [atD, unmarked_erase]
      · exact at_
    · have apart : ¬compare head context = .eq := fun h => same (Std.LawfulEqOrd.eq_of_compare h).symm
      simp only [List.mem_cons, same, false_or]
      split
      · rename_i inside
        congr 1
        split <;> simp [Std.ExtTreeMap.getD_erase, Std.ExtTreeMap.getD_insert, apart]
      · split <;> simp [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, apart]

theorem getD_holders (holders : Holders) (context : ScopeOccurrenceId) :
    holders.getD context ∅ = (holders[context]?).getD ∅ := Std.ExtTreeMap.getD_eq_getD_getElem?

theorem getD_holdersMark (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId)
    (context : ScopeOccurrenceId) :
    (holdersMark holders key contexts).getD context ∅ =
      if context ∈ contexts then (holders.getD context ∅).insert key () else holders.getD context ∅ := by
  rw [getD_holders, getElem?_holdersMark]
  split
  · rfl
  · rw [getD_holders]

theorem getD_holdersUnmark (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId)
    (context : ScopeOccurrenceId) :
    (holdersUnmark holders key contexts).getD context ∅ =
      if context ∈ contexts then (holders.getD context ∅).erase key else holders.getD context ∅ := by
  rw [getD_holders, getElem?_holdersUnmark]
  split
  · exact getD_of_unmarked _ _
  · rw [getD_holders]

/-! ## The run map and the slot -/

theorem insert_modify_same {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : TreeMap κ ν compare) (k : κ)
    (f : ν → ν) (v : ν) : (m.modify k f).insert k v = m.insert k v := by
  apply Std.ExtTreeMap.ext_getElem?; intro a
  simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_modify]
  split <;> simp_all

/-- The record edit `Compensation.ready` stores once it began the join `c`'s handler in the context `Y`. -/
def readyEdit (owner : CompensationRun) (c : Issue) (Y : ScopeOccurrenceId) (record : Compensable) : CompensationRun :=
  { owner with pending := owner.pending.erase c, running := owner.running.insert Y record, readied := owner.readied.erase c }

/-- The run with the context `X` no longer running, as `unholdContext` leaves it. -/
def without (run : CompensationRun) (X : ScopeOccurrenceId) : CompensationRun :=
  { run with running := run.running.erase X }

theorem without_readyEdit (run : CompensationRun) (c : Issue) {X Y : ScopeOccurrenceId} (record : Compensable)
    (apart : Y ≠ X) : without (readyEdit run c Y record) X = readyEdit (without run X) c Y record := by
  simp only [without, readyEdit, erase_insert_comm _ _ apart]

theorem reach_toRecord_eq (run : CompensationRun) : run.toRecord.reach = (run.onEnd.resume?.bind Resume.suspended?).toList.flatMap Suspended.reach := by
  simp [RunRecord.reach, CompensationRun.toRecord, RunRecord.resume]

/-- **The slot square**: unholding `X` and storing the run found, then storing `ready`'s edit of it, gives the slot
that storing `ready`'s edit, unholding `X` and storing the run found then gives. Any slot holding the run at its key. -/
theorem comp_square (C : Compensations) (run : CompensationRun) (found : C.runMap[run.key]? = some run.toRecord)
    {X Y : ScopeOccurrenceId} (apart : X ≠ Y) (c : Issue) (record : Compensable) :
    ((C.unholdContext run.key X).putRun (without run X)).putRun (readyEdit (without run X) c Y record) =
      ((C.putRun (readyEdit run c Y record)).unholdContext run.key X).putRun (without (readyEdit run c Y record) X) := by
  rw [without_readyEdit run c record (Ne.symm apart)]
  have k1 : (without run X).key = run.key := rfl
  have k2 : (readyEdit (without run X) c Y record).key = run.key := rfl
  have k3 : (readyEdit run c Y record).key = run.key := rfl
  have e1 : (without run X).onEnd = run.onEnd := rfl
  have e2 : (readyEdit (without run X) c Y record).onEnd = run.onEnd := rfl
  have e3 : (readyEdit run c Y record).onEnd = run.onEnd := rfl
  obtain ⟨retained, runMap, holders, resumes, triggers, touchedRuns, touchedRetained, retainedIn⟩ := C
  simp only at found
  simp only [Laws.State.putRun_def, Laws.State.unholdContext_def, k1, k2, k3, RunMap.put,
    Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getElem?_modify_self, found, Option.map_some,
    Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    RunRecord.contexts]
  have reach1 : ({ run.toRecord with running := run.toRecord.running.erase X } : RunRecord).reach = run.toRecord.reach := by
    simp [RunRecord.reach, RunRecord.resume, CompensationRun.toRecord]
  have reach2 : (without run X).toRecord.reach = run.toRecord.reach := by
    simp [RunRecord.reach, RunRecord.resume, CompensationRun.toRecord, without]
  have reach3 : (readyEdit (without run X) c Y record).toRecord.reach = run.toRecord.reach := by
    simp [RunRecord.reach, RunRecord.resume, CompensationRun.toRecord, without, readyEdit]
  have reach4 : (readyEdit run c Y record).toRecord.reach = run.toRecord.reach := by
    simp [RunRecord.reach, RunRecord.resume, CompensationRun.toRecord, readyEdit]
  have rec1 : ({ run.toRecord with running := run.toRecord.running.erase X } : RunRecord) = (without run X).toRecord := rfl
  have rec2 : ({ (readyEdit run c Y record).toRecord with running := (readyEdit run c Y record).toRecord.running.erase X } : RunRecord) =
      (readyEdit (without run X) c Y record).toRecord := by
    simp only [CompensationRun.toRecord, readyEdit, without, erase_insert_comm _ _ (Ne.symm apart)]
  rw [rec1, rec2]
  simp only [reach2, reach3, reach4]
  congr 1
  · -- the run map: the last store wins
    rw [insert_insert_same, insert_modify_same, insert_modify_same, insert_insert_same]
  · -- the running-context index, pointwise
    apply Std.ExtTreeMap.ext_getElem?
    intro ctx
    simp only [getElem?_holdersMark, getElem?_holdersUnmark, getD_holdersMark, getD_holdersUnmark,
      Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_insert, Std.ExtTreeMap.mem_erase, List.mem_singleton,
      CompensationRun.toRecord, without, readyEdit, Std.compare_eq_iff_eq]
    by_cases hX : ctx = X
    · subst hX
      have hY : ¬Y = ctx := fun h => apart h.symm
      simp [hY, unmarked_erase, unmarked_insert, erase_insert_same, insert_erase_same]
      by_cases hR : ctx ∈ run.running <;>
        simp [hR, unmarked_erase, unmarked_insert, erase_insert_same, insert_erase_same, erase_erase_same]
    · by_cases hY : ctx = Y
      · subst hY
        simp [hX, Ne.symm hX, unmarked_erase, unmarked_insert, erase_insert_same, insert_erase_same,
          insert_insert_same]
        by_cases hR : ctx ∈ run.running <;>
          simp [hR, erase_insert_same, insert_erase_same, insert_insert_same, erase_erase_same]
      · by_cases hR : ctx ∈ run.running
        · simp [hX, Ne.symm hX, hY, Ne.symm hY, hR, unmarked_erase, unmarked_insert, erase_insert_same,
            insert_erase_same, insert_insert_same]
        · simp [hX, Ne.symm hX, hY, Ne.symm hY, hR]

/-! ## A quiet advance -/

/-- Whether a pending or running handler of `run` must complete before `record`'s starts, as `advance` reads it. -/
def Blocked (ctx : Ctx) (run : CompensationRun) (record : Compensable) : Bool :=
  (run.pending.values ++ run.running.values).any (Feature.Compensation.precedes ctx record ·)

/-- Every pending handler of `run` is a readied join or blocked: an `advance` of it begins none and readies none. -/
def Quiet (ctx : Ctx) (run : CompensationRun) : Prop :=
  ∀ record ∈ run.pending.values, run.readied.contains record.completion = true ∨ Blocked ctx run record = true

theorem newlyReady_quiet {ctx : Ctx} {run : CompensationRun} (quiet : Quiet ctx run) :
    Feature.Compensation.newlyReady ctx run = [] := by
  unfold Feature.Compensation.newlyReady
  split
  · rfl
  · have none_ : (run.pending.values.filter fun record => run.joins.contains record.completion &&
        !run.readied.contains record.completion &&
        !(run.pending.values ++ run.running.values).any (Feature.Compensation.precedes ctx record ·)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r mem
      rcases quiet r mem with h | h <;> (try simp only [Blocked] at h) <;>
        simp only [h, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
    simp only [none_, List.map_nil, List.mergeSort_nil]

theorem marked_quiet {ctx : Ctx} {run : CompensationRun} (quiet : Quiet ctx run) :
    Feature.Compensation.marked ctx run = run := by
  rw [Laws.Compensation.marked_eq, newlyReady_quiet quiet]
  rfl

/-- **A quiet advance stores the run as found**: it finds `run`, every pending handler of which is a readied join or
blocked (`Quiet`), with something pending or running and something running or readied (so neither the end nor the
dependency-cycle refusal), and so begins no handler, queues no readiness and stores `run` unchanged. -/
theorem advance_quiet (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (state : State) (fuel : Nat)
    (run : CompensationRun)
    (found : (state.slots.compensation.runMap[({ scope, trigger } : RunKey)]?).map (·.toRun { scope, trigger }) = some run)
    (quiet : Quiet ctx run) (live : run.pending.isEmpty = false ∨ run.running.isEmpty = false)
    (progress : run.running.isEmpty = false ∨ run.readied.isEmpty = false) :
    Feature.Compensation.advance ctx scope trigger state (fuel + 1) = .ok (state.storeRun run) := by
  have nr := newlyReady_quiet quiet
  have mk := marked_quiet quiet
  have none_ : run.pending.values.filter (fun record => !run.readied.contains record.completion &&
      !(run.pending.values ++ run.running.values).any (Feature.Compensation.precedes ctx record ·)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r mem
    rcases quiet r mem with h | h <;> (try simp only [Blocked] at h) <;>
      simp only [h, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  have keep : run.pending.filter (fun _ record => !(!run.readied.contains record.completion &&
      !(run.pending.values ++ run.running.values).any (Feature.Compensation.precedes ctx record ·))) = run.pending := by
    rw [Std.ExtTreeMap.filter_eq_self_iff]
    intro k h
    have mem : run.pending[k]'h ∈ run.pending.values :=
      Laws.State.Keyed.mem_values_iff.mpr ⟨k, Std.ExtTreeMap.getElem?_eq_some_getElem h⟩
    rcases quiet _ mem with q | q <;> (try simp only [Blocked] at q) <;>
      simp only [q, Bool.not_true, Bool.and_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.and_true]
  rw [Feature.Compensation.advance]
  simp only [found, bind, Except.bind, mk, nr, none_, keep]
  have h1 : (run.pending.isEmpty && run.running.isEmpty) = false := by
    rcases live with l | l <;> simp [l]
  have h2 : (([] : List Compensable).isEmpty && run.running.isEmpty && run.readied.isEmpty : Bool) = false := by
    rcases progress with l | l <;> simp [l]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.mergeSort_nil, List.foldlM_nil, List.foldl_nil, pure,
    Except.pure]

/-! ## The square on the state -/

theorem nonempty_of_get {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {k : κ}
    {v : ν} (h : m[k]? = some v) : m.isEmpty = false := by
  rw [Std.ExtTreeMap.isEmpty_eq_false_iff]
  intro empty
  rw [empty] at h
  simp at h

theorem nonempty_of_contains {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {k : κ}
    (h : m.contains k = true) : m.isEmpty = false := by
  rw [Std.ExtTreeMap.isEmpty_eq_false_iff]
  intro empty
  rw [empty] at h
  simp at h

/-- `ready`'s edit keeps `Quiet` after `X` leaves: the join `c` moves from pending to running under the fresh `Y` and
stays a blocker of whatever it blocked, and every other pending record keeps its readied mark, its completion being its
key. -/
theorem quiet_readyEdit {ctx : Ctx} {run : CompensationRun} {X Y : ScopeOccurrenceId} (apart : X ≠ Y)
    (fresh : Y ∉ run.running) {c : Issue} {record : Compensable} (pending : run.pending[c]? = some record)
    (keyed : ∀ (k : Issue) (r : Compensable), run.pending[k]? = some r → r.completion = k) (quiet : Quiet ctx (without run X)) :
    Quiet ctx (without (readyEdit run c Y record) X) := by
  intro r mem
  obtain ⟨k, at_⟩ := Laws.State.Keyed.mem_values_iff.mp mem
  simp only [without, readyEdit, Std.ExtTreeMap.getElem?_erase] at at_
  split at at_
  · cases at_
  · rename_i kc
    have kc' : k ≠ c := fun h => kc (h ▸ Std.ReflCmp.compare_self)
    have old : r ∈ (without run X).pending.values := Laws.State.Keyed.mem_values_iff.mpr ⟨k, at_⟩
    rcases quiet r old with h | h
    · refine .inl ?_
      simp only [without, readyEdit, Std.ExtTreeMap.contains_erase, keyed k r at_]
      simp only [without] at h
      rw [keyed k r at_] at h
      simp [h, Ne.symm kc']
    · refine .inr ?_
      simp only [Blocked, List.any_eq_true, List.mem_append] at h ⊢
      obtain ⟨o, inside, prec⟩ := h
      refine ⟨o, ?_, prec⟩
      rcases inside with p | q
      · obtain ⟨k', at'⟩ := Laws.State.Keyed.mem_values_iff.mp p
        by_cases same : k' = c
        · subst same
          change run.pending[k']? = some o at at'
          rw [pending] at at'
          cases at'
          refine .inr (Laws.State.Keyed.mem_values_iff.mpr ⟨Y, ?_⟩)
          simp [without, readyEdit, Std.ExtTreeMap.getElem?_erase, apart]
        · refine .inl (Laws.State.Keyed.mem_values_iff.mpr ⟨k', ?_⟩)
          simp only [without, readyEdit, Std.ExtTreeMap.getElem?_erase]
          have : ¬compare c k' = .eq := fun h => same (Std.LawfulEqOrd.eq_of_compare h).symm
          simp only [this]
          exact at'
      · obtain ⟨k', at'⟩ := Laws.State.Keyed.mem_values_iff.mp q
        refine .inr (Laws.State.Keyed.mem_values_iff.mpr ⟨k', ?_⟩)
        simp only [without, Std.ExtTreeMap.getElem?_erase] at at'
        split at at'
        · cases at'
        · rename_i kx
          have ky : ¬compare Y k' = .eq := by
            intro h
            have := Std.LawfulEqOrd.eq_of_compare h
            subst this
            exact fresh (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [at']))
          simp only [without, readyEdit, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, kx, ky]
          exact at'

/-- **`ready`'s store against `release`'s advance on one run** (the slice of gate 3's `StateSquare`). From any state
holding `run` at its key: `release`'s advance once `X` is unheld finds `without run X`, quiet, and stores it; `ready`'s
store of the join `c` into the fresh context `Y` then gives the state that storing `ready`'s edit first and then
`release`'s unhold and advance gives. -/
theorem ready_release_square (ctx : Ctx) (s : State) (run : CompensationRun)
    (found : s.slots.compensation.runMap[run.key]? = some run.toRecord)
    {X Y : ScopeOccurrenceId} (apart : X ≠ Y) (fresh : Y ∉ run.running)
    {c : Issue} {record : Compensable} (pending : run.pending[c]? = some record) (readied : run.readied.contains c = true)
    (keyed : ∀ (k : Issue) (r : Compensable), run.pending[k]? = some r → r.completion = k)
    (quiet : Quiet ctx (without run X)) (n m : Nat) :
    ∃ a b, Feature.Compensation.advance ctx run.scope run.trigger (s.unholdRun run.key X) (n + 1) = .ok a ∧
      (a.slots.compensation.runMap[run.key]?).map (·.toRun run.key) = some (without run X) ∧
      Feature.Compensation.advance ctx run.scope run.trigger
        ((s.storeRun (readyEdit run c Y record)).unholdRun run.key X) (m + 1) = .ok b ∧
      a.storeRun (readyEdit (without run X) c Y record) = b := by
  have key : ({ scope := run.scope, trigger := run.trigger } : RunKey) = run.key := rfl
  have foundX : ((s.unholdRun run.key X).slots.compensation.runMap[({ scope := run.scope, trigger := run.trigger } : RunKey)]?).map
      (·.toRun { scope := run.scope, trigger := run.trigger }) = some (without run X) := by
    rw [key, Laws.State.unholdRun_eq]
    simp only [Laws.State.unholdContext_def, Std.ExtTreeMap.getElem?_modify_self, found, Option.map_some]
    rfl
  have foundY : (((s.storeRun (readyEdit run c Y record)).unholdRun run.key X).slots.compensation.runMap[({ scope := run.scope, trigger := run.trigger } : RunKey)]?).map
      (·.toRun { scope := run.scope, trigger := run.trigger }) = some (without (readyEdit run c Y record) X) := by
    rw [key, Laws.State.unholdRun_eq, Laws.State.storeRun_eq]
    simp only [Laws.State.unholdContext_def, Laws.State.putRun_def, Std.ExtTreeMap.getElem?_modify_self, RunMap.put]
    have k3 : (readyEdit run c Y record).key = run.key := rfl
    rw [k3, Std.ExtTreeMap.getElem?_insert_self, Option.map_some, Option.map_some]
    rfl
  have pendX : (without run X).pending[c]? = some record := pending
  have readyX : (without run X).readied.contains c = true := readied
  have runningY : (without (readyEdit run c Y record) X).running[Y]? = some record := by
    simp [without, readyEdit, Std.ExtTreeMap.getElem?_erase, apart]
  have advX := advance_quiet ctx run.scope run.trigger (s.unholdRun run.key X) n (without run X) foundX quiet
    (.inl (nonempty_of_get pendX)) (.inr (nonempty_of_contains readyX))
  have advY := advance_quiet ctx run.scope run.trigger _ m (without (readyEdit run c Y record) X) foundY
    (quiet_readyEdit apart fresh pending keyed quiet)
    (.inr (nonempty_of_get runningY)) (.inl (nonempty_of_get runningY))
  refine ⟨_, _, advX, ?_, advY, ?_⟩
  · rw [Laws.State.storeRun_eq]
    simp only [Laws.State.putRun_def, RunMap.put]
    have k1 : (without run X).key = run.key := rfl
    rw [k1, Std.ExtTreeMap.getElem?_insert_self, Option.map_some]
    exact congrArg some (Laws.State.toRun_toRecord (without run X))
  · have slot := comp_square s.slots.compensation run found apart c record
    simp only [Laws.State.storeRun_eq, Laws.State.unholdRun_eq]
    rw [slot]
    have k1 : (without run X).key = run.key := rfl
    have k2 : (readyEdit (without run X) c Y record).key = run.key := rfl
    have k3 : (readyEdit run c Y record).key = run.key := rfl
    have hP1 : (s.slots.compensation.unholdContext run.key X).putReach (without run X) =
        (run.toRecord.reach ++ run.toRecord.reach).map (·.1) := by
      rw [Laws.State.putReach_def, k1, Laws.State.unholdContext_def]
      simp only [Std.ExtTreeMap.getElem?_modify_self, found, Option.map_some, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      simp only [Laws.State.runRecordReach_def, RunRecord.resume, CompensationRun.toRecord, without, readyEdit]
    have hP2 : ((s.slots.compensation.unholdContext run.key X).putRun (without run X)).putReach
        (readyEdit (without run X) c Y record) = (run.toRecord.reach ++ run.toRecord.reach).map (·.1) := by
      rw [Laws.State.putReach_def, k2, Laws.State.putRun_def, k1]
      simp only [RunMap.put, k1, Std.ExtTreeMap.getElem?_insert_self, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      simp only [Laws.State.runRecordReach_def, RunRecord.resume, CompensationRun.toRecord, without, readyEdit]
    have hP3 : s.slots.compensation.putReach (readyEdit run c Y record) =
        (run.toRecord.reach ++ run.toRecord.reach).map (·.1) := by
      rw [Laws.State.putReach_def, k3, found]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [Laws.State.runRecordReach_def, RunRecord.resume, CompensationRun.toRecord, without, readyEdit]
    have hP4 : ((s.slots.compensation.putRun (readyEdit run c Y record)).unholdContext run.key X).putReach
        (without (readyEdit run c Y record) X) = (run.toRecord.reach ++ run.toRecord.reach).map (·.1) := by
      have k4 : (without (readyEdit run c Y record) X).key = run.key := rfl
      rw [Laws.State.putReach_def, k4, Laws.State.unholdContext_def, Laws.State.putRun_def, k3]
      simp only [RunMap.put, k3, Std.ExtTreeMap.getElem?_modify_self, Std.ExtTreeMap.getElem?_insert_self,
        Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [Laws.State.runRecordReach_def, RunRecord.resume, CompensationRun.toRecord, without, readyEdit]
    simp only [Laws.State.reachReported_def, hP1, hP2, hP3, hP4]

end K5bStateSquare.RunSquare

#print axioms K5bStateSquare.RunSquare.comp_square
#print axioms K5bStateSquare.RunSquare.advance_quiet
#print axioms K5bStateSquare.RunSquare.quiet_readyEdit
#print axioms K5bStateSquare.RunSquare.ready_release_square
