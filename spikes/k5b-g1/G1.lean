module

public import Kernel.Proofs.Concurrency.EqualThrow
public import Kernel.Laws.Compensation
public import Kernel.Laws.Registry
public import Kernel.Feature.Compensation
public import Kernel.Laws.State
public import Kernel.Proofs.Concurrency.EqualTerminate
public import Kernel.Run
public import Kernel.Proofs.Step
import all Kernel.State
import all Kernel.State.Summarized
import all Kernel.State.Slots
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Finish
import all Kernel.Step.Stale
import all Kernel.Feature.Compensation
import all Kernel.IL.Types
import all Kernel.IL.Types.Work
import all Kernel.State.Removal
import all Kernel.State.Occurrence
import all Kernel.State.Busy
import all Kernel.Step.Begin
import all Kernel.Step.Jobs
import all Kernel.Step.Outputs
import all Kernel.Feature.Work
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Subscriptions
import all Kernel.Step.Order
public import Kernel.Laws.AdmissionRegistry
public meta import Std.Data.ExtTreeMap.Basic
public import Kernel.Laws.Step.Elements
public import Kernel.Proofs.Concurrency.EqualSettled
import all Kernel.Proofs.Concurrency
import all Kernel.Laws.Step.Waiting
import all Kernel.Admission.Data
import all Kernel.Admission.Flow
import all Kernel.Admission.Flow.Check
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Concurrency
import all Kernel.Admission.Flow.Level
import all Kernel.Admission.Flow.Order
import all Kernel.Admission.Listeners
import all Kernel.Admission.MultiInstance
import all Kernel.Admission.Profile
import all Kernel.Admission.Propagation
import all Kernel.Admission.Scopes
import all Kernel.Admission.Subscriptions
import all Kernel.Admission.Subscriptions.Starts
import all Kernel.Admission.Work
import all Kernel.Admission.Work.Decision
import all Kernel.AdmissionRegistry
import all Kernel.Feature.Compensation.Kept
import all Kernel.Feature.Correlation
import all Kernel.Feature.Data.Juel
import all Kernel.Feature.Data.Juel.Coercion
import all Kernel.Feature.Decision
import all Kernel.Feature.Flow.Reach
import all Kernel.Feature.Listeners
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.MultiInstance.Opening
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Candidates
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Starts
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Subscriptions.Delivery
import all Kernel.Feature.Work.Call
import all Kernel.Feature.Work.UserTask
import all Kernel.Host
import all Kernel.IL.Codec
import all Kernel.IL.Codec.Decision
import all Kernel.IL.Codec.Stimulus
import all Kernel.IL.Codec.Value
import all Kernel.IL.Footprint
import all Kernel.IL.Paths
import all Kernel.IL.Reads
import all Kernel.IL.Timer
import all Kernel.IL.Types.Decision
import all Kernel.IL.Types.Expression
import all Kernel.IL.Types.Jobs
import all Kernel.IL.Types.Juel
import all Kernel.IL.Types.Lexical
import all Kernel.IL.Types.Message
import all Kernel.IL.Types.MultiInstance
import all Kernel.IL.Types.Options
import all Kernel.IL.Types.Recurrence
import all Kernel.IL.Types.Reference
import all Kernel.IL.Values
import all Kernel.Population
import all Kernel.Population.Conditions
import all Kernel.Population.Contract
import all Kernel.Population.Deploy
import all Kernel.Population.Messages
import all Kernel.Population.Signals
import all Kernel.Population.Timers
import all Kernel.Publish
import all Kernel.Registry
import all Kernel.Run
import all Kernel.Run.Fixture
import all Kernel.Run.Population
import all Kernel.Run.Wire
import all Kernel.State.CallDepth
import all Kernel.State.Called
import all Kernel.State.Criteria
import all Kernel.State.Crossing
import all Kernel.State.Draft
import all Kernel.State.Failure
import all Kernel.State.Fired
import all Kernel.State.Input
import all Kernel.State.Issue
import all Kernel.State.Items
import all Kernel.State.Journal
import all Kernel.State.Key
import all Kernel.State.KeyOrder
import all Kernel.State.Map
import all Kernel.State.MultiInstanceRun
import all Kernel.State.ParkedOrder
import all Kernel.State.Raise
import all Kernel.State.Range
import all Kernel.State.Reach
import all Kernel.State.Rename
import all Kernel.State.Request
import all Kernel.State.Root
import all Kernel.State.Signal
import all Kernel.State.Token
import all Kernel.State.Touched
import all Kernel.State.Tree
import all Kernel.State.Values
import all Kernel.State.Variables
import all Kernel.State.Wait
import all Kernel.Step.Budget
import all Kernel.Step.Commit
import all Kernel.Step.Context
import all Kernel.Step.Deferred
import all Kernel.Step.Idle
import all Kernel.Step.Inputs
import all Kernel.Step.Offer
import all Kernel.Step.OfferQueue
import all Kernel.Step.Release
import all Kernel.Step.Root

/-! # Spike (K5b G1): the B8 state square applied at the reached pair

This file is `spikes/k5b-statesquare/SharedSquare.lean` at `a88d8c9dd` verbatim, with G1's sections appended after its
`#print axioms` block and its import block widened for native evaluation (`import all` of every executable module).
Spike files are no Lake target, so a spike cannot import another; the copy is the price of elaborating with
`lake env lean` alone. G1's sections: the opening as `Step.step` computes it, the witness, program facts, the rest lemmas,
the premises at the reached state, the `clearInside` identity, chain freshness, `g1_square`, and `g1_applied` with its
controls.

# Spike (K5b StateSquare calibration): gate 3's B8 pair as two units sharing one compensation run

Four parts: the run-record square (`RunSquare`), the frame law with one shared run (`Shared`), the readiness unit `y`
(`ReadyUnit`, closed form and `LocalShared`) and the handler unit `x` (`HandlerUnit`, closed form and the locality of
leaving its context). The frame law with one shared run:

`Proofs.Concurrency.Equal.units_commute_beside` closes a square of two units whose footprints lie apart. Gate 3's B8
pair is not apart: both units write the one compensation run `K` they advance (the cells `.run K`, `.touchedRun K` and
the holder index cells `.holder _ K`). `LocalShared` is `LocalAt` with those cells taken out of the agreement and
replaced by what the unit does to the run's record: a transformer `φ`, defined where the record satisfies `Q`, and the
touched mark set. `units_commute_shared` is `units_commute_beside` for two such units whose transformers commute on the
record found and keep each other's `Q`; the holder cells come back from `WellFormed`'s `HoldersIndexed`, so neither unit
states them. No premise names a feature. -/

@[expose] public section
/-! ## `ready`'s store against `release`'s advance on one `CompensationRun`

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


namespace K5bStateSquare.Shared

open Kernel Kernel.Proofs.Concurrency.Equal

/-- The cells the run `K`'s two writers share: its record, its touched mark and its holder index entries. -/
def Shared (K : RunKey) (c : Cell) : Prop := c = .run K ∨ c = .touchedRun K ∨ ∃ context, c = .holder context K

/-- The run `K`'s record in `s`. -/
abbrev runOf (K : RunKey) (s : State) : Option RunRecord := s.slots.compensation.runMap[K]?

/-- **A step local but for one shared run**: from any state `s'` that holds, agrees with `s` on every cell it reads but
the run `K`'s shared ones, and holds `K` with a record satisfying `Q`, it runs as it ran from `s`, agrees on every
unshared cell it writes, leaves the unshared rest alone, maps `K`'s record by `φ` and marks `K` touched. -/
def LocalShared {α : Type} (K : RunKey) (Holds : State → Prop) (step : State → Except Failure (State × α)) (F : Kernel.Proofs.Concurrency.Equal.Footprint)
    (Q : RunRecord → Prop) (φ : RunRecord → RunRecord) (s : State) : Prop :=
  ∀ s', Holds s' → (∀ c, F.reads c → ¬ Shared K c → c.Agree s s') → (∃ r, runOf K s' = some r ∧ Q r) →
    ∀ t a, step s = .ok (t, a) → ∃ t', step s' = .ok (t', a) ∧
      (∀ c, ¬ Shared K c → (F.writes c → (c.Scan → c.Agree s s') → c.Agree t t') ∧ (¬ F.writes c → c.Agree s t ∧ c.Agree s' t')) ∧
      runOf K t' = (runOf K s').map φ ∧ t'.slots.compensation.touchedRuns[K]? = some ()

/-- In a well-formed state the holder index of `K` is `K`'s record's running contexts. -/
theorem holder_of_run {program program' : Program} {x y : State} (formedX : Laws.State.WellFormed program x)
    (formedY : Laws.State.WellFormed program' y) {K : RunKey} (same : runOf K x = runOf K y) (context : ScopeOccurrenceId) :
    (Cell.holder context K).Agree x y := by
  simp only [Cell.Agree]
  have a := formedX.holders context K
  have b := formedY.holders context K
  rw [runOf] at same
  rw [same] at a
  have iff : K ∈ x.slots.compensation.holders.getD context ∅ ↔ K ∈ y.slots.compensation.holders.getD context ∅ :=
    a.trans b.symm
  rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem]
  exact iff.symm

/-- **The frame law with one shared run**: two units local but for the run `K`, apart on every other cell, whose
transformers commute on the record found and keep each other's premise, run in either order to one state. -/
theorem units_commute_shared {α β : Type} {program : Program} {HoldsF HoldsG : State → Prop} {K : RunKey}
    {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)} {F G : Kernel.Proofs.Concurrency.Equal.Footprint} {s : State}
    {QF QG : RunRecord → Prop} {φF φG : RunRecord → RunRecord}
    (localF : LocalShared K HoldsF f F QF φF s) (localG : LocalShared K HoldsG g G QG φG s)
    {t u : State} {a : α} {b : β} (holdsF : HoldsF s) (holdsG : HoldsG s) (atT : HoldsG t) (atU : HoldsF u)
    (rest : Kernel.Proofs.Concurrency.Equal.Rested program s) (restT : Kernel.Proofs.Concurrency.Equal.Rested program t) (restU : Kernel.Proofs.Concurrency.Equal.Rested program u)
    (endsG : ∀ x b, g t = .ok (x, b) → Kernel.Proofs.Concurrency.Equal.Rested program x) (endsF : ∀ x a, f u = .ok (x, a) → Kernel.Proofs.Concurrency.Equal.Rested program x)
    (ranF : f s = .ok (t, a)) (ranG : g s = .ok (u, b))
    (apart : ∀ c, F.writes c → c ≠ .running → ¬ Shared K c → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c))
    (apart' : ∀ c, G.writes c → c ≠ .running → ¬ Shared K c → ¬ F.reads c)
    {r : RunRecord} (found : runOf K s = some r) (qF : QF r) (qG : QG r) (qF' : QF (φG r)) (qG' : QG (φF r))
    (comm : φG (φF r) = φF (φG r)) :
    ∃ x, g t = .ok (x, b) ∧ f u = .ok (x, a) := by
  have still : ∀ {s t : State}, Kernel.Proofs.Concurrency.Equal.Rested program s → Kernel.Proofs.Concurrency.Equal.Rested program t → Cell.running.Agree s t :=
    fun a b => b.running.trans a.running.symm
  obtain ⟨_, ranF', keptF, runT, _⟩ := localF s holdsF (fun c _ _ => .refl c s) ⟨r, found, qF⟩ t a ranF
  rw [ranF] at ranF'
  cases ranF'
  obtain ⟨_, ranG', keptG, runU, _⟩ := localG s holdsG (fun c _ _ => .refl c s) ⟨r, found, qG⟩ u b ranG
  rw [ranG] at ranG'
  cases ranG'
  rw [found, Option.map_some] at runT runU
  obtain ⟨x, runs, atX, runX, touchedX⟩ := localG t atT (fun c reads shared => by
    by_cases own : c = .running
    · subst own; exact still rest restT
    · exact ((keptF c shared).2 fun writes => (apart c writes own shared).1 reads).1) ⟨_, runT, qG'⟩ u b ranG
  obtain ⟨y, runs', atY, runY, touchedY⟩ := localF u atU (fun c reads shared => by
    by_cases own : c = .running
    · subst own; exact still rest restU
    · exact ((keptG c shared).2 fun writes => apart' c writes own shared reads).1) ⟨_, runU, qF'⟩ t a ranF
  have restX := endsG x b runs
  have restY := endsF y a runs'
  have runsAgree : runOf K x = runOf K y := by
    rw [runX, runY, runT, runU, Option.map_some, Option.map_some, comm]
  have agree : ∀ c : Cell, c.Agree x y := Cell.Agree.keyed fun c keyed => by
    by_cases own : c = .running
    · subst own; exact still restX restY
    by_cases shared : Shared K c
    · rcases shared with same | same | ⟨context, same⟩ <;> subst same
      · exact runsAgree.symm
      · simp only [Cell.Agree]; rw [touchedX, touchedY]
      · exact (holder_of_run restX.formed restY.formed runsAgree context)
    by_cases byF : F.writes c
    · have notG := (apart c byF own shared).2 keyed
      exact ((atX c shared).2 notG).2.symm.trans ((atY c shared).1 byF fun scan => absurd scan keyed)
    · by_cases byG : G.writes c
      · exact ((atX c shared).1 byG fun scan => absurd scan keyed).symm.trans ((atY c shared).2 byF).2
      · exact ((atX c shared).2 byG).2.symm.trans (((atY c shared).2 byF).1.symm.trans
          (((atX c shared).2 byG).1.trans ((atY c shared).2 byF).2))
  have same : y = x := Cell.ext agree
    (gathered_of restX.formed restY.formed restX.compact restY.compact agree restX.quiet restY.quiet)
  exact ⟨x, runs, same ▸ runs'⟩

end K5bStateSquare.Shared

/-! ## The readiness unit that begins a join's handler, as its stages

Gate 3's `y`: the signal unit of `Signal.compensationReady scope trigger ordinal` at an ordinal one of the run's joins
holds, where the join's handler is an Activity that stands no job. The whole unit on the registered hooks equals its
closed form `readyRun`: the unit's opening, `enterScope` of the context, `retain` of the record's children there, the
handler's begin queued, the snapshot's journal facts, the run stored with the join moved to running, and `conclude`
as `batchEnded`. Its `LocalShared` follows below. -/

namespace K5bStateSquare.ReadyUnit

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal

/-- The join's handler begin `beginHandler` queues in the context `context`. -/
def handlerBegin (ctx : Ctx) (handler : ElementId) (scope context : ScopeOccurrenceId) (s : State) : Signal :=
  .begin { element := handler, scope := context, continuation := .compensation (s.publishedIn ctx.program scope) }

/-- The unit's body, as stages, from the opened state `e`. -/
def readyBody (ctx : Ctx) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue) (record : Compensable)
    (handler : ElementId) (e : State) : State :=
  let (e1, context) := e.enterScope handler scope record.snapshot.toList none
  let e2 := e1.retain [] (Feature.Compensation.begunChildren record context)
  let e3 := e2.signal (handlerBegin ctx handler scope context e2)
  let e4 := e3.recordSnapshot record.occurrence record.snapshot
  e4.storeRun { owner with
    pending := owner.pending.erase c, running := owner.running.insert context record, readied := owner.readied.erase c }

/-- The whole unit. -/
def readyRun (ctx : Ctx) (u : UnitKey) (sig : Signal) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue)
    (record : Compensable) (handler : ElementId) (s : State) : State :=
  { batchEnded u (.signal (signalName sig)) none State.root
      (readyBody ctx scope owner c record handler
        { s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 }) with reporting := [] }

/-- What the run lookup, the join and its handler are at the unit's start: the join `c` at `ordinal` is pending,
readied and unblocked, and its handler an Activity that stands no job. -/
structure Joined (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (ordinal : Nat) (s : State)
    (owner : CompensationRun) (c : Issue) (record : Compensable) (handler : ElementId) : Prop where
  found : (s.slots.compensation.runMap[({ scope, trigger } : RunKey)]?).map (·.toRun { scope, trigger }) = some owner
  joined : owner.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none = some c
  pending : owner.pending[c]? = some record
  readied : owner.readied.contains c = true
  unblocked : (owner.pending.values ++ owner.running.values).any (Feature.Compensation.precedes ctx record ·) = false
  handled : record.handler = some handler
  activity : ∃ element, ctx.program.element? handler = some element ∧ (element.activity?.isSome ∨ element.scope?.isSome)
  unstood : ctx.program.standsHandler handler = false

theorem readyBody_ok {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {e : State}
    {owner : CompensationRun} {c : Issue} {record : Compensable} {handler : ElementId}
    (joined : Joined ctx scope trigger ordinal e owner c record handler) :
    Feature.Compensation.ready ctx scope trigger ordinal e = .ok (readyBody ctx scope owner c record handler e) := by
  obtain ⟨found, at_, pending, readied, unblocked, handled, ⟨element, elem, activity⟩, unstood⟩ := joined
  have bound : ∃ n, Feature.Compensation.runBound ctx scope = n + 1 := ⟨_, rfl⟩
  obtain ⟨n, bound⟩ := bound
  unfold Feature.Compensation.ready
  rw [found]
  simp only [at_, pending, readied, unblocked, Bool.not_true, Bool.false_eq_true, ite_false, bound]
  unfold Feature.Compensation.beginHandler
  have notNone : ¬(element.activity?.isNone = true ∧ element.scope?.isNone = true) := by
    rintro ⟨h1, h2⟩
    rcases activity with a | a
    · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at a; cases a
    · rw [Option.isNone_iff_eq_none] at h2; rw [h2] at a; cases a
  simp only [handled, elem, bind, Except.bind]
  rw [if_neg (by simpa [Bool.and_eq_true] using notNone)]
  simp only [Feature.Compensation.handlerPriority, unstood, Bool.false_eq_true, ite_false]
  rfl

/-- What `readyBody` keeps of the running parts: it appends the handler's begin to the batch and leaves the writes and
the cancellations alone. -/
theorem readyBody_parts (ctx : Ctx) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue) (record : Compensable)
    (handler : ElementId) (e : State) :
    ∃ sig, (readyBody ctx scope owner c record handler e).batchSignals = e.batchSignals ++ [sig] ∧
      (∃ request, sig = .begin request) ∧
      (readyBody ctx scope owner c record handler e).writes = e.writes ∧
      (readyBody ctx scope owner c record handler e).draft.cancelled = e.draft.cancelled := by
  let entered := e.enterScope handler scope record.snapshot.toList none
  let kept := entered.1.retain [] (Feature.Compensation.begunChildren record entered.2)
  refine ⟨handlerBegin ctx handler scope entered.2 kept, ?_, ⟨_, rfl⟩, ?_, ?_⟩ <;>
    simp [readyBody, kept, entered, storeRun_eq, recordWrites_eq, signal_eq, retain_eq, enterScope_eq]

/-- **The readiness unit that begins a join's handler is its stages**, on the registered hooks, from a state at rest. -/
theorem unitRun_ready {ctx : Ctx} {s : State} (at_ : Rested ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed)
    (fresh : s.transitions.contains u = false) {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {owner : CompensationRun} {c : Issue} {record : Compensable} {handler : ElementId} (stands : s.stands scope = true)
    (joined : Joined ctx scope trigger ordinal s owner c record handler) (batch : UnitKey) :
    unitRun Registry.hooks ctx (.signal u (.compensationReady scope trigger ordinal) batch) s =
      .ok (readyRun ctx u (.compensationReady scope trigger ordinal) scope owner c record handler s) := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, _, unwritten, draft⟩ := run
  generalize entered : ({ s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 } : State) = e
  have joined' : Joined ctx scope trigger ordinal e owner c record handler := by
    subst entered
    exact ⟨joined.found, joined.joined, joined.pending, joined.readied, joined.unblocked, joined.handled, joined.activity,
      joined.unstood⟩
  have stands' : e.stands scope = true := by subst entered; exact stands
  have body : dispatchSignal Registry.hooks ctx (.compensationReady scope trigger ordinal) e =
      .ok (readyBody ctx scope owner c record handler e) := by
    unfold dispatchSignal
    rw [Laws.Step.perform_run (by simp [stale, signalWork]) (by simp [gone, signalWork, stands'])]
    simp only [signalWork, Laws.Registry.hooks_compensationReady, readyBody_ok joined', Except.mapError]
  obtain ⟨sig, batched, ⟨request, begins⟩, writes, cancelled⟩ := readyBody_parts ctx scope owner c record handler e
  have eSignals : e.batchSignals = [] := by subst entered; exact signals
  have eWrites : e.writes = [] := by subst entered; exact unwritten
  have eDraft : e.draft = {} := by subst entered; exact draft
  have absorbed : absorb Registry.hooks ctx 0 (readyBody ctx scope owner c record handler e) =
      .ok (readyBody ctx scope owner c record handler e) := by
    unfold absorb
    rw [batched, eSignals, begins]
    simp [signalWork]
  have empty : s.batchSignals.length = 0 := by simp [signals]
  have seed : (u == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have concluded := conclude_batched (unit := u) (cause := .signal (signalName (.compensationReady scope trigger ordinal)))
    (element := none) (owner := State.root) unoffered silent (s := readyBody ctx scope owner c record handler e)
    (by rw [writes, eWrites]) (by rw [cancelled, eDraft])
    (by
      rw [batched, eSignals, begins]
      intro signal inside
      simp only [List.nil_append, List.mem_singleton] at inside
      subst inside
      cases h : ctx.program.options.branchSchedule <;>
        simp [h, groupKey?, finishKey?, finishOf?, readyKey?, signalWork, bind, Except.bind])
    (writeAheadOfEnd_unchanging (by
      rw [batched, eSignals, begins]
      intro work inside
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton] at inside
      subst inside
      rfl))
  unfold unitRun runEnabled microStep readyRun
  simp only [fresh, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure,
    Laws.Step.deferred_unmarked unmarked, empty]
  rw [entered, body]
  dsimp only
  rw [absorbed]
  dsimp only
  rw [concluded]
  rfl

/-! ### The unit as a store after a store-free run -/

/-- The run store alone, without its reach report, which the unit's end empties. -/
def storeOnly (run : CompensationRun) (s : State) : State :=
  { s with slots := { s.slots with compensation := s.slots.compensation.putRun run } }

/-- The unit's opening. -/
def opened (u : UnitKey) (s : State) : State := { s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 }

/-- `readyBody` without its store. -/
def plainBody (ctx : Ctx) (scope : ScopeOccurrenceId) (record : Compensable) (handler : ElementId) (e : State) : State :=
  let (e1, context) := e.enterScope handler scope record.snapshot.toList none
  let e2 := e1.retain [] (Feature.Compensation.begunChildren record context)
  let e3 := e2.signal (handlerBegin ctx handler scope context e2)
  e3.recordSnapshot record.occurrence record.snapshot

/-- `readyRun` without its store. -/
def plainRun (ctx : Ctx) (u : UnitKey) (sig : Signal) (scope : ScopeOccurrenceId) (record : Compensable) (handler : ElementId)
    (s : State) : State :=
  { batchEnded u (.signal (signalName sig)) none State.root (plainBody ctx scope record handler (opened u s)) with reporting := [] }

/-- The context the unit enters: the first issue of its own key. -/
abbrev contextOf (u : UnitKey) (handler : ElementId) (scope : ScopeOccurrenceId) : ScopeOccurrenceId :=
  scope.child handler (.fresh u 0)

/-- The run the unit stores. -/
def readied (owner : CompensationRun) (c : Issue) (context : ScopeOccurrenceId) (record : Compensable) : CompensationRun :=
  { owner with pending := owner.pending.erase c, running := owner.running.insert context record, readied := owner.readied.erase c }

/-- **The unit is its store-free run, then the store**: nothing after the store reads or writes the registry, and the
unit's end empties the store's reach report. -/
theorem readyRun_split (ctx : Ctx) (u : UnitKey) (sig : Signal) (scope : ScopeOccurrenceId) (owner : CompensationRun) (c : Issue)
    (record : Compensable) (handler : ElementId) (s : State) :
    readyRun ctx u sig scope owner c record handler s =
      storeOnly (readied owner c (contextOf u handler scope) record) (plainRun ctx u sig scope record handler s) := by
  simp only [readyRun, plainRun, storeOnly, readyBody, plainBody, opened, batchEnded, storeRun_eq, enterScope_eq, retain_eq,
    signal_eq, recordWrites_eq, Laws.Step.journalDraft_eq, readied, contextOf]
  rfl

/-! ### The store touches only the run it stores -/

open K5bStateSquare.Shared in
theorem storeOnly_unshared (run : CompensationRun) (x : State) (c : Cell) (unshared : ¬ Shared run.key c) :
    c.Agree x (storeOnly run x) := by
  cases c with
  | run k =>
    have apart : compare run.key k ≠ .eq := fun h => unshared (.inl (by rw [Std.LawfulEqCmp.eq_of_compare h]))
    simp only [Cell.Agree, storeOnly, putRun_def, RunMap.put, Std.ExtTreeMap.getElem?_insert, apart, ite_false]
  | touchedRun k =>
    have apart : compare run.key k ≠ .eq := fun h => unshared (.inr (.inl (by rw [Std.LawfulEqCmp.eq_of_compare h])))
    simp only [Cell.Agree, storeOnly, putRun_def, Std.ExtTreeMap.getElem?_insert, apart, ite_false]
  | holder context k =>
    have apart : k ≠ run.key := fun h => unshared (.inr (.inr ⟨context, by rw [h]⟩))
    simp only [Cell.Agree, storeOnly, putRun_def]
    rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem, mem_holdersMark, mem_holdersUnmark]
    simp [apart]
  | _ => rfl

theorem storeOnly_run (run : CompensationRun) (x : State) :
    (storeOnly run x).slots.compensation.runMap[run.key]? = some run.toRecord ∧
      (storeOnly run x).slots.compensation.touchedRuns[run.key]? = some () := by
  simp [storeOnly, putRun_def, RunMap.put]

/-! ### The store-free run is local -/

theorem retain_nil (s : State) : s.retain [] [] = s := by
  simp only [retain_eq, without_nil]; rfl

/-- The handler's begin queued and the snapshot's journal facts. -/
def signalled (ctx : Ctx) (handler : ElementId) (scope : ScopeOccurrenceId) (u : UnitKey) (record : Compensable) (s : State) :
    State :=
  (s.signal (handlerBegin ctx handler scope (contextOf u handler scope) s)).recordSnapshot record.occurrence record.snapshot

/-- The store-free run as stages. -/
def plainSteps (ctx : Ctx) (u : UnitKey) (sig : Signal) (scope : ScopeOccurrenceId) (record : Compensable) (handler : ElementId) :
    State → Except Failure (State × Unit) :=
  andThen (andThen (andThen (andThen (fun s => .ok (opened u s, ()))
    fun _ s => .ok (s.enterScope handler scope record.snapshot.toList none))
    fun _ s => .ok (signalled ctx handler scope u record s, ()))
    fun _ s => .ok (batchEnded u (.signal (signalName sig)) none State.root s, ()))
    fun _ s => .ok ({ s with reporting := [] }, ())

theorem plainRun_steps {ctx : Ctx} {u : UnitKey} {sig : Signal} {scope : ScopeOccurrenceId} {record : Compensable}
    {handler : ElementId} (childless : Feature.Compensation.begunChildren record (contextOf u handler scope) = []) (s : State) :
    plainSteps ctx u sig scope record handler s = .ok (plainRun ctx u sig scope record handler s, ()) := by
  have entered : ((opened u s).enterScope handler scope record.snapshot.toList none).2 = contextOf u handler scope := by
    rw [enterScope_eq]; rfl
  simp only [plainSteps, andThen, plainRun, plainBody, signalled]
  generalize ((opened u s).enterScope handler scope record.snapshot.toList none) = E at entered ⊢
  obtain ⟨e1, Y⟩ := E
  simp only at entered
  subst entered
  simp only [childless, retain_nil]

theorem publishedIn_seen {program : Program} {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Placed s base c → c.Agree s s') :
    s'.publishedIn program base = s.publishedIn program base := by
  have seen : ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x := fun x above => by
    have := agree _ (.scope above)
    simp only [Cell.Agree] at this
    simp only [State.scopeOf?, this]
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      State.publishedIn.go s' program segments x same = State.publishedIn.go s program segments x same := by
    intro segments
    induction segments with
    | nil => intro x same above; simp only [State.publishedIn.go]
    | cons segment rest ih =>
      intro x same above
      have next := ih (x.up same) rfl (above_up same above)
      simp only [State.publishedIn.go, State.stands, seen x above, seen _ (above_up same above), next]
      try rfl
  exact walk _ _ rfl (List.suffix_refl _)

theorem opened_local {Holds : State → Prop} (u : UnitKey) (s : State) :
    LocalAt Holds (fun s => .ok (opened u s, ())) ⟨Owns u, Owns u⟩ s := by
  refine LocalAt.step (w := fun s => (opened u s, ())) (fun _ h _ => h) fun s' _ agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, opened, r3, r4, r5, r6, r7]⟩
  case signal k =>
    by_cases same : u = k
    · subst same; exact .inl ⟨.taking, fun _ => by simp [Cell.Agree, opened]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, opened, Std.ExtTreeMap.getElem?_erase, same]
  all_goals exact .inr ⟨rfl, rfl⟩

theorem signalled_local {Holds : State → Prop} (ctx : Ctx) (handler : ElementId) (scope : ScopeOccurrenceId) (u : UnitKey)
    (record : Compensable) (s : State) :
    LocalAt Holds (fun s => .ok (signalled ctx handler scope u record s, ()))
      ⟨fun c => c = .running ∨ Placed s scope c, (· = .running)⟩ s := by
  refine LocalAt.step (w := fun s => (signalled ctx handler scope u record s, ())) (fun c h _ => .inl h)
    fun s' _ agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ (.inl rfl)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have published := publishedIn_seen (program := ctx.program) (base := scope) fun c placed => agree c (.inr placed)
  by_cases own : c = .running
  · subst own
    exact .inl ⟨rfl, fun _ => by
      simp [Cell.Agree, runningOf, signalled, handlerBegin, signal_eq, recordWrites_eq, published, r1, r2, r3, r4, r5, r6, r7]⟩
  · refine .inr ⟨?_, ?_⟩ <;> cases c <;> first | rfl | exact absurd rfl own

/-- What the store-free run reads and writes, at the state it starts in. -/
def plainFoot (u : UnitKey) (handler : ElementId) (scope : ScopeOccurrenceId) (record : Compensable) (s : State) :
    Kernel.Proofs.Concurrency.Equal.Footprint :=
  let e := opened u s
  let e1 := (e.enterScope handler scope record.snapshot.toList none).1
  let F := (((⟨Owns u, Owns u⟩ : Kernel.Proofs.Concurrency.Equal.Footprint).seq
      ⟨EnterWrites handler scope none e, EnterWrites handler scope none e⟩).seq
      ⟨fun c => c = .running ∨ Placed e1 scope c, (· = .running)⟩).seq ⟨Owns u, Owns u⟩
  let F := F.seq ⟨fun _ => False, fun _ => False⟩
  ⟨fun c => F.reads c ∨ c = .scope scope, F.writes⟩

theorem plain_local {ctx : Ctx} {u : UnitKey} {sig : Signal} {scope : ScopeOccurrenceId} {record : Compensable}
    {handler : ElementId} (s : State) :
    LocalAt Any (plainSteps ctx u sig scope record handler) (plainFoot u handler scope record s) s := by
  have issuing : ∀ x : State, (signalled ctx handler scope u record
      ((opened u x).enterScope handler scope record.snapshot.toList none).1).issuing = u := fun x => by
    simp [signalled, signal_eq, recordWrites_eq, enterScope_eq, opened]
  have one := (opened_local (Holds := Any) u s).bind (Then := Any) trivial
    (fun t _ ran => by
      cases ok_state ran
      exact (enterScope_local (Holds := Any) handler scope record.snapshot.toList none).at trivial)
    fun _ _ _ _ _ _ => trivial
  have two := one.bind (Then := Any) trivial
    (fun t _ ran => by
      simp only [andThen] at ran
      cases ok_state ran
      exact signalled_local ctx handler scope u record _)
    fun _ _ _ _ _ _ => trivial
  have three := two.bind (Then := fun t => t.issuing = u) trivial
    (fun t _ ran => by
      simp only [andThen] at ran
      cases ok_state ran
      exact batchEnded_at (cause := .signal (signalName sig)) (element := none) (owner := State.root) (issuing _) (issuing _))
    fun s' t _ _ _ ran => by
      simp only [andThen] at ran
      cases ok_state ran
      exact issuing _
  have four := three.bind (Then := fun _ => True) trivial
    (fun _ _ _ => reported_local) fun _ _ _ _ _ _ => trivial
  exact four.widen (fun c h => .inl h) (fun c h => h) fun c h _ => .inl h

/-! ### The readiness unit is local but for its run -/

/-- What the readiness unit needs of its run's record `r` under `K`: the join at `ordinal` is `c`, pending with `record`,
readied and unblocked. -/
structure ReadyQ (ctx : Ctx) (K : RunKey) (ordinal : Nat) (c : Issue) (record : Compensable) (r : RunRecord) : Prop where
  joined : (r.toRun K).joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none = some c
  pending : (r.toRun K).pending[c]? = some record
  readied : (r.toRun K).readied.contains c = true
  unblocked : ((r.toRun K).pending.values ++ (r.toRun K).running.values).any (Feature.Compensation.precedes ctx record ·) = false

/-- What the readiness unit does to its run's record. -/
def readyφ (K : RunKey) (c : Issue) (context : ScopeOccurrenceId) (record : Compensable) (r : RunRecord) : RunRecord :=
  (readied (r.toRun K) c context record).toRecord

open K5bStateSquare.Shared in
theorem plainFoot_unshared {u : UnitKey} {handler : ElementId} {scope : ScopeOccurrenceId} {record : Compensable} {s : State}
    {K : RunKey} (c : Cell) (reads : (plainFoot u handler scope record s).reads c) : ¬ Shared K c := by
  have o1 : ∀ k, ¬ Owns u (.run k) := fun _ h => nomatch h
  have o2 : ∀ k, ¬ Owns u (.touchedRun k) := fun _ h => nomatch h
  have o3 : ∀ x k, ¬ Owns u (.holder x k) := fun _ _ h => nomatch h
  have e1 : ∀ e k, ¬ EnterWrites handler scope none e (.run k) := fun _ _ h => nomatch h
  have e2 : ∀ e k, ¬ EnterWrites handler scope none e (.touchedRun k) := fun _ _ h => nomatch h
  have e3 : ∀ e x k, ¬ EnterWrites handler scope none e (.holder x k) := fun _ _ _ h => nomatch h
  have p1 : ∀ e k, ¬ Placed e scope (.run k) := fun _ _ h => nomatch h
  have p2 : ∀ e k, ¬ Placed e scope (.touchedRun k) := fun _ _ h => nomatch h
  have p3 : ∀ e x k, ¬ Placed e scope (.holder x k) := fun _ _ _ h => nomatch h
  rintro (rfl | rfl | ⟨x, rfl⟩) <;>
    simp [plainFoot, Kernel.Proofs.Concurrency.Equal.Footprint.seq, o1, o2, o3, e1, e2, e3, p1, p2, p3] at reads

open K5bStateSquare.Shared in
/-- **The readiness unit that begins a join's handler is local but for its run**: from any state at rest that agrees with
`s` on what its store-free run reads and holds the run with the join ready, it runs as from `s`, and it moves the join
from pending to running in the record it finds. -/
theorem ready_localShared {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx)
    (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed) {scope : ScopeOccurrenceId} {trigger : OccurrenceName}
    {ordinal : Nat} {c : Issue} {record : Compensable} {handler : ElementId} (handled : record.handler = some handler)
    (activity : ∃ element, ctx.program.element? handler = some element ∧ (element.activity?.isSome ∨ element.scope?.isSome))
    (unstood : ctx.program.standsHandler handler = false)
    (childless : Feature.Compensation.begunChildren record (contextOf u handler scope) = []) (batch : UnitKey) {s : State}
    (rest : Rested ctx.program s) (fresh : s.transitions.contains u = false) (stands : s.stands scope = true)
    {r : RunRecord} (found : runOf { scope, trigger } s = some r) (q : ReadyQ ctx { scope, trigger } ordinal c record r) :
    LocalShared { scope, trigger } (Rested ctx.program)
      (lift (unitRun Registry.hooks ctx (.signal u (.compensationReady scope trigger ordinal) batch)))
      (plainFoot u handler scope record s) (ReadyQ ctx { scope, trigger } ordinal c record)
      (readyφ { scope, trigger } c (contextOf u handler scope) record) s := by
  have joinedOf : ∀ {x : State} {r : RunRecord}, runOf { scope, trigger } x = some r → ReadyQ ctx { scope, trigger } ordinal c record r →
      ReadyUnit.Joined ctx scope trigger ordinal x (r.toRun { scope, trigger }) c record handler := fun found q =>
    ⟨by simp only [runOf] at found; simp [found], q.joined, q.pending, q.readied, q.unblocked, handled, activity, unstood⟩
  have runs : ∀ {x : State} {r : RunRecord}, Rested ctx.program x → x.transitions.contains u = false → x.stands scope = true →
      runOf { scope, trigger } x = some r → ReadyQ ctx { scope, trigger } ordinal c record r →
      lift (unitRun Registry.hooks ctx (.signal u (.compensationReady scope trigger ordinal) batch)) x =
        .ok (storeOnly (readied (r.toRun { scope, trigger }) c (contextOf u handler scope) record)
          (plainRun ctx u (.compensationReady scope trigger ordinal) scope record handler x), ()) := by
    intro x r at_ fresh stands found q
    rw [lift, unitRun_ready at_ unmarked unoffered silent unseeded fresh stands (joinedOf found q) batch, readyRun_split]
    rfl
  intro s' rest' agree ⟨r', found', q'⟩ t a ran
  have agree' : ∀ c, (plainFoot u handler scope record s).reads c → c.Agree s s' := fun c reads =>
    agree c reads (plainFoot_unshared c reads)
  have fresh' : s'.transitions.contains u = false := by
    have := agree' (.transition u) (.inl (.inl (.inl (.inl (.inl .transition)))))
    simp only [Cell.Agree] at this
    rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, this]
  have stands' : s'.stands scope = true := by
    have := agree' (.scope scope) (.inr rfl)
    simp only [Cell.Agree] at this
    rw [← stands]
    simp only [State.stands, State.scopeOf?, this]
  rw [runs rest fresh stands found q] at ran
  cases ran
  obtain ⟨p', ran', cells⟩ := plain_local (ctx := ctx) (sig := .compensationReady scope trigger ordinal) s s' trivial agree' _ ()
    (plainRun_steps childless s)
  rw [plainRun_steps childless s'] at ran'
  cases ran'
  refine ⟨_, runs rest' fresh' stands' found' q', fun c unshared => ⟨fun written before => ?_, fun unwritten => ?_⟩, ?_, ?_⟩
  · exact (storeOnly_unshared _ _ c (by simpa [readied, CompensationRun.key] using unshared)).symm.trans
      (((cells c).1 written before).trans (storeOnly_unshared _ _ c (by simpa [readied, CompensationRun.key] using unshared)))
  · have kept := (cells c).2 unwritten
    exact ⟨kept.1.trans (storeOnly_unshared _ _ c (by simpa [readied, CompensationRun.key] using unshared)),
      kept.2.trans (storeOnly_unshared _ _ c (by simpa [readied, CompensationRun.key] using unshared))⟩
  · have := (storeOnly_run (readied (r'.toRun { scope, trigger }) c (contextOf u handler scope) record)
      (plainRun ctx u (.compensationReady scope trigger ordinal) scope record handler s')).1
    simp only [readied, CompensationRun.key, scope_toRun, trigger_toRun] at this
    rw [runOf, found', Option.map_some]
    simpa [readyφ, readied] using this
  · have := (storeOnly_run (readied (r'.toRun { scope, trigger }) c (contextOf u handler scope) record)
      (plainRun ctx u (.compensationReady scope trigger ordinal) scope record handler s')).2
    simpa [readied, CompensationRun.key] using this

end K5bStateSquare.ReadyUnit

/-! ## The unit that begins and completes a plain compensation handler

Gate 3's `x`: the signal unit of a handler's begin, `Signal.begin` of a plain Task in a compensation context. The Task
completes with the empty submission, and its absorbed completion's continuation is `Hooks.handlerCompleted`, which
releases the context the run holds. `unitRun_handler` reduces the whole unit to its stages up to the run's `advance`,
taking as premises what the completion reads of the begun state (`Lone`, the context idle, the holder, the run not
ended) and the advance's result `d`; `advance_quiet` (`RunSquare.lean`) supplies `d` at the reached pair. -/


namespace K5bStateSquare.HandlerUnit

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal
open K5bStateSquare.ReadyUnit (opened opened_local)

/-- A plain Task begun as a compensation handler: no inputs, properties, boundaries, frame, loop or timers. -/
structure PlainHandler (ctx : Ctx) (request : BeginRequest) (header : Header) (payload : ActivityPayload) : Prop where
  found : ctx.program.element? request.element = some (.activity header payload)
  work : payload.work = .none
  inputs : payload.envelope.inputs = []
  boundaries : payload.envelope.boundaries = []
  unlooped : payload.envelope.multiInstance = none
  unframed : ctx.program.framesElement (.activity header payload) = false
  handler : ∃ home, request.continuation = .compensation home
  plain : request.reserved = none
  unwritten : request.writes = []
  outputs : payload.envelope.outputs = []
  unhandled : payload.envelope.compensationHandlers = []
  order : ctx.program.options.conditionOrder = .afterOutputs

/-- The begin's occurrence and the state it leaves, with the completion queued. -/
def begun (request : BeginRequest) (type_ : String) (e : State) : State × Occurrence :=
  e.beginOccurrence request .element type_

theorem begin_handler {ctx : Ctx} (unmarked : Unmarked ctx.program) (silent : Unlistened ctx) {request : BeginRequest}
    {header : Header} {payload : ActivityPayload} (plain : PlainHandler ctx request header payload) {type_ : String}
    (typed : ctx.program.sourceType? request.element = some type_) {e : State} (stands : e.stands request.scope = true) :
    dispatchSignal Registry.hooks ctx (.begin request) e =
      .ok ((begun request type_ e).1.signal (.complete (begun request type_ e).2.id .outgoing (.activity .outputSet [] []) .outward)) := by
  obtain ⟨home, continued⟩ := plain.handler
  have role : roleOf ctx.program request = .element := by
    simp [roleOf, continued, Continuation.body?, plain.found, Element.envelope?, plain.unlooped]
  unfold dispatchSignal
  rw [Laws.Step.perform_run (by simp [stale, signalWork, stands]) (by simp [gone, signalWork, beginActs, continued, Continuation.body?])]
  have elem : (begun request type_ e).2.element = request.element := by simp [begun, beginOccurrence_eq plain.plain]
  have roleOcc : (begun request type_ e).2.role = .element := by simp [begun, beginOccurrence_eq plain.plain]
  simp only [signalWork, begin, typed, requireScope, stands, ite_true, role, bind, Except.bind]
  simp only [begun] at elem roleOcc ⊢
  generalize e.beginOccurrence request .element type_ = b at elem roleOcc ⊢
  obtain ⟨t, occ⟩ := b
  dsimp only at elem roleOcc ⊢
  rw [Laws.Step.deferred_unmarked unmarked]
  have mapped : ctx.evaluateMappings (t.evalContext ctx.program occ.scope) [] = .ok (some []) := by
    simp [Ctx.evaluateMappings, Ctx.evaluateMappingsWith, lastWrites, keyed, pure, Except.pure, bind, Except.bind]
  simp only [dispatch, runStages, entryOf, elem, plain.found, bodyLoop?, roleOcc, activityEntry, Laws.Registry.hooks_enterActivity,
    Feature.Work.enterActivity, plain.work, Work.user?, Option.map_none, Option.getD_none, List.isEmpty_nil, ite_true,
    plain.inputs, mapped, Feature.Work.enterLocal, Feature.Work.instanceFrames, plain.unlooped, Option.isSome_none,
    Bool.false_and, Bool.false_eq_true, ite_false, Feature.Work.enterInputs, plain.unframed, Bool.not_false, Bool.and_self,
    Work.call?, Option.any_none, plain.unwritten, bind, Except.bind, pure, Except.pure, afterEntry, openStage, opensBoundaries,
    plain.boundaries, Bool.not_true, Laws.Registry.hooks_openTimers, Feature.Work.openTimers, List.foldlM_nil, silent.listen,
    Option.isNone_none, show (Listened.silent == Listened.raised) = false from rfl,
    show (Listened.silent == Listened.silent) = true from rfl, Laws.Registry.hooks_behaveActivity, Feature.Work.behaveActivity]
  simp only [show (ActivationRole.element == ActivationRole.multiInstanceBody) = false from rfl, Bool.false_eq_true, ite_false,
    Option.map_some, bind, Except.bind, afterEntry, openStage, opensBoundaries, plain.boundaries, List.isEmpty_nil, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, ite_false, Option.isNone_none, Bool.not_false, Bool.true_and, Bool.false_and,
    Feature.Work.openTimers, plain.work, Work.user?, Option.map_none, Option.getD_none, List.foldlM_nil, pure, Except.pure,
    silent.listen, show (Listened.silent == Listened.raised) = false from rfl,
    show (Listened.silent == Listened.silent) = true from rfl, Feature.Work.behaveActivity, Bool.and_self, ite_true]
  rfl

/-! ## The completion: the pipeline, then the run's release -/

open Kernel.Laws.Step in
theorem complete_handler {ctx : Ctx} (unmarked : Unmarked ctx.program) (silent : Unlistened ctx) {request : BeginRequest}
    {header : Header} {payload : ActivityPayload} (plain : PlainHandler ctx request header payload) {type_ : String}
    {occ : Occurrence} (named : occ.element = request.element) (typed : ctx.program.sourceType? occ.element = some type_)
    (continued : ∃ home, occ.continuation = .compensation home) (role : occ.role = .element) (started : occ.begun = true)
    {a : State} (found : a.occurrenceMap[occ.id]? = some occ)
    (lone : Lone occ.id a) :
    complete Registry.hooks ctx occ.id .outgoing (.activity .outputSet [] []) .outward [] a =
      (Feature.Compensation.handlerCompleted ctx occ (a.withoutRecord occ.id)).map
        fun t => t.recordEnd (a.keyOf occ) .completed := by
  obtain ⟨home, continued⟩ := continued
  have seen : a.occurrence? occ.id = some occ := by simp [State.occurrence?, found]
  have element : ctx.program.element? occ.element = some (.activity header payload) := named ▸ plain.found
  have landed : ∀ writer, Registry.hooks.writeOutputs ctx occ.scope [] writer a = .ok a := fun _ => by
    rw [Laws.Registry.hooks_writeOutputs]; rfl
  have outputs : resolveOutputs ctx occ (.activity .outputSet [] []) a = .ok [] := by
    simp [resolveOutputs, element, Laws.IL.envelope?_activity, plain.outputs, Ctx.completionOutputs, Ctx.evaluateMappingsWith,
      lastWrites, Kernel.keyed, pure, Except.pure, bind, Except.bind]
  have uninterrupted : a.interruptedIn occ.id = false := by
    simp [State.interruptedIn, State.localScope?, lone.owns]
  have ownedNone : Feature.Compensation.ownedScope? ctx occ a = none := by
    simp [Feature.Compensation.ownedScope?, element, Laws.IL.scope?_activity]
  have placed : Feature.Compensation.placement ctx occ a = none ∨
      ∃ target, Feature.Compensation.placement ctx occ a = some (none, target) := by
    unfold Feature.Compensation.placement
    simp only [element, Option.bind_some, Laws.IL.envelope?_activity, plain.unhandled, List.head?_nil, Option.bind_none]
    repeat' split
    all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  have kept : Feature.Compensation.completed ctx occ a = .ok a := by
    unfold Feature.Compensation.completed
    rcases placed with h | ⟨target, h⟩ <;> rw [h]
    simp [ownedNone]
  have removed : a.removeOccurrence ctx.positionLe occ.id = a.withoutRecord occ.id := by
    have owns : (a.withoutRecord occ.id).ownedBy occ.id = [] :=
      (lone.sub (t := a.withoutRecord occ.id) (by rw [withoutRecord_eq]; exact ItemsSub.refl _)
        (by rw [withoutRecord_eq]; exact fun _ _ h => h)).owns
    unfold State.removeOccurrence
    simp only [owns, List.mergeSort_nil, List.foldl_nil]
  have through : listenEnd Registry.hooks ctx occ .outgoing a = .ok (a, true) :=
    Laws.Step.listenEnd_through (.inl (silent.listen _ _ _ _))
  unfold complete
  simp only [seen, typed, State.startReserved, started, ite_true, Laws.Step.offerCaught_nil, Laws.Registry.hooks_leave,
    Feature.Subscriptions.leave, lone.closes, lone.disarms, bind, Except.bind, Laws.Registry.hooks_select, Feature.Flow.select,
    plain.order, through, outputs, landed, uninterrupted, Laws.Registry.hooks_completed, kept, removed, continueAfter,
    continued, Laws.Registry.hooks_handlerCompleted, Laws.Step.deferred_unmarked unmarked, Bool.false_eq_true, ite_false,
    Bool.not_true]
  cases Feature.Compensation.handlerCompleted ctx occ (a.withoutRecord occ.id) <;> rfl

/-- A completed handler whose context is idle and held by a run it does not end advances the run after leaving it. -/
theorem handlerCompleted_release {ctx : Ctx} {occ : Occurrence} {b : State} {owner : CompensationRun}
    (idle : b.idle occ.scope = true) (held : b.slots.compensation.holder? occ.scope = some owner)
    (going : Feature.Compensation.endsRun ctx occ.scope owner = false) :
    Feature.Compensation.handlerCompleted ctx occ b =
      Feature.Compensation.advance ctx owner.scope owner.trigger (Feature.Compensation.leaveContext ctx occ.scope owner b)
        (2 * (ctx.program.elements.length + occ.scope.spine.level) + 1) := by
  unfold Feature.Compensation.handlerCompleted
  simp only [idle, Bool.not_true, Bool.false_eq_true, ite_false, held, Feature.Compensation.runBound]
  rw [show 2 * (ctx.program.elements.length + occ.scope.spine.level) + 2 =
    (2 * (ctx.program.elements.length + occ.scope.spine.level) + 1) + 1 from rfl]
  simp only [Feature.Compensation.release, going, Bool.false_eq_true, ite_false]

/-- The unit after its run advanced to `d`: the end recorded, the batch concluded and the reports emptied. -/
def handlerRun (u : UnitKey) (sig : Signal) (key : OccurrenceKey) (d : State) : State :=
  { batchEnded u (.signal (signalName sig)) none State.root (d.recordEnd key .completed) with reporting := [] }

/-- **The handler's unit is its stages**: its begin, its absorbed completion, the run's release and advance to `d`, and
the unit's end, from a state at rest, given what the completion reads of the begun state. -/
theorem unitRun_handler {ctx : Ctx} {s : State} (at_ : Rested ctx.program s) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed)
    (fresh : s.transitions.contains u = false) (absorbs : Absorbs ctx u) {request : BeginRequest} {header : Header}
    {payload : ActivityPayload} (plain : PlainHandler ctx request header payload) {type_ : String}
    (typed : ctx.program.sourceType? request.element = some type_) (stands : s.stands request.scope = true)
    (schedule : ctx.program.options.branchSchedule = .orderInvariant)
    (lone : Lone (begun request type_ (opened u s)).2.id (begun request type_ (opened u s)).1)
    {owner : CompensationRun} {d : State}
    (idle : ((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id).idle request.scope = true)
    (held : s.slots.compensation.holder? request.scope = some owner)
    (going : Feature.Compensation.endsRun ctx request.scope owner = false)
    (advanced : Feature.Compensation.advance ctx owner.scope owner.trigger
      (Feature.Compensation.leaveContext ctx request.scope owner
        ((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id))
      (2 * (ctx.program.elements.length + request.scope.spine.level) + 1) = .ok d)
    (quietD : d.batchSignals = []) (unwrittenD : d.writes = []) (cleanD : d.draft.cancelled = [])
    (batch : UnitKey) :
    unitRun Registry.hooks ctx (.signal u (.begin request) batch) s =
      .ok (handlerRun u (.begin request) ((begun request type_ (opened u s)).1.keyOf (begun request type_ (opened u s)).2) d) := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, _, unwritten, draft⟩ := run
  obtain ⟨home, continued⟩ := plain.handler
  have stands' : (opened u s).stands request.scope = true := by
    rw [← stands]; simp [opened, State.stands, State.scopeOf?]
  have body := begin_handler unmarked silent plain typed stands'
  have shape := beginOccurrence_eq (s := opened u s) plain.plain .element type_
  have named : (begun request type_ (opened u s)).2.element = request.element := by rw [begun, shape]
  have placedIn : (begun request type_ (opened u s)).2.scope = request.scope := by rw [begun, shape]
  have contOcc : (begun request type_ (opened u s)).2.continuation = .compensation home := by rw [begun, shape]; simp [continued]
  have roleOcc : (begun request type_ (opened u s)).2.role = .element := by rw [begun, shape]
  have startedOcc : (begun request type_ (opened u s)).2.begun = true := by rw [begun, shape]
  have foundOcc : (begun request type_ (opened u s)).1.occurrenceMap[(begun request type_ (opened u s)).2.id]? =
      some (begun request type_ (opened u s)).2 := by rw [begun, shape]; simp
  have idOcc : (begun request type_ (opened u s)).2.id = ⟨request.scope, request.element, .fresh u 0⟩ := by
    rw [begun, shape]; rfl
  have bodiless := unissued_body at_.formed (congrArg Prod.fst at_.running) fresh unseeded request.scope request.element 0
  have unbatched : (begun request type_ (opened u s)).1.batchSignals = [] := by rw [begun, shape]; simp [opened, signals]
  have slotsSame : (begun request type_ (opened u s)).1.slots = s.slots := by rw [begun, shape]; simp [opened]
  have issuingT : (begun request type_ (opened u s)).1.issuing = u := by rw [begun, shape]; simp [opened]
  have writesT : (begun request type_ (opened u s)).1.writes = [] := by rw [begun, shape]; simp [opened, unwritten]
  generalize begun request type_ (opened u s) = B at *
  obtain ⟨t, occ⟩ := B
  dsimp only at *
  rw [← placedIn] at idle going advanced held
  have completed := complete_handler unmarked silent plain named (named ▸ typed) ⟨home, contOcc⟩ roleOcc startedOcc foundOcc lone
  have released : Feature.Compensation.handlerCompleted ctx occ (t.withoutRecord occ.id) = .ok d := by
    rw [handlerCompleted_release idle (by simpa [withoutRecord_eq, slotsSame] using held) going, advanced]
  have seen : t.occurrence? occ.id = some occ := by simp [State.occurrence?, foundOcc]
  have absorbed : absorb Registry.hooks ctx 0 (t.signal (.complete occ.id .outgoing (.activity .outputSet [] []) .outward)) =
      .ok (d.recordEnd (t.keyOf occ) .completed) := by
    have back : ({ t.signal (.complete occ.id .outgoing (.activity .outputSet [] []) .outward) with batchSignals := [] } : State) = t := by
      rw [signal_eq, ← unbatched]
    have quiet : offerFiring ctx (t.signal (.complete occ.id .outgoing (.activity .outputSet [] []) .outward)) = false :=
      absorbs _ (by rw [signal_eq]; exact issuingT)
    unfold absorb
    rw [signal_eq] at back quiet ⊢
    have none_ : t.slots.multiInstanceMap[occ.id]? = none := by rw [slotsSame, idOcc]; exact bodiless
    simp only [unbatched, List.nil_append, List.drop_zero, signalWork, finishOf?, schedule, Option.map_none, none_,
      Option.isNone_none, Bool.true_and, List.take_zero] at back quiet ⊢
    simp only [quiet, Bool.not_false, ite_true]
    rw [back, Laws.Step.perform_run (by simp [stale]) (by simp [gone, seen])]
    dsimp only
    rw [completed, released]
    rfl
  have seed : (u == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have empty : s.batchSignals.length = 0 := by simp [signals]
  unfold unitRun runEnabled microStep handlerRun
  simp only [fresh, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure,
    Laws.Step.deferred_unmarked unmarked, empty]
  have body' : dispatchSignal Registry.hooks ctx (.begin request)
      { s with queuedSignals := s.queuedSignals.erase u, issuing := u, issueNext := 0 } =
      .ok (t.signal (.complete occ.id .outgoing (.activity .outputSet [] []) .outward)) := body
  rw [body']
  dsimp only
  rw [absorbed]
  dsimp only
  rw [conclude_batched unoffered silent (by simp [recordEnd_eq, unwrittenD]) (by simp [recordEnd_eq, cleanD])
    (by simp [recordEnd_eq, quietD]) (by simp [recordEnd_eq, quietD, writeAheadOfEnd])]
  rfl

/-! ## Leaving an emptied context is local -/

/-- A context left with nothing in it: no scope occurrence, occurrence, item or token inside to clear, no retained
record in it, no called instance and no owning occurrence. -/
structure Emptied (le : Issue → Issue → Bool) (X : ScopeOccurrenceId) (st : State) : Prop where
  cleared : st.clearInside le X = st
  unretained : st.slots.compensation.dropRetainedIn [X] = st.slots.compensation
  uncalled : st.calledAt X = []
  ownerless : (st.scopeMap[X]?).bind (·.occurrence) = none

/-- What leaving `X` writes, which it reads as well. -/
inductive LeaveCells (X : ScopeOccurrenceId) (st : State) : Cell → Prop where
  | running : LeaveCells X st .running
  | scope : LeaveCells X st (.scope X)
  | idled : LeaveCells X st (.idled st.issuing)
  | scopeOrdinal {slot : ScopeSlot} : slot.parent = X → LeaveCells X st (.scopeOrdinal slot)
  | occurrenceOrdinal {slot : ScopeSlot} : slot.parent = X → LeaveCells X st (.occurrenceOrdinal slot)
  | binding (name) : LeaveCells X st (.binding X name)
  | bound : LeaveCells X st (.bound X)
  | interrupted : LeaveCells X st (.interrupted X)
  | calls : LeaveCells X st (.calls X)

theorem leaveScope_shape {le : Issue → Issue → Bool} {X : ScopeOccurrenceId} {st : State} (empty : Emptied le X st) :
    ∃ busy reach reported called, st.leaveScope le X = { st with
      scopeMap := st.scopeMap.erase X
      busyCount := busy, reachIn := reach, reporting := reported, calledIn := called
      idled := idleReport st.idled st.issuing ((st.scopeMap[X]?).toList.filterMap (·.parent))
      scopeOrdinals := st.scopeOrdinals.filter fun slot _ => slot.parent != X
      occurrenceOrdinals := st.occurrenceOrdinals.filter fun slot _ => slot.parent != X
      variables := st.variables.erase X
      draft := { st.draft with frames := st.draft.frames ++ st.framesOf [X] }
      interrupted := st.interrupted.erase X
      slots := { st.slots with instances := st.slots.instances.erase X } } := by
  have dropped := empty.unretained
  have owned := empty.ownerless
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply Exists.intro
  unfold State.leaveScope
  simp only [empty.cleared, empty.uncalled, owned, ownersDrop, eraseCounters_eq, dropped]
  rfl

theorem framesOf_seen {X : ScopeOccurrenceId} {s s' : State} (scopeAgree : (Cell.scope X).Agree s s')
    (bound : (Cell.bound X).Agree s s') (names : ∀ name, (Cell.binding X name).Agree s s') :
    s'.framesOf [X] = s.framesOf [X] := by
  simp only [Cell.Agree] at scopeAgree bound names
  have vars : s'.variables.getD X ∅ = s.variables.getD X ∅ := by
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases h : s.variables[X]? with
    | none =>
      have : s'.variables[X]? = none := by
        cases h' : s'.variables[X]? with
        | none => rfl
        | some _ => rw [h, h'] at bound; cases bound
      rw [this]
    | some v =>
      cases h' : s'.variables[X]? with
      | none => rw [h, h'] at bound; cases bound
      | some v' =>
        simp only [Option.getD_some]
        exact Std.ExtTreeMap.ext_getElem? fun name => by simpa [h, h'] using names name
  simp only [State.framesOf, List.filterMap_cons, List.filterMap_nil, State.scopeOf?, scopeAgree, vars]

theorem filter_kept {α : Type} (o : Option α) : o.filter (fun _ => true) = o := by cases o <;> rfl

theorem leaveScope_local {le : Issue → Issue → Bool} {X : ScopeOccurrenceId} {st : State} (empty : Emptied le X st) :
    LocalAt (Emptied le X) (fun t => .ok (t.leaveScope le X, ())) ⟨LeaveCells X st, LeaveCells X st⟩ st := by
  refine LocalAt.step (w := fun t : State => (t.leaveScope le X, ())) (fun _ h _ => h) fun s' empty' agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have here := agree _ .scope
  have report := agree _ .idled
  simp only [Cell.Agree] at here report
  have frames := framesOf_seen (agree _ .scope) (agree _ .bound) fun name => agree _ (.binding name)
  dsimp only
  obtain ⟨_, _, _, _, shape⟩ := leaveScope_shape empty
  obtain ⟨_, _, _, _, shape'⟩ := leaveScope_shape empty'
  rw [shape, shape']
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7, frames]⟩
  case scope x =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.scope, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case idled unit =>
    by_cases same : st.issuing = unit
    · subst same
      exact .inl ⟨.idled, fun _ => by
        simp only [Cell.Agree, r1, here]
        exact idleReport_congr _ report⟩
    · refine .inr ⟨?_, ?_⟩
      · simp only [Cell.Agree]; exact idleReport_other _ _ same
      · simp only [Cell.Agree]; exact idleReport_other _ _ (r1 ▸ same)
  case scopeOrdinal slot =>
    by_cases same : slot.parent = X
    · exact .inl ⟨.scopeOrdinal same, fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_filter, same]⟩
    · have keep : (slot.parent != X) = true := by simp [same]
      refine .inr ⟨?_, ?_⟩ <;> simp only [Cell.Agree, Std.ExtTreeMap.getElem?_filter', keep, filter_kept]
  case occurrenceOrdinal slot =>
    by_cases same : slot.parent = X
    · exact .inl ⟨.occurrenceOrdinal same, fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_filter, same]⟩
    · have keep : (slot.parent != X) = true := by simp [same]
      refine .inr ⟨?_, ?_⟩ <;> simp only [Cell.Agree, Std.ExtTreeMap.getElem?_filter', keep, filter_kept]
  case binding x name =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.binding name, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case bound x =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.bound, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case interrupted x =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.interrupted, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case calls x =>
    by_cases same : X = x
    · subst same; exact .inl ⟨.calls, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  all_goals exact .inr ⟨by simp [Cell.Agree], by simp [Cell.Agree]⟩

/-! ## The begin is local -/

/-- What the handler's begin reads: its own cells and the places of its scope and of the scope it is published in. -/
inductive BeginReads (u : UnitKey) (σ home : ScopeOccurrenceId) (t : State) : Cell → Prop where
  | own {c} : Owns u c → BeginReads u σ home t c
  | placed {c} : Placed t σ c → BeginReads u σ home t c
  | home {c} : Placed t home c → BeginReads u σ home t c

/-- The unit opened: it issues from its first number. -/
def Opened (u : UnitKey) (t : State) : Prop := t.issuing = u ∧ t.issueNext = 0

theorem begun_local {ctx : Ctx} {request : BeginRequest} {header : Header} {payload : ActivityPayload}
    (plain : PlainHandler ctx request header payload) {home : ScopeOccurrenceId} (continued : request.continuation = .compensation home)
    {type_ : String} {u : UnitKey} {t : State} (opens : Opened u t)
    (absent : t.occurrenceMap[(⟨request.scope, request.element, .fresh u 0⟩ : OccurrenceId)]? = none) :
    LocalAt (Opened u) (fun t => .ok (begun request type_ t)) ⟨BeginReads u request.scope home t, Owns u⟩ t := by
  refine LocalAt.step (fun _ owned _ => .own owned) fun t' opens' agree => ?_
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  have absent' : t'.occurrenceMap[(⟨request.scope, request.element, .fresh u 0⟩ : OccurrenceId)]? = none := by
    have := agree (.record ⟨request.scope, request.element, .fresh u 0⟩) (.own (.record ⟨0, rfl⟩))
    simp only [Cell.Agree] at this
    exact this.trans absent
  simp only [Cell.Agree] at report
  have place := instanceOf_seen (base := request.scope)
    (fun c seen => by cases seen with | scope at_ => exact agree _ (.placed (.scope at_))) (agree _ (.placed .instanceId))
  have parent := parentKey_seen (base := home) fun c placed => agree c (.home placed)
  have shape : ∀ x : State, Opened u x → x.occurrenceMap[(⟨request.scope, request.element, .fresh u 0⟩ : OccurrenceId)]? = none →
      ∃ busy reported, begun request type_ x = ({ x with
        issued := (x.issued.insert (.fresh u 0) (.occurrence ⟨request.scope, request.element⟩)).insert (.fresh u 1)
          (.activation ⟨x.instanceOf request.scope, request.element, .element⟩)
        issueNext := 2
        occurrenceMap := x.occurrenceMap.insert ⟨request.scope, request.element, .fresh u 0⟩
          ⟨⟨request.scope, request.element, .fresh u 0⟩, request.element, request.scope, .fresh u 1, .fresh u 0, .element,
            .compensation home, request.incoming, true, none⟩
        busyCount := busy
        idled := idleReport x.idled u []
        reporting := reported
        refs := x.refs.insert ⟨x.instanceOf request.scope, request.element, .fresh u 1, .element⟩
          ⟨request.scope, request.element, .fresh u 0⟩
        draft := { x.draft with started := x.draft.started ++
          [{ occurrence := ⟨x.instanceOf request.scope, request.element, .fresh u 1, .element⟩, parent := x.parentKey home,
             sourceType := type_ }] } },
        ⟨⟨request.scope, request.element, .fresh u 0⟩, request.element, request.scope, .fresh u 1, .fresh u 0, .element,
          .compensation home, request.incoming, true, none⟩) := by
    intro x ⟨issuing, next⟩ none_
    apply Exists.intro; apply Exists.intro
    rw [begun, beginOccurrence_eq plain.plain]
    simp only [issuing, next, Nat.zero_add, keyOf_eq, State.refsErase, State.idlePut, none_, Option.toList_none,
      List.flatMap_nil, continued, Continuation.home?, Option.getD_some]
    rfl
  obtain ⟨_, _, here⟩ := shape t opens absent
  obtain ⟨_, _, there⟩ := shape t' opens' absent'
  rw [here, there]
  refine ⟨by simp only [place], fun c => ?_⟩
  simp only [place, parent]
  cases c
  case running =>
    exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r1, r3, r4, r5, r6, r7]⟩
  case record id =>
    by_cases same : (⟨request.scope, request.element, .fresh u 0⟩ : OccurrenceId) = id
    · subst same; exact .inl ⟨.record ⟨0, rfl⟩, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case ref key =>
    by_cases same : (⟨t.instanceOf request.scope, request.element, .fresh u 1, .element⟩ : OccurrenceKey) = key
    · subst same; exact .inl ⟨.ref ⟨1, rfl⟩, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case issued issue =>
    by_cases one : Issue.fresh u 1 = issue
    · subst one; exact .inl ⟨.issued ⟨1, rfl⟩, fun _ => by simp [Cell.Agree]⟩
    · by_cases two : Issue.fresh u 0 = issue
      · subst two
        exact .inl ⟨.issued ⟨0, rfl⟩, fun _ => by
          simp only [Cell.Agree, Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ite_true]⟩
      · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, one, two]
  case idled key =>
    by_cases same : u = key
    · subst same; exact .inl ⟨.idled, fun _ => idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨by simp [Cell.Agree], by simp [Cell.Agree]⟩

/-- The handler's occurrence, as its begin makes it from an opened state. -/
def handlerOcc (u : UnitKey) (request : BeginRequest) (home : ScopeOccurrenceId) : Occurrence :=
  ⟨⟨request.scope, request.element, .fresh u 0⟩, request.element, request.scope, .fresh u 1, .fresh u 0, .element,
    .compensation home, request.incoming, true, none⟩

theorem begun_stands {ctx : Ctx} {request : BeginRequest} {header : Header} {payload : ActivityPayload}
    (plain : PlainHandler ctx request header payload) {home : ScopeOccurrenceId} (continued : request.continuation = .compensation home)
    {type_ : String} {u : UnitKey} {x : State} (opens : Opened u x)
    (absent : x.occurrenceMap[(⟨request.scope, request.element, .fresh u 0⟩ : OccurrenceId)]? = none) :
    (begun request type_ x).2 = handlerOcc u request home ∧ Standing (handlerOcc u request home) u (begun request type_ x).1 := by
  obtain ⟨issuing, next⟩ := opens
  rw [begun, beginOccurrence_eq plain.plain]
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · simp only [issuing, next, Nat.zero_add, continued]; rfl
  · simp [issuing]
  · simp [issuing, next, handlerOcc, continued]

/-! ## The completion's record removal and end record are local -/

/-- The record removal, returning the key the end is recorded under. -/
def ended (occ : Occurrence) (t : State) : State × OccurrenceKey := (t.withoutRecord occ.id, t.keyOf occ)

theorem ended_local {occ : Occurrence} {u : UnitKey} {s : State} (own : Of u occ.id.ordinal)
    (activated : Of u occ.activation) (at_ : Standing occ u s) :
    LocalAt (Standing occ u) (fun t => .ok (ended occ t)) ⟨OpenReads u occ.scope s, Owns u⟩ s := by
  refine LocalAt.step (fun _ owned _ => .own owned) fun s' at' agree => ?_
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  simp only [Cell.Agree] at report
  have place := instanceOf_seen (base := occ.scope)
    (fun c seen => by cases seen with | scope at_ => exact agree _ (.placed (.scope at_))) (agree _ (.placed .instanceId))
  have keys : s'.keyOf occ = s.keyOf occ := by simp only [keyOf_eq, key, place]
  have shape : ∀ t : State, Standing occ u t → ∃ busy, t.withoutRecord occ.id = { t with
      occurrenceMap := t.occurrenceMap.erase occ.id
      refs := t.refs.erase (t.keyOf occ)
      itemOrdinals := t.itemOrdinals.erase occ.id
      endRaised := t.endRaised.erase occ.id
      reporting := occ.id.scope :: t.reporting
      busyCount := busy
      idled := idleReport t.idled u occ.busy } := by
    intro t at_
    apply Exists.intro
    simp only [withoutRecord_eq, State.refsErase, at_.stands, at_.issuing, Option.toList_some, List.flatMap_singleton,
      List.map_cons, List.map_nil]
    rfl
  obtain ⟨_, here⟩ := shape s at_
  obtain ⟨_, there⟩ := shape s' at'
  refine ⟨by simp only [ended, keys], fun c => ?_⟩
  simp only [ended]
  rw [here, there, keys]
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7]⟩
  case record id =>
    by_cases same : occ.id = id
    · subst same; exact .inl ⟨.record own, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case itemOrdinal id =>
    by_cases same : occ.id = id
    · subst same; exact .inl ⟨.itemOrdinal own, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case endRaised id =>
    by_cases same : occ.id = id
    · subst same; exact .inl ⟨.endRaised own, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case ref ref =>
    by_cases same : s.keyOf occ = ref
    · subst same
      have mine : Of u (s.keyOf occ).activation := by simpa [keyOf_eq, key] using activated
      exact .inl ⟨.ref mine, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case idled unit =>
    by_cases same : u = unit
    · subst same; exact .inl ⟨.idled, fun _ => idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨by simp [Cell.Agree], by simp [Cell.Agree]⟩

/-! ## The release's registry writes touch only the run -/

open K5bStateSquare.Shared in
theorem unholdRun_unshared (K : RunKey) (X : ScopeOccurrenceId) (x : State) (c : Cell) (unshared : ¬ Shared K c) :
    c.Agree x (x.unholdRun K X) := by
  cases c with
  | run k =>
    have apart : compare K k ≠ .eq := fun h => unshared (.inl (by rw [Std.LawfulEqCmp.eq_of_compare h]))
    simp only [Cell.Agree, unholdRun_eq, unholdContext_def, Std.ExtTreeMap.getElem?_modify, apart, ite_false]
  | touchedRun k =>
    have apart : compare K k ≠ .eq := fun h => unshared (.inr (.inl (by rw [Std.LawfulEqCmp.eq_of_compare h])))
    simp only [Cell.Agree, unholdRun_eq, unholdContext_def, Std.ExtTreeMap.getElem?_insert, apart, ite_false]
  | holder context k =>
    have apart : k ≠ K := fun h => unshared (.inr (.inr ⟨context, by rw [h]⟩))
    simp only [Cell.Agree, unholdRun_eq, unholdContext_def]
    rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem, mem_holdersUnmark]
    simp [apart]
  | _ => rfl

/-- The release's registry writes: `X` no longer held, then the run stored, without the store's reach report, which the
unit's end empties. -/
def releaseOnly (K : RunKey) (X : ScopeOccurrenceId) (run : CompensationRun) (st : State) : State :=
  ReadyUnit.storeOnly run (st.unholdRun K X)

open K5bStateSquare.Shared in
theorem releaseOnly_unshared {K : RunKey} (X : ScopeOccurrenceId) {run : CompensationRun} (keyed : run.key = K) (x : State)
    (c : Cell) (unshared : ¬ Shared K c) : c.Agree x (releaseOnly K X run x) :=
  (unholdRun_unshared K X x c unshared).trans (ReadyUnit.storeOnly_unshared run _ c (keyed ▸ unshared))

/-! ## The end record is local -/

theorem recordEnd_local (key : OccurrenceKey) (s : State) :
    LocalAt Any (fun t => .ok (t.recordEnd key .completed, ())) ⟨(· = .running), (· = .running)⟩ s := by
  refine LocalAt.step (w := fun t : State => (t.recordEnd key .completed, ())) (fun _ h _ => h) fun s' _ agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ rfl
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  cases c
  case running => exact .inl ⟨rfl, fun _ => by simp [Cell.Agree, runningOf, recordEnd_eq, r1, r2, r3, r4, r5, r6, r7]⟩
  all_goals exact .inr ⟨by simp [Cell.Agree, recordEnd_eq], by simp [Cell.Agree, recordEnd_eq]⟩

theorem leaveKey_local {le : Issue → Issue → Bool} {X : ScopeOccurrenceId} {st : State} (key : OccurrenceKey) (empty : Emptied le X st) :
    LocalAt (Emptied le X) (fun t => .ok (t.leaveScope le X, key)) ⟨LeaveCells X st, LeaveCells X st⟩ st := by
  intro s' h agree t a ran
  cases ran
  obtain ⟨t', ran', cells⟩ := leaveScope_local empty s' h agree _ () rfl
  cases ran'
  exact ⟨_, rfl, cells⟩

theorem leaveScope_issuing {le : Issue → Issue → Bool} {X : ScopeOccurrenceId} {st : State} (empty : Emptied le X st) :
    (st.leaveScope le X).issuing = st.issuing := by
  obtain ⟨_, _, _, _, shape⟩ := leaveScope_shape empty
  rw [shape]

/-! ## The handler unit without its release is local -/

/-- The handler unit's store-free run as stages: open, begin, remove the record (taking its key), leave the context,
record the end, end the batch, empty the report. -/
def xSteps (ctx : Ctx) (u : UnitKey) (sig : Signal) (request : BeginRequest) (type_ : String) :
    State → Except Failure (State × Unit) :=
  andThen (andThen (andThen (andThen (andThen (andThen (fun s => .ok (opened u s, ()))
    fun _ s => .ok (begun request type_ s))
    fun occ s => .ok (ended occ s))
    fun key s => .ok (s.leaveScope ctx.positionLe request.scope, key))
    fun key s => .ok (s.recordEnd key .completed, ()))
    fun _ s => .ok (batchEnded u (.signal (signalName sig)) none State.root s, ()))
    fun _ s => .ok ({ s with reporting := [] }, ())

/-- The handler unit's store-free run. -/
def xPlain (ctx : Ctx) (u : UnitKey) (sig : Signal) (request : BeginRequest) (type_ : String) (s : State) : State :=
  { batchEnded u (.signal (signalName sig)) none State.root
      ((((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id).leaveScope
        ctx.positionLe request.scope).recordEnd
        ((begun request type_ (opened u s)).1.keyOf (begun request type_ (opened u s)).2) .completed) with reporting := [] }

theorem xSteps_run (ctx : Ctx) (u : UnitKey) (sig : Signal) (request : BeginRequest) (type_ : String) (s : State) :
    xSteps ctx u sig request type_ s = .ok (xPlain ctx u sig request type_ s, ()) := by
  simp only [xSteps, andThen, ended, xPlain]

/-- What the store-free run needs of a state: the handler's occurrence not yet there and its context emptied once the
occurrence's record is gone. -/
structure XHolds (ctx : Ctx) (u : UnitKey) (request : BeginRequest) (type_ : String) (s : State) : Prop where
  absent : s.occurrenceMap[(⟨request.scope, request.element, .fresh u 0⟩ : OccurrenceId)]? = none
  emptied : Emptied ctx.positionLe request.scope
    ((begun request type_ (opened u s)).1.withoutRecord ⟨request.scope, request.element, .fresh u 0⟩)

/-- The store-free run's footprint, at `s`. -/
def xFoot (ctx : Ctx) (u : UnitKey) (request : BeginRequest) (home : ScopeOccurrenceId) (type_ : String) (s : State) :
    Kernel.Proofs.Concurrency.Equal.Footprint :=
  let e := opened u s
  let b := (begun request type_ e).1
  let w := b.withoutRecord ⟨request.scope, request.element, .fresh u 0⟩
  let F := ((((((⟨Owns u, Owns u⟩ : Kernel.Proofs.Concurrency.Equal.Footprint).seq
      ⟨BeginReads u request.scope home e, Owns u⟩).seq
      ⟨OpenReads u request.scope b, Owns u⟩).seq
      ⟨LeaveCells request.scope w, LeaveCells request.scope w⟩).seq
      ⟨(· = .running), (· = .running)⟩).seq ⟨Owns u, Owns u⟩).seq ⟨fun _ => False, fun _ => False⟩
  ⟨fun c => F.reads c ∨ c = .scope request.scope, F.writes⟩

theorem opened_absent {u : UnitKey} {s : State} {id : OccurrenceId} (absent : s.occurrenceMap[id]? = none) :
    (opened u s).occurrenceMap[id]? = none := by simpa [opened] using absent

theorem x_local {ctx : Ctx} {request : BeginRequest} {header : Header} {payload : ActivityPayload}
    (plain : PlainHandler ctx request header payload) {home : ScopeOccurrenceId} (continued : request.continuation = .compensation home)
    {type_ : String} {u : UnitKey} {sig : Signal} {s : State} (holds : XHolds ctx u request type_ s) :
    LocalAt (XHolds ctx u request type_) (xSteps ctx u sig request type_) (xFoot ctx u request home type_ s) s := by
  have opens : ∀ x : State, Opened u (opened u x) := fun x => by simp [Opened, opened]
  have one := (opened_local (Holds := XHolds ctx u request type_) u s).bind (Then := Opened u)
    (g := fun _ s => .ok (begun request type_ s)) (G := ⟨BeginReads u request.scope home (opened u s), Owns u⟩) holds
    (fun t _ ran => by
      cases ran
      exact begun_local plain continued (opens s) (opened_absent holds.absent))
    fun s' t _ _ _ ran => by cases ran; exact opens s'
  have pair : ∀ x : State, XHolds ctx u request type_ x →
      begun request type_ (opened u x) = ((begun request type_ (opened u x)).1, handlerOcc u request home) := fun x h => by
    rw [← (begun_stands plain continued (opens x) (opened_absent h.absent)).1]
  have standsAt : ∀ x : State, XHolds ctx u request type_ x →
      Standing (handlerOcc u request home) u (begun request type_ (opened u x)).1 := fun x h =>
    (begun_stands plain continued (opens x) (opened_absent h.absent)).2
  have twoRan : ∀ x t a, XHolds ctx u request type_ x →
      andThen (fun s => .ok (opened u s, ())) (fun _ s => .ok (begun request type_ s)) x = .ok (t, a) →
      t = (begun request type_ (opened u x)).1 ∧ a = handlerOcc u request home := fun x t a h ran => by
    simp only [andThen] at ran
    rw [pair x h] at ran
    cases ran
    exact ⟨rfl, rfl⟩
  have two := one.bind (Then := Standing (handlerOcc u request home) u)
    (g := fun occ s => .ok (ended occ s)) (G := ⟨OpenReads u request.scope (begun request type_ (opened u s)).1, Owns u⟩) holds
    (fun t a ran => by
      obtain ⟨rfl, rfl⟩ := twoRan s t a holds ran
      exact ended_local ⟨0, rfl⟩ ⟨1, rfl⟩ (standsAt s holds))
    fun s' t a holds' _ ran => by
      obtain ⟨rfl, rfl⟩ := twoRan s' t a holds' ran
      exact standsAt s' holds'
  have threeRan : ∀ x t a, XHolds ctx u request type_ x →
      andThen (andThen (fun s => .ok (opened u s, ())) (fun _ s => .ok (begun request type_ s))) (fun occ s => .ok (ended occ s)) x
        = .ok (t, a) →
      t = (begun request type_ (opened u x)).1.withoutRecord ⟨request.scope, request.element, .fresh u 0⟩ ∧
        a = (begun request type_ (opened u x)).1.keyOf (handlerOcc u request home) := fun x t a h ran => by
    simp only [andThen] at ran
    rw [pair x h] at ran
    cases ran
    exact ⟨rfl, rfl⟩
  have three := two.bind (Then := Emptied ctx.positionLe request.scope)
    (g := fun key s => .ok (s.leaveScope ctx.positionLe request.scope, key))
    (G := ⟨LeaveCells request.scope ((begun request type_ (opened u s)).1.withoutRecord ⟨request.scope, request.element, .fresh u 0⟩),
      LeaveCells request.scope ((begun request type_ (opened u s)).1.withoutRecord ⟨request.scope, request.element, .fresh u 0⟩)⟩) holds
    (fun t a ran => by
      obtain ⟨rfl, rfl⟩ := threeRan s t a holds ran
      exact leaveKey_local _ holds.emptied)
    fun s' t a holds' _ ran => by
      obtain ⟨rfl, rfl⟩ := threeRan s' t a holds' ran
      exact holds'.emptied
  have issuingAt : ∀ x : State, XHolds ctx u request type_ x → ∀ key,
      ((((begun request type_ (opened u x)).1.withoutRecord ⟨request.scope, request.element, .fresh u 0⟩).leaveScope
        ctx.positionLe request.scope).recordEnd key .completed).issuing = u := fun x h key => by
    rw [recordEnd_eq]
    simp only
    rw [leaveScope_issuing h.emptied, withoutRecord_eq]
    exact (standsAt x h).issuing
  have fourRan : ∀ x t a, XHolds ctx u request type_ x →
      andThen (andThen (andThen (andThen (fun s => .ok (opened u s, ())) (fun _ s => .ok (begun request type_ s)))
        (fun occ s => .ok (ended occ s))) (fun key s => .ok (s.leaveScope ctx.positionLe request.scope, key)))
        (fun key s => .ok (s.recordEnd key .completed, ())) x = .ok (t, a) → t.issuing = u := fun x t a h ran => by
    simp only [andThen] at ran
    rw [pair x h] at ran
    cases ran
    exact issuingAt x h _
  have four := three.bind (Then := Any)
    (g := fun key s => .ok (s.recordEnd key .completed, ())) (G := ⟨(· = .running), (· = .running)⟩) holds
    (fun t a _ => recordEnd_local a t) fun _ _ _ _ _ _ => trivial
  have five := four.bind (Then := fun t => t.issuing = u)
    (g := fun _ s => .ok (batchEnded u (.signal (signalName sig)) none State.root s, ())) (G := ⟨Owns u, Owns u⟩) holds
    (fun t a ran => batchEnded_at (cause := .signal (signalName sig)) (element := none) (owner := State.root)
      (fourRan s t a holds ran) (fourRan s t a holds ran))
    fun s' t a holds' _ ran => fourRan s' t a holds' ran
  have six := five.bind (Then := Any)
    (g := fun _ s => .ok ({ s with reporting := [] }, ())) (G := ⟨fun _ => False, fun _ => False⟩) holds (fun _ _ _ => reported_local) fun _ _ _ _ _ _ => trivial
  exact six.widen (fun c h => .inl (by simpa [xFoot] using h)) (fun c h => by simpa [xFoot] using h)
    fun c h _ => .inl (by simpa [xFoot] using h)

/-- **The handler's begun occurrence stands alone** in a well-formed state it was absent from: no open item waits on it
and no scope occurrence names it as owner, since the begin writes neither index. -/
theorem begun_lone {program : Program} {s : State} (formed : Laws.State.WellFormed program s) {ctx : Ctx} {request : BeginRequest}
    {header : Header} {payload : ActivityPayload} (plain : PlainHandler ctx request header payload) {home : ScopeOccurrenceId}
    (continued : request.continuation = .compensation home) {type_ : String} {u : UnitKey}
    (absent : s.occurrenceMap[(⟨request.scope, request.element, .fresh u 0⟩ : OccurrenceId)]? = none) :
    Lone (begun request type_ (opened u s)).2.id (begun request type_ (opened u s)).1 := by
  have occ := (begun_stands (type_ := type_) (u := u) plain continued (by simp [Opened, opened]) (opened_absent (u := u) absent)).1
  have kept : (begun request type_ (opened u s)).1.openItems = s.openItems ∧
      (begun request type_ (opened u s)).1.scopeMap = s.scopeMap := by
    rw [begun, beginOccurrence_eq plain.plain]; simp [opened]
  rw [occ]
  refine ⟨kept.1 ▸ formed.distinct.items, fun item inside => unwaited formed absent item (kept.1 ▸ inside),
    fun x entry found => ?_⟩
  rw [kept.2] at found
  exact Proofs.Concurrency.ownerless formed absent entry (Laws.State.mem_scopeList.mpr ⟨_, found⟩)

/-! ## The handler unit is local but for its run -/

/-- **The handler unit is its store-free run, then the release's registry writes**: nothing after the release reads or
writes the registry, and the unit's end empties the store's reach report. -/
theorem handlerRun_split (ctx : Ctx) (u : UnitKey) (request : BeginRequest) (type_ : String) (owner run : CompensationRun)
    (s : State) :
    handlerRun u (.begin request) ((begun request type_ (opened u s)).1.keyOf (begun request type_ (opened u s)).2)
        ((Feature.Compensation.leaveContext ctx request.scope owner
          ((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id)).storeRun run) =
      releaseOnly owner.key request.scope run (xPlain ctx u (.begin request) request type_ s) := by
  simp only [handlerRun, xPlain, releaseOnly, ReadyUnit.storeOnly, storeRun_eq, Feature.Compensation.leaveContext,
    Feature.Compensation.unhold, unholdRun_eq]
  generalize (((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id).leaveScope
    ctx.positionLe request.scope) = L
  simp only [recordEnd_eq, batchEnded, Laws.Step.journalDraft_eq]
  rfl

theorem withoutRecord_slots {request : BeginRequest} {type_ : String} {u : UnitKey} {x : State} {header : Header}
    {payload : ActivityPayload} {ctx : Ctx} (plain : PlainHandler ctx request header payload) (id : OccurrenceId) :
    ((begun request type_ (opened u x)).1.withoutRecord id).slots = x.slots := by
  rw [begun, beginOccurrence_eq plain.plain, withoutRecord_eq]
  simp [opened]

theorem left_run (ctx : Ctx) {X : ScopeOccurrenceId} (owner : CompensationRun) {w : State} (empty : Emptied ctx.positionLe X w) :
    (Feature.Compensation.leaveContext ctx X owner w).slots.compensation.runMap[owner.key]? =
      (w.slots.compensation.runMap[owner.key]?).map fun r => { r with running := r.running.erase X } := by
  obtain ⟨_, _, _, _, shape⟩ := leaveScope_shape empty
  simp only [Feature.Compensation.leaveContext, Feature.Compensation.unhold, unholdRun_eq, unholdContext_def, shape,
    Std.ExtTreeMap.getElem?_modify_self]

/-- What the handler unit needs of its run's record `r` under `K`: once `X` no longer runs, the run is quiet, live and
progressing, and leaving `X` does not end it. -/
structure XQ (ctx : Ctx) (K : RunKey) (X : ScopeOccurrenceId) (r : RunRecord) : Prop where
  quiet : RunSquare.Quiet ctx (RunSquare.without (r.toRun K) X)
  live : (RunSquare.without (r.toRun K) X).pending.isEmpty = false ∨ (RunSquare.without (r.toRun K) X).running.isEmpty = false
  progress : (RunSquare.without (r.toRun K) X).running.isEmpty = false ∨ (RunSquare.without (r.toRun K) X).readied.isEmpty = false
  going : Feature.Compensation.endsRun ctx X (r.toRun K) = false

/-- What the handler unit does to its run's record. -/
def xφ (K : RunKey) (X : ScopeOccurrenceId) (r : RunRecord) : RunRecord := (RunSquare.without (r.toRun K) X).toRecord

/-- What the handler unit needs of a state besides its run's record: at rest, the store-free run's premises, the
completion's readings of the begun state, and `X` held by `K`'s run. -/
structure XRun (ctx : Ctx) (u : UnitKey) (request : BeginRequest) (type_ : String) (K : RunKey) (s : State) : Prop where
  rest : Rested ctx.program s
  holds : XHolds ctx u request type_ s
  lone : Lone (begun request type_ (opened u s)).2.id (begun request type_ (opened u s)).1
  idle : ((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id).idle request.scope = true
  held : ∀ r, s.slots.compensation.runMap[K]? = some r → s.slots.compensation.holder? request.scope = some (r.toRun K)
  tidy : (((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id).leaveScope
      ctx.positionLe request.scope).batchSignals = [] ∧
    (((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id).leaveScope
      ctx.positionLe request.scope).writes = [] ∧
    (((begun request type_ (opened u s)).1.withoutRecord (begun request type_ (opened u s)).2.id).leaveScope
      ctx.positionLe request.scope).draft.cancelled = []

open K5bStateSquare.Shared in
theorem xFoot_unshared {ctx : Ctx} {u : UnitKey} {request : BeginRequest} {home : ScopeOccurrenceId} {type_ : String} {s : State}
    {K : RunKey} (c : Cell) (reads : (xFoot ctx u request home type_ s).reads c) : ¬ Shared K c := by
  have o1 : ∀ k, ¬ Owns u (.run k) := fun _ h => nomatch h
  have o2 : ∀ k, ¬ Owns u (.touchedRun k) := fun _ h => nomatch h
  have o3 : ∀ x k, ¬ Owns u (.holder x k) := fun _ _ h => nomatch h
  have b1 : ∀ e k, ¬ BeginReads u request.scope home e (.run k) := fun _ _ h => by cases h <;> contradiction
  have b2 : ∀ e k, ¬ BeginReads u request.scope home e (.touchedRun k) := fun _ _ h => by cases h <;> contradiction
  have b3 : ∀ e x k, ¬ BeginReads u request.scope home e (.holder x k) := fun _ _ _ h => by cases h <;> contradiction
  have r1 : ∀ e k, ¬ OpenReads u request.scope e (.run k) := fun _ _ h => by cases h <;> contradiction
  have r2 : ∀ e k, ¬ OpenReads u request.scope e (.touchedRun k) := fun _ _ h => by cases h <;> contradiction
  have r3 : ∀ e x k, ¬ OpenReads u request.scope e (.holder x k) := fun _ _ _ h => by cases h <;> contradiction
  have l1 : ∀ e k, ¬ LeaveCells request.scope e (.run k) := fun _ _ h => nomatch h
  have l2 : ∀ e k, ¬ LeaveCells request.scope e (.touchedRun k) := fun _ _ h => nomatch h
  have l3 : ∀ e x k, ¬ LeaveCells request.scope e (.holder x k) := fun _ _ _ h => nomatch h
  rintro (rfl | rfl | ⟨x, rfl⟩) <;>
    simp [xFoot, Kernel.Proofs.Concurrency.Equal.Footprint.seq, o1, o2, o3, b1, b2, b3, r1, r2, r3, l1, l2, l3] at reads

open K5bStateSquare.Shared in
/-- **The handler unit is local but for its run**: from any state that holds what it needs, agrees with `s` on what its
store-free run reads and holds the run with `X` leaving quietly, it runs as from `s`, and it takes `X` off the running
contexts of the record it finds. -/
theorem x_localShared {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx)
    (silent : Unlistened ctx) {u : UnitKey} (unseeded : u ≠ .ofRoot .seed) (absorbs : Absorbs ctx u) {request : BeginRequest}
    {header : Header} {payload : ActivityPayload} (plain : PlainHandler ctx request header payload) {home : ScopeOccurrenceId}
    (continued : request.continuation = .compensation home) {type_ : String}
    (typed : ctx.program.sourceType? request.element = some type_)
    (schedule : ctx.program.options.branchSchedule = .orderInvariant) (batch : UnitKey) {K : RunKey} {s : State}
    (run : XRun ctx u request type_ K s) (fresh : s.transitions.contains u = false) (stands : s.stands request.scope = true)
    {r : RunRecord} (found : runOf K s = some r) (q : XQ ctx K request.scope r) :
    LocalShared K (XRun ctx u request type_ K) (lift (unitRun Registry.hooks ctx (.signal u (.begin request) batch)))
      (xFoot ctx u request home type_ s) (XQ ctx K request.scope) (xφ K request.scope) s := by
  have opens : ∀ x : State, Opened u (opened u x) := fun x => by simp [Opened, opened]
  have runs : ∀ {x : State} {r : RunRecord}, XRun ctx u request type_ K x → x.transitions.contains u = false →
      x.stands request.scope = true → runOf K x = some r → XQ ctx K request.scope r →
      lift (unitRun Registry.hooks ctx (.signal u (.begin request) batch)) x =
        .ok (releaseOnly K request.scope (RunSquare.without (r.toRun K) request.scope)
          (xPlain ctx u (.begin request) request type_ x), ()) := by
    intro x r h fresh stands found q
    have occ := (begun_stands (type_ := type_) plain continued (opens x) (opened_absent h.holds.absent)).1
    have emptied : Emptied ctx.positionLe request.scope
        ((begun request type_ (opened u x)).1.withoutRecord (begun request type_ (opened u x)).2.id) := by
      rw [occ]; exact h.holds.emptied
    have left := left_run ctx (r.toRun K) emptied
    rw [withoutRecord_slots plain, key_toRun] at left
    simp only [runOf] at found
    rw [found, Option.map_some] at left
    have advanced := RunSquare.advance_quiet ctx (r.toRun K).scope (r.toRun K).trigger
      (Feature.Compensation.leaveContext ctx request.scope (r.toRun K)
        ((begun request type_ (opened u x)).1.withoutRecord (begun request type_ (opened u x)).2.id))
      (2 * (ctx.program.elements.length + request.scope.spine.level)) (RunSquare.without (r.toRun K) request.scope)
      (by
        rw [scope_toRun, trigger_toRun, show ({ scope := K.scope, trigger := K.trigger } : RunKey) = K from rfl, left,
          Option.map_some]
        rfl)
      q.quiet q.live q.progress
    have tidy := h.tidy
    rw [lift, unitRun_handler h.rest unmarked unoffered silent unseeded fresh absorbs plain typed stands schedule h.lone h.idle
      (h.held r found) q.going advanced
      (by simpa [storeRun_eq, Feature.Compensation.leaveContext, Feature.Compensation.unhold, unholdRun_eq] using tidy.1)
      (by simpa [storeRun_eq, Feature.Compensation.leaveContext, Feature.Compensation.unhold, unholdRun_eq] using tidy.2.1)
      (by simpa [storeRun_eq, Feature.Compensation.leaveContext, Feature.Compensation.unhold, unholdRun_eq] using tidy.2.2)
      batch, handlerRun_split, key_toRun]
    rfl
  intro s' run' agree ⟨r', found', q'⟩ t a ran
  have agree' : ∀ c, (xFoot ctx u request home type_ s).reads c → c.Agree s s' := fun c reads =>
    agree c reads (xFoot_unshared c reads)
  have fresh' : s'.transitions.contains u = false := by
    have := agree' (.transition u) (.inl (.inl (.inl (.inl (.inl (.inl (.inl .transition)))))))
    simp only [Cell.Agree] at this
    rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, this]
  have stands' : s'.stands request.scope = true := by
    have := agree' (.scope request.scope) (.inr rfl)
    simp only [Cell.Agree] at this
    rw [← stands]
    simp only [State.stands, State.scopeOf?, this]
  rw [runs run fresh stands found q] at ran
  cases ran
  obtain ⟨p', ran', cells⟩ := x_local (sig := .begin request) plain continued run.holds s' run'.holds agree' _ ()
    (xSteps_run ctx u (.begin request) request type_ s)
  rw [xSteps_run] at ran'
  cases ran'
  have keyed : ∀ r : RunRecord, (RunSquare.without (r.toRun K) request.scope).key = K := fun r => by
    simp [RunSquare.without, CompensationRun.key]
  refine ⟨_, runs run' fresh' stands' found' q', fun c unshared => ⟨fun written before => ?_, fun unwritten => ?_⟩, ?_, ?_⟩
  · exact (releaseOnly_unshared _ (keyed r) _ c unshared).symm.trans
      (((cells c).1 written before).trans (releaseOnly_unshared _ (keyed r') _ c unshared))
  · have kept := (cells c).2 unwritten
    exact ⟨kept.1.trans (releaseOnly_unshared _ (keyed r) _ c unshared),
      kept.2.trans (releaseOnly_unshared _ (keyed r') _ c unshared)⟩
  · have := (ReadyUnit.storeOnly_run (RunSquare.without (r'.toRun K) request.scope)
      ((xPlain ctx u (.begin request) request type_ s').unholdRun K request.scope)).1
    rw [keyed] at this
    rw [runOf, found', Option.map_some]
    simpa [xφ, releaseOnly] using this
  · have := (ReadyUnit.storeOnly_run (RunSquare.without (r'.toRun K) request.scope)
      ((xPlain ctx u (.begin request) request type_ s').unholdRun K request.scope)).2
    rw [keyed] at this
    simpa [releaseOnly] using this

end K5bStateSquare.HandlerUnit


/-! ## The pair: the handler unit against the readiness unit on one run -/

namespace K5bStateSquare.Pair

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal K5bStateSquare.Shared
open K5bStateSquare.ReadyUnit K5bStateSquare.HandlerUnit

/-- **The two record transformers commute**: taking `X` off the running contexts and moving the join into `Y` commute
when `Y ≠ X`. -/
theorem φ_comm (K : RunKey) {X Y : ScopeOccurrenceId} (apart : Y ≠ X) (c : Issue) (record : Compensable) (r : RunRecord) :
    readyφ K c Y record (xφ K X r) = xφ K X (readyφ K c Y record r) := by
  simp only [readyφ, xφ, RunSquare.without, readied, RunRecord.toRun, CompensationRun.toRecord,
    RunSquare.erase_insert_comm _ _ apart]

/-- **The handler unit and the readiness unit sharing one run commute** (the general B8 shape): `x` begins and completes
a plain handler in the context `X` the run holds, `y` readies the join at `ordinal` into a fresh context; each is local
but for the run, they are apart elsewhere, and each keeps the other's record premise. -/
theorem handler_ready_commute {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx)
    (silent : Unlistened ctx) (schedule : ctx.program.options.branchSchedule = .orderInvariant)
    {uX uY : UnitKey} (unseededX : uX ≠ .ofRoot .seed) (unseededY : uY ≠ .ofRoot .seed) (absorbs : Absorbs ctx uX)
    {request : BeginRequest} {header : Header} {payload : ActivityPayload} (plain : PlainHandler ctx request header payload)
    {home : ScopeOccurrenceId} (continued : request.continuation = .compensation home) {type_ : String}
    (typed : ctx.program.sourceType? request.element = some type_) (batchX batchY : UnitKey)
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {c : Issue} {record : Compensable}
    {handler : ElementId} (handled : record.handler = some handler)
    (activity : ∃ element, ctx.program.element? handler = some element ∧ (element.activity?.isSome ∨ element.scope?.isSome))
    (unstood : ctx.program.standsHandler handler = false)
    (childless : Feature.Compensation.begunChildren record (contextOf uY handler scope) = [])
    (contexts : contextOf uY handler scope ≠ request.scope)
    {s t u : State} (xs : XRun ctx uX request type_ { scope, trigger } s) (freshX : s.transitions.contains uX = false)
    (standsX : s.stands request.scope = true) (freshY : s.transitions.contains uY = false) (standsY : s.stands scope = true)
    {r : RunRecord} (found : runOf { scope, trigger } s = some r)
    (qX : XQ ctx { scope, trigger } request.scope r) (qY : ReadyQ ctx { scope, trigger } ordinal c record r)
    (qX' : XQ ctx { scope, trigger } request.scope (readyφ { scope, trigger } c (contextOf uY handler scope) record r))
    (qY' : ReadyQ ctx { scope, trigger } ordinal c record (xφ { scope, trigger } request.scope r))
    (atT : Rested ctx.program t) (atU : XRun ctx uX request type_ { scope, trigger } u)
    (endsY : ∀ x b, lift (unitRun Registry.hooks ctx (.signal uY (.compensationReady scope trigger ordinal) batchY)) t = .ok (x, b) →
      Rested ctx.program x)
    (endsX : ∀ x a, lift (unitRun Registry.hooks ctx (.signal uX (.begin request) batchX)) u = .ok (x, a) → Rested ctx.program x)
    (ranX : lift (unitRun Registry.hooks ctx (.signal uX (.begin request) batchX)) s = .ok (t, ()))
    (ranY : lift (unitRun Registry.hooks ctx (.signal uY (.compensationReady scope trigger ordinal) batchY)) s = .ok (u, ()))
    (apart : ∀ c, (xFoot ctx uX request home type_ s).writes c → c ≠ .running → ¬ Shared { scope, trigger } c →
      ¬ (plainFoot uY handler scope record s).reads c ∧ (¬ c.Scan → ¬ (plainFoot uY handler scope record s).writes c))
    (apart' : ∀ c, (plainFoot uY handler scope record s).writes c → c ≠ .running → ¬ Shared { scope, trigger } c →
      ¬ (xFoot ctx uX request home type_ s).reads c) :
    ∃ x, lift (unitRun Registry.hooks ctx (.signal uY (.compensationReady scope trigger ordinal) batchY)) t = .ok (x, ()) ∧
      lift (unitRun Registry.hooks ctx (.signal uX (.begin request) batchX)) u = .ok (x, ()) :=
  units_commute_shared
    (x_localShared unmarked unoffered silent unseededX absorbs plain continued typed schedule batchX xs freshX standsX found qX)
    (ready_localShared unmarked unoffered silent unseededY handled activity unstood childless batchY xs.rest freshY standsY found qY)
    xs xs.rest atT atU xs.rest atT atU.rest endsY endsX ranX ranY apart apart' found qX qY qX' qY'
    (φ_comm _ contexts c record r)

/-! ### Apart: the two units' footprints, beside their shared run -/

/-- An issue of `uY`'s: the unit `uX` owns no cell keyed by it. -/
theorem owns_fresh_other {uX uY : UnitKey} (unrelated : Unrelated uX uY) {n : Nat} {i : Issue} (same : Issue.fresh uY n = i)
    (own : Of uX i) : False :=
  unrelated.1 (Of.apart own ⟨n, same.symm⟩)

/-- **A unit owns nothing another unit's scope entry writes** but the running micro-step, where the entered scope has no
owner yet. -/
theorem owns_enter {uX uY : UnitKey} (unrelated : Unrelated uX uY) {handler : ElementId} {scope : ScopeOccurrenceId}
    {e : State} (issuing : e.issuing = uY) {c : Cell} (own : Owns uX c) (enter : EnterWrites handler scope none e c)
    (free : ownerIn e.scopeMap (entered handler scope e) = none) : c = .running := by
  cases enter with
  | running => rfl
  | scope =>
    generalize h : Cell.scope (entered handler scope e) = c' at own
    cases own <;> try (cases h; done)
    rename_i mine; exact (owns_fresh_other unrelated (by have := child_inj (Cell.scope.inj h); rw [issuing] at this; exact this) mine).elim
  | binding name =>
    generalize h : Cell.binding (entered handler scope e) name = c' at own
    cases own <;> try (cases h; done)
    rename_i mine; exact (owns_fresh_other unrelated (by have := child_inj (Cell.binding.inj h).1; rw [issuing] at this; exact this) mine).elim
  | bound =>
    generalize h : Cell.bound (entered handler scope e) = c' at own
    cases own <;> try (cases h; done)
    rename_i mine; exact (owns_fresh_other unrelated (by have := child_inj (Cell.bound.inj h); rw [issuing] at this; exact this) mine).elim
  | issue =>
    generalize h : Cell.issued (.fresh e.issuing e.issueNext) = c' at own
    cases own <;> try (cases h; done)
    rename_i mine; exact (owns_fresh_other unrelated (by rw [issuing] at h; exact Cell.issued.inj h) mine).elim
  | position =>
    generalize h : Cell.issued (.fresh e.issuing (e.issueNext + 1)) = c' at own
    cases own <;> try (cases h; done)
    rename_i mine; exact (owns_fresh_other unrelated (by rw [issuing] at h; exact Cell.issued.inj h) mine).elim
  | idled =>
    generalize h : Cell.idled e.issuing = c' at own
    cases own <;> try (cases h; done)
    exact (unrelated.1 (by rw [issuing] at h; exact (Cell.idled.inj h).symm)).elim
  | owners moved =>
    rw [free] at moved
    rcases moved with moved | moved <;> cases moved
  | left => cases own

/-- **Leaving `X` writes nothing another unit owns or its scope entry writes**, where `X` is not that unit's and the
entered scope is not `X`. -/
theorem leave_owns {uX uY : UnitKey} (unrelated : Unrelated uX uY) {X : ScopeOccurrenceId} {w : State} (issuing : w.issuing = uX)
    (notY : ∀ (p : ScopeOccurrenceId) el i, X = p.child el i → ¬ Of uY i) {c : Cell} (leave : LeaveCells X w c) (own : Owns uY c) : c = .running := by
  cases leave with
  | running => rfl
  | scope =>
    generalize h : Cell.scope X = c' at own
    cases own <;> try (cases h; done)
    rename_i mine; exact (notY _ _ _ (Cell.scope.inj h) mine).elim
  | idled =>
    generalize h : Cell.idled w.issuing = c' at own
    cases own <;> try (cases h; done)
    exact (unrelated.1 (by rw [issuing] at h; exact Cell.idled.inj h)).elim
  | binding name =>
    generalize h : Cell.binding X name = c' at own
    cases own <;> try (cases h; done)
    rename_i mine; exact (notY _ _ _ (Cell.binding.inj h).1 mine).elim
  | bound =>
    generalize h : Cell.bound X = c' at own
    cases own <;> try (cases h; done)
    rename_i mine; exact (notY _ _ _ (Cell.bound.inj h) mine).elim
  | scopeOrdinal => cases own
  | occurrenceOrdinal => cases own
  | interrupted => cases own
  | calls => cases own

theorem leave_enter {uX uY : UnitKey} (unrelated : Unrelated uX uY) {X : ScopeOccurrenceId} {w e : State}
    (issuingW : w.issuing = uX) (issuingE : e.issuing = uY) {handler : ElementId} {scope : ScopeOccurrenceId}
    (contexts : entered handler scope e ≠ X) {c : Cell} (leave : LeaveCells X w c) (enter : EnterWrites handler scope none e c) :
    c = .running := by
  cases enter with
  | running => rfl
  | scope =>
    generalize h : Cell.scope (entered handler scope e) = c' at leave
    cases leave <;> try (cases h; done)
    exact (contexts (Cell.scope.inj h)).elim
  | binding name =>
    generalize h : Cell.binding (entered handler scope e) name = c' at leave
    cases leave <;> try (cases h; done)
    exact (contexts (Cell.binding.inj h).1).elim
  | bound =>
    generalize h : Cell.bound (entered handler scope e) = c' at leave
    cases leave <;> try (cases h; done)
    exact (contexts (Cell.bound.inj h)).elim
  | issue => cases leave
  | position => cases leave
  | idled =>
    generalize h : Cell.idled e.issuing = c' at leave
    cases leave <;> try (cases h; done)
    exact (unrelated.1 (by rw [issuingE, issuingW] at h; exact (Cell.idled.inj h).symm)).elim
  | owners => cases leave
  | left => cases leave

theorem xWrites_cases {ctx : Ctx} {u : UnitKey} {request : BeginRequest} {home : ScopeOccurrenceId} {type_ : String} {s : State}
    {c : Cell} (writes : (xFoot ctx u request home type_ s).writes c) :
    Owns u c ∨ LeaveCells request.scope ((begun request type_ (opened u s)).1.withoutRecord
      ⟨request.scope, request.element, .fresh u 0⟩) c ∨ c = .running := by
  simp only [xFoot, Kernel.Proofs.Concurrency.Equal.Footprint.seq] at writes
  rcases writes with (((((own | own) | own) | leave) | run) | own) | none
  all_goals first | exact .inl own | exact .inr (.inl leave) | exact .inr (.inr run) | exact none.elim

theorem xReads_cases {ctx : Ctx} {u : UnitKey} {request : BeginRequest} {home : ScopeOccurrenceId} {type_ : String} {s : State}
    {c : Cell} (reads : (xFoot ctx u request home type_ s).reads c) :
    Owns u c ∨ Placed (opened u s) request.scope c ∨ Placed (opened u s) home c ∨
      Placed (begun request type_ (opened u s)).1 request.scope c ∨
      LeaveCells request.scope ((begun request type_ (opened u s)).1.withoutRecord ⟨request.scope, request.element, .fresh u 0⟩) c ∨
      c = .running ∨ c = .scope request.scope := by
  simp only [xFoot, Kernel.Proofs.Concurrency.Equal.Footprint.seq] at reads
  rcases reads with ((((((own | ⟨_, begin⟩) | ⟨_, open_⟩) | ⟨_, leave⟩) | ⟨_, run⟩) | ⟨_, own⟩) | ⟨_, none⟩) | here
  · exact .inl own
  · cases begin with
    | own own => exact .inl own
    | placed placed => exact .inr (.inl placed)
    | home placed => exact .inr (.inr (.inl placed))
  · cases open_ with
    | own own => exact .inl own
    | placed placed => exact .inr (.inr (.inr (.inl placed)))
  · exact .inr (.inr (.inr (.inr (.inl leave))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl run)))))
  · exact .inl own
  · exact none.elim
  · exact .inr (.inr (.inr (.inr (.inr (.inr here)))))

theorem yWrites_cases {u : UnitKey} {handler : ElementId} {scope : ScopeOccurrenceId} {record : Compensable} {s : State}
    {c : Cell} (writes : (plainFoot u handler scope record s).writes c) :
    Owns u c ∨ EnterWrites handler scope none (opened u s) c ∨ c = .running := by
  simp only [plainFoot, Kernel.Proofs.Concurrency.Equal.Footprint.seq] at writes
  rcases writes with ((((own | enter) | run) | own) | none)
  all_goals first | exact .inl own | exact .inr (.inl enter) | exact .inr (.inr run) | exact none.elim

theorem yReads_cases {u : UnitKey} {handler : ElementId} {scope : ScopeOccurrenceId} {record : Compensable} {s : State}
    {c : Cell} (reads : (plainFoot u handler scope record s).reads c) :
    Owns u c ∨ EnterWrites handler scope none (opened u s) c ∨ c = .running ∨
      Placed ((opened u s).enterScope handler scope record.snapshot.toList none).1 scope c ∨ c = .scope scope := by
  simp only [plainFoot, Kernel.Proofs.Concurrency.Equal.Footprint.seq] at reads
  rcases reads with ((((own | ⟨_, enter⟩) | ⟨_, run | placed⟩) | ⟨_, own⟩) | ⟨_, none⟩) | here
  · exact .inl own
  · exact .inr (.inl enter)
  · exact .inr (.inr (.inl run))
  · exact .inr (.inr (.inr (.inl placed)))
  · exact .inl own
  · exact none.elim
  · exact .inr (.inr (.inr (.inr here)))

/-- **The pair's footprints are apart beside the shared run**, from the units' unrelated keys, `X` not `uY`'s, the
entered context not `X` and not yet owned, and each unit's chain free of the other's writes. -/
theorem footprints_apart {ctx : Ctx} {uX uY : UnitKey} (unrelated : Unrelated uX uY) {request : BeginRequest}
    {header : Header} {payload : ActivityPayload} (plain : PlainHandler ctx request header payload) {home : ScopeOccurrenceId}
    (continued : request.continuation = .compensation home) {type_ : String} {s : State} (xs : XHolds ctx uX request type_ s)
    {handler : ElementId} {scope : ScopeOccurrenceId} {record : Compensable} {K : RunKey}
    (notY : ∀ (p : ScopeOccurrenceId) el i, request.scope = p.child el i → ¬ Of uY i)
    (contexts : entered handler scope (opened uY s) ≠ request.scope)
    (free : ownerIn (opened uY s).scopeMap (entered handler scope (opened uY s)) = none)
    (chainX : ∀ c, Placed ((opened uY s).enterScope handler scope record.snapshot.toList none).1 scope c →
      ¬ Owns uX c ∧ ¬ LeaveCells request.scope
        ((begun request type_ (opened uX s)).1.withoutRecord ⟨request.scope, request.element, .fresh uX 0⟩) c)
    (chainY : ∀ c, (Placed (opened uX s) request.scope c ∨ Placed (opened uX s) home c ∨
      Placed (begun request type_ (opened uX s)).1 request.scope c) →
      ¬ Owns uY c ∧ ¬ EnterWrites handler scope none (opened uY s) c) :
    (∀ c, (xFoot ctx uX request home type_ s).writes c → c ≠ .running → ¬ Shared K c →
      ¬ (plainFoot uY handler scope record s).reads c ∧ (¬ c.Scan → ¬ (plainFoot uY handler scope record s).writes c)) ∧
    (∀ c, (plainFoot uY handler scope record s).writes c → c ≠ .running → ¬ Shared K c →
      ¬ (xFoot ctx uX request home type_ s).reads c) := by
  have issuingE : (opened uY s).issuing = uY := by simp [opened]
  have issuingW : ((begun request type_ (opened uX s)).1.withoutRecord ⟨request.scope, request.element, .fresh uX 0⟩).issuing = uX := by
    rw [withoutRecord_eq]
    exact (begun_stands (type_ := type_) plain continued (by simp [Opened, opened]) (opened_absent xs.absent)).2.issuing
  have self : Placed ((opened uY s).enterScope handler scope record.snapshot.toList none).1 scope (.scope scope) :=
    .scope (List.suffix_refl _)
  refine ⟨fun c writes notRun _ => ?_, fun c writes notRun _ reads => ?_⟩
  · rcases xWrites_cases writes with own | leave | run
    · refine ⟨fun reads => ?_, fun _ yw => ?_⟩
      · rcases yReads_cases reads with own' | enter | run | placed | rfl
        · exact notRun (owns_apart unrelated own own')
        · exact notRun (owns_enter unrelated issuingE own enter free)
        · exact notRun run
        · exact (chainX c placed).1 own
        · exact (chainX _ self).1 own
      · rcases yWrites_cases yw with own' | enter | run
        · exact notRun (owns_apart unrelated own own')
        · exact notRun (owns_enter unrelated issuingE own enter free)
        · exact notRun run
    · refine ⟨fun reads => ?_, fun _ yw => ?_⟩
      · rcases yReads_cases reads with own' | enter | run | placed | rfl
        · exact notRun (leave_owns unrelated issuingW notY leave own')
        · exact notRun (leave_enter unrelated issuingW issuingE contexts leave enter)
        · exact notRun run
        · exact (chainX c placed).2 leave
        · exact (chainX _ self).2 leave
      · rcases yWrites_cases yw with own' | enter | run
        · exact notRun (leave_owns unrelated issuingW notY leave own')
        · exact notRun (leave_enter unrelated issuingW issuingE contexts leave enter)
        · exact notRun run
    · exact (notRun run).elim
  · rcases yWrites_cases writes with own | enter | run
    · rcases xReads_cases reads with own' | p | p | p | leave | run | rfl
      · exact notRun (owns_apart unrelated own' own)
      · exact (chainY c (.inl p)).1 own
      · exact (chainY c (.inr (.inl p))).1 own
      · exact (chainY c (.inr (.inr p))).1 own
      · exact notRun (leave_owns unrelated issuingW notY leave own)
      · exact notRun run
      · exact Cell.noConfusion (leave_owns unrelated issuingW notY .scope own)
    · rcases xReads_cases reads with own' | p | p | p | leave | run | rfl
      · exact notRun (owns_enter unrelated issuingE own' enter free)
      · exact (chainY c (.inl p)).2 enter
      · exact (chainY c (.inr (.inl p))).2 enter
      · exact (chainY c (.inr (.inr p))).2 enter
      · exact notRun (leave_enter unrelated issuingW issuingE contexts leave enter)
      · exact notRun run
      · exact Cell.noConfusion (leave_enter unrelated issuingW issuingE contexts .scope enter)
    · exact notRun run

/-! ### Each unit keeps the other's record premise -/

theorem toRun_readyφ (K : RunKey) (c : Issue) (Y : ScopeOccurrenceId) (record : Compensable) (r : RunRecord) :
    (readyφ K c Y record r).toRun K = RunSquare.readyEdit (r.toRun K) c Y record := by
  simp only [readyφ, readied, RunSquare.readyEdit, RunRecord.toRun, CompensationRun.toRecord]

theorem toRun_xφ (K : RunKey) (X : ScopeOccurrenceId) (r : RunRecord) :
    (xφ K X r).toRun K = RunSquare.without (r.toRun K) X := by
  simp only [xφ, RunSquare.without, RunRecord.toRun, CompensationRun.toRecord]

/-- **The readiness unit keeps the handler unit's premise**: the join moves into the fresh context `Y ≠ X`, so the run
stays quiet, live and progressing once `X` leaves, and `Y` still runs, so leaving `X` does not end it. -/
theorem xq_ready {ctx : Ctx} {K : RunKey} {X Y : ScopeOccurrenceId} (apart : X ≠ Y) {c : Issue} {record : Compensable}
    {r : RunRecord} (fresh : Y ∉ (r.toRun K).running) (pending : (r.toRun K).pending[c]? = some record)
    (keyed : ∀ (k : Issue) (v : Compensable), (r.toRun K).pending[k]? = some v → v.completion = k) (q : XQ ctx K X r) :
    XQ ctx K X (readyφ K c Y record r) := by
  have runs : ((RunSquare.without (RunSquare.readyEdit (r.toRun K) c Y record) X).running).contains Y = true := by
    simp [RunSquare.without, RunSquare.readyEdit, Std.ExtTreeMap.contains_erase, Ne.symm apart, apart]
  have nonempty : (RunSquare.without (RunSquare.readyEdit (r.toRun K) c Y record) X).running.isEmpty = false := by
    rw [Std.ExtTreeMap.isEmpty_eq_false_iff]
    intro empty
    rw [empty] at runs
    simp at runs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toRun_readyφ]; exact RunSquare.quiet_readyEdit apart fresh pending keyed q.quiet
  · rw [toRun_readyφ]; exact .inr nonempty
  · rw [toRun_readyφ]; exact .inl nonempty
  · rw [toRun_readyφ]
    unfold Feature.Compensation.endsRun
    split
    · rfl
    · have := nonempty
      simp only [RunSquare.without] at this
      simp [this]

/-- **The handler unit keeps the readiness unit's premise**: taking `X` off the running contexts leaves the joins,
the pending and readied records alone and blocks no more than before. -/
theorem readyq_x {ctx : Ctx} {K : RunKey} {X : ScopeOccurrenceId} {ordinal : Nat} {c : Issue} {record : Compensable}
    {r : RunRecord} (q : ReadyQ ctx K ordinal c record r) : ReadyQ ctx K ordinal c record (xφ K X r) := by
  rw [show (xφ K X r) = { r with running := r.running.erase X } from by simp [xφ, RunSquare.without, RunRecord.toRun, CompensationRun.toRecord]]
  refine ⟨q.joined, q.pending, q.readied, ?_⟩
  have un := q.unblocked
  simp only [List.any_eq_false, List.mem_append] at un ⊢
  intro o inside
  apply un o
  rcases inside with p | p
  · exact .inl p
  · refine .inr ?_
    obtain ⟨k, at_⟩ := Laws.State.Keyed.mem_values_iff.mp p
    simp only [RunRecord.toRun, Std.ExtTreeMap.getElem?_erase] at at_
    split at at_
    · cases at_
    · exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, at_⟩

end K5bStateSquare.Pair

/-! ## The closure graph: a square of unit runs is gate 3's `StateSquare` -/

namespace K5bStateSquare.Graph

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal

/-! Gate 3's closure graph, verbatim from `spikes/k5b-gate3/B8Square.lean` (not a module, so not importable here). -/

structure Cl where
  draining : Option UnitKey
  round : List SlotKey
  log : Step.RunLog
  state : State

inductive Action where
  | unit (enabled : Step.Enabled)
  | slot (slot : SlotKey)
  | read
  | finish

def unitOf : Step.Enabled → Proofs.Concurrency.ClosureUnit
  | .signal unit _ _ => .signal unit
  | .token unit _ => .token unit
  | .idle scope => .idle scope.id

abbrev body (ctx : Ctx) (c : Cl) : Ctx := Step.settleCtx ctx c.log c.state

def later (hooks : Hooks) (ctx : Ctx) (c : Cl) : List SlotKey :=
  match c.round with
  | _ :: rest => rest
  | [] => match Step.readyJoins hooks (body ctx c) c.state with
    | .ok (_ :: rest) => rest
    | _ => []

def run (hooks : Hooks) (ctx : Ctx) : Action → Cl → Option Cl
  | .unit e, c => match Step.runEnabled hooks (body ctx c) e c.state with
    | .ok (key, after) => some ⟨(unitOf e).draining, [], c.log.record key, { after with reporting := [] }⟩
    | .error _ => none
  | .slot s, c => match Step.fireJoin hooks (body ctx c) s c.state with
    | .ok (key, after) => some ⟨none, later hooks ctx c, c.log.record key, { after with reporting := [] }⟩
    | .error _ => none
  | .read, _ => none
  | .finish, c => match Step.microStep hooks (body ctx c) (.ofRoot (.idle [])) (.idle State.root) none State.root
      (fun s => .ok (Step.endInstance (body ctx c).positionLe .completed none s)) c.state with
    | .ok after => some ⟨none, [], c.log.record (.ofRoot (.idle [])), after⟩
    | .error _ => none

theorem body_log (ctx : Ctx) (invariant : ctx.program.options.branchSchedule = .orderInvariant) (c c' : Cl) :
    body ctx c = body ctx c' := by
  simp only [body, Step.settleCtx, Step.unitCtx, Step.issuerOrder, Step.issueRanks, Step.scheduledRuns, invariant]

def sigAct (c : Cl) (k : UnitKey) : Action :=
  match c.state.queuedSignals[k]? with
  | some sig => .unit (.signal k sig (Step.batchOf k))
  | none => .read

def trigger : CommittedOccurrence := { scope := [], element := ⟨"E"⟩, ordinal := 0 }
def R (n : Nat) : UnitKey := .ofRoot (.ready [] (some trigger) n)
def kx : UnitKey := (R 0).signalUnit 0
def ky : UnitKey := R 1

def StateSquare (ctx : Ctx) (c1 : Cl) : Prop :=
  ∀ a a' b b', run Registry.hooks ctx (sigAct c1 kx) c1 = some a → run Registry.hooks ctx (sigAct c1 ky) a = some a' →
    run Registry.hooks ctx (sigAct c1 ky) c1 = some b → run Registry.hooks ctx (sigAct c1 kx) b = some b' → a'.state = b'.state

theorem run_unit_ok {hooks : Hooks} {ctx : Ctx} {e : Enabled} {c a : Cl} (ran : run hooks ctx (.unit e) c = some a) :
    lift (unitRun hooks (body ctx c) e) c.state = .ok (a.state, ()) := by
  simp only [run] at ran
  split at ran
  · rename_i key after stepped
    cases ran
    simp [lift, unitRun, stepped, Except.map]
  · cases ran

/-- **A square of unit runs at `c1` is the closure graph's state square**: under `orderInvariant` the unit context does
not read the log, so the two orders' runs at `c1`'s successors are the units' runs from their end states. -/
theorem stateSquare_of_units {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant) {c1 : Cl}
    {ex ey : Enabled} (sx : sigAct c1 kx = .unit ex) (sy : sigAct c1 ky = .unit ey)
    (commute : ∀ t u, lift (unitRun Registry.hooks (body ctx c1) ex) c1.state = .ok (t, ()) →
      lift (unitRun Registry.hooks (body ctx c1) ey) c1.state = .ok (u, ()) →
      ∃ x, lift (unitRun Registry.hooks (body ctx c1) ey) t = .ok (x, ()) ∧
        lift (unitRun Registry.hooks (body ctx c1) ex) u = .ok (x, ())) :
    StateSquare ctx c1 := by
  intro a a' b b' ranX ranYa ranY ranXb
  rw [sx] at ranX ranXb
  rw [sy] at ranY ranYa
  have x1 := run_unit_ok ranX
  have y1 := run_unit_ok ranY
  have y2 := run_unit_ok ranYa
  have x2 := run_unit_ok ranXb
  rw [body_log ctx invariant a c1] at y2
  rw [body_log ctx invariant b c1] at x2
  obtain ⟨x, yx, xy⟩ := commute _ _ x1 y1
  rw [yx] at y2
  rw [xy] at x2
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at y2 x2
  rw [← y2, ← x2]

end K5bStateSquare.Graph

/-! ## Step 3: `WellFormed` and `Between` at gate 3's `c1` -/

namespace K5bStateSquare.Reached

open Kernel Kernel.Step K5bStateSquare.Graph

/-- The registered contract, `Proofs.Step`'s instance. -/
theorem contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Laws.State.WellFormed :=
  Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts

theorem pipeline : Laws.Step.PipelineKeeps Registry.hooks Laws.State.WellFormed :=
  Laws.Step.complete_keeps contract Proofs.Step.phases.toBodyPhases Proofs.Step.pipelinePhases Proofs.State.stateFacts

/-- Every state a prefix of committed inputs leaves is at rest (`registered_startIs`, `registered_stepKeeps`), for any
fold step that answers `Step.step`'s state. -/
theorem prefix_atRest {program : Program} {f : Option State → Input → Except String (Option State)}
    (steps : ∀ b i o, f b i = .ok o → ∃ s, o = some s ∧ Step.step Registry.hooks program b i = .ok s) :
    ∀ (inputs : List Input) (init out : Option State), (∀ st, init = some st → Laws.Step.AtRest Registry.hooks program st) →
      inputs.foldlM f init = .ok out → ∀ st, out = some st → Laws.Step.AtRest Registry.hooks program st
  | [], init, out, held, ran => by
    simp only [List.foldlM_nil] at ran
    cases ran
    exact held
  | input :: rest, init, out, held, ran => by
    simp only [List.foldlM_cons] at ran
    cases folded : f init input with
    | error e => rw [folded] at ran; cases ran
    | ok o =>
      rw [folded] at ran
      obtain ⟨s, rfl, stepped⟩ := steps _ _ _ folded
      refine prefix_atRest steps rest (some s) out (fun st same => ?_) ran
      cases same
      cases init with
      | none => exact Proofs.Step.registered_startIs _ _ _ stepped
      | some b => exact Proofs.Step.registered_stepKeeps _ _ _ _ (held b rfl) stepped

/-- **An opened command's state is well-formed between micro-steps**: from a state at rest, its reset, clock and the
command's micro-step keep `WellFormed` (`microStep_carries` with `transition_keeps`), as `running_settles` does. -/
theorem opened_holds {program : Program} {before : State} (rest : Laws.Step.AtRest Registry.hooks program before)
    {ctx : Ctx} (prog : ctx.program = program) {at? : Option Nat} {start moved : State} {tag : Cause} {data : CommandInput}
    (clocked : advanceClock at? { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } = .ok start)
    (stepped : microStep Registry.hooks ctx (UnitKey.ofRoot .input) tag none State.root (command Registry.hooks ctx data) start = .ok moved) :
    Laws.State.WellFormed ctx.program { moved with reporting := [] } ∧ Laws.Step.Between { moved with reporting := [] } := by
  have entered : Laws.State.WellFormed ctx.program { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } := by
    rw [prog]; exact Laws.State.reset_wellFormed rest.formed rest.committed
  have started := Laws.Step.advanceClock_keeps Proofs.Step.phases.toBodyPhases entered clocked
  have between := Laws.Step.advanceClock_between (Laws.Step.reset_between rest.committed) clocked
  have first := Laws.Step.reset_inputStart rest.committed rest.rested clocked
  have done := Laws.Step.microStep_carries contract Proofs.Step.phases.toClosurePhases pipeline Proofs.Step.registered_framing
    (fun _ _ => id) started between
    (fun _ keeps keepPhases kept _ transitioned => Laws.Step.transition_keeps keeps keepPhases (.inl ⟨data, rfl⟩) kept first transitioned)
    stepped
  exact ⟨Proofs.Step.phases.toClosurePhases.unreport _ _ done.1, done.2.untabled, done.2.seed, done.2.seeded⟩

/-- **A signal unit's run keeps `WellFormed` between micro-steps** (`fireStep_carries` at the unit context). -/
theorem signal_holds {ctx : Ctx} {c c' : Cl} {k : UnitKey} (holds : Laws.State.WellFormed ctx.program c.state)
    (between : Laws.Step.Between c.state) (ran : run Registry.hooks ctx (sigAct c k) c = some c') :
    Laws.State.WellFormed ctx.program c'.state ∧ Laws.Step.Between c'.state := by
  unfold sigAct at ran
  split at ran
  · rename_i sig queued
    simp only [run] at ran
    split at ran
    · rename_i key after enabled
      cases ran
      simp only [runEnabled, bind, Except.bind] at enabled
      split at enabled
      · cases enabled
      · rename_i mid micro
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at enabled
        obtain ⟨-, rfl⟩ := enabled
        have step : Laws.Step.FireStep .free Registry.hooks (body ctx c) k c.state mid := .signal queued micro
        have done := Laws.Step.fireStep_carries (ctx := body ctx c) contract Proofs.Step.phases.toClosurePhases Proofs.State.stateFacts
          pipeline Proofs.Step.registered_framing (fun _ _ => id) holds between step
        exact ⟨Proofs.Step.phases.toClosurePhases.unreport _ _ done.1, done.2.untabled, done.2.seed, done.2.seeded⟩
    · cases ran
  · simp [run] at ran

/-- Gate 3's `opening` (`spikes/k5b-gate3/B8Square.lean`, `K5bGate3.B8.opening`), verbatim, over its two texts. -/
def openWith (programText scenarioText : String) : Except String (Ctx × Cl × Outcome × State) := do
  let program ← Codec.programFromJson (← Codec.parseStrict programText)
  let stimuli ← Run.stimuliFromJson (← Codec.parseStrict scenarioText)
  let inputs := stimuli.map (·.2.1)
  let some last := inputs.getLast? | .error "no stimuli"
  let before ← (inputs.dropLast).foldlM (init := (none : Option State)) fun before input =>
    match Step.step Registry.hooks program before input with
    | .ok s => .ok (some s)
    | .error _ => .error "a prefix stimulus failed"
  let some state := before | .error "no state"
  match last with
  | .command data =>
    let hooks := Registry.hooks
    let ctx : Ctx := { issuerContext hooks program (inputHead last).2.2.2.1 (inputAnswers last) with
      conditionChoices := (inputHead last).2.2.1 }
    let ctx := withTakeOrder ctx before .lastFirst (commandResumed? ctx · data)
    let (tag, at?, _, _, transients) := inputHead last
    let cleared : State := { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }
    (do
      let start ← advanceClock at? cleared
      admitHead hooks ctx tag transients
      let s ← microStep hooks ctx (UnitKey.ofRoot .input) (.input tag) none State.root (command hooks ctx data) start
      pure (ctx, ⟨none, [], RunLog.record {} (UnitKey.ofRoot .input), { s with reporting := [] }⟩,
        Step.step hooks program before last, start) : Except Failure _).mapError fun _ => "the opening failed"
  | _ => .error "a command expected"

/-- **Any opening the transcription makes is well-formed between micro-steps**, whatever its texts. -/
theorem openWith_holds (pt st : String) : match openWith pt st with
    | .ok (ctx, c0, _, _) => Laws.State.WellFormed ctx.program c0.state ∧ Laws.Step.Between c0.state
    | .error _ => True := by
  split
  · rename_i ctx c0 o start opened
    unfold openWith at opened
    simp only [bind, Except.bind] at opened
    repeat' split at opened
    all_goals (first | (simp at opened; done) | (cases opened; done) | skip)
    simp only [Except.mapError, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at opened
    obtain ⟨rfl, rfl, -, -⟩ := opened
    refine opened_holds (program := ?p) ?rest ?prog ‹_› ‹_›
    case prog => simp only [Laws.Step.withTakeOrder_program, Laws.Step.issuerContext_program]; rfl
    case rest =>
      refine prefix_atRest (fun b i o h => ?_) _ none _ (fun _ h => by cases h) ‹_› _ rfl
      split at h
      · cases h; exact ⟨_, rfl, ‹_›⟩
      · cases h
  · trivial

def programText : String := include_str "../k5b-induction/fixtures/b8-waitZ-YZW-plain.program.json"
def scenarioText : String := include_str "../k5b-induction/fixtures/b8-waitZ-YZW-plain.scenario.json"

/-- Gate 3's B8 opening. -/
def opening : Except String (Ctx × Cl × Outcome × State) := openWith programText scenarioText

/-- **Gate 3's open premise at `c1`**: at B8's opening, the state the first readiness `R 0` leaves is well-formed under
the unit context's program and lies between micro-steps. -/
theorem c1_holds : match opening with
    | .ok (ctx, c0, _, _) => ∀ c1, run Registry.hooks ctx (sigAct c0 (R 0)) c0 = some c1 →
        Laws.State.WellFormed (body ctx c1).program c1.state ∧ Laws.Step.Between c1.state
    | .error _ => True := by
  have opened := openWith_holds programText scenarioText
  unfold opening
  split
  · rename_i ctx c0 o start same
    rw [same] at opened
    intro c1 ran
    have kept := signal_holds opened.1 opened.2 ran
    exact ⟨by simpa only [body, Step.settleCtx, Laws.Step.unitCtx_program] using kept.1, kept.2⟩
  · trivial

end K5bStateSquare.Reached

#print axioms K5bStateSquare.RunSquare.comp_square
#print axioms K5bStateSquare.RunSquare.advance_quiet
#print axioms K5bStateSquare.RunSquare.quiet_readyEdit
#print axioms K5bStateSquare.RunSquare.ready_release_square
#print axioms K5bStateSquare.Shared.units_commute_shared
#print axioms K5bStateSquare.ReadyUnit.unitRun_ready
#print axioms K5bStateSquare.ReadyUnit.ready_localShared
#print axioms K5bStateSquare.HandlerUnit.begin_handler
#print axioms K5bStateSquare.HandlerUnit.complete_handler
#print axioms K5bStateSquare.HandlerUnit.unitRun_handler
#print axioms K5bStateSquare.HandlerUnit.leaveScope_local
#print axioms K5bStateSquare.HandlerUnit.begun_local
#print axioms K5bStateSquare.HandlerUnit.x_local
#print axioms K5bStateSquare.HandlerUnit.x_localShared
#print axioms K5bStateSquare.HandlerUnit.begun_lone
#print axioms K5bStateSquare.Pair.handler_ready_commute
#print axioms K5bStateSquare.Pair.footprints_apart
#print axioms K5bStateSquare.Pair.xq_ready
#print axioms K5bStateSquare.Pair.readyq_x
#print axioms K5bStateSquare.Graph.stateSquare_of_units
#print axioms K5bStateSquare.Reached.prefix_atRest
#print axioms K5bStateSquare.Reached.opened_holds
#print axioms K5bStateSquare.Reached.signal_holds
#print axioms K5bStateSquare.Reached.openWith_holds
#print axioms K5bStateSquare.Reached.c1_holds

/-! ## G1: the opening as `Step.step` computes it

The B8 opening is taken from the real `Step.step` of the scenario's last input, never a copied prefix: `step_opens`
unfolds `Step.step` on a running instance's command to the `settleFrom` it hands the opened state, with `admitHead`'s
validation and the command arm's context (`withTakeOrder`, `commandResumed?`) as `Step.step` selects them, and the
prefix is the fold of `Step.step` itself. -/

namespace K5bG1.Opening

open Kernel Kernel.Step K5bStateSquare.Graph

/-- The context `Step.step` gives a command. -/
def stepCtx (hooks : Hooks) (program : Program) (before : Option State) (data : CommandInput) : Ctx :=
  let ctx : Ctx := { issuerContext hooks program (inputHead (.command data)).2.2.2.1 (inputAnswers (.command data)) with
    conditionChoices := (inputHead (.command data)).2.2.1 }
  withTakeOrder ctx before .lastFirst (commandResumed? ctx · data)

/-- The per-input reset `onRunning` applies before the clock. -/
def cleared (state : State) : State :=
  { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }

/-- **`Step.step` on a running instance's command is `settleFrom` from its opened state**: once the clock advances to
`start`, `admitHead` admits the head and the command's micro-step leaves `s0`, the step is the commit of `settleFrom`
from `s0`. -/
theorem step_opens {hooks : Hooks} {program : Program} {st : State} {data : CommandInput} {start s0 : State}
    (running : st.status.isRunning = true)
    (clocked : advanceClock data.atMs (cleared st) = .ok start)
    (admitted : admitHead hooks (stepCtx hooks program (some st) data) .command data.transients = .ok ())
    (opened : microStep hooks (stepCtx hooks program (some st) data) (UnitKey.ofRoot .input) (.input .command) none State.root
      (command hooks (stepCtx hooks program (some st) data) data) start = .ok s0) :
    Step.step hooks program (some st) (.command data) =
      (boundIdentities (stepCtx hooks program (some st) data).program.options.bounds.instanceIdentityBytes =<<
        orderJournal (stepCtx hooks program (some st) data).program.options.branchSchedule start
          (settleFrom hooks (stepCtx hooks program (some st) data) (closureBound (stepCtx hooks program (some st) data))
            (closureWorkBound (stepCtx hooks program (some st) data)) (UnitKey.ofRoot .input) start s0)) := by
  simp only [cleared] at clocked
  show onRunning hooks (stepCtx hooks program (some st) data) (.command data) (some st)
    (command hooks (stepCtx hooks program (some st) data) data) = _
  simp only [onRunning, running, Bool.not_true, Bool.false_eq_true, ↓reduceIte, inputHead, clocked, admitted, opened, bind,
    Except.bind]

/-- The input a stimulus list ends on, when it is a command. -/
def commandOf : Input → Option CommandInput
  | .command data => some data
  | _ => none

theorem commandOf_some {i : Input} {data : CommandInput} (h : commandOf i = some data) : i = .command data := by
  cases i <;> simp [commandOf] at h; subst h; rfl

def programText : String := include_str "../k5b-induction/fixtures/b8-waitZ-YZW-plain.program.json"
def scenarioText : String := include_str "../k5b-induction/fixtures/b8-waitZ-YZW-plain.scenario.json"

def read : Except String (Program × List Input) := do
  let program ← Codec.programFromJson (← Codec.parseStrict programText)
  let stimuli ← Run.stimuliFromJson (← Codec.parseStrict scenarioText)
  pure (program, stimuli.map (·.2.1))

def parsed : Program × List Input := read.toOption.get (by native_decide)
def program : Program := parsed.1
def inputs : List Input := parsed.2

/-- The prefix, folded through `Step.step` itself. -/
def prefixFold (b : Option State) (i : Input) : Except String (Option State) :=
  match Step.step Registry.hooks program b i with
  | .ok s => .ok (some s)
  | .error _ => .error "a prefix stimulus failed"

def prefixRun : Except String (Option State) := inputs.dropLast.foldlM prefixFold none

def before : State := (prefixRun.toOption.bind id).get (by native_decide)
def data : CommandInput := (inputs.getLast?.bind commandOf).get (by native_decide)
def ctx : Ctx := stepCtx Registry.hooks program (some before) data
def start : State := (advanceClock data.atMs (cleared before)).toOption.get (by native_decide)
def s0 : State :=
  (microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input .command) none State.root (command Registry.hooks ctx data)
    start).toOption.get (by native_decide)

/-- The closure's first configuration, as `settleFrom` starts it. -/
def c0 : Cl := ⟨none, [], RunLog.record {} (UnitKey.ofRoot .input), { s0 with reporting := [] }⟩
def c1 : Cl := (run Registry.hooks ctx (sigAct c0 (R 0)) c0).get (by native_decide)

end K5bG1.Opening

/-! ## G1: the reached B8 pair's parts, read off the reached state

Each part is taken from the state `Step.step`'s closure reaches, as `Option.get` of a reading `native_decide` checks is
present, so no part is chosen apart from the run. -/

namespace K5bG1.Witness

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal K5bStateSquare.Graph K5bG1.Opening
open K5bStateSquare.Shared K5bStateSquare.ReadyUnit K5bStateSquare.HandlerUnit

/-- The unit context at `c1`. -/
abbrev C : Ctx := body ctx c1

def beginOf : Option Signal → Option BeginRequest
  | some (.begin request) => some request
  | _ => none

def readyOf : Option Signal → Option (ScopeOccurrenceId × OccurrenceName × Nat)
  | some (.compensationReady scope trigger ordinal) => some (scope, trigger, ordinal)
  | _ => none

theorem beginOf_some {o : Option Signal} {request : BeginRequest} (h : beginOf o = some request) : o = some (.begin request) := by
  unfold beginOf at h; split at h <;> simp_all

theorem readyOf_some {o : Option Signal} {a : ScopeOccurrenceId × OccurrenceName × Nat} (h : readyOf o = some a) :
    o = some (.compensationReady a.1 a.2.1 a.2.2) := by
  unfold readyOf at h; split at h
  · cases h; rfl
  · cases h

def request : BeginRequest := (beginOf c1.state.queuedSignals[kx]?).get (by native_decide)
def readyArgs : ScopeOccurrenceId × OccurrenceName × Nat := (readyOf c1.state.queuedSignals[ky]?).get (by native_decide)
def scope : ScopeOccurrenceId := readyArgs.1
def trig : OccurrenceName := readyArgs.2.1
def ordinal : Nat := readyArgs.2.2
def K : RunKey := { scope, trigger := trig }
def r : RunRecord := (c1.state.slots.compensation.runMap[K]?).get (by native_decide)
def joinOf (run : CompensationRun) : Option Issue :=
  run.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none
def cJ : Issue := (joinOf (r.toRun K)).get (by native_decide)
def record : Compensable := ((r.toRun K).pending[cJ]?).get (by native_decide)
def handler : ElementId := record.handler.get (by native_decide)

def activityOf : Option Element → Option (Header × ActivityPayload)
  | some (.activity header payload) => some (header, payload)
  | _ => none

theorem activityOf_some {o : Option Element} {hp : Header × ActivityPayload} (h : activityOf o = some hp) :
    o = some (.activity hp.1 hp.2) := by
  unfold activityOf at h; split at h
  · cases h; rfl
  · cases h

def hp : Header × ActivityPayload := (activityOf (C.program.element? request.element)).get (by native_decide)
def type_ : String := (C.program.sourceType? request.element).get (by native_decide)

def compensationOf : Continuation → Option ScopeOccurrenceId
  | .compensation home => some home
  | _ => none

theorem compensationOf_some {c : Continuation} {home : ScopeOccurrenceId} (h : compensationOf c = some home) :
    c = .compensation home := by
  unfold compensationOf at h; split at h <;> simp_all

def home : ScopeOccurrenceId := (compensationOf request.continuation).get (by native_decide)

/-- The two units of the pair, as `sigAct` reads them at `c1`. -/
def ex : Enabled := .signal kx (.begin request) (Step.batchOf kx)
def ey : Enabled := .signal ky (.compensationReady scope trig ordinal) (Step.batchOf ky)

/-- The four states the two orders reach, as the units compute them. -/
def after (e : Enabled) (st : State) : State :=
  match runEnabled Registry.hooks C e st with
  | .ok (_, t) => { t with reporting := [] }
  | .error _ => st

theorem after_ok {e : Enabled} {st : State} (ran : (runEnabled Registry.hooks C e st).isOk = true) :
    lift (unitRun Registry.hooks C e) st = .ok (after e st, ()) := by
  unfold after lift unitRun
  cases h : runEnabled Registry.hooks C e st with
  | error => rw [h] at ran; cases ran
  | ok v => rfl

def tX : State := after ex c1.state
def uY : State := after ey c1.state
def xy : State := after ey tX
def yx : State := after ex uY

end K5bG1.Witness

/-! ## G1: the program-level premises, from finite readings of the program

Each premise quantifies over every identifier; `Program.element?` and `Program.boundary?` find only what the program
declares, under its own identifier, so a check over the declared elements, boundaries and flows decides it. -/

namespace K5bG1.ProgramFacts

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal

/-- Every boundary a program's elements declare passes `check`. -/
def boundariesAll (program : Program) (check : Boundary → Bool) : Bool :=
  program.elements.all fun e => (e.envelope?.map fun env => env.boundaries.all check).getD true

theorem of_boundary {program : Program} {check : Boundary → Bool} (all : boundariesAll program check = true) {id : ElementId}
    {host : Element} {boundary : Boundary} (found : program.boundary? id = some (host, boundary)) :
    check boundary = true ∧ boundary.id = id := by
  obtain ⟨member, envelope, has, inside, named⟩ := Laws.IL.boundary?_declared found
  have := List.all_eq_true.mp all host member
  rw [has] at this
  exact ⟨List.all_eq_true.mp this boundary inside, named⟩

/-- **No Conditional subscription in the program**, from one check per element and per boundary. -/
theorem conditionless {ctx : Ctx}
    (elements : ctx.program.elements.all (fun e => (Feature.Subscriptions.conditionOf? ctx e.header.id).isNone) = true)
    (boundaries : boundariesAll ctx.program (fun b => (Feature.Subscriptions.conditionOf? ctx b.id).isNone) = true) :
    ∀ id, Feature.Subscriptions.conditionOf? ctx id = none := by
  intro id
  cases hb : ctx.program.boundary? id with
  | some found =>
    obtain ⟨host, boundary⟩ := found
    obtain ⟨none_, named⟩ := of_boundary boundaries hb
    rw [← named]; exact Option.isNone_iff_eq_none.mp none_
  | none =>
    cases he : ctx.program.element? id with
    | some element =>
      have named := Laws.IL.element?_header he
      rw [← named]
      exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp elements element (Laws.IL.element?_mem he))
    | none => simp [Feature.Subscriptions.conditionOf?, subscription?, hb, he]

/-- **No execution listener on any element or boundary.** -/
theorem executionless {program : Program} (elements : program.elements.all (·.executionListeners.isEmpty) = true)
    (boundaries : boundariesAll program (·.envelope.listeners.isEmpty) = true) : ∀ id, program.executionListeners id = [] := by
  intro id
  rw [Laws.IL.executionListeners_eq]
  split
  · rename_i element he
    exact List.isEmpty_iff.mp (List.all_eq_true.mp elements element (Laws.IL.element?_mem he))
  · cases hb : program.boundary? id with
    | none => rfl
    | some found =>
      obtain ⟨host, boundary⟩ := found
      exact List.isEmpty_iff.mp (of_boundary boundaries hb).1

theorem takeless {program : Program} (flows : program.flows.all (·.listeners.isEmpty) = true) :
    ∀ flow record, program.flow? flow = some record → record.listeners = [] := fun _ record found =>
  List.isEmpty_iff.mp (List.all_eq_true.mp flows record (List.mem_of_find?_eq_some found))

end K5bG1.ProgramFacts

/-! ## G1: the five states at rest

`conclude_running` is the micro-step's output lemma: once no open Conditional is offered a write, `conclude` leaves the
running parts at rest, whatever the body did, because `journalDraft` empties the draft and the write log,
`queueReleases` touches the signal batch alone and `queueBatch` empties the batches. `unit_rested` carries `Rested`
through one signal unit: `WellFormed` and `Between` through `fireStep_carries`, `Compact` from `WellFormed`, the
reports by `unitRun`'s construction and the running parts by `conclude_running` under `deferred`'s identity on an
unmarked program. -/

namespace K5bG1.Rest

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal

/-- **`conclude`'s output is at rest** in its running parts, when no Conditional is offered a write. -/
theorem conclude_running {hooks : Hooks} {ctx : Ctx} (unoffered : Unoffered hooks ctx) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {st t : State}
    (ran : conclude hooks ctx unit cause element owner st = .ok t) : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  unfold conclude at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · simp only [unoffered _ _] at ran
      split at ran
      · cases ran
      · split at ran
        · cases ran
        · split at ran
          · cases ran
          · cases ran
            simp [runningOf, queueBatch_grouped_eq, Laws.Step.queueReleases_eq, Laws.Step.journalDraft_eq]

theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} (h : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

/-- A micro-step that ran on an unmarked program left `conclude`'s output. -/
theorem microStep_running {hooks : Hooks} {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered hooks ctx)
    {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome}
    {st t : State} (ran : microStep hooks ctx unit cause element owner body st = .ok t) :
    runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  unfold microStep at ran
  have inner := mapError_ok ran
  simp only [Laws.Step.deferred_unmarked unmarked] at inner
  split at inner
  · cases inner
  · simp only [bind, Except.bind] at inner
    split at inner
    · cases inner
    · split at inner
      · cases inner
      · exact conclude_running unoffered inner

theorem contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Laws.State.WellFormed :=
  Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts

theorem pipeline : Laws.Step.PipelineKeeps Registry.hooks Laws.State.WellFormed :=
  Laws.Step.complete_keeps contract Proofs.Step.phases.toBodyPhases Proofs.Step.pipelinePhases Proofs.State.stateFacts

/-- A signal unit's run is its micro-step's, reports emptied. -/
theorem unit_split {ctx : Ctx} {k : UnitKey} {sig : Signal} {b : UnitKey} {st t : State}
    (ran : lift (unitRun Registry.hooks ctx (.signal k sig b)) st = .ok (t, ())) :
    ∃ mid, microStep Registry.hooks ctx k (.signal (signalName sig)) none State.root (dispatchSignal Registry.hooks ctx sig)
      { st with queuedSignals := st.queuedSignals.erase k } = .ok mid ∧ t = { mid with reporting := [] } := by
  cases hm : microStep Registry.hooks ctx k (.signal (signalName sig)) none State.root (dispatchSignal Registry.hooks ctx sig)
      { st with queuedSignals := st.queuedSignals.erase k } with
  | error e => simp [lift, unitRun, runEnabled, hm, Except.map, bind, Except.bind] at ran
  | ok mid =>
    refine ⟨mid, rfl, ?_⟩
    simp [lift, unitRun, runEnabled, hm, Except.map, bind, Except.bind, pure, Except.pure] at ran
    exact ran.symm

/-- **A queued signal's unit keeps `WellFormed` and `Between`** at any unit context. -/
theorem unit_holds {ctx : Ctx} {k : UnitKey} {sig : Signal} {b : UnitKey} {st t : State}
    (queued : st.queuedSignals[k]? = some sig) (holds : Laws.State.WellFormed ctx.program st) (between : Laws.Step.Between st)
    (ran : lift (unitRun Registry.hooks ctx (.signal k sig b)) st = .ok (t, ())) :
    Laws.State.WellFormed ctx.program t ∧ Laws.Step.Between t := by
  obtain ⟨mid, micro, rfl⟩ := unit_split ran
  have step : Laws.Step.FireStep .free Registry.hooks ctx k st mid := .signal queued micro
  have done := Laws.Step.fireStep_carries (ctx := ctx) contract Proofs.Step.phases.toClosurePhases Proofs.State.stateFacts
    pipeline Proofs.Step.registered_framing (fun _ _ => id) holds between step
  exact ⟨Proofs.Step.phases.toClosurePhases.unreport _ _ done.1, done.2.untabled, done.2.seed, done.2.seeded⟩

/-- **A queued signal's unit ends at rest.** -/
theorem unit_rested {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) {k : UnitKey}
    {sig : Signal} {b : UnitKey} {st t : State} (queued : st.queuedSignals[k]? = some sig)
    (holds : Laws.State.WellFormed ctx.program st) (between : Laws.Step.Between st)
    (ran : lift (unitRun Registry.hooks ctx (.signal k sig b)) st = .ok (t, ())) : Rested ctx.program t := by
  obtain ⟨formed, _⟩ := unit_holds queued holds between ran
  obtain ⟨mid, micro, rfl⟩ := unit_split ran
  refine ⟨formed, Kernel.Proofs.Concurrency.Equal.WellFormed.compact formed, rfl, ?_⟩
  have := microStep_running unmarked unoffered micro
  simpa [runningOf] using this

end K5bG1.Rest

namespace K5bG1.Apply0

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal K5bStateSquare.Graph K5bG1.Opening K5bG1.Witness
open K5bStateSquare.Shared K5bStateSquare.ReadyUnit K5bStateSquare.HandlerUnit K5bStateSquare.Pair

theorem C_program : C.program = program := by
  simp [C, body, Step.settleCtx, ctx, stepCtx, Laws.Step.withTakeOrder_program, Laws.Step.issuerContext_program]

theorem schedule : C.program.options.branchSchedule = .orderInvariant := by
  rw [C_program]; native_decide

theorem queuedX : c1.state.queuedSignals[kx]? = some (.begin request) := beginOf_some (Option.some_get _).symm
theorem queuedY : c1.state.queuedSignals[ky]? = some (.compensationReady scope trig ordinal) :=
  readyOf_some (Option.some_get _).symm

theorem sx : sigAct c1 kx = .unit ex := by simp only [sigAct, queuedX]; rfl
theorem sy : sigAct c1 ky = .unit ey := by simp only [sigAct, queuedY]; rfl
theorem unmarked : Unmarked C.program :=
  Laws.AdmissionRegistry.unmarked_of_admit (Option.isNone_iff_eq_none.mp (by rw [C_program]; native_decide)) schedule
    fun evented => Laws.Step.marks_of_event evented

theorem unoffered : Unoffered Registry.hooks C :=
  unoffered_of (K5bG1.ProgramFacts.conditionless (by native_decide) (by native_decide))

theorem silent : Unlistened C :=
  unlistened_of (K5bG1.ProgramFacts.executionless (by native_decide) (by native_decide))
    (K5bG1.ProgramFacts.takeless (by native_decide)) (by native_decide) (by native_decide)
theorem unseededX : kx ≠ .ofRoot .seed := fun same => by
  have := congrArg UnitKey.path same; simp [kx, R, UnitKey.ofRoot] at this
theorem unseededY : ky ≠ .ofRoot .seed := fun same => by
  have := congrArg UnitKey.root same; simp [ky, R, UnitKey.ofRoot] at this

/-- `kx` is no offer's: its parent is the readiness root `R 0`. -/
theorem absorbs : Absorbs C kx := fun t issuing => by
  unfold offerFiring; rw [schedule, issuing]; rfl

theorem continued : request.continuation = .compensation home := compensationOf_some (Option.some_get _).symm
theorem typed : C.program.sourceType? request.element = some type_ := (Option.some_get _).symm
theorem handled : record.handler = some handler := (Option.some_get _).symm
theorem foundHX1 : C.program.element? request.element = some (.activity hp.1 hp.2) := activityOf_some (Option.some_get _).symm

theorem isEmpty_nil {α : Type} {l : List α} (h : l.isEmpty = true) : l = [] := List.isEmpty_iff.mp h

theorem plain : PlainHandler C request hp.1 hp.2 where
  found := foundHX1
  work := by
    have h : (match hp.2.work with | .none => true | _ => false) = true := by native_decide
    split at h
    · assumption
    · cases h
  inputs := isEmpty_nil (by native_decide)
  boundaries := isEmpty_nil (by native_decide)
  unlooped := Option.isNone_iff_eq_none.mp (by native_decide)
  unframed := by native_decide
  handler := ⟨home, continued⟩
  plain := by native_decide
  unwritten := isEmpty_nil (by native_decide)
  outputs := isEmpty_nil (by native_decide)
  unhandled := isEmpty_nil (by native_decide)
  order := by rw [C_program]; native_decide

theorem activity : ∃ element, C.program.element? handler = some element ∧ (element.activity?.isSome ∨ element.scope?.isSome) :=
  ⟨(C.program.element? handler).get (by native_decide), (Option.some_get _).symm, .inl (by native_decide)⟩
theorem unstood : C.program.standsHandler handler = false := by native_decide
theorem childless : Feature.Compensation.begunChildren record (contextOf ky handler scope) = [] := isEmpty_nil (by native_decide)
theorem contexts : contextOf ky handler scope ≠ request.scope := by native_decide
end K5bG1.Apply0

/-! ## G1: leaving an emptied context, from finite readings

`cleared_of` is `XHolds.emptied`'s `clearInside` identity: a context whose subtree is itself and which holds no
occurrence, item, token, nested scope, parked or held arrival, run or reach is cleared to itself. Every premise is a
reading of the state; the lemma holds for every state. -/

namespace K5bG1.Empty

open Kernel Kernel.Laws.State

theorem filter_of_all {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare}
    {f : κ → ν → Bool} (all : m.toList.all (fun p => f p.1 p.2) = true) : m.filter f = m := by
  apply Std.ExtTreeMap.ext_getElem?; intro k
  rw [Std.ExtTreeMap.getElem?_filter']
  cases h : m[k]? with
  | none => rfl
  | some v =>
    have := List.all_eq_true.mp all _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h)
    simp [Option.filter, this]

@[simp] theorem filter_true' {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : TreeMap κ ν compare) :
    m.filter (fun _ _ => true) = m := filter_of_all (by simp)

theorem erase_absent {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {k : κ}
    (absent : m.contains k = false) : m.erase k = m := by
  apply Std.ExtTreeMap.ext_getElem?; intro x
  rw [Std.ExtTreeMap.getElem?_erase]
  split
  · rename_i same
    have e : k = x := Std.LawfulEqOrd.eq_of_compare same
    subst e
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at absent
    cases h : m[k]? with
    | none => rfl
    | some v => rw [h] at absent; cases absent
  · rfl

/-- **Clearing an emptied context is the identity.** -/
theorem cleared_of {le : Issue → Issue → Bool} {X : ScopeOccurrenceId} {w : State}
    (sub : w.subtree le X = [X]) (occ : (w.clearedOccurrences le X []).isEmpty = true)
    (items : (w.clearedItems X []).isEmpty = true) (tok : w.tokensIn.contains X = false)
    (batch : w.batchTokens.all (fun t => !([X] : List ScopeOccurrenceId).contains t.busyScope) = true)
    (scopes : w.scopeMap.toList.all (fun p => !State.below X.segments p.1.segments) = true)
    (below : (w.scopesBelow X).isEmpty = true) (within : (w.occurrencesWithin X).isEmpty = true)
    (parkedW : (w.parkedWithin X).isEmpty = true) (heldW : (w.heldWithin X).isEmpty = true)
    (parked : w.slots.parkedMap.toList.all (fun p => !([X] : List ScopeOccurrenceId).contains p.1.scope) = true)
    (parkedIx : w.slots.parkedIndex.toList.all (fun p => !([X] : List ScopeOccurrenceId).contains p.1.scope) = true)
    (held : w.slots.heldMap.toList.all (fun p => !([X] : List ScopeOccurrenceId).contains p.1.scope) = true)
    (owner : ((w.scopeOf? X).bind (·.occurrence)).isNone = true)
    (runs : (rangeKeys w.slots.compensation.runMap (RunKey.scopeAnchor X) (·.scope == X)).isEmpty = true)
    (reach : (w.clearedReach X [] []).isEmpty = true) (dropped : (w.slots.compensation.dropReach [X]).isEmpty = true) :
    w.clearInside le X = w := by
  have occ' := List.isEmpty_iff.mp occ
  have items' := List.isEmpty_iff.mp items
  have below' := List.isEmpty_iff.mp below
  have within' := List.isEmpty_iff.mp within
  have parkedW' := List.isEmpty_iff.mp parkedW
  have heldW' := List.isEmpty_iff.mp heldW
  have runs' := List.isEmpty_iff.mp runs
  have reach' := List.isEmpty_iff.mp reach
  have dropped' := List.isEmpty_iff.mp dropped
  have owner' := Option.isNone_iff_eq_none.mp owner
  have taken : tokensTake w.tokensIn [X] = (w.tokensIn, [], []) := by
    have none_ : w.tokensIn[X]? = none := by
      have t := tok; rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at t
      cases h : w.tokensIn[X]? with
      | none => rfl
      | some v => rw [h] at t; cases t
    simp [tokensTake, tokensTakeOne, erase_absent tok, Std.ExtTreeMap.getD_eq_getD_getElem?, none_]
  obtain ⟨draft, made⟩ := Laws.State.clearInside_eq (le := le) w X []
  have hd : (w.clearInside le X).draft = w.draft := by
    simp [State.clearInside, State.recordCancelled, occ', sub, State.framesOf]
  have dd : draft = w.draft := by rw [← hd, made]
  have scopes' : w.scopeMap.filter (fun key _ => !State.below X.segments key.segments) = w.scopeMap :=
    filter_of_all scopes
  have parked' : w.slots.parkedMap.filter (fun o _ => !decide (o.scope = X)) = w.slots.parkedMap :=
    filter_of_all (by simpa using parked)
  have parkedIx' : w.slots.parkedIndex.filter (fun o _ => !decide (o.scope = X)) = w.slots.parkedIndex :=
    filter_of_all (by simpa using parkedIx)
  have held' : w.slots.heldMap.filter (fun o _ => !decide (o.scope = X)) = w.slots.heldMap :=
    filter_of_all (by simpa using held)
  have batch' : w.batchTokens.filter (fun x => !decide (x.busyScope = X)) = w.batchTokens :=
    List.filter_eq_self.mpr fun t m => by simpa using List.all_eq_true.mp batch t m
  have batch'' : w.batchTokens.filter (fun x => decide (x.busyScope = X)) = [] :=
    List.filter_eq_nil_iff.mpr fun t m => by simpa using List.all_eq_true.mp batch t m
  rw [made, dd]
  simp only [sub, occ', items', below', within', parkedW', heldW', taken, reach', dropped']
  simp only [State.calledBelow, below', scopes', clearRuns, clearRun,
    Compensations.dropScopes, Compensations.dropRetainedIn, retainedReindex, countUnmark,
    leftRecord, idleReport, idleInsert, parkedReport, State.reachReported, owner', runs', List.foldl_nil,
    List.filterMap_nil, List.flatMap_nil, List.foldl_cons, List.filter_cons, List.filter_nil, List.map_nil, List.nil_append,
    List.append_nil, List.isEmpty_nil, List.contains_nil]
  simp [batch', batch'', parked', parkedIx', held']

theorem unretained_of {c : Compensations} {X : ScopeOccurrenceId} (none_ : (c.retainedIn.getD X ∅).isEmpty = true) :
    c.dropRetainedIn [X] = c := by
  have keys : (c.retainedIn.getD X ∅).keys = [] := by
    rw [Std.ExtTreeMap.isEmpty_iff] at none_
    rw [none_]; simp
  simp [Compensations.dropRetainedIn, keys, retainedReindex]

end K5bG1.Empty

/-! ## G1: the run from `Step.step`'s opening to the pair's four states, at rest -/

namespace K5bG1.Reach

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal K5bStateSquare.Graph K5bG1.Opening K5bG1.Witness
open K5bG1.Apply0 K5bStateSquare.ReadyUnit K5bStateSquare.HandlerUnit

theorem prefix_ok : prefixRun = .ok (some before) := by
  have h : prefixRun.toOption.bind id = some before := (Option.some_get _).symm
  cases hp : prefixRun with
  | error e => rw [hp] at h; cases h
  | ok o => rw [hp] at h; cases o with
    | none => cases h
    | some b => cases h; rfl

theorem last_command : inputs.getLast? = some (.command data) := by
  have h : inputs.getLast?.bind commandOf = some data := (Option.some_get _).symm
  cases hl : inputs.getLast? with
  | none => rw [hl] at h; cases h
  | some i => rw [hl] at h; exact congrArg some (commandOf_some h)

theorem clocked : advanceClock data.atMs (cleared before) = .ok start := by
  have h : (advanceClock data.atMs (cleared before)).toOption = some start := (Option.some_get _).symm
  cases hc : advanceClock data.atMs (cleared before) with
  | error e => rw [hc] at h; cases h
  | ok v => rw [hc] at h; cases h; rfl

theorem opened_ok : microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input .command) none State.root
    (command Registry.hooks ctx data) start = .ok s0 := by
  have h : (microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input .command) none State.root
    (command Registry.hooks ctx data) start).toOption = some s0 := (Option.some_get _).symm
  revert h
  cases microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input .command) none State.root
    (command Registry.hooks ctx data) start with
  | error e => intro h; cases h
  | ok v => intro h; cases h; rfl

theorem admitted : admitHead Registry.hooks ctx .command data.transients = .ok () := by
  cases h : admitHead Registry.hooks ctx .command data.transients with
  | error e => have : (admitHead Registry.hooks ctx .command data.transients).isOk = true := by native_decide
               rw [h] at this; cases this
  | ok u => rfl

theorem running : before.status.isRunning = true := by native_decide

/-- **The B8 opening is `Step.step`'s own**: the scenario's last input is the command `data`, the prefix is the fold of
`Step.step` to `before`, and `Step.step` on `data` is the commit of `settleFrom` from `c0`'s state. -/
theorem step_real : inputs.getLast? = some (.command data) ∧ prefixRun = .ok (some before) ∧
    Step.step Registry.hooks program (some before) (.command data) =
      (boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<<
        orderJournal ctx.program.options.branchSchedule start
          (settleFrom Registry.hooks ctx (closureBound ctx) (closureWorkBound ctx) (UnitKey.ofRoot .input) start s0)) :=
  ⟨last_command, prefix_ok, step_opens running clocked admitted opened_ok⟩

theorem ctx_program : ctx.program = program := by
  simp [ctx, stepCtx, Laws.Step.withTakeOrder_program, Laws.Step.issuerContext_program]

theorem body_C (c : Cl) : body ctx c = C := body_log ctx (by rw [ctx_program]; native_decide) c c1

theorem c0_holds : WellFormed C.program c0.state ∧ Laws.Step.Between c0.state := by
  have rest : Laws.Step.AtRest Registry.hooks program before :=
    K5bStateSquare.Reached.prefix_atRest (f := prefixFold)
      (fun b i o h => by
        unfold prefixFold at h
        split at h
        · cases h; exact ⟨_, rfl, ‹_›⟩
        · cases h)
      inputs.dropLast none (some before) (fun _ h => by cases h) prefix_ok before rfl
  have := K5bStateSquare.Reached.opened_holds (ctx := ctx) rest ctx_program clocked opened_ok
  rw [C_program, ← ctx_program]
  exact this

def sig0 : Signal := (c0.state.queuedSignals[R 0]?).get (by native_decide)
theorem queued0 : c0.state.queuedSignals[R 0]? = some sig0 := (Option.some_get _).symm
theorem ran0 : run Registry.hooks ctx (sigAct c0 (R 0)) c0 = some c1 := (Option.some_get _).symm

theorem c1_unit : lift (unitRun Registry.hooks C (.signal (R 0) sig0 (Step.batchOf (R 0)))) c0.state = .ok (c1.state, ()) := by
  have := run_unit_ok (e := .signal (R 0) sig0 (Step.batchOf (R 0))) (by simpa only [sigAct, queued0] using ran0)
  rwa [body_C] at this

theorem c1_holds : WellFormed C.program c1.state ∧ Laws.Step.Between c1.state :=
  K5bG1.Rest.unit_holds queued0 c0_holds.1 c0_holds.2 c1_unit

/-- `c1`, the state the first readiness leaves, is at rest. -/
theorem rest_c1 : Rested C.program c1.state :=
  K5bG1.Rest.unit_rested K5bG1.Apply0.unmarked K5bG1.Apply0.unoffered queued0 c0_holds.1 c0_holds.2 c1_unit

/-- The parts of a compensation handler's begin request that have decidable equality, when the rest are empty. -/
def reqKey (q : BeginRequest) :
    Option (ElementId × ScopeOccurrenceId × ScopeOccurrenceId × Option OccurrenceId × Option OccurrenceId) :=
  if q.writes.isEmpty && q.handled.isNone && q.locals.isEmpty && q.offers.isEmpty && q.incoming.isNone then
    (compensationOf q.continuation).map fun h => (q.element, q.scope, h, q.reserved, q.inner)
  else none

theorem reqKey_parts {q : BeginRequest} {k} (h : reqKey q = some k) :
    q.writes = [] ∧ q.handled = none ∧ q.locals = [] ∧ q.offers = [] ∧ q.incoming = none ∧
      q.continuation = .compensation k.2.2.1 ∧ q.element = k.1 ∧ q.scope = k.2.1 ∧ q.reserved = k.2.2.2.1 ∧
      q.inner = k.2.2.2.2 := by
  unfold reqKey at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at c
    obtain ⟨h0, hk0, hk⟩ := Option.map_eq_some_iff.mp h
    subst hk
    exact ⟨c.1.1.1.1, c.1.1.1.2, c.1.1.2, c.1.2, c.2, compensationOf_some hk0, rfl, rfl, rfl, rfl⟩
  · cases h

theorem reqKey_inj {a b : BeginRequest} {k} (ha : reqKey a = some k) (hb : reqKey b = some k) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := reqKey_parts ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := reqKey_parts hb
  clear ha hb
  cases a; cases b; simp_all

theorem queuedXat {st : State} (same : ((beginOf st.queuedSignals[kx]?).bind reqKey) = reqKey request)
    (keyed : (reqKey request).isSome = true) : st.queuedSignals[kx]? = some (.begin request) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp keyed
  cases hb : beginOf st.queuedSignals[kx]? with
  | none => rw [hb, hk] at same; cases same
  | some q =>
    rw [hb, hk] at same
    rw [beginOf_some hb, reqKey_inj (a := q) (by simpa using same) hk]

theorem queuedX_u : uY.queuedSignals[kx]? = some (.begin request) := queuedXat (by native_decide) (by native_decide)
theorem queuedY_t : tX.queuedSignals[ky]? = some (.compensationReady scope trig ordinal) := by
  have h : readyOf tX.queuedSignals[ky]? = some readyArgs := by native_decide
  exact readyOf_some h

theorem ranX : lift (unitRun Registry.hooks C ex) c1.state = .ok (tX, ()) := after_ok (by native_decide)
theorem ranY : lift (unitRun Registry.hooks C ey) c1.state = .ok (uY, ()) := after_ok (by native_decide)

theorem t_holds : WellFormed C.program tX ∧ Laws.Step.Between tX := K5bG1.Rest.unit_holds queuedX c1_holds.1 c1_holds.2 ranX
theorem u_holds : WellFormed C.program uY ∧ Laws.Step.Between uY := K5bG1.Rest.unit_holds queuedY c1_holds.1 c1_holds.2 ranY

theorem rest_t : Rested C.program tX := K5bG1.Rest.unit_rested unmarked unoffered queuedX c1_holds.1 c1_holds.2 ranX
theorem rest_u : Rested C.program uY := K5bG1.Rest.unit_rested unmarked unoffered queuedY c1_holds.1 c1_holds.2 ranY

theorem endsY : ∀ x b, lift (unitRun Registry.hooks C ey) tX = .ok (x, b) → Rested C.program x := fun _ b ran => by
  cases b; exact K5bG1.Rest.unit_rested unmarked unoffered queuedY_t t_holds.1 t_holds.2 ran
theorem endsX : ∀ x a, lift (unitRun Registry.hooks C ex) uY = .ok (x, a) → Rested C.program x := fun _ a ran => by
  cases a; exact K5bG1.Rest.unit_rested unmarked unoffered queuedX_u u_holds.1 u_holds.2 ran

theorem held_of {K : RunKey} {X : ScopeOccurrenceId} {st : State}
    (least : (st.slots.compensation.holders.getD X ∅).minKey? = some K)
    (runs : (st.slots.compensation.runMap[K]?).any (·.running.contains X) = true) :
    ∀ r', st.slots.compensation.runMap[K]? = some r' → st.slots.compensation.holder? X = some (r'.toRun K) := by
  intro r' h
  rw [h] at runs
  simp only [Option.any_some] at runs
  simp [Compensations.holder?, least, h, Std.ExtTreeMap.contains_iff_mem.mp runs]

/-- The begun handler's state with its record removed, where `XRun` reads its context. -/
abbrev wOf (st : State) : State :=
  (begun request type_ (opened kx st)).1.withoutRecord ⟨request.scope, request.element, .fresh kx 0⟩

/-- **`XRun` at a state**, from `Rested`, its context emptied and finite readings. -/
theorem xrun_of {st : State} (rest : Rested C.program st)
    (absent : (st.occurrenceMap[(⟨request.scope, request.element, .fresh kx 0⟩ : OccurrenceId)]?).isNone = true)
    (emptied : Emptied C.positionLe request.scope (wOf st))
    (idle : (wOf st).idle request.scope = true)
    (least : (st.slots.compensation.holders.getD request.scope ∅).minKey? = some K)
    (runs : (st.slots.compensation.runMap[K]?).any (·.running.contains request.scope) = true)
    (tidy : ((wOf st).leaveScope C.positionLe request.scope).batchSignals.isEmpty = true ∧
      ((wOf st).leaveScope C.positionLe request.scope).writes.isEmpty = true ∧
      ((wOf st).leaveScope C.positionLe request.scope).draft.cancelled.isEmpty = true) :
    XRun C kx request type_ K st := by
  have absent' := Option.isNone_iff_eq_none.mp absent
  have idEq : (begun request type_ (opened kx st)).2.id = ⟨request.scope, request.element, .fresh kx 0⟩ := by
    rw [(begun_stands plain continued (by simp [Opened, opened]) (opened_absent absent')).1]; rfl
  refine ⟨rest, ⟨absent', emptied⟩, begun_lone rest.formed plain continued absent', ?_, held_of least runs, ?_⟩
  · rw [idEq]; exact idle
  · rw [idEq]; exact ⟨List.isEmpty_iff.mp tidy.1, List.isEmpty_iff.mp tidy.2.1, List.isEmpty_iff.mp tidy.2.2⟩

theorem emptied_s : Emptied C.positionLe request.scope (wOf c1.state) where
  cleared := K5bG1.Empty.cleared_of (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide)
  unretained := K5bG1.Empty.unretained_of (by native_decide)
  uncalled := List.isEmpty_iff.mp (by native_decide)
  ownerless := by native_decide

theorem emptied_u : Emptied C.positionLe request.scope (wOf uY) where
  cleared := K5bG1.Empty.cleared_of (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide)
  unretained := K5bG1.Empty.unretained_of (by native_decide)
  uncalled := List.isEmpty_iff.mp (by native_decide)
  ownerless := by native_decide

theorem xs : XRun C kx request type_ K c1.state :=
  xrun_of rest_c1 (by native_decide) emptied_s (by native_decide) (by native_decide) (by native_decide)
    ⟨by native_decide, by native_decide, by native_decide⟩
theorem atU : XRun C kx request type_ K uY :=
  xrun_of rest_u (by native_decide) emptied_u (by native_decide) (by native_decide) (by native_decide)
    ⟨by native_decide, by native_decide, by native_decide⟩

/-! ### Apart: the pair's keys, and the `Placed` chains fresh -/

theorem seg_ext {a b : ScopeOccurrenceId} (h : a.segments = b.segments) : a = b := by
  obtain ⟨sa, pa, oa⟩ := a; obtain ⟨sb, pb, ob⟩ := b
  simp only at h; subst h; subst oa; subst ob; rfl

theorem above_root {x : ScopeOccurrenceId} (h : Above State.root x) : x = State.root :=
  seg_ext (List.suffix_nil.mp h)

theorem above_child {x : ScopeOccurrenceId} {el : ElementId} {i : Issue} (h : Above (State.root.child el i) x) :
    x = State.root.child el i ∨ x = State.root := by
  unfold Above at h
  rw [ScopeOccurrenceId.child_segments] at h
  rcases List.suffix_cons_iff.mp h with same | rest
  · exact .inl (seg_ext (by rw [same, ScopeOccurrenceId.child_segments]))
  · exact .inr (seg_ext (List.suffix_nil.mp rest))

theorem root_not_child {p : ScopeOccurrenceId} {el : ElementId} {i : Issue} : State.root ≠ p.child el i := fun h => by
  have := congrArg ScopeOccurrenceId.segments h
  simp [State.root, ScopeOccurrenceId.ofSegments] at this

theorem placed_of {st : State} {base : ScopeOccurrenceId} {c : Cell}
    (unowned : ∀ x, Above base x → ownerIn st.scopeMap x = none) (h : Placed st base c) :
    (∃ x, Above base x ∧ (c = .scope x ∨ c = .calls x)) ∨ c = .instanceId := by
  cases h with
  | scope a => exact .inl ⟨_, a, .inl rfl⟩
  | owner a e o => have := unowned _ a; simp [ownerIn, e, o] at this
  | home a e o _ _ => have := unowned _ a; simp [ownerIn, e, o] at this
  | instanceId => exact .inr rfl
  | calls a => exact .inl ⟨_, a, .inr rfl⟩

theorem owns_scope {u : UnitKey} {x : ScopeOccurrenceId} (h : Owns u (.scope x)) :
    ∃ (p : ScopeOccurrenceId) (el : ElementId) (i : Issue), x = p.child el i ∧ Of u i := by
  cases h; exact ⟨_, _, _, rfl, ‹_›⟩

theorem leave_scope {X y : ScopeOccurrenceId} {st : State} (l : LeaveCells X st (.scope y)) : y = X := by
  generalize hc : Cell.scope y = c at l
  cases l <;> cases hc <;> rfl

theorem leave_calls {X y : ScopeOccurrenceId} {st : State} (l : LeaveCells X st (.calls y)) : y = X := by
  generalize hc : Cell.calls y = c at l
  cases l <;> cases hc <;> rfl

theorem enter_scope {el : ElementId} {p y : ScopeOccurrenceId} {o : Option OccurrenceId} {st : State}
    (e : EnterWrites el p o st (.scope y)) : y = entered el p st := by
  generalize hc : Cell.scope y = c at e
  cases e <;> cases hc <;> rfl

theorem hX : request.scope = State.root.child ⟨"HX1"⟩ (.fresh (R 0) 0) := by native_decide
theorem hScope : scope = State.root := by native_decide
theorem hHome : home = State.root := by native_decide

theorem unrelated : Unrelated kx ky := by
  refine ⟨fun h => ?_, fun index => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩ <;>
    (have := congrArg UnitKey.root h; simp [kx, ky, R, UnitKey.ofRoot] at this)

theorem notY : ∀ (p : ScopeOccurrenceId) el i, request.scope = p.child el i → ¬ Of ky i := by
  intro p el i same of
  rw [hX] at same
  have := Kernel.Proofs.Concurrency.Equal.child_inj same
  obtain ⟨n, hn⟩ := of
  rw [hn] at this
  have := (Issue.fresh.inj this).1
  have := congrArg UnitKey.root this; simp [ky, R, UnitKey.ofRoot] at this

theorem enteredX : entered handler scope (opened ky c1.state) ≠ request.scope := by
  unfold entered; native_decide

theorem freeY : ownerIn (opened ky c1.state).scopeMap (entered handler scope (opened ky c1.state)) = none := by
  unfold ownerIn entered; native_decide

theorem chainX : ∀ c, Placed ((opened ky c1.state).enterScope handler scope record.snapshot.toList none).1 scope c →
    ¬ Owns kx c ∧ ¬ LeaveCells request.scope (wOf c1.state) c := by
  have unowned : ∀ x, Above scope x →
      ownerIn ((opened ky c1.state).enterScope handler scope record.snapshot.toList none).1.scopeMap x = none := by
    intro x ab; rw [hScope] at ab; rw [above_root ab]; unfold ownerIn; native_decide
  intro c hp
  rcases placed_of unowned hp with ⟨x, ab, rfl | rfl⟩ | rfl
  · rw [hScope] at ab; rw [above_root ab]
    refine ⟨fun o => ?_, fun l => ?_⟩
    · obtain ⟨p, el, i, same, -⟩ := owns_scope o; exact root_not_child same
    · exact root_not_child ((leave_scope l).trans hX)
  · rw [hScope] at ab; rw [above_root ab]
    refine ⟨fun o => (by cases o), fun l => ?_⟩
    exact root_not_child ((leave_calls l).trans hX)
  · exact ⟨fun o => (by cases o), fun l => (by cases l)⟩

theorem chainY : ∀ c, (Placed (opened kx c1.state) request.scope c ∨ Placed (opened kx c1.state) home c ∨
      Placed (begun request type_ (opened kx c1.state)).1 request.scope c) →
      ¬ Owns ky c ∧ ¬ EnterWrites handler scope none (opened ky c1.state) c := by
  have ofX : ∀ x, Above request.scope x → x = request.scope ∨ x = State.root := fun x ab => by
    rw [hX] at ab ⊢; exact above_child ab
  have ofHome : ∀ x, Above home x → x = request.scope ∨ x = State.root := fun x ab => by
    rw [hHome] at ab; exact .inr (above_root ab)
  have u1 : ∀ x, Above request.scope x → ownerIn (opened kx c1.state).scopeMap x = none := fun x ab => by
    rcases ofX x ab with rfl | rfl <;> (unfold ownerIn; native_decide)
  have u2 : ∀ x, Above home x → ownerIn (opened kx c1.state).scopeMap x = none := fun x ab => by
    rcases ofHome x ab with rfl | rfl <;> (unfold ownerIn; native_decide)
  have u3 : ∀ x, Above request.scope x → ownerIn (begun request type_ (opened kx c1.state)).1.scopeMap x = none :=
    fun x ab => by rcases ofX x ab with rfl | rfl <;> (unfold ownerIn; native_decide)
  have cells : ∀ x, (x = request.scope ∨ x = State.root) → ∀ c, (c = .scope x ∨ c = .calls x) →
      ¬ Owns ky c ∧ ¬ EnterWrites handler scope none (opened ky c1.state) c := by
    intro x hx c hc
    rcases hc with rfl | rfl
    · refine ⟨fun o => ?_, fun e => ?_⟩
      · obtain ⟨p, el, i, same, of⟩ := owns_scope o
        rcases hx with rfl | rfl
        · exact notY p el i same of
        · exact root_not_child same
      · have same := enter_scope e
        rcases hx with rfl | rfl
        · exact enteredX same.symm
        · exact root_not_child same
    · exact ⟨fun o => (by cases o), fun e => (by cases e)⟩
  intro c hp
  rcases hp with hp | hp | hp
  · rcases placed_of u1 hp with ⟨x, ab, hc⟩ | rfl
    · exact cells x (ofX x ab) c hc
    · exact ⟨fun o => (by cases o), fun e => (by cases e)⟩
  · rcases placed_of u2 hp with ⟨x, ab, hc⟩ | rfl
    · exact cells x (ofHome x ab) c hc
    · exact ⟨fun o => (by cases o), fun e => (by cases e)⟩
  · rcases placed_of u3 hp with ⟨x, ab, hc⟩ | rfl
    · exact cells x (ofX x ab) c hc
    · exact ⟨fun o => (by cases o), fun e => (by cases e)⟩

theorem footprints :
    (∀ c, (xFoot C kx request home type_ c1.state).writes c → c ≠ .running → ¬ K5bStateSquare.Shared.Shared K c →
      ¬ (plainFoot ky handler scope record c1.state).reads c ∧ (¬ c.Scan → ¬ (plainFoot ky handler scope record c1.state).writes c)) ∧
    (∀ c, (plainFoot ky handler scope record c1.state).writes c → c ≠ .running → ¬ K5bStateSquare.Shared.Shared K c →
      ¬ (xFoot C kx request home type_ c1.state).reads c) :=
  K5bStateSquare.Pair.footprints_apart unrelated plain continued xs.holds notY enteredX freeY chainX chainY

end K5bG1.Reach

namespace K5bG1.Apply

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal K5bStateSquare.Graph K5bG1.Opening K5bG1.Witness
open K5bStateSquare.Shared K5bStateSquare.ReadyUnit K5bStateSquare.HandlerUnit K5bStateSquare.Pair

open K5bG1.Apply0 K5bG1.Reach

theorem freshX : c1.state.transitions.contains kx = false := by native_decide
theorem standsX : c1.state.stands request.scope = true := by native_decide
theorem freshY : c1.state.transitions.contains ky = false := by native_decide
theorem standsY : c1.state.stands scope = true := by native_decide
theorem found : runOf K c1.state = some r := (Option.some_get _).symm

theorem qX : XQ C K request.scope r where
  quiet := by unfold K5bStateSquare.RunSquare.Quiet; native_decide
  live := .inl (by native_decide)
  progress := by native_decide
  going := by native_decide

theorem qY : ReadyQ C K ordinal cJ record r where
  joined := (Option.some_get _).symm
  pending := (Option.some_get _).symm
  readied := by native_decide
  unblocked := by native_decide

theorem apartXY : request.scope ≠ contextOf ky handler scope := fun h => contexts h.symm
theorem freshRun : contextOf ky handler scope ∉ (r.toRun K).running := by
  rw [← Std.ExtTreeMap.contains_iff_mem]; native_decide
theorem keyed : ∀ (k : Issue) (v : Compensable), (r.toRun K).pending[k]? = some v → v.completion = k := by
  have all : (r.toRun K).pending.toList.all (fun (k, v) => v.completion == k) = true := by native_decide
  intro k v found
  have mem := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  simpa using List.all_eq_true.mp all _ mem

/-- **G1: the state square at the reached B8 pair.** -/
theorem g1_square : StateSquare ctx c1 := by
  refine stateSquare_of_units (ctx := ctx) (by simpa [body, Step.settleCtx] using schedule) sx sy fun t u ranX' ranY' => ?_
  have tt : t = tX := by rw [ranX] at ranX'; cases ranX'; rfl
  have uu : u = uY := by rw [ranY] at ranY'; cases ranY'; rfl
  subst tt uu
  exact handler_ready_commute unmarked unoffered silent schedule unseededX unseededY absorbs plain continued typed
    (Step.batchOf kx) (Step.batchOf ky) handled activity unstood childless contexts xs freshX standsX freshY standsY found qX qY
    (xq_ready apartXY freshRun qY.pending keyed qX) (readyq_x qY) rest_t atU endsY endsX ranX ranY footprints.1 footprints.2

end K5bG1.Apply

/-! ## G1: both real orders at the reached pair, and the controls

`g1_applied` runs both orders through the closure graph's real unit steps (`run`, which is `Step.runEnabled` with the
registered hooks) from `c1`, the state `Step.step`'s real opening and the first ready unit reach, and concludes from
`g1_square` that they end in literally equal states, hence equal journals and intents (as lists, so as multisets). -/

namespace K5bG1.Applied

open Kernel Kernel.Step K5bStateSquare.Graph K5bG1.Opening K5bG1.Witness K5bG1.Apply0 K5bG1.Reach K5bG1.Apply
open Kernel.Proofs.Concurrency.Equal K5bStateSquare.HandlerUnit

theorem okA : (run Registry.hooks ctx (sigAct c1 kx) c1).isSome = true := by native_decide
def a : Cl := (run Registry.hooks ctx (sigAct c1 kx) c1).get okA
theorem okA' : (run Registry.hooks ctx (sigAct c1 ky) a).isSome = true := by native_decide
def a' : Cl := (run Registry.hooks ctx (sigAct c1 ky) a).get okA'
theorem okB : (run Registry.hooks ctx (sigAct c1 ky) c1).isSome = true := by native_decide
def b : Cl := (run Registry.hooks ctx (sigAct c1 ky) c1).get okB
theorem okB' : (run Registry.hooks ctx (sigAct c1 kx) b).isSome = true := by native_decide
def b' : Cl := (run Registry.hooks ctx (sigAct c1 kx) b).get okB'

/-- **G1 applied**: from the reached state, X then Y and Y then X both run and commit literally equal states, journals and
intents. -/
theorem g1_applied :
    run Registry.hooks ctx (sigAct c1 kx) c1 = some a ∧ run Registry.hooks ctx (sigAct c1 ky) a = some a' ∧
    run Registry.hooks ctx (sigAct c1 ky) c1 = some b ∧ run Registry.hooks ctx (sigAct c1 kx) b = some b' ∧
    a'.state = b'.state ∧ a'.state.journal.Perm b'.state.journal ∧ a'.state.intents.Perm b'.state.intents := by
  have hA := (Option.some_get okA).symm
  have hA' := (Option.some_get okA').symm
  have hB := (Option.some_get okB).symm
  have hB' := (Option.some_get okB').symm
  have same := g1_square a a' b b' hA hA' hB hB'
  exact ⟨hA, hA', hB, hB', same, same ▸ List.Perm.refl _, same ▸ List.Perm.refl _⟩

/-- The fingerprint the controls compare: sizes no renaming changes. -/
def fp (st : State) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (st.journal.length, st.intents.length, st.scopeMap.size, st.occurrenceMap.size, st.slots.compensation.runMap.size,
    st.slots.compensation.retained.size)

/-- Reversed-order control: the two orders' first steps end in different states, so the square's equality is not that
of two runs that did nothing apart. -/
theorem reversed_differs : a.state ≠ b.state := fun same => by
  have := congrArg fp same
  revert this; native_decide

/-- Wrong-pair control, state: one micro-step earlier, at `c0`, X is not queued, so `sx` fails and no square forms. -/
theorem wrong_state : ∀ e, sigAct c0 kx ≠ .unit e := fun e same => by
  have : (match sigAct c0 kx with | .read => true | _ => false) = true := by native_decide
  rw [same] at this; cases this

/-- Wrong-pair control, roles: Y's queued signal is no begin, so the X role's premises (`queuedX`) fail with the pair
swapped. -/
theorem swapped_roles : ∀ r, c1.state.queuedSignals[ky]? ≠ some (.begin r) := fun r same => by
  have : (match c1.state.queuedSignals[ky]? with | some (.begin _) => true | _ => false) = false := by native_decide
  rw [same] at this; cases this

/-- Mutated premise, context: leaving the root instead of X is no identity, so `XHolds.emptied` fails there. -/
theorem emptied_root_fails : ¬ Emptied C.positionLe State.root (wOf c1.state) := fun e => by
  have := congrArg (fun st => st.scopeMap.size) e.cleared
  revert this; native_decide

/-- Mutated premise, chain base: with X itself as the base, X's own scope cell is placed and left, so the chain
freshness premise fails. -/
theorem chain_base_fails : ¬ ∀ c, Placed (wOf c1.state) request.scope c →
    ¬ Owns kx c ∧ ¬ LeaveCells request.scope (wOf c1.state) c := fun chain =>
  (chain _ (.scope (List.suffix_refl _))).2 .scope

end K5bG1.Applied

/-! ## G1: axioms -/

#print axioms K5bG1.Applied.g1_applied
#print axioms K5bG1.Apply.g1_square
#print axioms K5bG1.Empty.cleared_of
#print axioms K5bG1.Rest.conclude_running
#print axioms K5bG1.Reach.step_real
#print axioms K5bG1.Applied.reversed_differs
#print axioms K5bG1.Applied.wrong_state
#print axioms K5bG1.Applied.swapped_roles
#print axioms K5bG1.Applied.emptied_root_fails
#print axioms K5bG1.Applied.chain_base_fails
