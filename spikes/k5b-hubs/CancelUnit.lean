module

public import Kernel.Laws.Step.Waiting
public import Kernel.Proofs.Concurrency.EqualComposed
import all Kernel.State.Removal
import all Kernel.Step.Order
import all Kernel.Step

/-! Scratch (K5b hubs calibration, task 4): `RootAlone` preservation for a second ordinary unit kind, the `.cancel`
signal unit, whose body is a State writer (`State.cancelOccurrence`) and whose conclusion runs the `cancelled` hooks of
what it cancelled. Premises: the hooks' obligations `Laws.Step.WaitingHooks` and one more on `Hooks.cancelled`,
`CancelledUnrooted`, which no record states today. -/

@[expose] public section

namespace K5bHubs.CancelUnit

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- A signal no group root keys: neither a completion nor a compensation readiness. -/
def Unrooted (signal : Signal) : Prop :=
  (∀ o leave writes rule, signal ≠ .complete o leave writes rule) ∧ ∀ scope trigger ordinal, signal ≠ .compensationReady scope trigger ordinal

/-- The obligation of `Hooks.cancelled` the unit needs: it keeps the queue and appends only signals no root keys. -/
def CancelledUnrooted (hooks : Hooks) : Prop :=
  ∀ ctx occurrence state after, hooks.cancelled ctx occurrence state = .ok after →
    after.queuedSignals = state.queuedSignals ∧ ∃ added, after.batchSignals = state.batchSignals ++ added ∧ ∀ signal ∈ added, Unrooted signal

theorem fold_field {α β : Type} (g : State → β) (f : State → α → State) (keeps : ∀ s a, g (f s a) = g s) :
    ∀ (l : List α) (s : State), g (l.foldl f s) = g s := by
  intro l
  induction l with
  | nil => intro s; rfl
  | cons a rest ih => intro s; rw [List.foldl_cons, ih, keeps]

theorem leaveScope_queues {le : Issue → Issue → Bool} (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).queuedSignals = s.queuedSignals ∧ (s.leaveScope le scope).batchSignals = s.batchSignals := by
  refine ⟨?_, leaveScope_signals s scope⟩
  rw [(leaveScope_eq s scope).1]
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope []
  rw [made]

/-- Cancelling an occurrence queues and drops no signal. -/
theorem cancelOccurrence_queues {le : Issue → Issue → Bool} (s : State) (id : OccurrenceId) :
    (s.cancelOccurrence le id).queuedSignals = s.queuedSignals ∧ (s.cancelOccurrence le id).batchSignals = s.batchSignals := by
  unfold State.cancelOccurrence
  split
  · exact ⟨rfl, rfl⟩
  · simp only [State.recordCancelled, State.removeOccurrence, State.withdrawOccurrence]
    refine ⟨?_, ?_⟩
    · rw [fold_field (·.queuedSignals) (fun state (scope : ScopeOccurrence) => state.leaveScope le scope.id)
        (fun t sc => (leaveScope_queues t sc.id).1)]
      simp only [State.withoutRecord]
      rw [fold_field (·.queuedSignals) (fun state (scope : ScopeOccurrence) => state.withdrawInside scope.id) (fun t sc => rfl)]
      rfl
    · rw [fold_field (·.batchSignals) (fun state (scope : ScopeOccurrence) => state.leaveScope le scope.id)
        (fun t sc => (leaveScope_queues t sc.id).2)]
      simp only [State.withoutRecord]
      rw [fold_field (·.batchSignals) (fun state (scope : ScopeOccurrence) => state.withdrawInside scope.id) (fun t sc => rfl)]
      rfl

/-- A fold of `Hooks.cancelled` keeps the queue and appends only unrooted signals. -/
theorem cancelled_fold_unrooted {hooks : Hooks} (obligation : CancelledUnrooted hooks) {ctx : Ctx} :
    ∀ (occurrences : List Occurrence) (state after : State),
      occurrences.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) state = .ok after →
      after.queuedSignals = state.queuedSignals ∧ ∃ added, after.batchSignals = state.batchSignals ++ added ∧
        ∀ signal ∈ added, Unrooted signal := by
  intro occurrences
  induction occurrences with
  | nil => intro state after ran; cases ran; exact ⟨rfl, [], by simp, by simp⟩
  | cons first rest ih =>
    intro state after ran
    simp only [List.foldlM_cons] at ran
    obtain ⟨mid, stepped, ran⟩ := bind_ok ran
    obtain ⟨q₁, added₁, b₁, u₁⟩ := obligation _ _ _ _ stepped
    obtain ⟨q₂, added₂, b₂, u₂⟩ := ih mid after ran
    refine ⟨q₂.trans q₁, added₁ ++ added₂, by rw [b₂, b₁, List.append_assoc], fun signal inside => ?_⟩
    rcases List.mem_append.mp inside with one | two
    · exact u₁ _ one
    · exact u₂ _ two

/-- A signal unit's key is no group root. -/
theorem signalUnit_unrooted (unit : UnitKey) (index : Nat) : groupRoot (unit.signalUnit index) = false := by
  unfold groupRoot
  rw [UnitKey.signalUnit, UnitKey.push_path]

/-- **A `.cancel` unit keeps `RootAlone`**, from `WaitingHooks` and `CancelledUnrooted`. -/
theorem cancelUnit_alone {hooks : Hooks} (obligations : WaitingHooks hooks) (cancelled : CancelledUnrooted hooks) {ctx : Ctx}
    {key batch key' : UnitKey} {id : OccurrenceId} {s after : State} (quiet : Quiet s)
    (alone : Proofs.Concurrency.Equal.RootAlone s) (queued : s.queuedSignals[key]? = some (.cancel id))
    (ran : runEnabled hooks ctx (.signal key (.cancel id) batch) s = .ok (key', after)) :
    Proofs.Concurrency.Equal.RootAlone after := by
  obtain ⟨same, stepped⟩ := runEnabled_signal ran
  subst key'
  obtain ⟨-, -, steps⟩ := microStep_ok stepped
  obtain ⟨next, absorbed, body, steps⟩ := steps
  obtain ⟨absorbs, concluded⟩ := steps
  rw [dispatchSignal_eq] at body
  obtain ⟨-, -, run⟩ := perform_ok body
  simp only [signalWork, Except.ok.injEq] at run
  have bodyQueued : next.queuedSignals = s.queuedSignals.erase key := by
    rw [← run]; exact (cancelOccurrence_queues _ id).1
  have bodyBatch : next.batchSignals = s.batchSignals := by
    rw [← run]; exact (cancelOccurrence_queues _ id).2
  have none_ : next.batchSignals.drop ({ s with queuedSignals := s.queuedSignals.erase key } : State).batchSignals.length = [] := by
    rw [bodyBatch]; exact List.drop_length
  rw [absorb_quiet none_] at absorbs
  cases absorbs
  obtain ⟨notified, written, grouped, steps⟩ := conclude_ok concluded
  obtain ⟨folded, ⟨offered, wrote, released⟩, groups, made⟩ := steps
  obtain ⟨cancelledState, folded, ended⟩ := folded.parts
  obtain ⟨foldQueued, added, foldBatch, foldUnrooted⟩ := cancelled_fold_unrooted cancelled _ _ _ folded
  obtain ⟨heard, heardBatch⟩ : WaitFrame cancelledState notified ∧ notified.batchSignals = cancelledState.batchSignals := by
    rcases processEnd_ok ended with rfl | ⟨_, ran⟩
    · exact ⟨WaitFrame.refl _, rfl⟩
    · exact obligations.processListen _ _ _ _ ran
  obtain ⟨notice, fires, appended, onlyFires⟩ := obligations.written _ _ _ _ wrote
  subst made
  have shape := released.trans (queueReleases_eq _ _ _)
  have batchEq : written.batchSignals = added ++ fires ++ (releases ctx notified.writes offered).map (.release ·.id) := by
    rw [shape, appended, heardBatch, foldBatch, bodyBatch]; simp [quiet.2]
  have unrooted : ∀ signal ∈ written.batchSignals, Unrooted signal := by
    intro signal inside
    rw [batchEq, List.mem_append, List.mem_append] at inside
    rcases inside with (one | fired) | queued'
    · exact foldUnrooted _ one
    · obtain ⟨item, fired', rfl⟩ := onlyFires _ fired
      exact ⟨fun _ _ _ _ same => (by cases same), fun _ _ _ same => (by cases same)⟩
    · obtain ⟨occurrence, _, rfl⟩ := List.mem_map.mp queued'
      exact ⟨fun _ _ _ _ same => (by cases same), fun _ _ _ same => (by cases same)⟩
  have queue : written.queuedSignals = s.queuedSignals.erase key := by
    rw [shape, notice.queued, heard.queued, foldQueued, bodyQueued]
  have ungrouped : ∀ x ∈ written.batchSignals.zipIdx, grouped x.2 = none := by
    intro x member
    cases group : grouped x.2 with
    | none => rfl
    | some root =>
      have at_ : written.batchSignals[x.2]? = some x.1 := List.mem_zipIdx_iff_getElem?.mp member
      have free := unrooted _ (List.mem_of_getElem? at_)
      rcases groups.1 x.2 root group with ⟨⟨_, _, ⟨_, _, completes⟩⟩, -⟩ | ⟨_, _, _, ⟨readies, -⟩⟩
      · rw [at_] at completes; exact absurd (Option.some.inj completes) (free.1 _ _ _ _)
      · rw [at_] at readies; exact absurd (Option.some.inj readies) (free.2 _ _ _)
  intro k signal found root
  simp only [queueBatch_grouped_eq] at found
  rcases fold_insert_found (f := batchKey key grouped) (fun _ _ => rfl) _ _ found with old | ⟨x, member, keyed, -⟩
  · rw [queue, Std.ExtTreeMap.getElem?_erase] at old
    split at old
    · cases old
    · rename_i apart
      have isKey := alone k signal old root key _ queued
      exact absurd (by rw [isKey]; exact Std.ReflCmp.compare_self) apart
  · rw [batchKey_none (ungrouped x member)] at keyed
    rw [← keyed, signalUnit_unrooted] at root; cases root

end K5bHubs.CancelUnit
