module

public import Kernel.Laws.Step.Waiting
public import Kernel.Proofs.Concurrency.EqualComposed
import all Kernel.Step.Order

/-! Scratch (K5b hubs calibration, task 4): `RootAlone` preservation for one ordinary unit kind, the `write` unit, from
its hooks' obligations (`Laws.Step.WaitingHooks`, the same premises `Laws.Step.writeUnit_waits` reads). A `write` unit
runs from the queue, so a root queued before would be alone and so be the `write` itself; every key the unit adds is a
signal unit of its own, never a root. So the unit leaves no root at all. -/

@[expose] public section

namespace K5bHubs.RootWrite

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- A signal unit's key is no group root: its last step is a signal's place. -/
theorem signalUnit_unrooted (unit : UnitKey) (index : Nat) : groupRoot (unit.signalUnit index) = false := by
  unfold groupRoot
  rw [UnitKey.signalUnit, UnitKey.push_path]

/-- What a `write` unit leaves in the queue: what stood there but its own key, and signal units of its own. -/
theorem writeUnit_keys {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx} {key batch key' : UnitKey}
    {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer} {s after : State} (quiet : Quiet s)
    (ran : runEnabled hooks ctx (.signal key (.write scope writes writer) batch) s = .ok (key', after)) :
    ∀ k' signal, after.queuedSignals[k']? = some signal →
      (k' ≠ key ∧ s.queuedSignals[k']? = some signal) ∨ ∃ i, k' = key.signalUnit i := by
  obtain ⟨same, stepped⟩ := runEnabled_signal ran
  subst key'
  obtain ⟨-, -, steps⟩ := microStep_ok stepped
  obtain ⟨next, absorbed, body, steps⟩ := steps
  obtain ⟨absorbs, concluded⟩ := steps
  rw [dispatchSignal_eq] at body
  obtain ⟨-, -, run⟩ := perform_ok body
  rw [writeWork_run] at run
  obtain ⟨frame, batched⟩ := obligations.writeOutputs _ _ _ _ _ _ run
  have none_ : next.batchSignals.drop ({ s with queuedSignals := s.queuedSignals.erase key } : State).batchSignals.length = [] := by
    rw [batched]; exact List.drop_length
  rw [absorb_quiet none_] at absorbs
  cases absorbs
  obtain ⟨notified, written, grouped, steps⟩ := conclude_ok concluded
  obtain ⟨folded, ⟨offered, wrote, released⟩, groups, made⟩ := steps
  have clean : next.draft.cancelled = [] := frame.cancelled.trans quiet.1
  obtain ⟨cancelled, folded, ended⟩ := folded.parts
  rw [clean, List.foldlM_nil] at folded
  cases folded
  obtain ⟨heard, heardBatch⟩ : WaitFrame next notified ∧ notified.batchSignals = next.batchSignals := by
    rcases processEnd_ok ended with rfl | ⟨_, ran⟩
    · exact ⟨WaitFrame.refl _, rfl⟩
    · exact obligations.processListen _ _ _ _ ran
  obtain ⟨notice, fires, appended, onlyFires⟩ := obligations.written _ _ _ _ wrote
  subst made
  have shape := released.trans (queueReleases_eq _ _ _)
  have batch : written.batchSignals = fires ++ (releases ctx notified.writes offered).map (.release ·.id) := by
    rw [shape, appended, heardBatch, batched]; simp [quiet.2]
  have woken : ∀ signal ∈ written.batchSignals,
      (∃ item fired, signal = .fire item fired) ∨ ∃ occurrence, signal = .release occurrence := by
    intro signal inside
    rw [batch, List.mem_append] at inside
    rcases inside with fired | queued
    · exact .inl (onlyFires _ fired)
    · obtain ⟨occurrence, _, rfl⟩ := List.mem_map.mp queued
      exact .inr ⟨_, rfl⟩
  have queue : written.queuedSignals = s.queuedSignals.erase key := by rw [shape, notice.queued, heard.queued, frame.queued]
  have ungrouped : ∀ x ∈ written.batchSignals.zipIdx, grouped x.2 = none := by
    intro x member
    cases group : grouped x.2 with
    | none => rfl
    | some root =>
      have at_ : written.batchSignals[x.2]? = some x.1 := List.mem_zipIdx_iff_getElem?.mp member
      rcases woken _ (List.mem_of_getElem? at_) with ⟨item, fired, isWoken⟩ | ⟨occurrence, isWoken⟩ <;>
      rcases groups.1 x.2 root group with ⟨⟨_, _, ⟨_, _, completes⟩⟩, -⟩ | ⟨_, _, _, ⟨readies, -⟩⟩
      · rw [at_, isWoken] at completes; cases completes
      · rw [at_, isWoken] at readies; cases readies
      · rw [at_, isWoken] at completes; cases completes
      · rw [at_, isWoken] at readies; cases readies
  intro k' signal found
  simp only [queueBatch_grouped_eq] at found
  rcases fold_insert_found (f := batchKey key grouped) (fun _ _ => rfl) _ _ found with old | ⟨x, member, keyed, -⟩
  · rw [queue, Std.ExtTreeMap.getElem?_erase] at old
    split at old
    · cases old
    · rename_i apart
      exact .inl ⟨fun same => apart (by rw [same]; exact Std.ReflCmp.compare_self), old⟩
  · rw [batchKey_none (ungrouped x member)] at keyed
    exact .inr ⟨_, keyed.symm⟩

/-- **A `write` unit keeps `RootAlone`**: it ran from the queue, so a root standing before was alone and so was the
`write` itself, which no root is; it leaves none. -/
theorem writeUnit_alone {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx} {key batch key' : UnitKey}
    {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer} {s after : State} (quiet : Quiet s)
    (alone : Proofs.Concurrency.Equal.RootAlone s) (queued : s.queuedSignals[key]? = some (.write scope writes writer))
    (ran : runEnabled hooks ctx (.signal key (.write scope writes writer) batch) s = .ok (key', after)) :
    Proofs.Concurrency.Equal.RootAlone after := by
  have keys := writeUnit_keys obligations quiet ran
  intro k signal found root
  rcases keys k signal found with ⟨apart, old⟩ | ⟨i, rfl⟩
  · exact absurd (alone k signal old root key _ queued) (Ne.symm apart)
  · rw [signalUnit_unrooted] at root; cases root

end K5bHubs.RootWrite
