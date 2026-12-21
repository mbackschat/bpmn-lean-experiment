import Lean
import Kernel.Proofs.Concurrency
import Kernel.Laws.Work.Waits
import Kernel.Laws.Listeners
import Kernel.Laws.Data
import Kernel.Laws.Registry
import Kernel.Laws.Subscriptions
import Kernel.Laws.Propagation
import Kernel.Feature.Work
import Kernel.Laws.Step.Bodied
import Kernel.Run

/-! # Spike (K5b gate 2c): two non-write kinds' (E) at the micro-step, `cancel` and `raise`, and `WaitingHooks Registry.hooks`

M16's `Establishing` per unit kind, mirroring `Laws.Step.writeUnit_waits`/`writeUnit_establishes`.

**`cancel`**, the calibration unit for "every other unit queues none and begins no occurrence a queued completion
names", establishes (E) vacuously (`cancelUnit_establishes`). What it needs beyond `WaitingHooks` is two named premises:

- `CancelFrame`: `State.cancelOccurrence` keeps the queue and the running batch and adds no occurrence. Proved
  (`cancelFrame`) from the removal laws the base has, a one-time `State.Removal` law.
- `CancelledFrame`: `Hooks.cancelled`, which a cancellation calls on every begun occurrence it removed, keeps the queue
  and the batch and adds no occurrence. `WaitingHooks.cancelled` gives only `draft.cancelled`, enough for a `write`
  unit, which removes nothing. Proved for the registered hooks (`registered_cancelledFrame`) from
  `Laws.Listeners.cancelledEnds_keeps`; a landing states it as a stronger `WaitingHooks.cancelled` (the shape
  `processListen` has), a field the record already carries.

**`WaitingHooks Registry.hooks`**, which K5b discharges per field and the base does not yet hold, is discharged
(`registered_waitingHooks`), so the base's `write` kind holds for the registered hooks (`registered_writeUnit_establishes`)
and so does `cancel` (`registered_cancelUnit_establishes`).

**`raise`**, the riskiest kind and the one unit the monitor saw queue a waiting Task's completion (`eff-err`). The state
the unit hands the raise hook is a definition (`unitStart`: the signal dequeued, the unit the issuer), and the branch
`Propagation.raise` takes there is a function of it (`raiseBranch`, checked against the body by `raise_selected`). On
the `fires` branch (the host's own boundary catches, not `asyncBefore`) the body keeps the frame and appends the host's
raised completion and the boundary's occurrence (`raise_fires_hostCaught`), and the unit establishes (E) outright
(`registered_raiseUnit_fires`) under four closure-level premises: a quiet start, the raise alone in the queue, the host
holding its item, and `RunsBodied` at the state the unit leaves (T84's premise 2, through `Laws.Step.waiting_unkeyed`).
`registered_raiseUnit_establishes` concludes (E) or that the run's own branch at that state was `stands` or `searches`;
`registered_raiseUnit_stands` and `registered_raiseUnit_searches` give what the run did there, (E) on both still open.
`raise_hostCaught` and `registered_raise_hostCaught` (gate 2c) classify a raise at any state, their alternatives not
pinned to a run; the registered unit theorems no longer use them. `K5bInd3.EffErr` applies `registered_raiseUnit_fires`
on the reachable `eff-err` pair with every premise read off the actual state (C9), with controls.

Run from the repository root: `./scripts/lake.sh env lean spikes/k5b-induction3/EstablishKinds.lean`. -/

namespace K5bInd3

open Kernel Kernel.Step Kernel.Laws Kernel.Laws.Step Kernel.Laws.State


/-- The queue frame of a cancellation's state operation (`cancelFrame`). -/
def CancelFrame : Prop :=
  ∀ (le : Issue → Issue → Bool) (s : State) (id : OccurrenceId),
    (s.cancelOccurrence le id).queuedSignals = s.queuedSignals ∧
      (s.cancelOccurrence le id).batchSignals = s.batchSignals ∧
      ∀ o ∈ (s.cancelOccurrence le id).occurrences, o ∈ s.occurrences

theorem removeOccurrence_signalsKept (s : State) (le : Issue → Issue → Bool) (id : OccurrenceId) :
    (s.removeOccurrence le id).queuedSignals = s.queuedSignals ∧ (s.removeOccurrence le id).batchSignals = s.batchSignals ∧
      ∀ o ∈ (s.removeOccurrence le id).occurrences, o ∈ s.occurrences := by
  rw [removeOccurrence_def]
  have base : (State.withoutRecord s id).queuedSignals = s.queuedSignals ∧
      (State.withoutRecord s id).batchSignals = s.batchSignals ∧
      ∀ o ∈ (State.withoutRecord s id).occurrences, o ∈ s.occurrences :=
    ⟨rfl, rfl, fun _ member => (withoutRecord_occurrences_sublist s id).subset member⟩
  generalize ((s.ownedBy id).mergeSort _) = scopes
  generalize State.withoutRecord s id = t at base
  induction scopes generalizing t with
  | nil => exact base
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    exact ih _ ⟨base.1, (leaveScope_signals t entry.id).trans base.2.1,
      fun o member => base.2.2 o ((leaveScope_occurrences t entry.id).subset member)⟩

theorem withdrawOccurrence_signalsKept (s : State) (id : OccurrenceId) :
    (s.withdrawOccurrence id).queuedSignals = s.queuedSignals ∧ (s.withdrawOccurrence id).batchSignals = s.batchSignals := by
  have kept := withdrawAll_kept (s.ownedBy id) ((s.closeOwnItems id).disarm id)
  rw [withdrawOccurrence_def, kept.queuedSignals, kept.batchSignals, disarm_def, closeOwnItems_def]
  exact ⟨rfl, rfl⟩

/-- `CancelFrame` holds: a one-time State law from the removal laws the base already has. -/
theorem cancelFrame : CancelFrame := by
  intro le s id
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact ⟨rfl, rfl, fun _ member => member⟩
  | some occurrence =>
    obtain ⟨ended, cancelled, eq⟩ := cancelOccurrence_some (le := le) found
    rw [eq]
    obtain ⟨rq, rb, ro⟩ := removeOccurrence_signalsKept (s.withdrawOccurrence id) le id
    obtain ⟨wq, wb⟩ := withdrawOccurrence_signalsKept s id
    exact ⟨rq.trans wq, rb.trans wb, fun o member => (withdrawOccurrence_kept s id).1 o (ro o member)⟩

/-- What `Hooks.cancelled` has to keep beyond `WaitingHooks.cancelled` (`registered_cancelledFrame`). -/
def CancelledFrame (hooks : Hooks) : Prop :=
  ∀ ctx occurrence state after, hooks.cancelled ctx occurrence state = .ok after →
    after.queuedSignals = state.queuedSignals ∧ after.batchSignals = state.batchSignals ∧
      ∀ o ∈ after.occurrences, o ∈ state.occurrences

/-- What a cancelled occurrence's end listeners keep: the queue, the batch, the occurrences and the draft's
cancellations. -/
def NoticeFrame (before after : State) : Prop :=
  after.queuedSignals = before.queuedSignals ∧ after.batchSignals = before.batchSignals ∧
    after.occurrenceMap = before.occurrenceMap ∧ after.draft.cancelled = before.draft.cancelled ∧
      after.openItems = before.openItems

theorem noticeFrames : Laws.Listeners.Frames NoticeFrame where
  refl _ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  trans one two := ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1, two.2.2.2.1.trans one.2.2.2.1,
    two.2.2.2.2.trans one.2.2.2.2⟩
  occurrences same _ member := occurrences_of_map same.2.2.1.symm member

/-- A listener's variable operations, applied by the registered Data writer, keep the notice frame. -/
theorem applyOps_notice {α : Type} {held : α → String → Option Value → Option α} {ctx : Ctx}
    {start : ScopeOccurrenceId} {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource}
    {operations : List VariableOp} {carried : α} {state : State} {result : α × State}
    (ran : Feature.Data.applyOps held ctx start own source operations carried state = .ok result) :
    NoticeFrame state result.2 :=
  Laws.Data.applyOps_induction (NoticeFrame state)
    (fun s _ _ _ _ kept _ wrote => Laws.Data.writeOutputs_induction (NoticeFrame state)
      (fun t offered target name value same => by
        rcases setVariableAs_cases t offered target name value with eq | eq <;> rw [eq] <;> exact same)
      (fun t facts same => by rw [recordWrites_eq]; exact same)
      (fun t target name same => by rw [holdTransient_eq]; exact same) kept wrote)
    (fun s name owner kept => by
      unfold Feature.Data.removeAt
      split
      · split <;> exact kept
      · exact kept)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ran

/-- The registered end listeners of a cancelled occurrence keep the notice frame. -/
theorem registered_cancelled_notice {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Registry.hooks.cancelled ctx occurrence state = .ok after) : NoticeFrame state after := by
  rw [Laws.Registry.hooks_cancelled] at ran
  exact (Laws.Listeners.cancelledEnds_keeps (inv := fun _ => True) noticeFrames
    (fun _ _ _ _ _ _ _ _ _ wrote => by
      rw [Laws.Registry.listenersHooks_apply] at wrote
      exact ⟨trivial, applyOps_notice wrote⟩)
    (fun _ chain _ => by rw [rewriteFrames_eq]; exact ⟨trivial, rfl, rfl, rfl, rfl, rfl⟩) trivial ran).2

/-- `WaitingHooks.cancelled` for the registered hooks. -/
theorem registered_waiting_cancelled {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Registry.hooks.cancelled ctx occurrence state = .ok after) : after.draft.cancelled = state.draft.cancelled :=
  (registered_cancelled_notice ran).2.2.2.1

/-- A notice frame is a wait frame that keeps the batch. -/
theorem NoticeFrame.waits {before after : State} (frame : NoticeFrame before after) :
    WaitFrame before after ∧ after.batchSignals = before.batchSignals :=
  ⟨⟨fun _ held => by unfold HoldsItem; rw [frame.2.2.2.2]; exact held, fun _ member => occurrences_of_map frame.2.2.1 member,
    frame.1, frame.2.2.2.1⟩, frame.2.1⟩

/-- `WaitingHooks.processListen` for the registered hooks. -/
theorem registered_waiting_processListen {ctx : Ctx} {event : ListenerEvent} {state after : State}
    (ran : Registry.hooks.processListen ctx event State.root state = .ok after) :
    WaitFrame state after ∧ after.batchSignals = state.batchSignals := by
  rw [Laws.Registry.hooks_processListen] at ran
  exact (Laws.Listeners.processListen_keeps (inv := fun _ => True) noticeFrames
    (fun _ _ _ _ _ _ _ _ wrote => by
      rw [Laws.Registry.listenersHooks_apply] at wrote
      exact ⟨trivial, applyOps_notice wrote⟩) trivial ran).2.waits

/-- **`CancelledFrame` for the registered hooks**: `Listeners.cancelledEnds` keeps the queue, the batch and the
occurrences, from `Laws.Listeners.cancelledEnds_keeps`. -/
theorem registered_cancelledFrame : CancelledFrame Registry.hooks := fun _ _ _ _ ran =>
  have ⟨q, b, m, _⟩ := registered_cancelled_notice ran
  ⟨q, b, fun _ member => occurrences_of_map m member⟩

/-- The notices of a removal's cancellations keep what `CancelledFrame` keeps, one by one. -/
theorem cancelled_fold_frame {hooks : Hooks} (frame : CancelledFrame hooks) {ctx : Ctx} :
    ∀ (list : List Occurrence) (state after : State),
      list.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) state = .ok after →
      after.queuedSignals = state.queuedSignals ∧ after.batchSignals = state.batchSignals ∧
        ∀ o ∈ after.occurrences, o ∈ state.occurrences
  | [], state, after, ran => by cases ran; exact ⟨rfl, rfl, fun _ inside => inside⟩
  | occurrence :: rest, state, after, ran => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨middle, first, ran⟩ := bind_ok ran
    obtain ⟨q1, b1, o1⟩ := frame _ _ _ _ first
    obtain ⟨q2, b2, o2⟩ := cancelled_fold_frame frame rest middle after ran
    exact ⟨q2.trans q1, b2.trans b1, fun o inside => o1 o (o2 o inside)⟩

/-- **A `cancel` unit establishes (E) vacuously**: every waiting completion it leaves was queued before, at another
key, of a Task waiting then. -/
theorem cancelUnit_establishes {waits : Work → Bool} {program : Program} {hooks : Hooks}
    (obligations : WaitingHooks hooks) (cancelFrame : CancelFrame) (cancelledFrame : CancelledFrame hooks)
    {ctx : Ctx} {key batch key' : UnitKey} {id : OccurrenceId} {s after : State} (quiet : Quiet s)
    (d : Option UnitKey) (ran : runEnabled hooks ctx (.signal key (.cancel id) batch) s = .ok (key', after)) :
    Establishes waits program s key' d after := by
  obtain ⟨same, stepped⟩ := runEnabled_signal ran
  subst key'
  obtain ⟨-, -, steps⟩ := microStep_ok stepped
  obtain ⟨next, absorbed, body, steps⟩ := steps
  obtain ⟨absorbs, concluded⟩ := steps
  rw [dispatchSignal_eq] at body
  obtain ⟨-, -, run⟩ := perform_ok body
  simp only [signalWork] at run
  have frame : ∀ t, State.cancelOccurrence t ctx.positionLe id = next → next.queuedSignals = t.queuedSignals ∧
      next.batchSignals = t.batchSignals ∧ ∀ o ∈ next.occurrences, o ∈ t.occurrences := by
    intro t e; subst e; exact cancelFrame _ _ _
  obtain ⟨cq, cb, co⟩ := frame _ (Except.ok.inj run)
  have none_ : next.batchSignals.drop ({ s with queuedSignals := s.queuedSignals.erase key } : State).batchSignals.length = [] := by
    simp [cb]
  rw [absorb_quiet none_] at absorbs
  cases absorbs
  obtain ⟨notified, written, grouped, steps⟩ := conclude_ok concluded
  obtain ⟨folded, ⟨offered, wrote, released⟩, groups, made⟩ := steps
  obtain ⟨cancelled, folded, ended⟩ := folded.parts
  obtain ⟨fq, fb, fo⟩ := cancelled_fold_frame cancelledFrame _ _ _ folded
  obtain ⟨heard, heardBatch⟩ : WaitFrame cancelled notified ∧ notified.batchSignals = cancelled.batchSignals := by
    rcases processEnd_ok ended with rfl | ⟨_, ran⟩
    · exact ⟨WaitFrame.refl _, rfl⟩
    · exact obligations.processListen _ _ _ _ ran
  obtain ⟨notice, fires, appended, onlyFires⟩ := obligations.written _ _ _ _ wrote
  subst made
  have shape := released.trans (queueReleases_eq _ _ _)
  have batch : written.batchSignals = fires ++ (releases ctx notified.writes offered).map (.release ·.id) := by
    rw [shape, appended, heardBatch, fb, cb]; simp [quiet.2]
  have woken : ∀ signal ∈ written.batchSignals,
      (∃ item fired, signal = .fire item fired) ∨ ∃ occurrence, signal = .release occurrence := by
    intro signal inside
    rw [batch, List.mem_append] at inside
    rcases inside with fired | queued
    · exact .inl (onlyFires _ fired)
    · obtain ⟨occurrence, _, rfl⟩ := List.mem_map.mp queued
      exact .inr ⟨_, rfl⟩
  have queue : written.queuedSignals = s.queuedSignals.erase key := by
    rw [shape, notice.queued, heard.queued, fq, cq]
  have occurrenceMap : written.occurrenceMap = offered.occurrenceMap := by rw [shape]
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
  -- what the unit leaves is what `writeUnit_establishes` reads: old signals at other keys, or fires and releases
  have occurrences : ∀ occurrence ∈ ({ written.queueBatch key grouped with issuing := .ofRoot .seed, issueNext := 0 } : State).occurrences,
      occurrence ∈ s.occurrences := fun occurrence member =>
    occurrences_of_map rfl (co _ (fo _ (heard.occurrences _ (notice.occurrences _
      (occurrences_of_map occurrenceMap (occurrences_of_map (by simp [queueBatch_grouped_eq]) member))))))
  have found : ∀ k' signal,
      ({ written.queueBatch key grouped with issuing := .ofRoot .seed, issueNext := 0 } : State).queuedSignals[k']? = some signal →
      (k' ≠ key ∧ s.queuedSignals[k']? = some signal) ∨
        ((∃ item fired, signal = .fire item fired) ∨ ∃ occurrence, signal = .release occurrence) := by
    intro k' signal at_
    simp only [queueBatch_grouped_eq] at at_
    rcases fold_insert_found (f := batchKey key grouped) (fun _ _ => rfl) _ _ at_ with old | ⟨x, member, -, named⟩
    · rw [queue, Std.ExtTreeMap.getElem?_erase] at old
      split at old
      · cases old
      · rename_i apart
        exact .inl ⟨fun same => apart (by rw [same]; exact Std.ReflCmp.compare_self), old⟩
    · rw [← named]
      exact .inr (woken _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)))
  intro k o queued waiting fresh
  obtain ⟨leave, ws, r, at_⟩ := queued
  rcases found k _ at_ with ⟨apart, old⟩ | ⟨_, _, isFire⟩ | ⟨_, isRelease⟩
  · exact absurd ⟨⟨leave, ws, r, old⟩, waiting.of_occurrences occurrences, apart⟩ fresh
  · cases isFire
  · cases isRelease

/-- **C9 at the registered hooks**: the `cancel` kind's (E) with both its premises discharged. -/
theorem registered_cancelUnit_establishes {waits : Work → Bool} {program : Program}
    (obligations : WaitingHooks Registry.hooks) {ctx : Ctx} {key batch key' : UnitKey} {id : OccurrenceId}
    {s after : State} (quiet : Quiet s) (d : Option UnitKey)
    (ran : runEnabled Registry.hooks ctx (.signal key (.cancel id) batch) s = .ok (key', after)) :
    Establishes waits program s key' d after :=
  cancelUnit_establishes obligations cancelFrame registered_cancelledFrame quiet d ran

/-! ## `WaitingHooks Registry.hooks`: the record every unit-level (E) theorem here takes -/

/-- Rekinding an item keeps every item held: the item keeps its key and its site, and only its kind changes. -/
theorem rekindItem_holds (s : State) (id : ItemKey) (kind : OpenKind) (o : OccurrenceId) (held : HoldsItem s o) :
    HoldsItem (s.rekindItem id kind) o := by
  obtain ⟨item, inside, named, hung, active⟩ := held
  obtain ⟨k, found⟩ := mem_itemList.mp inside
  rw [rekindItem_eq]
  by_cases same : k = id
  · subst same
    refine ⟨{ item with kind }, mem_itemList.mpr ⟨k, ?_⟩, named, by simpa [openItem_attachedTo_def] using hung,
      by simpa [openItem_passive_def] using active⟩
    simp [found]
  · refine ⟨item, mem_itemList.mpr ⟨k, ?_⟩, named, hung, active⟩
    rw [Std.ExtTreeMap.getElem?_modify]
    split
    · rename_i eq
      exact absurd (Std.LawfulEqOrd.eq_of_compare eq).symm same
    · exact found

/-- What the write notice keeps of the state it started from, and what it queued: Conditional firings only. -/
def Noticed (start s : State) : Prop :=
  WaitFrame start s ∧ ∃ fires, s.batchSignals = start.batchSignals ++ fires ∧ ∀ signal ∈ fires, ∃ item fired, signal = .fire item fired

theorem noticed_rekind {start s : State} (kept : Noticed start s) (id : ItemKey) (kind : OpenKind) :
    Noticed start (s.rekindItem id kind) := by
  obtain ⟨frame, fires, batched, only⟩ := kept
  refine ⟨⟨fun o held => rekindItem_holds _ _ _ o (frame.holds o held), fun o member => frame.occurrences o ?_, ?_, ?_⟩,
    fires, ?_, only⟩
  · rw [rekindItem_eq] at member; exact member
  · rw [rekindItem_eq]; exact frame.queued
  · rw [rekindItem_eq]; exact frame.cancelled
  · rw [rekindItem_eq]; exact batched

theorem noticed_evaluate {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {start s after : State} {fires : Bool}
    (kept : Noticed start s) (ran : Feature.Subscriptions.evaluateItem ctx item trigger s = .ok (after, fires)) :
    Noticed start after := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | exact kept | exact noticed_rekind kept _ _

theorem noticed_fireAll {start s : State} (kept : Noticed start s) (write : Option WriteEvent) :
    ∀ items : List OpenItem, Noticed start (Feature.Subscriptions.fireAll write items s) := by
  intro items
  unfold Feature.Subscriptions.fireAll
  induction items generalizing s with
  | nil => exact kept
  | cons item rest next =>
    refine next ?_
    obtain ⟨frame, fires, batched, only⟩ := kept
    refine ⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, fires ++ [.fire item.id (.condition write)], ?_, ?_⟩
    · show s.batchSignals ++ [_] = _
      rw [batched, List.append_assoc]
    · intro signal inside
      rcases List.mem_append.mp inside with old | new
      · exact only signal old
      · exact ⟨item.id, .condition write, List.mem_singleton.mp new⟩

/-- **`WaitingHooks.written` for the registered hooks**: `Subscriptions.offerWrites` keeps the wait frame and queues
Conditional firings only. -/
theorem registered_waiting_written {ctx : Ctx} {writes : List WriteEvent} {state after : State}
    (ran : Registry.hooks.written ctx writes state = .ok after) :
    WaitFrame state after ∧ ∃ fires, after.batchSignals = state.batchSignals ++ fires ∧
      ∀ signal ∈ fires, ∃ item fired, signal = .fire item fired := by
  rw [Laws.Registry.hooks_written] at ran
  unfold Feature.Subscriptions.offerWrites at ran
  obtain ⟨⟨offered, _⟩, folded, ran⟩ := Laws.ok_bind ran
  cases ran
  unfold Feature.Subscriptions.offerBeside at folded
  refine Laws.foldlM_holds (holds := fun pair => Noticed state pair.1) _ ?_ _ (after, _)
    ⟨WaitFrame.refl _, [], by simp, by simp⟩ folded
  intro ⟨current, earlier⟩ write next _ kept stepped
  obtain ⟨⟨evaluated, fired⟩, inner, stepped⟩ := Laws.ok_bind stepped
  obtain ⟨⟨firings, dropped⟩, resolved, stepped⟩ := Laws.ok_bind stepped
  cases stepped
  have evaluatedKept := Laws.foldlM_holds (holds := fun pair => Noticed state pair.1) _ ?step _ _ kept inner
  · refine noticed_fireAll ?_ _ _
    obtain ⟨frame, fires, batched, only⟩ := evaluatedKept
    rw [recordDropped_eq]
    exact ⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, fires, batched, only⟩
  case step =>
    intro ⟨current, fired⟩ ⟨item, trigger⟩ next _ kept stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := Laws.ok_bind stepped
    cases stepped
    exact noticed_evaluate kept evaluation

/-- `WaitingHooks.writeOutputs` for the registered hooks. -/
theorem registered_waiting_writeOutputs {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {writer : Writer} {state after : State} (ran : Registry.hooks.writeOutputs ctx scope writes writer state = .ok after) :
    WaitFrame state after ∧ after.batchSignals = state.batchSignals := by
  rw [Laws.Registry.hooks_writeOutputs] at ran
  exact Laws.Data.writeOutputs_induction (fun t => WaitFrame state t ∧ t.batchSignals = state.batchSignals)
    (fun s offered target name value ⟨frame, batched⟩ => by
      rcases setVariableAs_cases s offered target name value with same | same <;> rw [same] <;>
        exact ⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, batched⟩)
    (fun s facts ⟨frame, batched⟩ => by
      rw [recordWrites_eq]; exact ⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, batched⟩)
    (fun s target name ⟨frame, batched⟩ => by
      rw [holdTransient_eq]; exact ⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, batched⟩)
    ⟨WaitFrame.refl _, rfl⟩ ran

/-- **`WaitingHooks Registry.hooks`**, every field discharged: the premise of `writeUnit_establishes`,
`cancelUnit_establishes`, `pending_reachable`, `holds_reachable` and `noWithdrawal` for the registered hooks. -/
theorem registered_waitingHooks : WaitingHooks Registry.hooks where
  writeOutputs _ _ _ _ _ _ ran := registered_waiting_writeOutputs ran
  cancelled _ _ _ _ ran := registered_waiting_cancelled ran
  processListen _ _ _ _ ran := registered_waiting_processListen ran
  written _ _ _ _ ran := registered_waiting_written ran

/-- **C9**: the `write` kind's (E) in the base (`Laws.Step.writeUnit_establishes`) holds for the registered hooks with
no premise left but the quiet start every micro-step leaves. -/
theorem registered_writeUnit_establishes {waits : Work → Bool} {program : Program} {ctx : Ctx}
    {key batch key' : UnitKey} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    {s after : State} (quiet : Quiet s) (d : Option UnitKey)
    (ran : runEnabled Registry.hooks ctx (.signal key (.write scope writes writer) batch) s = .ok (key', after)) :
    Establishes waits program s key' d after :=
  writeUnit_establishes registered_waitingHooks quiet d ran

/-! ## The `raise` kind -/


theorem WaitFrame.trans' {a b c : State} (one : WaitFrame a b) (two : WaitFrame b c) : WaitFrame a c :=
  ⟨fun o held => two.holds o (one.holds o held), fun o member => one.occurrences o (two.occurrences o member),
    two.queued.trans one.queued, two.cancelled.trans one.cancelled⟩

/-- Appending a signal keeps the frame. -/
theorem WaitFrame.signal (s : State) (signal : Signal) : WaitFrame s (s.signal signal) :=
  ⟨fun _ held => held, fun _ member => member, rfl, rfl⟩

/-- The registered Error-path writer keeps what its writes keep. -/
theorem mappedErrorOutputs_frame {write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome}
    (frame : ∀ ctx scope writes writer state after, write ctx scope writes writer state = .ok after →
      WaitFrame state after ∧ after.batchSignals = state.batchSignals)
    {ctx : Ctx} {origin : Origin} {installed : List (String × Value)} {state after : State}
    (ran : Feature.Work.mappedErrorOutputs write ctx origin installed state = .ok after) :
    WaitFrame state after ∧ after.batchSignals = state.batchSignals := by
  unfold Feature.Work.mappedErrorOutputs at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | cases ran
    | exact frame _ _ _ _ _ _ ran
    | (obtain ⟨one, b1⟩ := frame _ _ _ _ _ _ ‹write _ _ _ _ state = .ok _›
       obtain ⟨two, b2⟩ := frame _ _ _ _ _ _ ran
       exact ⟨WaitFrame.trans' one two, b2.trans b1⟩)

/-- **The raise's body, host-caught**: a raise its host's own boundary catches, not `asyncBefore`, keeps the frame and
appends the host's raised completion, then the boundary's occurrence. -/
theorem raise_hostCaught {hooks : Feature.Propagation.PropagationHooks}
    (mapped : ∀ ctx origin installed state after, hooks.mappedErrorOutputs ctx origin installed state = .ok after →
      WaitFrame state after ∧ after.batchSignals = state.batchSignals)
    {ctx : Ctx} {raised : Raised} {origin : Origin} {state after : State} {carried : Bool}
    (ran : Feature.Propagation.raise hooks ctx raised origin state = .ok (after, carried)) :
    (∃ (boundary : Boundary) (host : OccurrenceId) (offers : List WriteEvent), origin.host = some host ∧ WaitFrame state after ∧
        after.batchSignals = state.batchSignals ++
          [.complete host .raised (.values []) .outward, .occur boundary.id origin.scope (.flows boundary.outgoing) [] .outward offers]) ∨
    (∃ (boundary : Boundary) (host : OccurrenceId) (left : State), origin.host = some host ∧ Feature.Propagation.standCaught hooks ctx boundary origin.scope
        (Feature.Propagation.raisedLeave host left) = .ok after) ∨
    Feature.Propagation.searchScopes hooks ctx raised origin state (state.scopeMap.size + 1) none
      (some ((Feature.Propagation.ownStart? ctx origin state).getD origin.scope)) = .ok (after, carried) := by
  rcases Propagation.raise_spec ran with ⟨boundary, writes, host, left, ⟨named, -⟩, leaves, fired | stood⟩ | searched
  · obtain ⟨frame, batched⟩ := mapped _ _ _ _ _ leaves
    refine .inl ⟨boundary, host, (left.carryUnoffered origin.offers).2, named, ?_, ?_⟩
    · subst fired
      have carry : WaitFrame left (left.carryUnoffered origin.offers).1 := ⟨fun _ held => held, fun _ member => member, rfl, rfl⟩
      refine WaitFrame.trans' frame (WaitFrame.trans' carry
        (WaitFrame.trans' (WaitFrame.signal _ (.complete host .raised (.values []) .outward)) ?_))
      unfold Boundary.fire
      split <;> first | exact WaitFrame.signal _ _ | (exfalso; simp_all)
    · subst fired
      unfold Boundary.fire Feature.Propagation.raisedLeave
      split <;> first | (simp [State.signal, State.carryUnoffered, batched]; done) | (exfalso; simp_all)
  · exact .inr (.inl ⟨boundary, host, left, named, stood⟩)
  · exact .inr (.inr searched)

/-- **C9 at the registered hooks**: `raise_hostCaught`'s premise discharged for `Registry.hooks.raise`, at every state. -/
theorem registered_raise_hostCaught {ctx : Ctx} {raised : Raised} {origin : Origin} {state after : State} {carried : Bool}
    (ran : Registry.hooks.raise ctx raised origin state = .ok (after, carried)) :
    (∃ (boundary : Boundary) (host : OccurrenceId) (offers : List WriteEvent), origin.host = some host ∧
        WaitFrame state after ∧ after.batchSignals = state.batchSignals ++
          [.complete host .raised (.values []) .outward, .occur boundary.id origin.scope (.flows boundary.outgoing) [] .outward offers]) ∨
    (∃ (boundary : Boundary) (host : OccurrenceId) (left : State), origin.host = some host ∧
        Feature.Propagation.standCaught Registry.propagationHooks ctx boundary origin.scope
          (Feature.Propagation.raisedLeave host left) = .ok after) ∨
    Feature.Propagation.searchScopes Registry.propagationHooks ctx raised origin state (state.scopeMap.size + 1) none
      (some ((Feature.Propagation.ownStart? ctx origin state).getD origin.scope)) = .ok (after, carried) := by
  have registered : Registry.hooks.raise = Feature.Propagation.raise Registry.propagationHooks := rfl
  have mapped : Registry.propagationHooks.mappedErrorOutputs =
      Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs := rfl
  rw [registered] at ran
  refine raise_hostCaught (fun _ _ _ _ _ wrote => ?_) ran
  rw [mapped] at wrote
  exact mappedErrorOutputs_frame (write := Feature.Data.writeOutputs)
    (fun _ _ _ _ _ _ w => registered_waiting_writeOutputs (by rw [Laws.Registry.hooks_writeOutputs]; exact w)) wrote

/-! ### The conclusion's half: the unit's (E) on the host-caught branch -/

/-- The host-caught form of a raise's run (`raise_hostCaught`'s first branch). -/
def HostCaught (origin : Origin) (state after : State) : Prop :=
  ∃ (boundary : Boundary) (host : OccurrenceId) (offers : List WriteEvent), origin.host = some host ∧
    WaitFrame state after ∧ after.batchSignals = state.batchSignals ++
      [.complete host .raised (.values []) .outward, .occur boundary.id origin.scope (.flows boundary.outgoing) [] .outward offers]

/-- What a group root's work is: a completion of one occurrence a Multi-Instance record keys, or a readiness. -/
theorem groupKey_holds {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : groupKey? ctx state work = .ok (some key)) :
    (work.completion = true ∧ ∃ body, work.acts = [body] ∧ (state.slots.multiInstanceMap[body]?).isSome = true) ∨
      work.ready.isSome = true := by
  unfold groupKey? at keyed
  cases finished : finishKey? ctx state work with
  | error _ => rw [finished] at keyed; cases keyed
  | ok found =>
    rw [finished] at keyed
    cases found with
    | some _ =>
      unfold finishKey? at finished
      cases f : finishOf? ctx state work with
      | none => rw [f] at finished; cases finished
      | some _ =>
        have := finishOf_isSome (ctx := ctx) (state := state) (work := work) (by rw [f]; rfl)
        exact .inl ⟨this.2.1, this.2.2⟩
    | none => exact .inr (readyKey_ready keyed)

/-! ### The run's own state and branch

Second opinion 3, finding 4: gate 2c's `registered_raiseUnit_establishes` ended in `∃ state raised carried, …`, so its
escape named some state, boundary and leave, never the run's own. Here the state the run hands to the raise hook is a
definition (`unitStart`), the branch `Propagation.raise` takes there is a function of it (`raiseBranch`), and each
branch lemma ties the hook's answer at that state to what the branch does. -/

/-- The state a signal unit's work runs on, as `Step.runEnabled` and `Step.microStep` make it: the signal off the queue,
its unit the issuer, numbering from 0. -/
def unitStart (s : State) (key : UnitKey) : State :=
  { ({ s with queuedSignals := s.queuedSignals.erase key } : State) with issuing := key, issueNext := 0 }

/-- The host catch `Propagation.raise` selects at `state`: the best of the raising host's own boundaries. A
transcription of the body's `hostBoundaries` and `best?`, checked against the body by `raise_selected`. -/
def hostCatch? (ctx : Ctx) (raised : Raised) (origin : Origin) (state : State) :
    Option (Boundary × List (String × Value)) :=
  Feature.Propagation.best? ctx raised (·.subscription.trigger) <|
    Feature.Propagation.decidedOnly origin
      (fun scope => (state.exitOwner? scope).any fun owner => origin.host == some owner.id) (·.id) <|
      if ctx.runsAsInstance state origin.element origin.scope || (Feature.Propagation.ownStart? ctx origin state).isSome
      then [] else Feature.Propagation.boundariesOf ctx origin.element

/-- The branch `Propagation.raise` takes: the host's own boundary fires, or stands its job (`asyncBefore`), or the
search goes outward. -/
inductive RaiseBranch where
  | fires
  | stands
  | searches
  deriving DecidableEq, Repr

/-- The branch `Propagation.raise` takes at `state`. -/
def raiseBranch (ctx : Ctx) (raised : Raised) (origin : Origin) (state : State) : RaiseBranch :=
  match origin.host, hostCatch? ctx raised origin state with
  | some _, some (boundary, _) => if boundary.envelope.asyncBefore then .stands else .fires
  | _, _ => .searches

/-- `Propagation.raise` is its three branches over `hostCatch?` (the transcription's check). -/
theorem raise_selected {hooks : Feature.Propagation.PropagationHooks} {ctx : Ctx} {raised : Raised} {origin : Origin}
    {state : State} :
    Feature.Propagation.raise hooks ctx raised origin state =
      match origin.host, hostCatch? ctx raised origin state with
      | some host, some (boundary, writes) =>
        if boundary.envelope.asyncBefore then
          Feature.Propagation.uncarried (hooks.mappedErrorOutputs ctx origin (lastWrites writes) state >>= fun written =>
            Feature.Propagation.standCaught hooks ctx boundary origin.scope (Feature.Propagation.raisedLeave host written))
        else
          (hooks.mappedErrorOutputs ctx origin (lastWrites writes) state).map fun written =>
            let carried := written.carryUnoffered origin.offers
            (boundary.fire none none origin.scope [] carried.2 (Feature.Propagation.raisedLeave host carried.1), true)
      | _, _ => Feature.Propagation.searchScopes hooks ctx raised origin state (state.scopeMap.size + 1) none
          (some ((Feature.Propagation.ownStart? ctx origin state).getD origin.scope)) := by
  unfold Feature.Propagation.raise
  dsimp only
  split
  · rename_i host boundary writes hh hc
    have selected : hostCatch? ctx raised origin state = some (boundary, writes) := hc
    rw [hh, selected]
  · rename_i hnot
    split
    · rename_i host boundary writes hh hc
      exact absurd hc (hnot host boundary writes hh)
    · rfl

/-- **The `fires` branch**: the run fired the host's own boundary it selected at `state`, after the host's Error-path
writes there, and carried the raise's offers to it. -/
theorem raise_fires {hooks : Feature.Propagation.PropagationHooks} {ctx : Ctx} {raised : Raised} {origin : Origin}
    {state after : State} {carried : Bool} (branch : raiseBranch ctx raised origin state = .fires)
    (ran : Feature.Propagation.raise hooks ctx raised origin state = .ok (after, carried)) :
    ∃ host boundary writes written, origin.host = some host ∧ hostCatch? ctx raised origin state = some (boundary, writes) ∧
      boundary.envelope.asyncBefore = false ∧ hooks.mappedErrorOutputs ctx origin (lastWrites writes) state = .ok written ∧
      after = boundary.fire none none origin.scope [] (written.carryUnoffered origin.offers).2
        (Feature.Propagation.raisedLeave host (written.carryUnoffered origin.offers).1) ∧ carried = true := by
  rw [raise_selected] at ran
  unfold raiseBranch at branch
  cases hh : origin.host with
  | none => simp only [hh] at branch; cases branch
  | some host =>
    cases hc : hostCatch? ctx raised origin state with
    | none => simp only [hh, hc] at branch; cases branch
    | some pair =>
      obtain ⟨boundary, writes⟩ := pair
      simp only [hh, hc] at branch ran
      cases ab : boundary.envelope.asyncBefore
      · simp only [ab, Bool.false_eq_true, ite_false] at ran
        obtain ⟨written, leaves, made⟩ := Laws.ok_map ran
        exact ⟨host, boundary, writes, written, rfl, rfl, ab, leaves, (Prod.mk.inj made).1, (Prod.mk.inj made).2⟩
      · simp [ab] at branch

/-- **The `stands` branch**: the run stood the job of the host's own `asyncBefore` boundary it selected at `state`,
after the host's Error-path writes and its leave there, carrying nothing. -/
theorem raise_stands {hooks : Feature.Propagation.PropagationHooks} {ctx : Ctx} {raised : Raised} {origin : Origin}
    {state after : State} {carried : Bool} (branch : raiseBranch ctx raised origin state = .stands)
    (ran : Feature.Propagation.raise hooks ctx raised origin state = .ok (after, carried)) :
    ∃ host boundary writes written, origin.host = some host ∧ hostCatch? ctx raised origin state = some (boundary, writes) ∧
      boundary.envelope.asyncBefore = true ∧ hooks.mappedErrorOutputs ctx origin (lastWrites writes) state = .ok written ∧
      Feature.Propagation.standCaught hooks ctx boundary origin.scope (Feature.Propagation.raisedLeave host written) =
        .ok after ∧ carried = false := by
  rw [raise_selected] at ran
  unfold raiseBranch at branch
  cases hh : origin.host with
  | none => simp only [hh] at branch; cases branch
  | some host =>
    cases hc : hostCatch? ctx raised origin state with
    | none => simp only [hh, hc] at branch; cases branch
    | some pair =>
      obtain ⟨boundary, writes⟩ := pair
      simp only [hh, hc] at branch ran
      cases ab : boundary.envelope.asyncBefore
      · simp [ab] at branch
      · simp only [ab, ite_true] at ran
        obtain ⟨stood, none_⟩ := Propagation.uncarried_ok ran
        obtain ⟨written, leaves, stood⟩ := Laws.ok_bind stood
        exact ⟨host, boundary, writes, written, rfl, rfl, ab, leaves, stood, none_⟩

/-- **The `searches` branch**: the run searched outward from `state`'s own start. -/
theorem raise_searches {hooks : Feature.Propagation.PropagationHooks} {ctx : Ctx} {raised : Raised} {origin : Origin}
    {state after : State} {carried : Bool} (branch : raiseBranch ctx raised origin state = .searches)
    (ran : Feature.Propagation.raise hooks ctx raised origin state = .ok (after, carried)) :
    Feature.Propagation.searchScopes hooks ctx raised origin state (state.scopeMap.size + 1) none
      (some ((Feature.Propagation.ownStart? ctx origin state).getD origin.scope)) = .ok (after, carried) := by
  rw [raise_selected] at ran
  unfold raiseBranch at branch
  cases hh : origin.host with
  | none => simpa only [hh] using ran
  | some host =>
    cases hc : hostCatch? ctx raised origin state with
    | none => simpa only [hh, hc] using ran
    | some pair =>
      obtain ⟨boundary, writes⟩ := pair
      simp only [hh, hc] at branch
      split at branch <;> cases branch

/-- On the `fires` branch the run's answer at `state` is host-caught there, given an Error-path writer that keeps the
frame and the batch. -/
theorem raise_fires_hostCaught {hooks : Feature.Propagation.PropagationHooks}
    (mapped : ∀ ctx origin installed state after, hooks.mappedErrorOutputs ctx origin installed state = .ok after →
      WaitFrame state after ∧ after.batchSignals = state.batchSignals)
    {ctx : Ctx} {raised : Raised} {origin : Origin} {state after : State} {carried : Bool}
    (branch : raiseBranch ctx raised origin state = .fires)
    (ran : Feature.Propagation.raise hooks ctx raised origin state = .ok (after, carried)) :
    HostCaught origin state after := by
  obtain ⟨host, boundary, writes, left, named, -, async, leaves, fired, -⟩ := raise_fires branch ran
  obtain ⟨frame, batched⟩ := mapped _ _ _ _ _ leaves
  refine ⟨boundary, host, (left.carryUnoffered origin.offers).2, named, ?_, ?_⟩
  · subst fired
    have carry : WaitFrame left (left.carryUnoffered origin.offers).1 := ⟨fun _ held => held, fun _ member => member, rfl, rfl⟩
    refine WaitFrame.trans' frame (WaitFrame.trans' carry
      (WaitFrame.trans' (WaitFrame.signal _ (.complete host .raised (.values []) .outward)) ?_))
    unfold Boundary.fire
    split <;> first | exact WaitFrame.signal _ _ | (exfalso; simp_all)
  · subst fired
    unfold Boundary.fire Feature.Propagation.raisedLeave
    split <;> first | (simp [State.signal, State.carryUnoffered, batched]; done) | (exfalso; simp_all)

/-- The registered Error-path writer keeps the frame and the batch. -/
theorem registered_mapped : ∀ ctx origin installed state after,
    Registry.propagationHooks.mappedErrorOutputs ctx origin installed state = .ok after →
      WaitFrame state after ∧ after.batchSignals = state.batchSignals := by
  intro _ _ _ _ _ wrote
  have mapped : Registry.propagationHooks.mappedErrorOutputs =
      Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs := rfl
  rw [mapped] at wrote
  exact mappedErrorOutputs_frame (write := Feature.Data.writeOutputs)
    (fun _ _ _ _ _ _ w => registered_waiting_writeOutputs (by rw [Laws.Registry.hooks_writeOutputs]; exact w)) wrote

theorem registered_raise_eq : Registry.hooks.raise = Feature.Propagation.raise Registry.propagationHooks := rfl

/-- A committed raise unit ran its hook at `unitStart s key`, under its own key. -/
theorem raiseUnit_hook {hooks : Hooks} {ctx : Ctx} {key batch key' : UnitKey} {event : Raised} {origin : Origin}
    {s after : State} (ran : runEnabled hooks ctx (.signal key (.raise event origin) batch) s = .ok (key', after)) :
    key' = key ∧ ∃ raised carried, hooks.raise ctx event origin (unitStart s key) = .ok (raised, carried) := by
  obtain ⟨same, stepped⟩ := runEnabled_signal ran
  obtain ⟨-, -, next, -, body, -⟩ := microStep_ok stepped
  rw [dispatchSignal_eq] at body
  obtain ⟨-, -, run⟩ := perform_ok body
  change (signalWork hooks ctx (.raise event origin)).run (unitStart s key) = .ok next at run
  cases raisedEq : hooks.raise ctx event origin (unitStart s key) with
  | error e => simp [signalWork, raisedEq, bind, Except.bind] at run
  | ok pair => exact ⟨same, pair.1, pair.2, rfl⟩

/-- **The `raise` unit's (E), host-caught**: a raise whose hook answers host-caught at the state the unit hands it
(`unitStart s key`), run alone in the queue from a quiet state whose host holds its item, leaves the host's completion
holding its item, in `Shape` and `Before`, first in its batch and ungrouped (`waiting_unkeyed` at the state it leaves). -/
theorem raiseUnit_establishes {waits : Work → Bool} {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx}
    {key batch key' : UnitKey} {event : Raised} {origin : Origin} {s after : State} (quiet : Quiet s)
    (alone : ∀ k', k' ≠ key → s.queuedSignals[k']? = none)
    (hostHolds : ∀ host, origin.host = some host → HoldsItem s host)
    (bodied : RunsBodied after) (d : Option UnitKey)
    (caught : ∀ raised carried, hooks.raise ctx event origin (unitStart s key) = .ok (raised, carried) →
      HostCaught origin (unitStart s key) raised)
    (ran : runEnabled hooks ctx (.signal key (.raise event origin) batch) s = .ok (key', after)) :
    Establishes waits ctx.program s key' d after := by
  obtain ⟨same, stepped⟩ := runEnabled_signal ran
  subst key'
  obtain ⟨-, -, next, absorbed, body, absorbs, concluded⟩ := microStep_ok stepped
  rw [dispatchSignal_eq] at body
  obtain ⟨-, -, run⟩ := perform_ok body
  have stQueue : (unitStart s key).queuedSignals = s.queuedSignals.erase key := rfl
  have stBatch : (unitStart s key).batchSignals = s.batchSignals := rfl
  have stDraft : (unitStart s key).draft = s.draft := rfl
  have stItems : (unitStart s key).openItems = s.openItems := rfl
  change (signalWork hooks ctx (.raise event origin)).run (unitStart s key) = .ok next at run
  cases raisedEq : hooks.raise ctx event origin (unitStart s key) with
  | error e => simp [signalWork, raisedEq, bind, Except.bind] at run
  | ok pair =>
  obtain ⟨raised, carried⟩ := pair
  obtain ⟨boundary, host, offers, named, frame, batched⟩ := caught raised carried raisedEq
  obtain ⟨frame2, fires, batchNext, onlyFires⟩ : WaitFrame raised next ∧ ∃ fires, next.batchSignals = raised.batchSignals ++ fires ∧
      ∀ signal ∈ fires, ∃ item fired, signal = .fire item fired := by
    simp only [signalWork, raisedEq, bind, Except.bind] at run
    cases carried
    · simp only [Bool.false_eq_true, ite_false] at run
      exact obligations.written _ _ _ _ run
    · simp only [ite_true] at run
      cases run
      exact ⟨WaitFrame.refl _, [], by simp, by simp⟩
  have batchNext' : next.batchSignals = .complete host .raised (.values []) .outward ::
      .occur boundary.id origin.scope (.flows boundary.outgoing) [] .outward offers :: fires := by
    rw [batchNext, batched, stBatch, quiet.2]; rfl
  rw [absorb_unsole (fun sole => by simp [batchNext', quiet.2])] at absorbs
  cases absorbs
  unfold conclude at concluded
  obtain ⟨cancelled, fold, ran1⟩ := bind_ok concluded
  obtain ⟨notified, ended, ran1⟩ := bind_ok ran1
  rw [journalDraft_eq] at ran1
  obtain ⟨offered, wrote, ran1⟩ := bind_ok ran1
  obtain ⟨groups, keyed, ran1⟩ := bind_ok ran1
  generalize hW : queueReleases ctx notified.writes offered = W at keyed ran1
  split at ran1
  · cases ran1
  split at ran1
  · cases ran1
  have made := (Except.ok.inj ran1).symm
  subst made
  have clean : next.draft.cancelled = [] := by rw [frame2.cancelled, frame.cancelled, stDraft]; exact quiet.1
  rw [clean, List.foldlM_nil] at fold
  cases fold
  obtain ⟨heard, heardBatch⟩ : WaitFrame next notified ∧ notified.batchSignals = next.batchSignals := by
    rcases processEnd_ok ended with rfl | ⟨_, ran⟩
    · exact ⟨WaitFrame.refl _, rfl⟩
    · exact obligations.processListen _ _ _ _ ran
  obtain ⟨notice, fires2, appended, onlyFires2⟩ := obligations.written _ _ _ _ wrote
  have shapeW := hW.symm.trans (queueReleases_eq _ _ _)
  have batchW : W.batchSignals = .complete host .raised (.values []) .outward ::
      .occur boundary.id origin.scope (.flows boundary.outgoing) [] .outward offers ::
        (fires ++ fires2 ++ (releases ctx notified.writes offered).map (.release ·.id)) := by
    rw [shapeW]; simp only [appended]; simp [heardBatch, batchNext']
  have tail : ∀ signal ∈ fires ++ fires2 ++ (releases ctx notified.writes offered).map (.release ·.id),
      (∃ item fired, signal = .fire item fired) ∨ ∃ occurrence, signal = .release occurrence := by
    intro signal inside
    rcases List.mem_append.mp inside with inside | released
    · rcases List.mem_append.mp inside with one | two
      · exact .inl (onlyFires _ one)
      · exact .inl (onlyFires2 _ two)
    · obtain ⟨occurrence, _, rfl⟩ := List.mem_map.mp released
      exact .inr ⟨_, rfl⟩
  have queueOld : ∀ k' : UnitKey, W.queuedSignals[k']? = none := by
    intro k'
    rw [shapeW]
    show offered.queuedSignals[k']? = none
    rw [notice.queued]
    show notified.queuedSignals[k']? = none
    rw [heard.queued, frame2.queued, frame.queued, stQueue, Std.ExtTreeMap.getElem?_erase]
    split
    · rfl
    · rename_i apart
      exact alone k' fun same => apart (by rw [same]; exact Std.ReflCmp.compare_self)
  have holdsGroup := fun {index : Nat} {root : UnitKey} (g : groups[index]?.join = some root) =>
    groupKeys_each (holds := fun work _ => (work.completion = true ∧ ∃ body, work.acts = [body] ∧
      (W.slots.multiInstanceMap[body]?).isSome = true) ∨ work.ready.isSome = true)
      (fun _ _ k => groupKey_holds k) keyed index root g
  have ungroupedTail : ∀ j, groups[j + 1]?.join = none := by
    intro j
    cases g : groups[j + 1]?.join with
    | none => rfl
    | some root =>
      obtain ⟨item, at_, holds⟩ := holdsGroup g
      rw [batchW] at at_
      cases j with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at_
        subst at_
        rcases holds with ⟨c, -⟩ | c <;> simp [signalWork] at c
      | succ j =>
        simp only [List.getElem?_cons_succ] at at_
        rcases tail _ (List.mem_of_getElem? at_) with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
          rcases holds with ⟨c, -⟩ | c <;> simp [signalWork] at c
  have keyOf : groups[0]?.join = none → ∀ (k' : UnitKey) (sig : Signal), ({ W.queueBatch key (fun index => groups[index]?.join) with
      issuing := .ofRoot .seed, issueNext := 0 } : State).queuedSignals[k']? = some sig →
      k' = batchKey key (fun index => groups[index]?.join) 0 ∨ ∃ p, p ≠ 0 ∧ k' = key.signalUnit p := by
    intro g0 k' sig found
    simp only [queueBatch_grouped_eq] at found
    rcases fold_insert_found (f := batchKey key fun index => groups[index]?.join) (fun _ _ => rfl) _ _ found with
      old | ⟨y, -, keyedy, -⟩
    · rw [queueOld] at old; cases old
    · cases hy : y.2 with
      | zero => rw [hy] at keyedy; exact .inl keyedy.symm
      | succ j =>
        rw [hy, batchKey_none (grouped := fun index => groups[index]?.join) (index := j + 1) (ungroupedTail j)] at keyedy
        refine .inr ⟨_, ?_, keyedy.symm⟩
        have one : signalPlace (fun index => groups[index]?.join) 1 = 1 := by simp [signalPlace, g0]
        have := signalPlace_mono (fun index => groups[index]?.join) (Nat.le_add_left 1 j)
        omega
  intro k o queued waiting _
  obtain ⟨leave, ws, rule, found⟩ := queued
  have found' := found
  simp only [queueBatch_grouped_eq] at found'
  rcases fold_insert_found (f := batchKey key fun index => groups[index]?.join) (fun _ _ => rfl) _ _ found' with
    old | ⟨x, member, keyedx, namedx⟩
  · rw [queueOld] at old; cases old
  have at_ := List.mem_zipIdx_iff_getElem?.mp member
  rw [namedx, batchW] at at_
  cases hx : x.2 with
  | succ j =>
    rw [hx] at at_
    cases j with
    | zero => simp at at_
    | succ j =>
      simp only [List.getElem?_cons_succ] at at_
      rcases tail _ (List.mem_of_getElem? at_) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | zero =>
  rw [hx] at at_ keyedx
  simp only [List.getElem?_cons_zero, Option.some.injEq, Signal.complete.injEq] at at_
  obtain ⟨same, -, -, -⟩ := at_
  subst same
  have g0 : groups[0]?.join = none := by
    cases g : groups[0]?.join with
    | none => rfl
    | some root =>
      obtain ⟨item, at0, holds⟩ := holdsGroup g
      rw [batchW] at at0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at0
      subst at0
      rcases holds with ⟨-, body, acts, mi⟩ | r
      · simp only [signalWork, List.cons.injEq, and_true] at acts
        subst acts
        have unkeyed := waiting_unkeyed bodied waiting
        simp only [queueBatch_grouped_eq] at unkeyed
        rw [unkeyed] at mi
        cases mi
      · simp [signalWork] at r
  have k0 := batchKey_none (unit := key) (grouped := fun index => groups[index]?.join) (index := 0) g0
  rw [k0] at keyedx
  subst keyedx
  have place0 : signalPlace (fun index => groups[index]?.join) 0 = 0 := rfl
  refine ⟨?_, fun k' sig found2 apart => ?_, fun k' sig found2 apart lt => ?_⟩
  · have h1 : HoldsItem (unitStart s key) host := HoldsItem.of_items stItems (hostHolds host named)
    have h5 := notice.holds host (HoldsItem.of_items rfl (heard.holds host (frame2.holds host (frame.holds host h1))))
    refine HoldsItem.of_items ?_ h5
    simp [queueBatch_grouped_eq, shapeW]
  · rcases keyOf g0 k' sig found2 with same | ⟨p, hp, rfl⟩
    · exact absurd (same.trans k0) apart
    · refine .inl ⟨by rw [batchOf_signalUnit, batchOf_signalUnit], .inl ?_⟩
      rw [place0, UnitKey.breadth_siblings, UnitKey.compare_signal]
      exact Nat.compare_eq_lt.mpr (by omega)
  · rcases keyOf g0 k' sig found2 with same | ⟨p, hp, rfl⟩
    · exact absurd (same.trans k0) apart
    · rw [place0, UnitKey.breadth_siblings, UnitKey.compare_signal] at lt
      exact absurd (Nat.compare_eq_lt.mp lt) (by omega)

/-- **C9 at the registered hooks, `fires` branch**: where `Propagation.raise` fires the host's own boundary at the state
the unit hands it, the `raise` unit's (E) holds outright; the closure-level premises stay. -/
theorem registered_raiseUnit_fires {waits : Work → Bool} {ctx : Ctx} {key batch key' : UnitKey} {event : Raised}
    {origin : Origin} {s after : State} (quiet : Quiet s) (alone : ∀ k', k' ≠ key → s.queuedSignals[k']? = none)
    (hostHolds : ∀ host, origin.host = some host → HoldsItem s host) (bodied : RunsBodied after) (d : Option UnitKey)
    (fires : raiseBranch ctx event origin (unitStart s key) = .fires)
    (ran : runEnabled Registry.hooks ctx (.signal key (.raise event origin) batch) s = .ok (key', after)) :
    Establishes waits ctx.program s key' d after :=
  raiseUnit_establishes registered_waitingHooks quiet alone hostHolds bodied d
    (fun _ _ raisedEq => raise_fires_hostCaught registered_mapped fires (by rw [← registered_raise_eq]; exact raisedEq))
    ran

/-- **C9 at the registered hooks**: the `raise` unit's (E), or the branch the run's own hook took at the state the unit
handed it was another one, named there (`registered_raiseUnit_stands`, `registered_raiseUnit_searches` give what it did). -/
theorem registered_raiseUnit_establishes {waits : Work → Bool} {ctx : Ctx} {key batch key' : UnitKey} {event : Raised}
    {origin : Origin} {s after : State} (quiet : Quiet s) (alone : ∀ k', k' ≠ key → s.queuedSignals[k']? = none)
    (hostHolds : ∀ host, origin.host = some host → HoldsItem s host) (bodied : RunsBodied after) (d : Option UnitKey)
    (ran : runEnabled Registry.hooks ctx (.signal key (.raise event origin) batch) s = .ok (key', after)) :
    Establishes waits ctx.program s key' d after ∨ raiseBranch ctx event origin (unitStart s key) = .stands ∨
      raiseBranch ctx event origin (unitStart s key) = .searches := by
  cases branch : raiseBranch ctx event origin (unitStart s key) with
  | fires => exact .inl (registered_raiseUnit_fires quiet alone hostHolds bodied d branch ran)
  | stands => exact .inr (.inl rfl)
  | searches => exact .inr (.inr rfl)

/-- What the run did on the `stands` branch, at the state the unit handed its hook. -/
theorem registered_raiseUnit_stands {ctx : Ctx} {key batch key' : UnitKey} {event : Raised} {origin : Origin}
    {s after : State} (branch : raiseBranch ctx event origin (unitStart s key) = .stands)
    (ran : runEnabled Registry.hooks ctx (.signal key (.raise event origin) batch) s = .ok (key', after)) :
    ∃ raised host boundary writes written,
      Registry.hooks.raise ctx event origin (unitStart s key) = .ok (raised, false) ∧ origin.host = some host ∧
      hostCatch? ctx event origin (unitStart s key) = some (boundary, writes) ∧ boundary.envelope.asyncBefore = true ∧
      Registry.propagationHooks.mappedErrorOutputs ctx origin (lastWrites writes) (unitStart s key) = .ok written ∧
      Feature.Propagation.standCaught Registry.propagationHooks ctx boundary origin.scope
        (Feature.Propagation.raisedLeave host written) = .ok raised := by
  obtain ⟨-, raised, carried, raisedEq⟩ := raiseUnit_hook ran
  rw [registered_raise_eq] at raisedEq
  obtain ⟨host, boundary, writes, written, named, selected, async, leaves, stood, none_⟩ := raise_stands branch raisedEq
  subst none_
  exact ⟨raised, host, boundary, writes, written, raisedEq, named, selected, async, leaves, stood⟩

/-- What the run did on the `searches` branch, at the state the unit handed its hook. -/
theorem registered_raiseUnit_searches {ctx : Ctx} {key batch key' : UnitKey} {event : Raised} {origin : Origin}
    {s after : State} (branch : raiseBranch ctx event origin (unitStart s key) = .searches)
    (ran : runEnabled Registry.hooks ctx (.signal key (.raise event origin) batch) s = .ok (key', after)) :
    ∃ raised carried, Registry.hooks.raise ctx event origin (unitStart s key) = .ok (raised, carried) ∧
      Feature.Propagation.searchScopes Registry.propagationHooks ctx event origin (unitStart s key)
        ((unitStart s key).scopeMap.size + 1) none
        (some ((Feature.Propagation.ownStart? ctx origin (unitStart s key)).getD origin.scope)) = .ok (raised, carried) := by
  obtain ⟨-, raised, carried, raisedEq⟩ := raiseUnit_hook ran
  exact ⟨raised, carried, raisedEq, raise_searches branch (by rw [← registered_raise_eq]; exact raisedEq)⟩

end K5bInd3

/-! The derived `Repr` of `Kernel.State` that `agrees` compares by (gate 2c's `Monitor.lean`, copied verbatim, since a
spike is not importable). -/

section DeriveRepr
open Lean Elab Command Meta

/-- Every `Kernel` inductive reachable from `roots`' constructor fields (through type aliases), dependencies first. -/
partial def reachableTypesFrom (env : Environment) (roots : List Lean.Name) : Array Lean.Name := Id.run do
  let mut visited : NameSet := {}
  let mut order : Array Lean.Name := #[]
  let mut stack : List (Lean.Name × Bool) := roots.map (·, false)
  while true do
    match stack with
    | [] => break
    | (n, true) :: rest => stack := rest; order := order.push n
    | (n, false) :: rest =>
      stack := rest
      if visited.contains n then continue
      visited := visited.insert n
      let deps : Array Lean.Name := match env.find? n with
        | some (.inductInfo info) => info.ctors.toArray.flatMap fun c => match env.find? c with
          | some ci => ci.type.getUsedConstants
          | none => #[]
        | some (.defnInfo d) => d.value.getUsedConstants
        | _ => #[]
      let isInd := match env.find? n with | some (.inductInfo _) => true | _ => false
      if isInd then stack := (n, true) :: stack
      for d in deps do
        if (`Kernel : Lean.Name).isPrefixOf d && !visited.contains d then stack := (d, false) :: stack
  return order

/-- Derive `Repr` for `Kernel.State` and every `Kernel` type its fields reach that has none: the candidate key's text. -/
elab "#derive_state_repr" : command => do
  let env ← getEnv
  for n in reachableTypesFrom env [`Kernel.State] do
    let has ← liftTermElabM do
      try pure (← synthInstance? (mkApp (mkConst ``Repr [Level.zero]) (mkConst n))).isSome
      catch _ => pure true
    unless has do
      -- A type whose derivation fails (one carrying a function) is reported, not an error: `State` needs none of them.
      let before := (← get).messages
      try elabCommand (← `(deriving instance Repr for $(mkIdent n)))
      catch e => logWarning m!"derive {n} failed: {e.toMessageData}"
      if (← get).messages.hasErrors && !before.hasErrors then
        modify fun st => { st with messages := before }
        logInfo m!"no Repr derived for {n} (a field without one)"

#derive_state_repr

end DeriveRepr

/-! ## C9: the registered `fires` theorem applied on the reachable `eff-err` pair

Gate 2c's fixture `eff-err` (an external Task `V` whose business failure `E1` its own Error boundary catches) at its
second stimulus. `opening` computes the state the kernel's own schedule reaches: stimulus 0 through `Step.step`, then
stimulus 1's opening as `Step.step`'s `effectResult` path runs it (`Step.onRunning` before `settleFrom`, transcribed as
gate 2c's `Monitor.opened` transcribes it; `Step.effectContinuation` passes a committed run through unchanged). The
unit is the one `Step.settle` runs first there (`firstBreadth`), under the context `settle` gives it (`settleCtx`).

Every premise of `registered_raiseUnit_fires` is read off that actual state by `Bool` transcriptions whose soundness is
proved here (`facts_sound`); only their evaluation on the concrete state is `native_decide`'s, so the application rests
on the compiler's evaluation of the kernel (`#print axioms` names that axiom). Guard 6 forbids that reduction in
`Kernel`; this is spike evidence for C9, not a landing. -/

namespace K5bInd3.EffErr

open Kernel Kernel.Step Kernel.Laws Kernel.Laws.Step Kernel.Laws.State

/-- `HoldsItem` as a `Bool` (gate 2c's `Monitor.holdsItem`). -/
def holdsItemB (s : State) (o : OccurrenceId) : Bool :=
  (itemList s.openItems).any fun item => decide (item.id.occurrence = o) && item.attachedTo.isNone && !item.passive

theorem holdsItemB_sound {s : State} {o : OccurrenceId} (h : holdsItemB s o = true) : HoldsItem s o := by
  unfold holdsItemB at h
  obtain ⟨item, inside, holds⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at holds
  exact ⟨item, inside, holds.1.1, holds.1.2, holds.2⟩

def hostHoldsB (s : State) (origin : Origin) : Bool :=
  match origin.host with
  | some host => holdsItemB s host
  | none => true

theorem hostHoldsB_sound {s : State} {origin : Origin} (h : hostHoldsB s origin = true) :
    ∀ host, origin.host = some host → HoldsItem s host := by
  intro host named
  unfold hostHoldsB at h
  rw [named] at h
  exact holdsItemB_sound h

/-- `RunsBodied` as a `Bool`. -/
def runsBodiedB (s : State) : Bool :=
  s.slots.multiInstances.all fun run => s.occurrences.all fun occurrence =>
    !decide (occurrence.id = run.occurrence) || decide (occurrence.role = .multiInstanceBody)

theorem runsBodiedB_sound {s : State} (h : runsBodiedB s = true) : RunsBodied s := by
  intro run member occurrence present named
  unfold runsBodiedB at h
  have each := List.all_eq_true.mp (List.all_eq_true.mp h run member) occurrence present
  simpa [named] using each

/-- The raise alone in the queue, read off the actual queue. -/
theorem alone_of_erase {s : State} {key : UnitKey} (h : (s.queuedSignals.erase key).isEmpty = true) :
    ∀ k', k' ≠ key → s.queuedSignals[k']? = none := by
  intro k' apart
  have empty := Std.ExtTreeMap.isEmpty_iff.mp h
  have gone : (s.queuedSignals.erase key)[k']? = none := by rw [empty]; simp
  rw [Std.ExtTreeMap.getElem?_erase] at gone
  split at gone
  · rename_i same
    exact absurd (Std.LawfulEqOrd.eq_of_compare same).symm apart
  · exact gone

/-- `WaitingTask` as a `Bool` (gate 2c's `Monitor.waitingTask`). -/
def waitingTaskB (program : Program) (s : State) (o : OccurrenceId) : Bool :=
  s.occurrences.any fun occurrence => decide (occurrence.id = o) && decide (occurrence.role = .element) &&
    match program.element? occurrence.element with
    | some (.activity _ payload) => Laws.Work.Waits payload.work
    | _ => false

theorem waitingTaskB_sound {program : Program} {s : State} {o : OccurrenceId} (h : waitingTaskB program s o = true) :
    WaitingTask Laws.Work.Waits program s o := by
  unfold waitingTaskB at h
  obtain ⟨occurrence, present, holds⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
  obtain ⟨⟨named, role⟩, waits⟩ := holds
  split at waits
  · rename_i header payload found
    exact ⟨occurrence, present, named, role, header, payload, found, waits⟩
  · cases waits

/-- A waiting Task's completion the unit left queued at a key the state it ran from held nothing at: a question (E)
answers, so the application is not vacuous. -/
def asksB (program : Program) (s after : State) : Bool :=
  after.queuedSignals.toList.any fun (k, signal) => match signal with
    | .complete o _ _ _ => waitingTaskB program after o && (s.queuedSignals[k]?).isNone
    | _ => false

theorem asksB_sound {program : Program} {s after : State} (h : asksB program s after = true) :
    ∃ k o, CompletionAt after k o ∧ WaitingTask Laws.Work.Waits program after o ∧ s.queuedSignals[k]? = none := by
  unfold asksB at h
  obtain ⟨⟨k, signal⟩, inside, holds⟩ := List.any_eq_true.mp h
  have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  cases signal with
  | complete o leave outputs rule =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at holds
    exact ⟨k, o, ⟨leave, outputs, rule, found⟩, waitingTaskB_sound holds.1, holds.2⟩
  | _ => cases holds

/-- Every premise of `registered_raiseUnit_fires` and the question (E) answers, at the unit `settle` runs first from
`s` under the run log `log`. -/
def facts (ctx : Ctx) (log : RunLog) (s : State) : Bool :=
  match firstBreadth s.queuedSignals with
  | some (key, .raise event origin) =>
    s.draft.cancelled.isEmpty && s.batchSignals.isEmpty && (s.queuedSignals.erase key).isEmpty &&
      hostHoldsB s origin && decide (raiseBranch (settleCtx ctx log s) event origin (unitStart s key) = .fires) &&
      match runEnabled Registry.hooks (settleCtx ctx log s) (.signal key (.raise event origin) key) s with
      | .ok (_, after) => runsBodiedB after && asksB (settleCtx ctx log s).program s after
      | .error _ => false
  | _ => false

/-- **The application, for any state the facts hold at**: `registered_raiseUnit_fires` with every premise discharged
from the facts, and (E)'s conclusion for a waiting Task's completion the unit queued. -/
theorem facts_sound {ctx : Ctx} {log : RunLog} {s : State} (h : facts ctx log s = true) :
    ∃ key event origin after, firstBreadth s.queuedSignals = some (key, .raise event origin) ∧
      runEnabled Registry.hooks (settleCtx ctx log s) (.signal key (.raise event origin) key) s = .ok (key, after) ∧
      Quiet s ∧ (∀ k', k' ≠ key → s.queuedSignals[k']? = none) ∧ (∀ host, origin.host = some host → HoldsItem s host) ∧
      RunsBodied after ∧ raiseBranch (settleCtx ctx log s) event origin (unitStart s key) = .fires ∧
      Establishes Laws.Work.Waits (settleCtx ctx log s).program s key
        (Proofs.Concurrency.ClosureUnit.draining (.signal key)) after ∧
      ∃ k o, CompletionAt after k o ∧ WaitingTask Laws.Work.Waits (settleCtx ctx log s).program after o ∧
        s.queuedSignals[k]? = none ∧ HoldsItem after o ∧
        Shape after (Proofs.Concurrency.ClosureUnit.draining (.signal key)) k ∧ Before after k := by
  unfold facts at h
  split at h
  · rename_i key event origin first
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨cancelled, batch⟩, erased⟩, holds⟩, branch⟩, run⟩ := h
    split at run
    · rename_i key' after ran
      simp only [Bool.and_eq_true] at run
      obtain ⟨bodiedB, asks⟩ := run
      obtain ⟨same, -⟩ := runEnabled_signal ran
      subst same
      have quiet : Quiet s := ⟨List.isEmpty_iff.mp cancelled, List.isEmpty_iff.mp batch⟩
      have alone := alone_of_erase erased
      have hostHolds := hostHoldsB_sound holds
      have bodied := runsBodiedB_sound bodiedB
      have established := registered_raiseUnit_fires (waits := Laws.Work.Waits) quiet alone hostHolds bodied
        (Proofs.Concurrency.ClosureUnit.draining (.signal key')) branch ran
      obtain ⟨k, o, at_, waiting, fresh⟩ := asksB_sound asks
      obtain ⟨held, shape, before⟩ := established k o at_ waiting (by
        rintro ⟨⟨leave, outputs, rule, old⟩, -, -⟩
        rw [fresh] at old
        cases old)
      exact ⟨key', event, origin, after, first, ran, quiet, alone, hostHolds, bodied, branch, established, k, o, at_,
        waiting, fresh, held, shape, before⟩
    · cases run
  · cases h

def programText : String := include_str "fixtures/eff-err.program.json"
def scenarioText : String := include_str "fixtures/eff-err.scenario.json"

/-- A two-stimulus fixture's second closure as `Step.step` opens it for an effect result: its context, the state the
input micro-step starts from and the one it leaves, and `Step.step`'s own answer for the same input. -/
structure Opened where
  ctx : Ctx
  start : State
  after : State
  kernel : Outcome

def openedOf (programText scenarioText : String) : Except String Opened := do
  let program ← Codec.programFromJson (← Codec.parseStrict programText)
  let stimuli ← Run.stimuliFromJson (← Codec.parseStrict scenarioText)
  let [first, second] := stimuli.map (·.2.1) | .error "two stimuli expected"
  let before ← (Step.step Registry.hooks program none first).mapError fun _ => "the start failed"
  match second with
  | .effectResult data =>
    let hooks := Registry.hooks
    let ctx : Ctx := { issuerContext hooks program (inputHead second).2.2.2.1 (inputAnswers second) with
      conditionChoices := (inputHead second).2.2.1 }
    let ctx := { withTakeOrder ctx (some before) .declared (effectResumed? ctx · data) with userUnknown := true }
    let (tag, at?, _, _, transients) := inputHead second
    let cleared : State :=
      { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {},
                    writes := [], completionBase := before.nextOrder }
    let unit := UnitKey.ofRoot .input
    (do
      let start ← advanceClock at? cleared
      admitHead hooks ctx tag transients
      let after ← microStep hooks ctx unit (.input tag) none State.root (deliverEffectResult hooks ctx data) start
      pure { ctx, start, after, kernel := Step.step hooks program (some before) second } : Except Failure _).mapError
        fun _ => "the opening failed"
  | _ => .error "an effect result expected"

/-- The closure where it opens: its context, the run log `settle` starts from (the input unit) and the state after the
input's own micro-step, its reach reports emptied as `settle` empties them first. -/
def openingOf (programText scenarioText : String) : Except String (Ctx × RunLog × State) := do
  let opened ← openedOf programText scenarioText
  pure (opened.ctx, RunLog.record {} (UnitKey.ofRoot .input), { opened.after with reporting := [] })

/-- The transcription's check: `Step.onRunning`'s own remaining steps (`settleFrom`, `orderJournal`, `boundIdentities`)
from the opened state commit exactly the state `Step.step` commits, compared by derived representation. -/
def agrees (opened : Except String Opened) : Bool :=
  match opened with
  | .ok o =>
    let rest := boundIdentities o.ctx.program.options.bounds.instanceIdentityBytes =<<
      orderJournal o.ctx.program.options.branchSchedule o.start
        (settleFrom Registry.hooks o.ctx (closureBound o.ctx) (closureWorkBound o.ctx) (UnitKey.ofRoot .input) o.start o.after)
    match rest, o.kernel with
    | .ok mine, .ok theirs => (repr mine).pretty 1000000 == (repr theirs).pretty 1000000
    | _, _ => false
  | .error _ => false

/-- `eff-err`'s second closure where it opens. -/
def opening : Except String (Ctx × RunLog × State) := openingOf programText scenarioText

/-- The facts at `eff-err`'s opening, evaluated by the compiled kernel. -/
theorem opening_facts : (match opening with
    | .ok (ctx, log, s) => facts ctx log s
    | .error _ => false) = true := by
  native_decide

/-- **C9 for the `raise` kind on `eff-err`**: at the state the kernel's schedule reaches, the raise unit `settle` runs
first takes the `fires` branch, every premise of `registered_raiseUnit_fires` holds, and the unit's (E) gives the
waiting Task's completion it queued its item, `Shape` and `Before`. -/
theorem effErr_raise_establishes :
    ∃ ctx log s key event origin after, opening = .ok (ctx, log, s) ∧
      firstBreadth s.queuedSignals = some (key, .raise event origin) ∧
      runEnabled Registry.hooks (settleCtx ctx log s) (.signal key (.raise event origin) key) s = .ok (key, after) ∧
      Quiet s ∧ (∀ k', k' ≠ key → s.queuedSignals[k']? = none) ∧ (∀ host, origin.host = some host → HoldsItem s host) ∧
      RunsBodied after ∧ raiseBranch (settleCtx ctx log s) event origin (unitStart s key) = .fires ∧
      Establishes Laws.Work.Waits (settleCtx ctx log s).program s key
        (Proofs.Concurrency.ClosureUnit.draining (.signal key)) after ∧
      ∃ k o, CompletionAt after k o ∧ WaitingTask Laws.Work.Waits (settleCtx ctx log s).program after o ∧
        s.queuedSignals[k]? = none ∧ HoldsItem after o ∧
        Shape after (Proofs.Concurrency.ClosureUnit.draining (.signal key)) k ∧ Before after k := by
  have computed := opening_facts
  split at computed
  · rename_i ctx log s opened
    obtain ⟨key, event, origin, after, rest⟩ := facts_sound computed
    exact ⟨ctx, log, s, key, event, origin, after, opened, rest⟩
  · cases computed

/-! ### Controls: the facts are not constant

The same reading on gate 2c's other effect-result raise witnesses, whose catch is not the host's own boundary, and on
`eff-err` with one premise broken by hand; each must make `facts` false at the conjunct named. -/

/-- Each conjunct of `facts` at the unit `settle` runs first, with the premises read under `key`. -/
def breakdown (ctx : Ctx) (log : RunLog) (s : State) : String :=
  match firstBreadth s.queuedSignals with
  | some (key, .raise event origin) =>
    let body := settleCtx ctx log s
    let run := match runEnabled Registry.hooks body (.signal key (.raise event origin) key) s with
      | .ok (_, after) => s!"bodied {runsBodiedB after}, asks {asksB body.program s after}"
      | .error _ => "run failed"
    s!"quiet {s.draft.cancelled.isEmpty && s.batchSignals.isEmpty}, alone {(s.queuedSignals.erase key).isEmpty}, " ++
      s!"hostHolds {hostHoldsB s origin}, branch {repr (raiseBranch body event origin (unitStart s key))}, {run}, " ++
      s!"facts {facts ctx log s}"
  | some _ => "first unit not a raise"
  | none => "no signal queued"

def upText := (include_str "fixtures/eff-err-up.program.json", include_str "fixtures/eff-err-up.scenario.json")
def espText := (include_str "fixtures/eff-err-esp.program.json", include_str "fixtures/eff-err-esp.scenario.json")
def noneText := (include_str "fixtures/eff-err-none.program.json", include_str "fixtures/eff-err-none.scenario.json")
def bndText := (include_str "fixtures/ext-def-bnd.program.json", include_str "fixtures/ext-def-bnd.scenario.json")

def report (opened : Except String (Ctx × RunLog × State)) : String :=
  match opened with
  | .ok (ctx, log, s) => breakdown ctx log s
  | .error e => e

/-- `eff-err` with its items dropped (`hostHolds` broken), and with a second signal queued beside the raise (`alone`
broken); the factual run is unchanged in both, so only the named conjunct can turn `facts` false. -/
def injected (opened : Except String (Ctx × RunLog × State)) : Bool × Bool × Bool × Bool :=
  match opened with
  | .ok (ctx, log, s) =>
    match firstBreadth s.queuedSignals with
    | some (key, .raise _ origin) =>
      let noItems : State := { s with openItems := ∅ }
      let crowded : State := { s with queuedSignals := s.queuedSignals.insert (key.signalUnit 7) (.endInstance .completed none) }
      (hostHoldsB noItems origin, facts ctx log noItems, (crowded.queuedSignals.erase key).isEmpty, facts ctx log crowded)
    | _ => (true, true, true, true)
  | .error _ => (true, true, true, true)

end K5bInd3.EffErr


#print axioms K5bInd3.cancelUnit_establishes
#print axioms K5bInd3.cancelFrame
#print axioms K5bInd3.registered_cancelledFrame
#print axioms K5bInd3.registered_cancelUnit_establishes
#print axioms K5bInd3.registered_waitingHooks
#print axioms K5bInd3.registered_writeUnit_establishes
#print axioms K5bInd3.raise_hostCaught
#print axioms K5bInd3.mappedErrorOutputs_frame
#print axioms K5bInd3.registered_raise_hostCaught
#print axioms K5bInd3.raiseUnit_establishes
#print axioms K5bInd3.registered_raiseUnit_establishes
#print axioms K5bInd3.raise_selected
#print axioms K5bInd3.raise_fires
#print axioms K5bInd3.raise_stands
#print axioms K5bInd3.raise_searches
#print axioms K5bInd3.raise_fires_hostCaught
#print axioms K5bInd3.raiseUnit_hook
#print axioms K5bInd3.registered_raiseUnit_fires
#print axioms K5bInd3.registered_raiseUnit_stands
#print axioms K5bInd3.registered_raiseUnit_searches
#print axioms K5bInd3.EffErr.facts_sound
#print axioms K5bInd3.EffErr.opening_facts
#print axioms K5bInd3.EffErr.effErr_raise_establishes

#eval match K5bInd3.EffErr.opening with
  | .ok (ctx, log, s) =>
    let unit := Kernel.Step.firstBreadth s.queuedSignals
    let named := match unit with
      | some (key, .raise event origin) =>
        s!"raise, host {origin.host.isSome}, branch {repr (K5bInd3.raiseBranch (Kernel.Step.settleCtx ctx log s) event origin (K5bInd3.unitStart s key))}"
      | some _ => "another signal"
      | none => "no signal"
    s!"queued {s.queuedSignals.size}, first unit: {named}, facts {K5bInd3.EffErr.facts ctx log s}"
  | .error e => e

#eval s!"eff-err:      {K5bInd3.EffErr.report K5bInd3.EffErr.opening}"
#eval s!"eff-err-up:   {K5bInd3.EffErr.report (K5bInd3.EffErr.openingOf K5bInd3.EffErr.upText.1 K5bInd3.EffErr.upText.2)}"
#eval s!"eff-err-esp:  {K5bInd3.EffErr.report (K5bInd3.EffErr.openingOf K5bInd3.EffErr.espText.1 K5bInd3.EffErr.espText.2)}"
#eval s!"eff-err-none: {K5bInd3.EffErr.report (K5bInd3.EffErr.openingOf K5bInd3.EffErr.noneText.1 K5bInd3.EffErr.noneText.2)}"
#eval s!"ext-def-bnd:  {K5bInd3.EffErr.report (K5bInd3.EffErr.openingOf K5bInd3.EffErr.bndText.1 K5bInd3.EffErr.bndText.2)}"
#eval s!"injected (hostHolds, facts, alone, facts): {K5bInd3.EffErr.injected K5bInd3.EffErr.opening}"
-- `eff-err` is admitted, and its schedule
#eval match Kernel.Codec.parseStrict K5bInd3.EffErr.programText >>= Kernel.Codec.programFromJson with
  | .ok program => s!"eff-err admission {(Kernel.AdmissionRegistry.admit program).getD "admitted"}, orderInvariant {program.options.branchSchedule matches .orderInvariant}"
  | .error e => e
#guard match Kernel.Codec.parseStrict K5bInd3.EffErr.programText >>= Kernel.Codec.programFromJson with
  | .ok program => (Kernel.AdmissionRegistry.admit program).isNone
  | .error _ => false
-- the controls fail the file: each other witness must leave `facts` false, and each injection must break its conjunct
#guard K5bInd3.EffErr.injected K5bInd3.EffErr.opening == (false, false, false, false)
#guard K5bInd3.EffErr.agrees (K5bInd3.EffErr.openedOf K5bInd3.EffErr.programText K5bInd3.EffErr.scenarioText)
#guard K5bInd3.EffErr.agrees (K5bInd3.EffErr.openedOf K5bInd3.EffErr.bndText.1 K5bInd3.EffErr.bndText.2)
-- the agreement's own control: an opened state renamed by hand no longer agrees
#guard !K5bInd3.EffErr.agrees ((K5bInd3.EffErr.openedOf K5bInd3.EffErr.programText K5bInd3.EffErr.scenarioText).map
  fun o => { o with after := { o.after with instanceId := "J" } })
#guard !(K5bInd3.EffErr.report (K5bInd3.EffErr.openingOf K5bInd3.EffErr.upText.1 K5bInd3.EffErr.upText.2)).endsWith "facts true"
#guard !(K5bInd3.EffErr.report (K5bInd3.EffErr.openingOf K5bInd3.EffErr.espText.1 K5bInd3.EffErr.espText.2)).endsWith "facts true"
#guard !(K5bInd3.EffErr.report (K5bInd3.EffErr.openingOf K5bInd3.EffErr.noneText.1 K5bInd3.EffErr.noneText.2)).endsWith "facts true"
