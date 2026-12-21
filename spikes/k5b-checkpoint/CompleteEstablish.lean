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
import Kernel.Laws.Step.Release
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Compensation
import Kernel.Run

/-! # Spike (K5b final checkpoint, G2): M16 `Establishing` for the `complete` kind

The `complete` unit runs the one completion pipeline (`Step.complete`), absorbs a sole completion it queued (a second run
of the pipeline) and concludes. Its (E) reduces to one frame of the pipeline (`Quietly`): the queue kept, no occurrence
of the element role added but the ones the state had, and the batch extended only by signals that complete no waiting
Task of the state reached (`completeUnit_establishes`). The frame's discharge for the registered pipeline follows, stage
by stage. The wait-frame helpers for the conclusion's hooks are gate 2c's (`spikes/k5b-induction3/EstablishKinds.lean`),
copied, since a spike imports no spike.

Run from the repository root: `./scripts/lake.sh env lean spikes/k5b-checkpoint/CompleteEstablish.lean`. -/

namespace K5bCPC

open Kernel Kernel.Step Kernel.Laws Kernel.Laws.Step Kernel.Laws.State

/-! ## Gate 2c's conclusion frames (copied) -/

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

def CancelledFrame (hooks : Hooks) : Prop :=
  ∀ ctx occurrence state after, hooks.cancelled ctx occurrence state = .ok after →
    after.queuedSignals = state.queuedSignals ∧ after.batchSignals = state.batchSignals ∧
      ∀ o ∈ after.occurrences, o ∈ state.occurrences

/-- What a cancelled occurrence's end listeners keep: the queue, the batch, the occurrences and the draft's
cancellations. -/
def NoticeFrame (before after : State) : Prop :=
  after.queuedSignals = before.queuedSignals ∧ after.batchSignals = before.batchSignals ∧
    after.occurrenceMap = before.occurrenceMap ∧ after.draft.cancelled = before.draft.cancelled ∧
      after.openItems = before.openItems ∧ after.slots = before.slots

theorem noticeFrames : Laws.Listeners.Frames NoticeFrame where
  refl _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  trans one two := ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1, two.2.2.2.1.trans one.2.2.2.1,
    two.2.2.2.2.1.trans one.2.2.2.2.1, two.2.2.2.2.2.trans one.2.2.2.2.2⟩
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
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ran

/-- The registered end listeners of a cancelled occurrence keep the notice frame. -/
theorem registered_cancelled_notice {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Registry.hooks.cancelled ctx occurrence state = .ok after) : NoticeFrame state after := by
  rw [Laws.Registry.hooks_cancelled] at ran
  exact (Laws.Listeners.cancelledEnds_keeps (inv := fun _ => True) noticeFrames
    (fun _ _ _ _ _ _ _ _ _ wrote => by
      rw [Laws.Registry.listenersHooks_apply] at wrote
      exact ⟨trivial, applyOps_notice wrote⟩)
    (fun _ chain _ => by rw [rewriteFrames_eq]; exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩) trivial ran).2

/-- `WaitingHooks.cancelled` for the registered hooks. -/
theorem registered_waiting_cancelled {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Registry.hooks.cancelled ctx occurrence state = .ok after) : after.draft.cancelled = state.draft.cancelled :=
  (registered_cancelled_notice ran).2.2.2.1

/-- A notice frame is a wait frame that keeps the batch. -/
theorem NoticeFrame.waits {before after : State} (frame : NoticeFrame before after) :
    WaitFrame before after ∧ after.batchSignals = before.batchSignals :=
  ⟨⟨fun _ held => by unfold HoldsItem; rw [frame.2.2.2.2.1]; exact held, fun _ member => occurrences_of_map frame.2.2.1 member,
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
  (WaitFrame start s ∧ s.slots = start.slots) ∧ ∃ fires, s.batchSignals = start.batchSignals ++ fires ∧ ∀ signal ∈ fires, ∃ item fired, signal = .fire item fired

theorem noticed_rekind {start s : State} (kept : Noticed start s) (id : ItemKey) (kind : OpenKind) :
    Noticed start (s.rekindItem id kind) := by
  obtain ⟨⟨frame, runs⟩, fires, batched, only⟩ := kept
  refine ⟨⟨⟨fun o held => rekindItem_holds _ _ _ o (frame.holds o held), fun o member => frame.occurrences o ?_, ?_, ?_⟩,
    by rw [rekindItem_eq]; exact runs⟩, fires, ?_, only⟩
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
    obtain ⟨⟨frame, runs⟩, fires, batched, only⟩ := kept
    refine ⟨⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, runs⟩, fires ++ [.fire item.id (.condition write)], ?_, ?_⟩
    · show s.batchSignals ++ [_] = _
      rw [batched, List.append_assoc]
    · intro signal inside
      rcases List.mem_append.mp inside with old | new
      · exact only signal old
      · exact ⟨item.id, .condition write, List.mem_singleton.mp new⟩

/-- `Subscriptions.offerBeside` keeps the wait frame and queues Conditional firings only (gate 2c's proof of
`registered_waiting_written`, for any `skip`). -/
theorem noticed_offerBeside {skip : OpenItem → Bool} {ctx : Ctx} {writes : List WriteEvent} {state after : State}
    {wrote : List OpenItem} (folded : Feature.Subscriptions.offerBeside skip ctx writes state = .ok (after, wrote)) :
    Noticed state after := by
  unfold Feature.Subscriptions.offerBeside at folded
  refine Laws.foldlM_holds (holds := fun pair => Noticed state pair.1) _ ?_ _ (after, _)
    ⟨⟨WaitFrame.refl _, rfl⟩, [], by simp, by simp⟩ folded
  intro ⟨current, earlier⟩ write next _ kept stepped
  obtain ⟨⟨evaluated, fired⟩, inner, stepped⟩ := Laws.ok_bind stepped
  obtain ⟨⟨firings, dropped⟩, resolved, stepped⟩ := Laws.ok_bind stepped
  cases stepped
  have evaluatedKept := Laws.foldlM_holds (holds := fun pair => Noticed state pair.1) _ ?step _ _ kept inner
  · refine noticed_fireAll ?_ _ _
    obtain ⟨⟨frame, runs⟩, fires, batched, only⟩ := evaluatedKept
    rw [recordDropped_eq]
    exact ⟨⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, runs⟩, fires, batched, only⟩
  case step =>
    intro ⟨current, fired⟩ ⟨item, trigger⟩ next _ kept stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := Laws.ok_bind stepped
    cases stepped
    exact noticed_evaluate kept evaluation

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
  obtain ⟨⟨frame, -⟩, rest⟩ := noticed_offerBeside folded
  exact ⟨frame, rest⟩

/-- `WaitingHooks.writeOutputs` for the registered hooks. -/
theorem registered_waiting_writeOutputs {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {writer : Writer} {state after : State} (ran : Registry.hooks.writeOutputs ctx scope writes writer state = .ok after) :
    WaitFrame state after ∧ after.batchSignals = state.batchSignals ∧
      after.slots = state.slots := by
  rw [Laws.Registry.hooks_writeOutputs] at ran
  exact Laws.Data.writeOutputs_induction (fun t => WaitFrame state t ∧ t.batchSignals = state.batchSignals ∧
      t.slots = state.slots)
    (fun s offered target name value ⟨frame, batched, runs⟩ => by
      rcases setVariableAs_cases s offered target name value with same | same <;> rw [same] <;>
        exact ⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, batched, runs⟩)
    (fun s facts ⟨frame, batched, runs⟩ => by
      rw [recordWrites_eq]; exact ⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, batched, runs⟩)
    (fun s target name ⟨frame, batched, runs⟩ => by
      rw [holdTransient_eq]; exact ⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, batched, runs⟩)
    ⟨WaitFrame.refl _, rfl, rfl⟩ ran

/-- **`WaitingHooks Registry.hooks`**, every field discharged: the premise of `writeUnit_establishes`,
`cancelUnit_establishes`, `pending_reachable`, `holds_reachable` and `noWithdrawal` for the registered hooks. -/
theorem registered_waitingHooks : WaitingHooks Registry.hooks where
  writeOutputs _ _ _ _ _ _ ran := ⟨(registered_waiting_writeOutputs ran).1, (registered_waiting_writeOutputs ran).2.1⟩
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

/-! ## The pipeline frame and the reduction -/

/-- `sig` completes no waiting Task of `t`. -/
def Unwaiting (waits : Work → Bool) (program : Program) (t : State) (sig : Signal) : Prop :=
  ∀ o leave writes rule, sig = .complete o leave writes rule → ¬ WaitingTask waits program t o

/-- `o` names an element the program declares an Event. -/
def EventNamed (program : Program) (o : OccurrenceId) : Prop :=
  ((program.element? o.element).bind (·.event?)).isSome = true

/-- A signal completes only an occurrence of an Event, if any. -/
def Calm (program : Program) (sig : Signal) : Prop := ∀ o l w r, sig = .complete o l w r → EventNamed program o

/-- Every compensation run of `u` resumes an Event, if it completes one (`ResumesEvent.runs`). -/
def RunsEvent (program : Program) (u : State) : Prop :=
  ∀ run ∈ u.slots.compensation.runs, ResumeEvent program run.resume

/-- Every occurrence of the element role `t` holds stands for one of `s` of its identity, element and role. -/
def Tracked (s t : State) : Prop :=
  ∀ occ ∈ t.occurrences, occ.role = .element →
    ∃ occ' ∈ s.occurrences, occ'.id = occ.id ∧ occ'.element = occ.element ∧ occ'.role = .element

theorem Tracked.refl (s : State) : Tracked s s := fun occ member role => ⟨occ, member, rfl, rfl, role⟩

theorem Tracked.trans {s t u : State} (one : Tracked s t) (two : Tracked t u) : Tracked s u := by
  intro occ member role
  obtain ⟨occ', member', id', element', role'⟩ := two occ member role
  obtain ⟨occ'', member'', id'', element'', role''⟩ := one occ' member' role'
  exact ⟨occ'', member'', id''.trans id', element''.trans element', role''⟩

theorem Tracked.of_subset {s t : State} (within : ∀ occ ∈ t.occurrences, occ ∈ s.occurrences) : Tracked s t :=
  fun occ member role => ⟨occ, within occ member, rfl, rfl, role⟩

/-- A waiting Task of `t` is one of `s`, for `t` tracked by `s`. -/
theorem Tracked.waiting {waits : Work → Bool} {program : Program} {s t : State} (tracked : Tracked s t) {o : OccurrenceId}
    (waiting : WaitingTask waits program t o) : WaitingTask waits program s o := by
  obtain ⟨occ, member, named, role, header, payload, found, waits'⟩ := waiting
  obtain ⟨occ', member', id', element', role'⟩ := tracked occ member role
  exact ⟨occ', member', id'.trans named, role', header, payload, element' ▸ found, waits'⟩

theorem Unwaiting.later {waits : Work → Bool} {program : Program} {t u : State} {sig : Signal}
    (quiet : Unwaiting waits program t sig) (tracked : Tracked t u) : Unwaiting waits program u sig :=
  fun o leave writes rule same waiting => quiet o leave writes rule same (tracked.waiting waiting)

/-- **What the completion pipeline keeps and adds** of the state it ran on: the queue, the occurrences of the element
role, and a batch extended by signals none of which completes a waiting Task of the state it leaves. -/
structure Quietly (waits : Work → Bool) (program : Program) (s t : State) : Prop where
  queued : t.queuedSignals = s.queuedSignals
  tracked : Tracked s t
  appended : ∃ xs, t.batchSignals = s.batchSignals ++ xs ∧ ∀ sig ∈ xs, Unwaiting waits program t sig ∨ Calm program sig

theorem Quietly.refl {waits : Work → Bool} {program : Program} (s : State) : Quietly waits program s s :=
  ⟨rfl, Tracked.refl s, [], by simp, by simp⟩

theorem Quietly.trans {waits : Work → Bool} {program : Program} {s t u : State} (one : Quietly waits program s t)
    (two : Quietly waits program t u) : Quietly waits program s u := by
  obtain ⟨q1, t1, xs, b1, u1⟩ := one
  obtain ⟨q2, t2, ys, b2, u2⟩ := two
  refine ⟨q2.trans q1, t1.trans t2, xs ++ ys, by rw [b2, b1, List.append_assoc], fun sig member => ?_⟩
  rcases List.mem_append.mp member with old | new
  · exact (u1 sig old).imp (·.later t2) id
  · exact u2 sig new

/-- An occurrence of an element the program declares an Event is no waiting Task (gate 2c's `not_waiting_of_event`). -/
theorem not_waiting_of_event {waits : Work → Bool} {program : Program} {s : State} {o : OccurrenceId}
    (elements : ∀ occurrence ∈ s.occurrences, occurrence.id.element = occurrence.element)
    (event : EventNamed program o) : ¬ WaitingTask waits program s o := by
  rintro ⟨occurrence, member, same, -, header, payload, found, -⟩
  unfold EventNamed at event
  rw [← same, elements occurrence member, found] at event
  simp [Element.event?] at event

/-- The pipeline frame for one program's registered pipeline: every committed run of the completion pipeline on a state
`inv` holds keeps `Quietly`. -/
def PipelineQuietly (waits : Work → Bool) (ctx : Ctx) (inv : State → Prop) : Prop :=
  ∀ id leave outputs rule t t', inv t →
    complete Registry.hooks ctx id leave outputs rule [] t = .ok t' → Quietly waits ctx.program t t' ∧ inv t'

/-- **The reduction: a `complete` unit establishes (E) vacuously** where its pipeline keeps `Quietly`: every waiting
completion it leaves was queued before at another key, of a Task waiting then. Its pipeline runs once, and once more on
the sole completion it queued (`Step.absorb`); the conclusion's hooks keep the queue and the occurrences, and queue only
Conditional firings and releases (gate 2c's frames). -/
theorem completeUnit_establishes {waits : Work → Bool} {ctx : Ctx} {P : FeatureSlots → Prop}
    (pipeline : PipelineQuietly waits ctx (fun u => RunsEvent ctx.program u ∧ P u.slots))
    {key batch key' : UnitKey} {id : OccurrenceId} {leave : Leave} {outputs : Outputs} {rule : WriteRule}
    {s after : State} (quiet : Quiet s) (runsEvent : RunsEvent ctx.program s) (start : P s.slots)
    (elements : ∀ occurrence ∈ after.occurrences, occurrence.id.element = occurrence.element) (d : Option UnitKey)
    (ran : runEnabled Registry.hooks ctx (.signal key (.complete id leave outputs rule) batch) s = .ok (key', after)) :
    Establishes waits ctx.program s key' d after := by
  obtain ⟨same, stepped⟩ := runEnabled_signal ran
  subst key'
  obtain ⟨-, -, steps⟩ := microStep_ok stepped
  obtain ⟨next, absorbed, body, absorbs, concluded⟩ := steps
  rw [dispatchSignal_eq] at body
  obtain ⟨-, -, run⟩ := perform_ok body
  simp only [signalWork] at run
  obtain ⟨first, firstRuns⟩ := pipeline _ _ _ _ _ _ (by exact ⟨fun run member => runsEvent run member, start⟩) run
  -- the absorbed completion, if any, runs the pipeline once more on the batch the unit began with, which is empty
  have empty : ({ s with queuedSignals := s.queuedSignals.erase key } : State).batchSignals.length = 0 := by simp [quiet.2]
  rw [empty] at absorbs
  have whole : Quietly waits ctx.program { s with queuedSignals := s.queuedSignals.erase key, issuing := key, issueNext := 0 }
      absorbed := by
    rcases absorb_ok absorbs with rfl | ⟨o, l, w, r, -, again⟩
    · exact first
    · have second := (pipeline _ _ _ _ _ _ (by exact ⟨fun run member => firstRuns.1 run member, firstRuns.2⟩) again).1
      refine Quietly.trans ?_ second
      obtain ⟨q, t, xs, b, -⟩ := first
      exact ⟨q, fun occ member role => t occ member role, [], by simp [quiet.2], by simp⟩
  obtain ⟨wq, wt, xs, wb, wu⟩ := whole
  obtain ⟨notified, written, grouped, steps⟩ := conclude_ok concluded
  obtain ⟨folded, ⟨offered, wrote, released⟩, groups, made⟩ := steps
  obtain ⟨cancelled, folded, ended⟩ := folded.parts
  obtain ⟨fq, fb, fo⟩ := cancelled_fold_frame registered_cancelledFrame _ _ _ folded
  obtain ⟨heard, heardBatch⟩ : WaitFrame cancelled notified ∧ notified.batchSignals = cancelled.batchSignals := by
    rcases processEnd_ok ended with rfl | ⟨_, ran⟩
    · exact ⟨WaitFrame.refl _, rfl⟩
    · exact registered_waitingHooks.processListen _ _ _ _ ran
  obtain ⟨notice, fires, appended, onlyFires⟩ := registered_waitingHooks.written _ _ _ _ wrote
  subst made
  have shape := released.trans (queueReleases_eq _ _ _)
  have batchW : written.batchSignals = (xs ++ fires) ++ (releases ctx notified.writes offered).map (.release ·.id) := by
    rw [shape, appended, heardBatch, fb, wb]; simp [quiet.2]
  have queue : written.queuedSignals = s.queuedSignals.erase key := by
    rw [shape, notice.queued, heard.queued, fq, wq]
  have occurrenceMap : written.occurrenceMap = offered.occurrenceMap := by rw [shape]
  have later : Tracked absorbed ({ written.queueBatch key grouped with issuing := .ofRoot .seed, issueNext := 0 } : State) :=
    Tracked.of_subset fun occurrence member =>
      fo _ (heard.occurrences _ (notice.occurrences _
        (occurrences_of_map occurrenceMap (occurrences_of_map (by simp [queueBatch_grouped_eq]) member))))
  have tracked : Tracked s ({ written.queueBatch key grouped with issuing := .ofRoot .seed, issueNext := 0 } : State) :=
    (Tracked.of_subset fun occurrence member => member).trans (wt.trans later)
  intro k o queued waiting fresh
  obtain ⟨l, ws, r, at_⟩ := queued
  simp only [queueBatch_grouped_eq] at at_
  rcases fold_insert_found (f := batchKey key grouped) (fun _ _ => rfl) _ _ at_ with old | ⟨x, member, -, named⟩
  · rw [queue, Std.ExtTreeMap.getElem?_erase] at old
    split at old
    · cases old
    · rename_i apart
      exact (fresh ⟨⟨l, ws, r, old⟩, tracked.waiting waiting,
        fun same => apart (by rw [same]; exact Std.ReflCmp.compare_self)⟩).elim
  · have inside := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
    rw [named, batchW, List.mem_append, List.mem_append] at inside
    rcases inside with (ours | fired) | queuedRelease
    · rcases wu _ ours with unwaiting | calm
      · exact (unwaiting.later later o l ws r rfl waiting).elim
      · exact (not_waiting_of_event elements (calm o l ws r rfl) waiting).elim
    · obtain ⟨_, _, h⟩ := onlyFires _ fired; cases h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp queuedRelease; cases h

/-! ## The registered pipeline's stages -/

/-- The compensation runs and the Multi-Instance records of `u` are ones `t` holds: every run's resume stays one the start
held (`RunsEvent`), and a body's run is the one it had. -/
structure SlotsSub (t u : State) : Prop where
  runs : ∀ run ∈ u.slots.compensation.runs, run ∈ t.slots.compensation.runs
  bodies : ∀ (k : OccurrenceId) (r : MultiInstanceRecord), u.slots.multiInstanceMap[k]? = some r →
    t.slots.multiInstanceMap[k]? = some r

theorem SlotsSub.of_eq {t u : State} (same : u.slots = t.slots) : SlotsSub t u :=
  ⟨fun run member => by rw [same] at member; exact member, fun k r found => by rw [same] at found; exact found⟩

theorem SlotsSub.of_parts {t u : State} (runMap : u.slots.compensation.runMap = t.slots.compensation.runMap)
    (bodies : u.slots.multiInstanceMap = t.slots.multiInstanceMap) : SlotsSub t u :=
  ⟨fun run member => by rw [runs_eq, runMap] at member; exact member, fun k r found => by rw [bodies] at found; exact found⟩

theorem SlotsSub.refl (t : State) : SlotsSub t t := SlotsSub.of_eq rfl

theorem SlotsSub.trans {t u v : State} (one : SlotsSub t u) (two : SlotsSub u v) : SlotsSub t v :=
  ⟨fun run member => one.runs run (two.runs run member), fun k r found => one.bodies k r (two.bodies k r found)⟩

/-- A stage that keeps the queue, adds no occurrence of the element role and appends no completion. -/
structure Plain (t u : State) : Prop where
  queued : u.queuedSignals = t.queuedSignals
  tracked : Tracked t u
  appended : ∃ xs, u.batchSignals = t.batchSignals ++ xs ∧ ∀ sig ∈ xs, ∀ o l w r, sig ≠ .complete o l w r
  /-- The compensation runs and the Multi-Instance runs only shrink. -/
  slots : SlotsSub t u

theorem Plain.refl (t : State) : Plain t t := ⟨rfl, Tracked.refl t, ⟨[], by simp, by simp⟩, SlotsSub.refl t⟩

theorem Plain.trans {t u v : State} (one : Plain t u) (two : Plain u v) : Plain t v := by
  obtain ⟨q1, t1, ⟨xs, b1, n1⟩, r1⟩ := one
  obtain ⟨q2, t2, ⟨ys, b2, n2⟩, r2⟩ := two
  refine ⟨q2.trans q1, t1.trans t2, ⟨xs ++ ys, by rw [b2, b1, List.append_assoc], fun sig member => ?_⟩,
    r1.trans r2⟩
  rcases List.mem_append.mp member with old | new
  · exact n1 sig old
  · exact n2 sig new

theorem Plain.of_eq {t u : State} (queued : u.queuedSignals = t.queuedSignals)
    (within : ∀ occ ∈ u.occurrences, occ ∈ t.occurrences) (batch : u.batchSignals = t.batchSignals)
    (slots : SlotsSub t u) : Plain t u :=
  ⟨queued, Tracked.of_subset within, ⟨[], by simp [batch], by simp⟩, slots⟩

theorem Plain.of_map {t u : State} (queued : u.queuedSignals = t.queuedSignals) (map : u.occurrenceMap = t.occurrenceMap)
    (batch : u.batchSignals = t.batchSignals) (slots : u.slots = t.slots) :
    Plain t u :=
  Plain.of_eq queued (fun _ member => occurrences_of_map map member) batch (SlotsSub.of_eq slots)

theorem Plain.signal (t : State) (sig : Signal) (other : ∀ o l w r, sig ≠ .complete o l w r) : Plain t (t.signal sig) :=
  ⟨by rw [signal_eq], Tracked.of_subset fun _ member => occurrences_of_map (by rw [signal_eq]) member, ⟨[sig],
    by rw [signal_eq], by simpa using other⟩, SlotsSub.of_eq (by rw [signal_eq])⟩

theorem Plain.ofWait {t u : State} (frame : WaitFrame t u) (batch : u.batchSignals = t.batchSignals)
    (slots : u.slots = t.slots) : Plain t u :=
  Plain.of_eq frame.queued frame.occurrences batch (SlotsSub.of_eq slots)

theorem Plain.ofNoticed {t u : State} (noticed : Noticed t u) : Plain t u := by
  obtain ⟨⟨frame, slots⟩, fires, batch, only⟩ := noticed
  refine ⟨frame.queued, Tracked.of_subset frame.occurrences, ⟨fires, batch, fun sig member o l w r same => ?_⟩,
    SlotsSub.of_eq slots⟩
  obtain ⟨_, _, h⟩ := only sig member
  rw [h] at same; cases same

theorem Plain.quietly {waits : Work → Bool} {program : Program} {t u : State} (plain : Plain t u) :
    Quietly waits program t u := by
  obtain ⟨q, tr, ⟨xs, b, n⟩, -⟩ := plain
  exact ⟨q, tr, xs, b, fun sig member => .inl fun o l w r same => absurd same (n sig member o l w r)⟩

theorem RunsEvent.sub {program : Program} {t u : State} (holds : RunsEvent program t)
    (runs : ∀ run ∈ u.slots.compensation.runs, run ∈ t.slots.compensation.runs) : RunsEvent program u :=
  fun run member => holds run (runs run member)

theorem Plain.both {waits : Work → Bool} {program : Program} {t u : State} (plain : Plain t u)
    (holds : RunsEvent program t) : Quietly waits program t u ∧ RunsEvent program u :=
  ⟨plain.quietly, holds.sub plain.slots.runs⟩

/-- `State.startReserved` replaces the occurrence by its begun self: same identity, element and role. -/
theorem plain_startReserved (t : State) (occ : Occurrence) (sourceType : String) (member : occ ∈ t.occurrences) :
    Plain t (t.startReserved occ sourceType).1 := by
  unfold State.startReserved
  split
  · exact Plain.refl t
  · refine ⟨rfl, fun o inside role => ?_, ⟨[], by simp [State.recordStart], by simp⟩,
      SlotsSub.of_eq (by simp [State.recordStart])⟩
    simp only [State.recordStart] at inside
    rw [occurrences_eq, mem_occurrenceList] at inside
    obtain ⟨k, found⟩ := inside
    rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found
      exact ⟨occ, member, rfl, rfl, role⟩
    · exact ⟨o, by rw [occurrences_eq, mem_occurrenceList]; exact ⟨k, found⟩, rfl, rfl, role⟩

theorem foldl_erase_sub {m : OccurrenceMap} {k : OccurrenceId} {o : Occurrence} :
    ∀ (l : List OccurrenceId), (l.foldl (·.erase ·) m)[k]? = some o → m[k]? = some o := by
  intro l
  induction l generalizing m with
  | nil => exact id
  | cons x rest ih =>
    intro h
    have := ih h
    rw [Std.ExtTreeMap.getElem?_erase] at this
    split at this
    · cases this
    · exact this

theorem plain_disarm (t : State) (host : OccurrenceId) : Plain t (t.disarm host) := by
  refine Plain.of_eq (by simp [State.disarm]) (fun o inside => ?_) (by simp [State.disarm])
    (SlotsSub.of_eq (by simp [State.disarm]))
  simp only [State.disarm] at inside
  rw [occurrences_eq, mem_occurrenceList] at inside ⊢
  obtain ⟨k, found⟩ := inside
  exact ⟨k, foldl_erase_sub _ found⟩

theorem plain_closeOwnItems (t : State) (id : OccurrenceId) : Plain t (t.closeOwnItems id) :=
  Plain.of_map (by rw [closeOwnItems_def]) (by rw [closeOwnItems_def]) (by rw [closeOwnItems_def])
    (by rw [closeOwnItems_def])

theorem leaveScope_runs (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    ∀ run ∈ (s.leaveScope le scope).slots.compensation.runs, run ∈ s.slots.compensation.runs := fun run member => by
  rw [(leaveScope_slots s scope).2.2, clearInside_runs] at member
  exact (List.mem_filter.mp member).1

theorem removeOccurrence_runs (s : State) (le : Issue → Issue → Bool) (id : OccurrenceId) :
    ∀ run ∈ (s.removeOccurrence le id).slots.compensation.runs, run ∈ s.slots.compensation.runs := by
  rw [removeOccurrence_def]
  have base : ∀ run ∈ (State.withoutRecord s id).slots.compensation.runs, run ∈ s.slots.compensation.runs :=
    fun run member => by simpa [State.withoutRecord] using member
  generalize ((s.ownedBy id).mergeSort _) = scopes
  generalize State.withoutRecord s id = t at base
  induction scopes generalizing t with
  | nil => exact base
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    exact ih _ fun run member => base run (leaveScope_runs t le entry.id run member)

theorem removeOccurrence_bodies (s : State) (le : Issue → Issue → Bool) (id : OccurrenceId) :
    ∀ (k : OccurrenceId) (r : MultiInstanceRecord), (s.removeOccurrence le id).slots.multiInstanceMap[k]? = some r →
      s.slots.multiInstanceMap[k]? = some r := by
  rw [removeOccurrence_def]
  have base : ∀ (k : OccurrenceId) (r : MultiInstanceRecord), (State.withoutRecord s id).slots.multiInstanceMap[k]? = some r →
      s.slots.multiInstanceMap[k]? = some r :=
    fun k r found => by simpa [State.withoutRecord] using found
  generalize ((s.ownedBy id).mergeSort _) = scopes
  generalize State.withoutRecord s id = t at base
  induction scopes generalizing t with
  | nil => exact base
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    exact ih _ fun k r found => base k r (leaveScope_records (le := le) entry.id found)

theorem plain_removeOccurrence (t : State) (le : Issue → Issue → Bool) (id : OccurrenceId) :
    Plain t (t.removeOccurrence le id) :=
  have ⟨q, b, o⟩ := removeOccurrence_signalsKept t le id
  Plain.of_eq q o b ⟨removeOccurrence_runs t le id, removeOccurrence_bodies t le id⟩

theorem plain_recordEnd (t : State) (key : OccurrenceKey) (terminal : Terminal) : Plain t (t.recordEnd key terminal) :=
  Plain.of_map (by rw [recordEnd_eq]) (by rw [recordEnd_eq]) (by rw [recordEnd_eq]) (by rw [recordEnd_eq])

theorem plain_markOffered (listened : Listened) (heard t : State) : Plain t (markOffered listened heard t) := by
  rcases markOffered_cases listened heard t with h | h <;> rw [h]
  · exact Plain.refl t
  · exact Plain.of_map rfl rfl rfl rfl

theorem plain_raiseCarrying (t : State) (event : Raised) (origin : Origin) : Plain t (t.raiseCarrying event origin) := by
  rw [raiseCarrying_eq]
  refine (Plain.of_map ?_ ?_ ?_ ?_).trans (Plain.signal _ _ (fun _ _ _ _ h => by cases h))
  all_goals simp [carryUnoffered_eq]

theorem plain_markEndRaised (t : State) (id : OccurrenceId) : Plain t (t.markEndRaised id) :=
  Plain.of_map (by rw [markEndRaised_eq]) (by rw [markEndRaised_eq]) (by rw [markEndRaised_eq])
    (by rw [markEndRaised_eq])

/-- The registered end listeners keep `Plain`: their writes keep the notice frame, their raise queues a `raise`. -/
theorem plain_listen {ctx : Ctx} {occurrence : Occurrence} {leave : Option Leave} {carried : List WriteEvent}
    {t0 state after : State} {outcome : Listened} (holds : Plain t0 state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true)
    (ran : Registry.hooks.listen ctx occurrence leave carried state = .ok (after, outcome)) : Plain t0 after := by
  rw [Laws.Registry.hooks_listen] at ran
  refine (Laws.Listeners.listen_keeps (inv := Plain t0) (taken := fun _ _ _ _ => True) (frame := NoticeFrame)
    (program := ctx.program) ?ops noticeFrames ?writes holds member begun ran).1
  case ops =>
    exact {
      raise := fun state occurrence code message marked carried kept _ _ => by
        refine kept.trans (Plain.trans ?_ (plain_raiseCarrying _ _ _))
        split
        · exact plain_markEndRaised _ _
        · exact Plain.refl _
      raiseTaken := fun state flow record scope source code message kept _ _ =>
        kept.trans (plain_raiseCarrying _ _ _) }
  case writes =>
    intro held own source operations chain state after kept _ wrote
    rw [Laws.Registry.listenersHooks_apply] at wrote
    have frame := applyOps_notice wrote
    exact ⟨kept.trans (Plain.of_map frame.1 frame.2.2.1 frame.2.1 frame.2.2.2.2.2), frame⟩

theorem plain_evaluateBegun {ctx : Ctx} {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId}
    {writes : List WriteEvent} {state after : State} {interrupted : Bool}
    (ran : Registry.hooks.evaluateBegun ctx host boundaries opened writes state = .ok (after, interrupted)) :
    Plain state after := by
  rw [Laws.Registry.hooks_evaluateBegun] at ran
  unfold Feature.Subscriptions.evaluateBegun at ran
  obtain ⟨⟨offered, wrote⟩, beside, ran⟩ := Laws.ok_bind ran
  have one := noticed_offerBeside beside
  dsimp only at ran
  split at ran
  · cases ran; exact Plain.ofNoticed one
  obtain ⟨⟨evaluated, fired⟩, items, ran⟩ := Laws.ok_bind ran
  unfold Feature.Subscriptions.evaluateItems at items
  obtain ⟨⟨firings, dropped⟩, -, ran⟩ := Laws.ok_bind ran
  cases ran
  have two := Laws.foldlM_holds (holds := fun pair => Noticed state pair.1) _ (fun ⟨current, fired⟩ item next _ kept stepped => by
      dsimp only at stepped
      split at stepped
      · cases stepped; exact kept
      · obtain ⟨⟨e, f⟩, evaluation, stepped⟩ := Laws.ok_bind stepped
        cases stepped
        exact noticed_evaluate kept evaluation) _ _ one items
  refine Plain.ofNoticed (noticed_fireAll ?_ _ _)
  obtain ⟨⟨frame, runs⟩, fires, batched, only⟩ := two
  rw [recordDropped_eq]
  exact ⟨⟨⟨frame.holds, frame.occurrences, frame.queued, frame.cancelled⟩, runs⟩, fires, batched, only⟩

theorem plain_evaluateTaken {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List WriteEvent} {state after : State}
    {interrupted : Bool} (ran : Registry.hooks.evaluateTaken ctx scope writes state = .ok (after, interrupted)) :
    Plain state after := by
  rw [Laws.Registry.hooks_evaluateTaken] at ran
  unfold Feature.Subscriptions.evaluateTaken at ran
  obtain ⟨⟨offered, wrote⟩, beside, ran⟩ := Laws.ok_bind ran
  cases ran
  exact Plain.ofNoticed (noticed_offerBeside beside)

theorem plain_writeOutputs {ctx : Ctx} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    {state after : State} (ran : Registry.hooks.writeOutputs ctx scope writes writer state = .ok after) : Plain state after :=
  have ⟨frame, batch, slots⟩ := registered_waiting_writeOutputs ran
  Plain.ofWait frame batch slots

theorem plain_completed {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Registry.hooks.completed ctx occurrence state = .ok after) : Plain state after := by
  rw [Laws.Registry.hooks_completed] at ran
  unfold Feature.Compensation.completed at ran
  revert ran
  split
  · intro ran; cases ran; exact Plain.refl _
  dsimp only
  split
  · intro ran; cases ran; exact Plain.refl _
  split
  · intro ran; cases ran
    exact Plain.of_eq (by simp [retain_eq]) (fun _ m => occurrences_of_map (by simp [retain_eq]) m) (by simp [retain_eq])
      (SlotsSub.of_parts (by simp [retain_eq]) (by simp [retain_eq]))
  · intro ran; cases ran
    exact Plain.of_eq (by simp [retain_eq, issuePosition_eq])
      (fun _ m => occurrences_of_map (by simp [retain_eq, issuePosition_eq]) m) (by simp [retain_eq, issuePosition_eq])
      (SlotsSub.of_parts (by simp [retain_eq, issuePosition_eq]) (by simp [retain_eq, issuePosition_eq]))

/-- An opened subscription of a site whose role is not the element's adds no occurrence of the element role. -/
theorem plain_openSubscription (t : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource) (role : site.role ≠ .element) :
    Plain t (t.openSubscription kind element scope site released).1 := by
  rw [openSubscription_eq t kind element scope site released, putItem_eq]
  have ⟨q, b⟩ := reserve_signals t element scope site.role .flow released
  refine ⟨by simpa using q, fun o inside r => ?_, ⟨[], by simpa using b, by simp⟩,
    SlotsSub.of_eq (by simp [State.reserve, State.activate, State.issueOccurrence, State.issue])⟩
  have inside' : o ∈ (t.reserve element scope site.role .flow released).1.occurrences :=
    occurrences_of_map (by rfl) inside
  simp only [State.reserve, State.activate, State.issueOccurrence, State.issue] at inside'
  rw [occurrences_eq, mem_occurrenceList] at inside'
  obtain ⟨k, found⟩ := inside'
  rw [Std.ExtTreeMap.getElem?_insertIfNew] at found
  split at found
  · cases found; exact absurd r role
  · exact ⟨o, by rw [occurrences_eq, mem_occurrenceList]; exact ⟨k, found⟩, rfl, rfl, r⟩

theorem plain_outflow {ctx : Ctx} {occurrence : Occurrence} {leave : Leave} {state after : State}
    (ran : Registry.hooks.outflow ctx occurrence leave state = .ok after) : Plain state after := by
  rw [Laws.Registry.hooks_outflow] at ran
  have leaveBy : ∀ flows t u, Feature.Flow.leaveBy ctx occurrence flows t = .ok u → Plain t u := by
    intro flows t u ran
    unfold Feature.Flow.leaveBy at ran
    obtain ⟨last, -, ran⟩ := Laws.ok_bind ran
    split at ran
    · refine Laws.foldlM_holds (holds := Plain t) _ ?_ _ _ (Plain.refl t) ran
      intro v job w _ kept opened
      unfold Feature.Flow.openJob at opened
      split at opened
      · split at opened
        · cases opened
        · obtain ⟨priority, -, opened⟩ := Laws.ok_bind opened
          cases opened
          exact kept.trans (plain_openSubscription _ _ _ _ _ _ (by simp [ItemSite.role, ItemSite.siteView]))
      · cases opened
    · cases ran
      exact Plain.of_map (by rw [emit_eq]) (by rw [emit_eq]) (by rw [emit_eq]) (by rw [emit_eq])
  unfold Feature.Flow.outflow at ran
  split at ran
  · split at ran
    · cases ran
    · exact leaveBy _ _ _ ran
  · split at ran
    · split at ran
      · cases ran
      · obtain ⟨selected, -, ran⟩ := Laws.ok_bind ran
        exact leaveBy _ _ _ ran
    · cases ran
  · cases ran

theorem lookup_of_found {t : State} {id : OccurrenceId} {occurrence : Occurrence} (found : t.occurrence? id = some occurrence) :
    t.occurrenceMap[occurrence.id]? = some occurrence := by
  have named := (occurrence?_some found).2
  rw [occurrence?_def] at found
  cases h : t.occurrenceMap[id]? with
  | none => rw [h] at found; cases found
  | some o =>
    rw [h] at found
    simp only [Option.filter_some] at found
    split at found
    · cases found; rw [named]; exact h
    · cases found

/-- The begun occurrence stands after its own items close and its unbegun attached reservations go. -/
theorem begun_stands {t : State} {id : OccurrenceId} {occurrence : Occurrence} {sourceType : String}
    (found : t.occurrence? id = some occurrence) :
    (t.startReserved occurrence sourceType).2 ∈
      (((t.startReserved occurrence sourceType).1.closeOwnItems id).disarm (t.startReserved occurrence sourceType).2.id).occurrences ∧
    (t.startReserved occurrence sourceType).2.begun = true := by
  have at_ := lookup_of_found found
  have started : (t.startReserved occurrence sourceType).1.occurrenceMap[(t.startReserved occurrence sourceType).2.id]? =
      some (t.startReserved occurrence sourceType).2 ∧ (t.startReserved occurrence sourceType).2.begun = true := by
    unfold State.startReserved
    split
    · rename_i begun; exact ⟨at_, begun⟩
    · simp [State.recordStart]
  obtain ⟨started, begun⟩ := started
  generalize (t.startReserved occurrence sourceType) = pair at started begun ⊢
  obtain ⟨st, b⟩ := pair
  refine ⟨?_, begun⟩
  have closed : (st.closeOwnItems id).occurrenceMap[b.id]? = some b := by rw [closeOwnItems_def]; exact started
  rw [occurrences_eq, mem_occurrenceList]
  refine ⟨b.id, ?_⟩
  simp only [State.disarm]
  generalize (st.closeOwnItems id) = u at closed ⊢
  have notDropped : ∀ x ∈ (u.attachedItems b.id).filterMap (fun item =>
      ((u.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence), x ≠ b.id := by
    intro x member same
    obtain ⟨item, -, hit⟩ := List.mem_filterMap.mp member
    simp only [Option.map_eq_some_iff] at hit
    obtain ⟨o, hf, named⟩ := hit
    rw [named, same, closed] at hf
    simp at hf
    obtain ⟨rfl, nb⟩ := hf
    simp_all
  generalize ((u.attachedItems b.id).filterMap _) = dropped at notDropped
  induction dropped generalizing u with
  | nil => exact closed
  | cons x rest ih =>
    simp only [List.foldl_cons]
    refine ih (u := { u with occurrenceMap := u.occurrenceMap.erase x }) ?_ (fun y m => notDropped y (List.mem_cons_of_mem _ m))
    show (u.occurrenceMap.erase x)[b.id]? = some b
    rw [Std.ExtTreeMap.getElem?_erase]
    split
    · rename_i eq
      exact absurd (Std.LawfulEqOrd.eq_of_compare eq) (notDropped x List.mem_cons_self)
    · exact closed

/-! ## The compensation continuation -/

/-- What the compensation continuation keeps and adds: the queue, the occurrences of the element role, and a batch
extended by signals that complete only Events. -/
structure Comp (program : Program) (t u : State) : Prop where
  queued : u.queuedSignals = t.queuedSignals
  tracked : Tracked t u
  appended : ∃ xs, u.batchSignals = t.batchSignals ++ xs ∧ ∀ sig ∈ xs, Calm program sig
  bodies : ∀ (k : OccurrenceId) (r : MultiInstanceRecord), u.slots.multiInstanceMap[k]? = some r →
    t.slots.multiInstanceMap[k]? = some r

theorem Comp.refl (program : Program) (t : State) : Comp program t t :=
  ⟨rfl, Tracked.refl t, ⟨[], by simp, by simp⟩, fun _ _ => id⟩

theorem Comp.quietly {waits : Work → Bool} {program : Program} {t u : State} (comp : Comp program t u) :
    Quietly waits program t u := by
  obtain ⟨q, tr, ⟨xs, b, n⟩, -⟩ := comp
  exact ⟨q, tr, xs, b, fun sig member => .inr (n sig member)⟩

theorem Comp.trans {program : Program} {t u v : State} (one : Comp program t u) (two : Comp program u v) :
    Comp program t v := by
  obtain ⟨q1, t1, ⟨xs, b1, n1⟩, m1⟩ := one
  obtain ⟨q2, t2, ⟨ys, b2, n2⟩, m2⟩ := two
  refine ⟨q2.trans q1, t1.trans t2, ⟨xs ++ ys, by rw [b2, b1, List.append_assoc], fun sig member => ?_⟩,
    fun k r found => m1 k r (m2 k r found)⟩
  rcases List.mem_append.mp member with old | new
  · exact n1 sig old
  · exact n2 sig new

theorem Comp.of_plain {program : Program} {t u : State} (plain : Plain t u) : Comp program t u := by
  obtain ⟨q, tr, ⟨xs, b, n⟩, slots⟩ := plain
  exact ⟨q, tr, ⟨xs, b, fun sig member o l w r same => absurd same (n sig member o l w r)⟩, slots.bodies⟩

theorem Comp.signal {program : Program} (t : State) (sig : Signal) (calm : Calm program sig) : Comp program t (t.signal sig) :=
  ⟨by rw [signal_eq], Tracked.of_subset fun _ member => occurrences_of_map (by rw [signal_eq]) member, ⟨[sig],
    by rw [signal_eq], by simpa using calm⟩, fun k r found => by rw [signal_eq] at found; exact found⟩

theorem calm_other {program : Program} {sig : Signal} (other : ∀ o l w r, sig ≠ .complete o l w r) : Calm program sig :=
  fun o l w r same => absurd same (other o l w r)

/-- A step that keeps the run map keeps `RunsEvent`. -/
theorem RunsEvent.same {program : Program} {t u : State} (holds : RunsEvent program t)
    (same : u.slots.compensation.runMap = t.slots.compensation.runMap) : RunsEvent program u := by
  intro run member
  rw [runs_eq, same] at member
  exact holds run member

theorem leaveScope_queued (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).queuedSignals = s.queuedSignals := by
  rw [(leaveScope_eq s scope).1]
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope []
  rw [made]

theorem comp_leaveScope (program : Program) (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    Comp program s (s.leaveScope le scope) :=
  Comp.of_plain (Plain.of_eq (leaveScope_queued s le scope) (fun _ member => (leaveScope_occurrences s scope).subset member)
    (leaveScope_signals s scope) ⟨leaveScope_runs s le scope, fun k r found => leaveScope_records (le := le) scope found⟩)

theorem runsEvent_leaveScope {program : Program} {s : State} (holds : RunsEvent program s) (le : Issue → Issue → Bool)
    (scope : ScopeOccurrenceId) : RunsEvent program (s.leaveScope le scope) := by
  intro run member
  exact holds run (leaveScope_runs s le scope run member)

theorem runsEvent_storeRun {program : Program} {s : State} (holds : RunsEvent program s) (run : CompensationRun)
    (event : ResumeEvent program run.resume) : RunsEvent program (s.storeRun run) := by
  intro other member
  rw [storeRun_eq] at member
  rcases mem_putRun_or member with old | rfl
  · exact holds other old
  · exact event

theorem runsEvent_eraseRun {program : Program} {s : State} (holds : RunsEvent program s) (key : RunKey) :
    RunsEvent program (s.eraseRun key) := by
  intro other member
  rw [eraseRun_eq] at member
  simp only [runs_eq, removeRun_runMap, mem_runList, Std.ExtTreeMap.getElem?_erase] at member
  split at member
  · cases member
  · exact holds other (by rw [runs_eq, mem_runList]; exact member)

theorem runsEvent_unholdRun {program : Program} {s : State} (holds : RunsEvent program s) (key : RunKey)
    (context : ScopeOccurrenceId) : RunsEvent program (s.unholdRun key context) := by
  intro other member
  rw [unholdRun_eq] at member
  simp only [runs_eq, unholdContext_runMap, runList_unhold] at member
  obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
  split
  · exact holds old inside
  · exact holds old inside

theorem comp_slots {program : Program} {t u : State} (queued : u.queuedSignals = t.queuedSignals)
    (map : u.occurrenceMap = t.occurrenceMap) (batch : u.batchSignals = t.batchSignals)
    (bodies : u.slots.multiInstanceMap = t.slots.multiInstanceMap) : Comp program t u :=
  ⟨queued, Tracked.of_subset fun _ member => occurrences_of_map map member, ⟨[], by simp [batch], by simp⟩,
    fun k r found => by rw [bodies] at found; exact found⟩

theorem comp_advanceEnded {program : Program} {state : State} {run : CompensationRun} (key : RunKey) :
    Comp program state (run.leave.elim (state.eraseRun key) fun occurrence => (state.eraseRun key).signal (.cancel occurrence)) ∧
      ((∀ t, RunsEvent program t → RunsEvent program (t.eraseRun key)) →
        RunsEvent program state → RunsEvent program
          (run.leave.elim (state.eraseRun key) fun occurrence => (state.eraseRun key).signal (.cancel occurrence))) := by
  have erased : Comp program state (state.eraseRun key) :=
    comp_slots (by rw [eraseRun_eq]) (by rw [eraseRun_eq]) (by rw [eraseRun_eq]) (by rw [eraseRun_eq])
  cases run.leave with
  | none => exact ⟨erased, fun keep holds => keep _ holds⟩
  | some occurrence =>
    refine ⟨erased.trans (Comp.signal _ _ (calm_other fun _ _ _ _ h => by cases h)), fun keep holds => ?_⟩
    exact RunsEvent.same (keep _ holds) (by simp only [Option.elim, signal_eq])

/-- **The compensation continuation keeps `Comp` and `RunsEvent`**, by induction on the fuel `advance`, `release` and
`beginHandler` share. -/
theorem comp_fuel (ctx : Ctx) : ∀ fuel : Nat,
    (∀ scope trigger state after, RunsEvent ctx.program state →
      Feature.Compensation.advance ctx scope trigger state fuel = .ok after →
        RunsEvent ctx.program after ∧ Comp ctx.program state after) ∧
    (∀ context owner state after, RunsEvent ctx.program state →
      Feature.Compensation.release ctx context owner state fuel = .ok after →
        RunsEvent ctx.program after ∧ Comp ctx.program state after) ∧
    (∀ trigger scope state record after context, RunsEvent ctx.program state →
      Feature.Compensation.beginHandler ctx trigger scope state record fuel = .ok (after, context) →
        RunsEvent ctx.program after ∧ Comp ctx.program state after)
  | 0 => by
    refine ⟨fun _ _ _ _ _ ran => ?_, fun _ _ _ _ _ ran => ?_, fun _ _ _ _ _ _ _ ran => ?_⟩
    · obtain ⟨_, _, h, _⟩ := Laws.Compensation.advance_spec ran; cases h
    · obtain ⟨_, h, _⟩ := Laws.Compensation.release_spec ran; cases h
    · simp [Feature.Compensation.beginHandler] at ran
  | less + 1 => by
    obtain ⟨advanceIH, releaseIH, beginIH⟩ := comp_fuel ctx less
    refine ⟨fun scope trigger state after holds ran => ?_, fun context owner state after holds ran => ?_,
      fun trigger scope state record after context holds ran => ?_⟩
    · -- advance
      obtain ⟨less', run, same, first, branch⟩ := Laws.Compensation.advance_spec ran
      cases same
      have member := first.mem
      have event := holds run member
      rcases branch with ⟨-, -, dropped, ended, rfl, rfl, none', complete', occur', group', raise'⟩ | ⟨started, begun, -, -, -, -, each, rfl⟩
      · obtain ⟨endedComp, endedKeeps⟩ := comp_advanceEnded (program := ctx.program) (state := state) (run := run) { scope, trigger }
        have endedHolds := endedKeeps (fun t h => runsEvent_eraseRun h _) holds
        generalize run.leave.elim _ _ = ended at endedComp endedHolds complete' occur' none' group' raise'
        cases hEnd : run.onEnd with
        | group =>
          obtain ⟨owner, -, released⟩ := group' hEnd
          have ⟨h, c⟩ := releaseIH _ _ _ _ endedHolds released
          exact ⟨h, endedComp.trans c⟩
        | resume resume =>
          cases resume with
          | none => rw [none' hEnd]; exact ⟨endedHolds, endedComp⟩
          | some resume =>
            cases resume with
            | complete o l =>
              rw [complete' o l hEnd]
              refine ⟨RunsEvent.same endedHolds (by rw [signal_eq]), endedComp.trans (Comp.signal _ _ ?_)⟩
              intro o' l' w r same
              cases same
              exact event o l (by simp [CompensationRun.resume, hEnd])
            | occur element at_ l =>
              rw [occur' element at_ l hEnd]
              exact ⟨RunsEvent.same endedHolds (by rw [signal_eq]),
                endedComp.trans (Comp.signal _ _ (calm_other fun _ _ _ _ h => by cases h))⟩
            | raise code message decided =>
              obtain ⟨owner, -, rfl⟩ := raise' code message decided hEnd
              exact ⟨RunsEvent.same endedHolds (by rw [signal_eq]),
                endedComp.trans (Comp.signal _ _ (calm_other fun _ _ _ _ h => by cases h))⟩
      · have began : ∀ {from_ : State} {started : List (ScopeOccurrenceId × Compensable)} {to_ : State},
            Laws.Compensation.BeginsEach (fun current record => Feature.Compensation.beginHandler ctx trigger scope current record less)
              from_ started to_ → RunsEvent ctx.program from_ → RunsEvent ctx.program to_ ∧ Comp ctx.program from_ to_ := by
          intro from_ started to_ each
          induction each with
          | nil state => exact fun h => ⟨h, Comp.refl _ _⟩
          | cons ran _ ih =>
            intro h
            have ⟨h1, c1⟩ := beginIH _ _ _ _ _ _ h ran
            have ⟨h2, c2⟩ := ih h1
            exact ⟨h2, c1.trans c2⟩
        have ⟨h1, c1⟩ := began each holds
        have stored := runsEvent_storeRun h1
          { Feature.Compensation.marked ctx run with
            pending := (Feature.Compensation.marked ctx run).pending.filter fun _ record =>
              !Laws.Compensation.startable ctx (Feature.Compensation.marked ctx run) record
            running := Laws.Compensation.withStarted (Feature.Compensation.marked ctx run).running started } event
        have storedComp : Comp ctx.program begun (begun.storeRun { Feature.Compensation.marked ctx run with
            pending := (Feature.Compensation.marked ctx run).pending.filter fun _ record =>
              !Laws.Compensation.startable ctx (Feature.Compensation.marked ctx run) record
            running := Laws.Compensation.withStarted (Feature.Compensation.marked ctx run).running started }) :=
          comp_slots (by rw [storeRun_eq]) (by rw [storeRun_eq]) (by rw [storeRun_eq]) (by rw [storeRun_eq])
        generalize begun.storeRun _ = st at stored storedComp
        have folded : ∀ (l : List Issue) (t : State), RunsEvent ctx.program t →
            RunsEvent ctx.program (l.foldl (fun current completion => current.signal
              (Feature.Compensation.joinReady (Feature.Compensation.marked ctx run) completion)) t) ∧
            Comp ctx.program t (l.foldl (fun current completion => current.signal
              (Feature.Compensation.joinReady (Feature.Compensation.marked ctx run) completion)) t) := by
          intro l
          induction l with
          | nil => exact fun t h => ⟨h, Comp.refl _ _⟩
          | cons c rest ih =>
            intro t h
            have ⟨h', c'⟩ := ih (t.signal (Feature.Compensation.joinReady (Feature.Compensation.marked ctx run) c))
              (RunsEvent.same h (by rw [signal_eq]))
            refine ⟨h', (Comp.signal _ _ (calm_other fun _ _ _ _ e => ?_)).trans c'⟩
            rw [Laws.Compensation.joinReady_eq] at e; cases e
        exact ⟨(folded (Feature.Compensation.newlyReady ctx run) st stored).1,
          c1.trans (storedComp.trans (folded (Feature.Compensation.newlyReady ctx run) st stored).2)⟩
    · -- release
      obtain ⟨less', same, branch⟩ := Laws.Compensation.release_spec ran
      cases same
      rcases branch with ⟨-, rfl⟩ | advanced
      · rw [Laws.Compensation.holdEnd_eq]
        exact ⟨RunsEvent.same (runsEvent_leaveScope holds _ _) (by rw [signal_eq]),
          (comp_leaveScope _ _ _ _).trans (Comp.signal _ _ (calm_other fun _ _ _ _ h => by cases h))⟩
      · have left := runsEvent_unholdRun (runsEvent_leaveScope holds ctx.positionLe context) owner.key context
        have ⟨h, c⟩ := advanceIH _ _ _ _ left advanced
        have unheld : Comp ctx.program (state.leaveScope ctx.positionLe context)
            ((state.leaveScope ctx.positionLe context).unholdRun owner.key context) :=
          comp_slots (by rw [unholdRun_eq]) (by rw [unholdRun_eq]) (by rw [unholdRun_eq]) (by rw [unholdRun_eq])
        exact ⟨h, ((comp_leaveScope _ _ _ _).trans unheld).trans c⟩
    · -- beginHandler
      have snapshot : ∀ (t : State) subject restored, Comp ctx.program t (t.recordSnapshot subject restored) ∧
          (RunsEvent ctx.program t → RunsEvent ctx.program (t.recordSnapshot subject restored)) := by
        intro t subject restored
        exact ⟨comp_slots (by simp [State.recordSnapshot, recordWrites_eq]) (by simp [State.recordSnapshot, recordWrites_eq])
          (by simp [State.recordSnapshot, recordWrites_eq]) (by simp [State.recordSnapshot, recordWrites_eq]),
          fun h => RunsEvent.same h (by simp [State.recordSnapshot, recordWrites_eq])⟩
      have entered : ∀ (t : State) element parent locals occurrence,
          Comp ctx.program t (t.enterScope element parent locals occurrence false).1 ∧
          (RunsEvent ctx.program t → RunsEvent ctx.program (t.enterScope element parent locals occurrence false).1) := by
        intro t element parent locals occurrence
        rw [enterScope_eq]
        exact ⟨comp_slots rfl rfl rfl rfl, fun h => RunsEvent.same h rfl⟩
      simp only [Feature.Compensation.beginHandler] at ran
      cases hHandler : record.handler with
      | none =>
        simp only [hHandler] at ran
        -- a group's nested run
        rcases hEnter : state.enterScope record.subject scope record.snapshot.toList none with ⟨entered', ctxId⟩
        obtain ⟨c0, h0⟩ := entered state record.subject scope record.snapshot.toList none
        simp only [hEnter] at c0 h0 ran
        obtain ⟨advanced, ranA, ran⟩ := Laws.ok_bind ran
        cases ran
        have ⟨h1, c1⟩ := advanceIH _ _ _ _ (runsEvent_storeRun (h0 holds) _ (by intro o l h; simp at h)) ranA
        obtain ⟨c2, h2⟩ := snapshot advanced record.occurrence record.snapshot
        exact ⟨h2 h1, c0.trans ((comp_slots (by rw [storeRun_eq]) (by rw [storeRun_eq]) (by rw [storeRun_eq]) (by rw [storeRun_eq])).trans
          (c1.trans c2))⟩
      | some handler =>
        simp only [hHandler] at ran
        split at ran
        · cases ran
        · split at ran
          · cases ran
          rcases hEnter : state.enterScope handler scope record.snapshot.toList none with ⟨entered', ctxId⟩
          obtain ⟨c0, h0⟩ := entered state handler scope record.snapshot.toList none
          simp only [hEnter] at c0 h0 ran
          obtain ⟨priority, -, ran⟩ := Laws.ok_bind ran
          cases ran
          have retained : Comp ctx.program entered' (entered'.retain [] (Feature.Compensation.begunChildren record context)) ∧
              RunsEvent ctx.program (entered'.retain [] (Feature.Compensation.begunChildren record context)) :=
            ⟨comp_slots (by rw [retain_eq]) (by rw [retain_eq]) (by rw [retain_eq]) (by rw [retain_eq]),
              RunsEvent.same (h0 holds) (by rw [retain_eq])⟩
          generalize entered'.retain [] _ = kept at retained ⊢
          have opened : ∀ st, (st = (kept.openHandlerJob kept.logicalTimeMs priority handler context).1 ∨
              ∃ sig, (∀ o l w r, sig ≠ .complete o l w r) ∧ st = kept.signal sig) →
              Comp ctx.program kept st ∧ RunsEvent ctx.program st := by
            rintro st (rfl | ⟨sig, other, rfl⟩)
            · refine ⟨Comp.of_plain (plain_openSubscription _ _ _ _ _ _ (by simp [ItemSite.role, ItemSite.siteView])), ?_⟩
              exact RunsEvent.same retained.2 (by simp [State.openHandlerJob, openSubscription_eq, putItem_eq, State.reserve,
                State.activate, State.issueOccurrence, State.issue])
            · exact ⟨Comp.signal _ _ (calm_other other), RunsEvent.same retained.2 (by rw [signal_eq])⟩
          split
          · have ⟨c2, h2⟩ := opened _ (.inl rfl)
            obtain ⟨c3, h3⟩ := snapshot _ record.occurrence record.snapshot
            exact ⟨h3 h2, c0.trans (retained.1.trans (c2.trans c3))⟩
          · exact ⟨(snapshot _ _ _).2 (RunsEvent.same retained.2 (by rw [signal_eq])),
              c0.trans (retained.1.trans ((Comp.signal _ _ (calm_other fun _ _ _ _ h => by cases h)).trans (snapshot _ _ _).1))⟩

/-! ## The pipeline, composed -/

/-- The two continuation hooks a looping instance's completion runs, each keeping `Quietly` and `RunsEvent`: the
premise the composition leaves, Multi-Instance's own. -/
structure InstanceContinuations (waits : Work → Bool) (ctx : Ctx) (P : FeatureSlots → Prop) : Prop where
  /-- `P` reads only the Multi-Instance records, kept by every stage that keeps or drops them. -/
  stable : ∀ t u : State, (∀ (k : OccurrenceId) (r : MultiInstanceRecord), u.slots.multiInstanceMap[k]? = some r →
    t.slots.multiInstanceMap[k]? = some r) → P t.slots → P u.slots
  instanceCompleted : ∀ body occurrence writes completion state after, RunsEvent ctx.program state → P state.slots →
    Registry.hooks.instanceCompleted ctx body occurrence writes completion state = .ok after →
      Quietly waits ctx.program state after ∧ RunsEvent ctx.program after ∧ P after.slots
  instanceEnded : ∀ body occurrence state after, RunsEvent ctx.program state → P state.slots →
    Registry.hooks.instanceEnded ctx body occurrence state = .ok after →
      Quietly waits ctx.program state after ∧ RunsEvent ctx.program after ∧ P after.slots

/-- **Multi-Instance's premise holds vacuously where no body runs**: both hooks look the body's run up first. -/
theorem unbodied_continuations (waits : Work → Bool) (ctx : Ctx) :
    InstanceContinuations waits ctx (fun slots => ∀ k : OccurrenceId, slots.multiInstanceMap[k]? = none) where
  stable t u sub none' k := by
    cases h : u.slots.multiInstanceMap[k]? with
    | none => rfl
    | some r => have := sub k r h; rw [none' k] at this; cases this
  instanceCompleted body occurrence writes completion state after _ none' ran := by
    rw [Laws.Registry.hooks_instanceCompleted] at ran
    simp [Feature.MultiInstance.instanceCompleted, Feature.MultiInstance.runOf?, none' body] at ran
  instanceEnded body occurrence state after _ none' ran := by
    rw [Laws.Registry.hooks_instanceEnded] at ran
    simp [Feature.MultiInstance.instanceEnded, Feature.MultiInstance.runOf?, none' body] at ran

theorem comp_handlerCompleted {ctx : Ctx} {occurrence : Occurrence} {state after : State} (holds : RunsEvent ctx.program state)
    (ran : Feature.Compensation.handlerCompleted ctx occurrence state = .ok after) :
    Comp ctx.program state after ∧ RunsEvent ctx.program after := by
  obtain ⟨owner, -, released⟩ := Laws.Compensation.handlerCompleted_spec ran
  have ⟨h, c⟩ := (comp_fuel ctx _).2.1 _ _ _ _ holds released
  exact ⟨c, h⟩

theorem comp_handlerEnded {ctx : Ctx} {occurrence : Occurrence} {state after : State} (holds : RunsEvent ctx.program state)
    (ran : Feature.Compensation.handlerEnded ctx occurrence state = .ok after) :
    Comp ctx.program state after ∧ RunsEvent ctx.program after := by
  unfold Feature.Compensation.handlerEnded at ran
  split at ran
  · exact comp_handlerCompleted holds ran
  · cases ran; exact ⟨Comp.refl _ _, holds⟩

theorem quietly_continueAfter {waits : Work → Bool} {ctx : Ctx} {P : FeatureSlots → Prop}
    (rest : InstanceContinuations waits ctx P)
    {occurrence : Occurrence} {leave : Leave} {writes : List (String × Value)} {state after : State}
    (holds : RunsEvent ctx.program state) (bodies : P state.slots)
    (ran : continueAfter Registry.hooks ctx occurrence leave writes state = .ok after) :
    Quietly waits ctx.program state after ∧ RunsEvent ctx.program after ∧ P after.slots := by
  rcases continueAfter_ok ran with rfl | ⟨-, flowed⟩ | ⟨body, offered, ⟨⟨evaluated, taken, rfl⟩, rfl, -⟩ |
      ⟨⟨evaluated, taken, rfl⟩, counted⟩⟩ | ⟨body, ended⟩ | completed | ended
  · exact ⟨Quietly.refl _, holds, bodies⟩
  · have plain := plain_outflow flowed
    exact ⟨plain.quietly, holds.sub plain.slots.runs, rest.stable _ _ plain.slots.bodies bodies⟩
  · have plain := (plain_evaluateTaken taken).trans (plain_markOffered .ran state evaluated)
    exact ⟨plain.quietly, holds.sub plain.slots.runs, rest.stable _ _ plain.slots.bodies bodies⟩
  · have plain := (plain_evaluateTaken taken).trans (plain_markOffered .ran state evaluated)
    have ⟨q, h, b⟩ := rest.instanceCompleted _ _ _ _ _ _ (holds.sub plain.slots.runs)
      (rest.stable _ _ plain.slots.bodies bodies) counted
    exact ⟨plain.quietly.trans q, h, b⟩
  · exact rest.instanceEnded _ _ _ _ holds bodies ended
  · rw [Laws.Registry.hooks_handlerCompleted] at completed
    have ⟨c, h⟩ := comp_handlerCompleted holds completed
    exact ⟨c.quietly, h, rest.stable _ _ c.bodies bodies⟩
  · rw [Laws.Registry.hooks_handlerEnded] at ended
    have ⟨c, h⟩ := comp_handlerEnded holds ended
    exact ⟨c.quietly, h, rest.stable _ _ c.bodies bodies⟩

/-- **The registered completion pipeline keeps `Quietly` and `RunsEvent`**, given Multi-Instance's two continuation
hooks do; the Flow, Listeners, Subscriptions, Data and Compensation stages are discharged here. -/
theorem pipeline_quietly {waits : Work → Bool} {ctx : Ctx} {P : FeatureSlots → Prop}
    (rest : InstanceContinuations waits ctx P) :
    PipelineQuietly waits ctx (fun u => RunsEvent ctx.program u ∧ P u.slots) := by
  intro id leave outputs rule t t' ⟨holds, bodies⟩ ran
  have keep : ∀ {u}, Plain t u → Quietly waits ctx.program t u ∧ RunsEvent ctx.program u ∧ P u.slots :=
    fun plain => ⟨plain.quietly, holds.sub plain.slots.runs, rest.stable _ _ plain.slots.bodies bodies⟩
  obtain ⟨occurrence, sourceType, caught, cut, found, -, catching, more⟩ := complete_ok ran
  unfold offerCaught at catching
  simp only [List.isEmpty_nil, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at catching
  obtain ⟨rfl, rfl⟩ := catching
  have member := (occurrence?_some found).1
  have opened : Plain t (((t.startReserved occurrence sourceType).1.closeOwnItems id)) :=
    (plain_startReserved t occurrence sourceType member).trans (plain_closeOwnItems _ _)
  obtain ⟨stands, begun⟩ := begun_stands (sourceType := sourceType) found
  rcases more with ⟨h, -⟩ | ⟨b, left, selected, leaving, rfl, -, listened⟩
  · cases h
  rw [Laws.Registry.hooks_leave] at leaving
  unfold Feature.Subscriptions.leave at leaving
  cases leaving
  have disarmed := opened.trans (plain_disarm _ (t.startReserved occurrence sourceType).2.id)
  rcases listened with out | ⟨offered, writes, written, through, -, wrote, finished⟩
  · rcases out with raised | ⟨heard, evaluated, lran, evaluation, rfl⟩
    · exact keep (plain_listen disarmed stands begun raised)
    · exact keep ((plain_listen disarmed stands begun lran).trans
        ((plain_evaluateBegun evaluation).trans (plain_markOffered _ _ _)))
  · have heard : Plain t offered := by
      rcases through with silent | ⟨heard, evaluated, lran, evaluation, rfl⟩
      · exact plain_listen disarmed stands begun silent
      · exact (plain_listen disarmed stands begun lran).trans
          ((plain_evaluateBegun evaluation).trans (plain_markOffered _ _ _))
    have wrote := heard.trans (plain_writeOutputs wrote)
    cases finished with
    | raised continued =>
      have ⟨q0, h0, b0⟩ := keep (wrote.trans ((plain_removeOccurrence written ctx.positionLe id).trans
        (plain_recordEnd _ (written.keyOf (t.startReserved occurrence sourceType).2) .cancelled)))
      have ⟨q, h, b⟩ := quietly_continueAfter rest h0 b0 continued
      exact ⟨q0.trans q, h, b⟩
    | @left _ _ retainedState continuedState _ retained continued =>
      have ⟨q0, h0, b0⟩ := keep (wrote.trans ((plain_completed retained).trans
        (plain_removeOccurrence retainedState ctx.positionLe id)))
      have ⟨q, h, b⟩ := quietly_continueAfter rest h0 b0 continued
      have last := plain_recordEnd continuedState (written.keyOf (t.startReserved occurrence sourceType).2)
        (if written.interruptedIn id then .cancelled else .completed)
      exact ⟨(q0.trans q).trans last.quietly, h.sub last.slots.runs, rest.stable _ _ last.slots.bodies b⟩

/-- **(E) for the `complete` kind at the registered hooks**, given Multi-Instance's two continuation hooks keep
`Quietly` and `RunsEvent`; `runsEvent` and `elements` are `WellFormed` facts of the unit's states
(`ResumesEvent.runs`, `Owned.occurrenceElements`). -/
theorem registered_completeUnit_establishes {waits : Work → Bool} {ctx : Ctx} {P : FeatureSlots → Prop}
    (rest : InstanceContinuations waits ctx P)
    {key batch key' : UnitKey} {id : OccurrenceId} {leave : Leave} {outputs : Outputs} {rule : WriteRule}
    {s after : State} (quiet : Quiet s) (runsEvent : RunsEvent ctx.program s) (start : P s.slots)
    (elements : ∀ occurrence ∈ after.occurrences, occurrence.id.element = occurrence.element) (d : Option UnitKey)
    (ran : runEnabled Registry.hooks ctx (.signal key (.complete id leave outputs rule) batch) s = .ok (key', after)) :
    Establishes waits ctx.program s key' d after :=
  completeUnit_establishes (pipeline_quietly rest) quiet runsEvent start elements d ran

/-! ## C9: the application on a reachable witness -/

/-- A fixture's second closure as `Step.step` opens it for an effect result (gate 2c's `openedOf`, first two stimuli):
its context, the state the input micro-step starts from and the one it leaves, and `Step.step`'s own answer. -/
structure Opened where
  ctx : Ctx
  start : State
  after : State
  kernel : Outcome

def openedOf (programText scenarioText : String) : Except String Opened := do
  let program ← Codec.programFromJson (← Codec.parseStrict programText)
  let stimuli ← Run.stimuliFromJson (← Codec.parseStrict scenarioText)
  let first :: second :: _ := stimuli.map (·.2.1) | .error "two stimuli expected"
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

def openingOf (programText scenarioText : String) : Except String (Ctx × RunLog × State) := do
  let opened ← openedOf programText scenarioText
  pure (opened.ctx, RunLog.record {} (UnitKey.ofRoot .input), { opened.after with reporting := [] })


/-! ### The witness: the completion `w1`'s remover queued, reached by the closure relation (M1's states) -/

theorem fire_signal_runs {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {key : UnitKey} {s after : State}
    {keys : List UnitKey} (ran : Proofs.Concurrency.fire hooks ctx d (.signal key) s = some (.ok (keys, after))) :
    ∃ sig batch key' after', s.queuedSignals[key]? = some sig ∧
      runEnabled hooks ctx (.signal key sig batch) s = .ok (key', after') ∧ after = { after' with reporting := [] } := by
  unfold Proofs.Concurrency.fire at ran
  simp only at ran
  obtain ⟨found, hfind, hrun⟩ := Option.map_eq_some_iff.mp ran
  have member := List.mem_of_find?_eq_some hfind
  have named := List.find?_some hfind
  cases found with
  | signal unit sig batch =>
    simp only [Proofs.Concurrency.ClosureUnit.names, beq_iff_eq] at named
    subst named
    cases h : runEnabled hooks ctx (.signal key sig batch) s with
    | error e => rw [h] at hrun; cases hrun
    | ok pair =>
      rw [h] at hrun
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun
      refine ⟨sig, batch, pair.1, pair.2, ?_, h, hrun.2.symm⟩
      rcases List.mem_append.mp member with listed | root
      · exact mem_enabledUnits listed
      · unfold Proofs.Concurrency.rootFirst at root
        split at root
        · rename_i u sig' first
          split at root
          · simp only [List.mem_singleton, Enabled.signal.injEq] at root
            obtain ⟨rfl, rfl, -⟩ := root
            exact firstBreadth_mem first
          · cases root
        · cases root
  | token => simp [Proofs.Concurrency.ClosureUnit.names] at named
  | idle => simp [Proofs.Concurrency.ClosureUnit.names] at named


namespace W1

def w1Program : String := include_str "fixtures/w1.program.json"
def w1Scenario : String := include_str "fixtures/w1.scenario.json"

theorem get_ok {ε α : Type} {e : Except ε α} (h : e.toOption.isSome = true) : e = .ok (e.toOption.get h) := by
  cases e with
  | error _ => simp [Except.toOption] at h
  | ok a => rfl

def after? (o : Option (Except Failure (List UnitKey × State))) : Option State :=
  match o with
  | some (.ok (_, s)) => some s
  | _ => none

theorem fire_of_after {o : Option (Except Failure (List UnitKey × State))} {s : State} (ran : after? o = some s) :
    ∃ keys, o = some (.ok (keys, s)) := by
  unfold after? at ran
  split at ran
  · cases ran; exact ⟨_, rfl⟩
  · cases ran

def runningB (s : State) : Bool := match s.status with | .running => true | _ => false

theorem running_of {s : State} (b : runningB s = true) : s.status = .running := by
  unfold runningB at b; split at b <;> simp_all

def parse (programText scenarioText : String) : Except String (Program × List Input) := do
  let program ← Codec.programFromJson (← Codec.parseStrict programText)
  let stimuli ← Run.stimuliFromJson (← Codec.parseStrict scenarioText)
  pure (program, stimuli.map (·.2.1))

theorem parsedOk : (parse w1Program w1Scenario).toOption.isSome = true := by native_decide
def prog : Program := ((parse w1Program w1Scenario).toOption.get parsedOk).1
def stimulus? : Option (Input × CommandInput) :=
  match ((parse w1Program w1Scenario).toOption.get parsedOk).2 with
  | [first, .command data] => some (first, data)
  | _ => none
theorem stimulusOk : stimulus?.isSome = true := by native_decide
def i0 : Input := (stimulus?.get stimulusOk).1
def data : CommandInput := (stimulus?.get stimulusOk).2
abbrev i1 : Input := .command data

theorem bOk : (Step.step Registry.hooks prog none i0).toOption.isSome = true := by native_decide
/-- The committed state the start leaves: `UA`, `T` and `UC` wait. -/
def B : State := (Step.step Registry.hooks prog none i0).toOption.get bOk

abbrev ctx : Ctx := Laws.Step.inputCtx Registry.hooks prog (some B) i1

def clockE : Except Failure State :=
  advanceClock (inputHead i1).2.1 { B with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := B.nextOrder }
theorem clockOk : clockE.toOption.isSome = true := by native_decide
def C : State := clockE.toOption.get clockOk

def startE : Except Failure State :=
  microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead i1).1) none State.root (command Registry.hooks ctx data) C
theorem startOk : startE.toOption.isSome = true := by native_decide
/-- The closure's start: completing `UC` queued its token into `SE`. -/
def start : State := startE.toOption.get startOk

def k0 : UnitKey := (UnitKey.ofRoot .input).tokenUnit 0
def kF1 : UnitKey := k0.signalUnit 0
def kF2 : UnitKey := k0.signalUnit 1
def kSE : UnitKey := k0.signalUnit 2
/-- **The remover**: the cancellation `fire BSP` queued. -/
def kx : UnitKey := kF1.signalUnit 0
/-- The pending batch beside it: `fire BT`'s `[cancel T, complete BT]`. -/
def ky : UnitKey := kF2.signalUnit 0
def ky' : UnitKey := kF2.signalUnit 1

theorem ran1 : (after? (Proofs.Concurrency.fire Registry.hooks ctx none (.token k0) start)).isSome = true := by native_decide
def a1 : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx none (.token k0) start)).get ran1
theorem ran2 : (after? (Proofs.Concurrency.fire Registry.hooks ctx none (.signal kF1) a1)).isSome = true := by native_decide
def a2 : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx none (.signal kF1) a1)).get ran2
abbrev d2 : Option UnitKey := (Proofs.Concurrency.ClosureUnit.signal kF1).draining
theorem ran3 : (after? (Proofs.Concurrency.fire Registry.hooks ctx d2 (.signal kF2) a2)).isSome = true := by native_decide
def a3 : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx d2 (.signal kF2) a2)).get ran3
abbrev d3 : Option UnitKey := (Proofs.Concurrency.ClosureUnit.signal kF2).draining
theorem ran4 : (after? (Proofs.Concurrency.fire Registry.hooks ctx d3 (.signal kSE) a3)).isSome = true := by native_decide
/-- **The state the remover runs on**: the throw's batch drained, both firings' batches pending. -/
def a : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx d3 (.signal kSE) a3)).get ran4
abbrev dA : Option UnitKey := (Proofs.Concurrency.ClosureUnit.signal kSE).draining
theorem ran5 : (after? (Proofs.Concurrency.fire Registry.hooks ctx dA (.signal kx) a)).isSome = true := by native_decide
/-- The state after the remover. -/
def b : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx dA (.signal kx) a)).get ran5


theorem admitted : AdmissionRegistry.admit ctx.program = none := by native_decide
theorem scheduled : ctx.program.options.branchSchedule = .orderInvariant := by
  have h : (match ctx.program.options.branchSchedule with | .orderInvariant => true | _ => false) = true := by native_decide
  split at h <;> simp_all

abbrev dB : Option UnitKey := (Proofs.Concurrency.ClosureUnit.signal kx).draining
theorem kcOk : b.queuedSignals.toList.head?.isSome = true := by native_decide
/-- **The `complete` unit**: the completion the remover's unit queued, enabled first at `b`. -/
def kc : UnitKey := (b.queuedSignals.toList.head?.get kcOk).1

theorem fire_at {d : Option UnitKey} {u : Proofs.Concurrency.ClosureUnit} {x : State}
    (ran : (after? (Proofs.Concurrency.fire Registry.hooks ctx d u x)).isSome = true) :
    ∃ keys, Proofs.Concurrency.fire Registry.hooks ctx d u x =
      some (.ok (keys, (after? (Proofs.Concurrency.fire Registry.hooks ctx d u x)).get ran)) :=
  fire_of_after (Option.some_get ran).symm

/-- **`b` is reached by the closure relation from the closure's start** (M1's `reach_b`). -/
theorem reach_b (log : RunLog) : ∃ d log', Proofs.Concurrency.Reaches Registry.hooks ctx none log start d log' b := by
  obtain ⟨_, f1⟩ := fire_at ran1; obtain ⟨_, f2⟩ := fire_at ran2; obtain ⟨_, f3⟩ := fire_at ran3
  obtain ⟨_, f4⟩ := fire_at ran4; obtain ⟨_, f5⟩ := fire_at ran5
  exact ⟨_, _, .step (running_of (by native_decide)) f1 (.step (running_of (by native_decide)) f2
    (.step (running_of (by native_decide)) f3 (.step (running_of (by native_decide)) f4
    (.step (running_of (by native_decide)) f5 (.refl _ _ _)))))⟩

end W1

/-- The premises of `registered_completeUnit_establishes` the unit's states must give, as one `Bool`: the run is a
`complete` unit, its start is quiet, its compensation runs resume Events, no body runs, and the state it leaves carries
each occurrence's element in its identity. -/
def completeFacts (ctx : Ctx) (d : Option UnitKey) (key : UnitKey) (s : State) : Bool :=
  match s.queuedSignals[key]? with
  | some (.complete _ _ _ _) =>
    s.draft.cancelled.isEmpty && s.batchSignals.isEmpty &&
      s.slots.compensation.runs.all (fun run => match run.resume with
        | some (.complete o _) => ((ctx.program.element? o.element).bind (·.event?)).isSome
        | _ => true) &&
      s.slots.multiInstanceMap.isEmpty &&
      match Proofs.Concurrency.fire Registry.hooks ctx d (.signal key) s with
      | some (.ok (_, after)) => after.occurrences.all fun occurrence => decide (occurrence.id.element = occurrence.element)
      | _ => false
  | _ => false

theorem w1_facts : completeFacts W1.ctx W1.dB W1.kc W1.b = true := by native_decide

/-- **C9 for the `complete` kind on `w1`**: at `b`, which the closure relation reaches (`W1.reach_b`), the `complete`
unit the remover's unit queued runs, and every premise of `registered_completeUnit_establishes` holds there, Multi-Instance's by
`unbodied_continuations`; so the unit establishes (E). -/
theorem w1_complete_establishes (d : Option UnitKey) :
    ∃ id leave outputs rule batch key' after', W1.b.queuedSignals[W1.kc]? = some (.complete id leave outputs rule) ∧
      runEnabled Registry.hooks W1.ctx (.signal W1.kc (.complete id leave outputs rule) batch) W1.b = .ok (key', after') ∧
      Establishes Laws.Work.Waits W1.ctx.program W1.b key' d after' := by
  have facts := w1_facts
  unfold completeFacts at facts
  split at facts
  · rename_i id leave outputs rule found
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Std.ExtTreeMap.isEmpty_iff] at facts
    obtain ⟨⟨⟨⟨cancelled, batched⟩, resumes⟩, unbodied⟩, ran⟩ := facts
    split at ran
    · rename_i keys after fired
      obtain ⟨sig, batch, key', after', queued, run, rfl⟩ := fire_signal_runs fired
      rw [found] at queued
      cases queued
      refine ⟨id, leave, outputs, rule, batch, key', after', found, run, ?_⟩
      refine registered_completeUnit_establishes (unbodied_continuations _ _) ⟨cancelled, batched⟩ ?_ ?_ ?_ d run
      · intro r member o l same
        have := resumes r member
        rw [same] at this
        exact this
      · intro k; rw [unbodied]; simp
      · intro occurrence member
        have all := List.all_eq_true.mp ran occurrence member
        exact of_decide_eq_true all
    · cases ran
  · cases facts

/-! ### Controls: the facts and the frame are not constant -/

/-- `WaitingTask` as a `Bool` (gate 2c's `waitingTaskB`). -/
def waitingTaskB (program : Program) (s : State) (o : OccurrenceId) : Bool :=
  s.occurrences.any fun occurrence => decide (occurrence.id = o) && decide (occurrence.role = .element) &&
    match program.element? occurrence.element with
    | some (.activity _ payload) => Laws.Work.Waits payload.work
    | _ => false

/-- A completion of a waiting Task the unit left at a key the state it ran from held nothing at: what the `complete`
kind's frame (`Quietly`) excludes and an establishing kind adds. -/
def appendsWaitingB (program : Program) (s after : State) : Bool :=
  after.queuedSignals.toList.any fun (k, signal) => match signal with
    | .complete o _ _ _ => waitingTaskB program after o && (s.queuedSignals[k]?).isNone
    | _ => false

/-- The unit at `key` from `s`, under the closure relation's step: whether it left a new waiting completion. -/
def firedAppends (ctx : Ctx) (d : Option UnitKey) (key : UnitKey) (s : State) : Bool :=
  match Proofs.Concurrency.fire Registry.hooks ctx d (.signal key) s with
  | some (.ok (_, after)) => appendsWaitingB ctx.program s after
  | _ => false

/-- The first raise unit of a fixture's opening (gate 2c's `eff-err`), run as `settle` runs it: whether it left a new
waiting completion. -/
def raiseAppends (opened : Except String (Ctx × RunLog × State)) : Bool :=
  match opened with
  | .ok (ctx, log, s) =>
    match firstBreadth s.queuedSignals with
    | some (key, .raise event origin) =>
      match runEnabled Registry.hooks (settleCtx ctx log s) (.signal key (.raise event origin) key) s with
      | .ok (_, after) => appendsWaitingB (settleCtx ctx log s).program s after
      | .error _ => false
    | _ => false
  | .error _ => false

/-- **Contrast**: the `complete` unit at `b` leaves no new waiting completion, while `eff-err`'s raise unit, an
establishing kind, leaves one; so the frame the `complete` kind keeps is a property of its kind, not of every unit. -/
theorem control_contrast : firedAppends W1.ctx W1.dB W1.kc W1.b = false ∧
    raiseAppends (openingOf (include_str "fixtures/eff-err.program.json") (include_str "fixtures/eff-err.scenario.json")) = true := by
  native_decide

/-- **Injections**: a batch left pending at `b` breaks `Quiet`, and the pending cancellation's key is no `complete`
unit; each makes the facts false. -/
theorem control_injected : completeFacts W1.ctx W1.dB W1.kc { W1.b with batchSignals := (W1.b.queuedSignals[W1.ky]?).toList } = false ∧
    completeFacts W1.ctx W1.dB W1.ky W1.b = false := by
  native_decide

end K5bCPC

#print axioms K5bCPC.completeUnit_establishes
#print axioms K5bCPC.comp_fuel
#print axioms K5bCPC.pipeline_quietly
#print axioms K5bCPC.unbodied_continuations
#print axioms K5bCPC.registered_completeUnit_establishes
#print axioms K5bCPC.w1_complete_establishes
#print axioms K5bCPC.W1.reach_b
#print axioms K5bCPC.control_contrast
#print axioms K5bCPC.control_injected
