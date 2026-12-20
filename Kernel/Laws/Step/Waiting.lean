module

public import Kernel.Laws.Step.Inputs
import all Kernel.Step.Order

/-! # Laws of the step function: a waiting Task holds its item (DC18)

DC18's clause over queued completions (`WaitingHolds`): every waiting Task whose completion is queued holds its item. It
is a closure-level premise of L1 (`complete_downstream`), not a `WellFormed` clause: stated per occurrence it is false
between `State.beginOccurrence` and the item's opening and between `State.closeOwnItems` and the removal (DC18s). Its
facts: (C) one queued completion per waiting Task (`OneCompletion`), (D) no withdrawal while a waiting Task's
completion is queued, and (E) the unit that queues one leaves the Task holding its item (`Establishes`).

(D) holds by schedule, not per withdrawal site (T84): an enclosing scope occurrence's withdrawal removes the Task's
item, yet while the completion waits at `k` with the queue in the provenance shape `Shape` (every other queued signal
lies in `k`'s batch after it, or before it as a `write`, or in another batch while `k`'s batch drains), the only unit
other than `k` that `Step.enabledUnits` offers is a `write` of `k`'s batch (`enabled_write`), and a `write` keeps every
item and the shape (`writeUnit_waits`). The kernel's own order also runs a group root that is the global breadth
minimum while another batch drains (B8), so `Pending` also carries `Before` (M16): every queued signal before the
completion in breadth order is a `write` of its batch below the batch's root, so no group root runs while it waits, and
a `write` keeps `Before` (`before_write`). So the waiting completions with their items, shape and order
(`Pending`) carry over every unit the closure relation runs but the ones that queue a waiting completion, which
establish it (`pending_runEnabled`); two waiting completions in that shape share their key (`pending_one`, (C)). The
schedule core reads `Step`'s order only; the `write` unit's hooks are premises, one per `Hooks` field
(`WaitingHooks`). `Kernel.Proofs.Concurrency` lifts these to the closure relation.

What "waiting" means is a parameter `waits` over the work of a Task, since the work kind's dispatch owner is
`Feature.Work`: `Laws.Work.Waits` is the registered classification. Nothing executable imports this module; it reads
no hook body.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-! ## The clause and its facts -/

/-- The occurrence `o` stands in `s` as a waiting Task: an occurrence of the element role (no Multi-Instance body) of an
Activity whose work `waits` classifies as opening one item and waiting on it. -/
def WaitingTask (waits : Work → Bool) (program : Program) (s : State) (o : OccurrenceId) : Prop :=
  ∃ occurrence ∈ s.occurrences, occurrence.id = o ∧ occurrence.role = .element ∧
    ∃ header payload, program.element? occurrence.element = some (.activity header payload) ∧ waits payload.work = true

/-- `o` holds its item: an open item of its own, neither attached to a host nor passive, which `State.closeOwnItems o`
removes in its completion. -/
def HoldsItem (s : State) (o : OccurrenceId) : Prop :=
  ∃ item ∈ itemList s.openItems, item.id.occurrence = o ∧ item.attachedTo = none ∧ item.passive = false

/-- A completion of `o` is queued at `key`. -/
def CompletionAt (s : State) (key : UnitKey) (o : OccurrenceId) : Prop :=
  ∃ leave writes rule, s.queuedSignals[key]? = some (.complete o leave writes rule)

/-- **DC18's clause over queued completions**: every waiting Task whose completion is queued holds its item. -/
def WaitingHolds (waits : Work → Bool) (program : Program) (s : State) : Prop :=
  ∀ key o, CompletionAt s key o → WaitingTask waits program s o → HoldsItem s o

/-- **(C)** One queued completion per waiting Task. -/
def OneCompletion (waits : Work → Bool) (program : Program) (s : State) : Prop :=
  ∀ k k' o, CompletionAt s k o → CompletionAt s k' o → WaitingTask waits program s o → k = k'

/-- **The provenance shape** of the queue around a completion queued at `k` while the batch `d` drains: every other
queued signal lies in `k`'s batch, after `k` in breadth order or before it as a `write` keyed below the batch's root, or
in another batch while `k`'s is the one draining. -/
def Shape (s : State) (d : Option UnitKey) (k : UnitKey) : Prop :=
  ∀ k' signal, s.queuedSignals[k']? = some signal → k' ≠ k →
    (batchOf k' = batchOf k ∧ (UnitKey.breadth.val k k' = .lt ∨ (UnitKey.breadth.val k' k = .lt ∧ k' ≠ batchOf k ∧
      ∃ scope writes rule, signal = .write scope writes rule))) ∨
    (batchOf k' ≠ batchOf k ∧ d = some (batchOf k))

/-- A group root's key (DC30): a body's finish or a compensation run's readiness, fresh (its last step) or committed (a
parentless root). The kernel's order runs one as the global breadth minimum wherever it stands (B8). -/
def groupRoot (k : UnitKey) : Bool :=
  match k.path with
  | .finish _ _ :: _ | .ready _ _ :: _ => true
  | _ :: _ => false
  | [] => match k.root with
    | .finish _ _ _ | .ready _ _ _ => true
    | _ => false

/-- **The order around a completion queued at `k`** (M16): every queued signal before it in breadth order is a `write`
keyed below the root of `k`'s batch, in that batch, and no group root, so the kernel's order, which runs the global
breadth minimum, runs only such a `write` while the completion waits. -/
def Before (s : State) (k : UnitKey) : Prop :=
  ∀ k' sig, s.queuedSignals[k']? = some sig → k' ≠ k → UnitKey.breadth.val k' k = .lt →
    batchOf k' = batchOf k ∧ k' ≠ batchOf k ∧ groupRoot k' = false ∧ ∃ scope writes rule, sig = .write scope writes rule

/-- Every waiting Task whose completion is queued holds its item, its completion in `Shape` while `d` drains and in
`Before`. -/
def Pending (waits : Work → Bool) (program : Program) (s : State) (d : Option UnitKey) : Prop :=
  ∀ k o, CompletionAt s k o → WaitingTask waits program s o → HoldsItem s o ∧ Shape s d k ∧ Before s k

/-- What every micro-step leaves (`microStep_quiet`): no cancellation noted in the draft and no running batch. -/
def Quiet (s : State) : Prop := s.draft.cancelled = [] ∧ s.batchSignals = []

/-- **(E) at one unit**: the unit run under `key` from `s` to `after`, `d` draining after it, leaves every waiting Task
whose completion is queued holding its item in `Shape`, but those it carries: a completion queued before at a key
other than its own, of a Task waiting then. -/
def Establishes (waits : Work → Bool) (program : Program) (s : State) (key : UnitKey) (d : Option UnitKey)
    (after : State) : Prop :=
  ∀ k o, CompletionAt after k o → WaitingTask waits program after o →
    ¬ (CompletionAt s k o ∧ WaitingTask waits program s o ∧ k ≠ key) → HoldsItem after o ∧ Shape after d k ∧ Before after k

/-! ## What the hooks must keep -/

/-- What a hook keeps of the state it runs on while a waiting Task's completion may wait: every held item, the queue and
the draft's cancellations, adding no occurrence. -/
structure WaitFrame (before after : State) : Prop where
  holds : ∀ o, HoldsItem before o → HoldsItem after o
  occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences
  queued : after.queuedSignals = before.queuedSignals
  cancelled : after.draft.cancelled = before.draft.cancelled

/-- **What the hooks must keep for DC18's (D)**, one obligation per `Hooks` field, never per mechanism pair (KD7): the
body of a `write` signal (`Hooks.writeOutputs`) and the two notifications a micro-step's conclusion runs
(`Hooks.cancelled`, `Hooks.written`), the only hooks a `write` unit runs. The body keeps the frame and queues nothing;
the cancellation notice notes no cancellation; the write notice keeps the frame and queues only Conditional firings.
Apart from `HookContract`, so the registered hooks' contract stands unchanged; the registered hooks discharge it with
the feature bodies (K5b): `Data.writeOutputs` only sets variables, `Hooks.cancelled` is `Listeners.cancelledEnds` (`Laws.Registry.hooks_cancelled`), and
`Subscriptions.offerWrites` rekinds items and queues firings. -/
structure WaitingHooks (hooks : Hooks) : Prop where
  writeOutputs : ∀ ctx scope writes writer state after, hooks.writeOutputs ctx scope writes writer state = .ok after →
    WaitFrame state after ∧ after.batchSignals = state.batchSignals
  cancelled : ∀ ctx occurrence state after, hooks.cancelled ctx occurrence state = .ok after →
    after.draft.cancelled = state.draft.cancelled
  /-- The process's listeners, which only set variables, as `writeOutputs`. -/
  processListen : ∀ ctx event state after, hooks.processListen ctx event State.root state = .ok after →
    WaitFrame state after ∧ after.batchSignals = state.batchSignals
  written : ∀ ctx writes state after, hooks.written ctx writes state = .ok after → WaitFrame state after ∧
    ∃ fires, after.batchSignals = state.batchSignals ++ fires ∧ ∀ signal ∈ fires, ∃ item fired, signal = .fire item fired

theorem WaitFrame.refl (s : State) : WaitFrame s s := ⟨fun _ held => held, fun _ member => member, rfl, rfl⟩

/-! ## Every micro-step is quiet -/

/-- A fold of `Hooks.cancelled` keeps the draft's cancellations. -/
theorem cancelled_fold {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx} :
    ∀ (occurrences : List Occurrence) (state after : State),
      occurrences.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) state = .ok after →
      after.draft.cancelled = state.draft.cancelled := by
  intro occurrences
  induction occurrences with
  | nil => intro state after ran; cases ran; rfl
  | cons first rest ih =>
    intro state after ran
    simp only [List.foldlM_cons] at ran
    obtain ⟨mid, stepped, ran⟩ := bind_ok ran
    exact (ih mid after ran).trans (obligations.cancelled _ _ _ _ stepped)

/-- **A micro-step leaves the draft without cancellations and no running batch**: the conclusion empties the draft, its
notices note none, and `State.queueBatch` moves the batch. -/
theorem microStep_quiet {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {state after : State}
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) : Quiet after := by
  obtain ⟨-, -, steps⟩ := microStep_ok ran
  obtain ⟨next, absorbed, -, steps⟩ := steps
  obtain ⟨-, concluded⟩ := steps
  obtain ⟨notified, written, grouped, rest⟩ := conclude_ok concluded
  obtain ⟨-, ⟨offered, wrote, rfl⟩, -, made⟩ := rest
  subst made
  refine ⟨?_, by simp [queueBatch_grouped_eq]⟩
  have kept := (obligations.written _ _ _ _ wrote).1.cancelled
  simpa [queueBatch_grouped_eq, queueReleases_eq] using kept

/-- **Every unit `Step.runEnabled` runs leaves a quiet state.** -/
theorem runEnabled_quiet {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx} {enabled : Enabled}
    {state after : State} {key : UnitKey} (ran : runEnabled hooks ctx enabled state = .ok (key, after)) : Quiet after :=
  let ⟨_, _, _, rest⟩ := runEnabled_microStep ran
  let ⟨_, _, stepped⟩ := rest
  microStep_quiet obligations stepped

/-! ## The schedule: while a completion waits in `Shape`, only a `write` of its batch runs -/

/-- **The schedule argument**: while a completion is queued at `k` in `Shape`, every unit `Step.enabledUnits` lists that
runs under another key is a `write` of `k`'s batch, keyed below its root and before `k` in breadth order. Reads `Step`'s
order only. -/
theorem enabled_write {hooks : Hooks} {ctx : Ctx} {s after : State} {d : Option UnitKey} {idle : List ScopeOccurrence}
    {e : Enabled} {key k : UnitKey} {o : OccurrenceId} (queued : CompletionAt s k o) (shape : Shape s d k)
    (enabled : e ∈ enabledUnits s d idle) (ran : runEnabled hooks ctx e s = .ok (key, after)) (other : k ≠ key) :
    (∃ scope writes writer, e = .signal key (.write scope writes writer) (batchOf key)) ∧ batchOf key = batchOf k ∧
      key ≠ batchOf k ∧ UnitKey.breadth.val key k = .lt := by
  obtain ⟨leave, writes, rule, found⟩ := queued
  obtain ⟨allHeads, -, draining⟩ := enabled_heads (d := d) (idle := idle) found
  have spec := headsOf_spec s
  have kIn : (k, Signal.complete o leave writes rule) ∈ s.queuedSignals.toList :=
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  obtain ⟨p, pIn, rfl⟩ := allHeads e enabled
  obtain ⟨keyEq, -⟩ := runEnabled_signal ran
  subst keyEq
  have queuedP : s.queuedSignals[p.1]? = some p.2 :=
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (spec.within p pIn)
  rcases shape p.1 p.2 queuedP (Ne.symm other) with ⟨sameBatch, later | ⟨lt, below, ⟨scope, ws, r, isWrite⟩⟩⟩ | ⟨apart, dk⟩
  · exact absurd later (spec.least p pIn _ kIn sameBatch.symm)
  · exact ⟨⟨scope, ws, r, by rw [← isWrite]⟩, sameBatch, below, lt⟩
  · obtain ⟨p', _, same, batch'⟩ := draining dk _ enabled
    simp only [Enabled.signal.injEq] at same
    exact absurd (same.1 ▸ batch') apart

/-- **(C) in `Shape`**: two queued completions, each in `Shape` while one batch drains, share their key. -/
theorem shape_unique {s : State} {d : Option UnitKey} {k k' : UnitKey} {o o' : OccurrenceId}
    (queued : CompletionAt s k o) (queued' : CompletionAt s k' o') (shape : Shape s d k) (shape' : Shape s d k') :
    k = k' := by
  apply Classical.byContradiction
  intro apart
  obtain ⟨_, _, _, found⟩ := queued
  obtain ⟨_, _, _, found'⟩ := queued'
  rcases shape k' _ found' (Ne.symm apart) with ⟨same, lt | ⟨_, _, ⟨_, _, _, isWrite⟩⟩⟩ | ⟨diff, dk⟩
  · rcases shape' k _ found apart with ⟨_, lt' | ⟨_, _, ⟨_, _, _, isWrite'⟩⟩⟩ | ⟨diff', _⟩
    · exact breadth_asymm lt lt'
    · cases isWrite'
    · exact diff' same.symm
  · cases isWrite
  · rcases shape' k _ found apart with ⟨same', _⟩ | ⟨_, dk'⟩
    · exact diff same'.symm
    · rw [dk] at dk'
      exact diff (Option.some.inj dk').symm

/-- **(C) where the completions are pending**: a waiting Task has one queued completion. -/
theorem pending_one {waits : Work → Bool} {program : Program} {s : State} {d : Option UnitKey}
    (pending : Pending waits program s d) : OneCompletion waits program s :=
  fun _ _ _ queued queued' waiting =>
    shape_unique queued queued' (pending _ _ queued waiting).2.1 (pending _ _ queued' waiting).2.1

/-- `HoldsItem` reads only the open items. -/
theorem HoldsItem.of_items {s t : State} {o : OccurrenceId} (same : t.openItems = s.openItems) (holds : HoldsItem s o) :
    HoldsItem t o := by
  unfold HoldsItem; rw [same]; exact holds

/-- An occurrence of a state is one of every state with its occurrence map. -/
theorem occurrences_of_map {s t : State} (same : t.occurrenceMap = s.occurrenceMap) {occurrence : Occurrence}
    (member : occurrence ∈ t.occurrences) : occurrence ∈ s.occurrences :=
  occurrences_congr same ▸ member

/-- A state with no occurrence `s` lacks has no waiting Task `s` lacks. -/
theorem WaitingTask.of_occurrences {waits : Work → Bool} {program : Program} {s t : State} {o : OccurrenceId}
    (within : ∀ occurrence ∈ t.occurrences, occurrence ∈ s.occurrences) (waiting : WaitingTask waits program t o) :
    WaitingTask waits program s o := by
  obtain ⟨occurrence, member, rest⟩ := waiting
  exact ⟨occurrence, within _ member, rest⟩

/-! ## The `write` unit -/

/-- A fold that inserts each entry of a list under a key of its index finds under `k` what the start held, or an entry
inserted under `k`. -/
theorem fold_insert_found {g : TreeMap UnitKey Signal compare → Signal × Nat → TreeMap UnitKey Signal compare}
    {f : Nat → UnitKey} (inserts : ∀ q x, g q x = q.insert (f x.2) x.1) {k : UnitKey} {v : Signal} :
    ∀ (l : List (Signal × Nat)) (q : TreeMap UnitKey Signal compare), (l.foldl g q)[k]? = some v →
      q[k]? = some v ∨ ∃ x ∈ l, f x.2 = k ∧ x.1 = v := by
  intro l
  induction l with
  | nil => intro q found; exact .inl found
  | cons x rest ih =>
    intro q found
    rw [List.foldl_cons] at found
    rcases ih _ found with old | ⟨y, member, keyed, named⟩
    · rw [inserts, Std.ExtTreeMap.getElem?_insert] at old
      split at old
      · rename_i same
        exact .inr ⟨x, List.mem_cons_self .., Std.LawfulEqOrd.eq_of_compare same, Option.some.inj old⟩
      · exact .inl old
    · exact .inr ⟨y, List.mem_cons_of_mem _ member, keyed, named⟩

/-- A fold that inserts under keys other than `k` keeps what the start held under `k`. -/
theorem fold_insert_other {g : TreeMap UnitKey Signal compare → Signal × Nat → TreeMap UnitKey Signal compare}
    {f : Nat → UnitKey} (inserts : ∀ q x, g q x = q.insert (f x.2) x.1) {k : UnitKey} :
    ∀ (l : List (Signal × Nat)) (q : TreeMap UnitKey Signal compare), (∀ x ∈ l, f x.2 ≠ k) →
      (l.foldl g q)[k]? = q[k]? := by
  intro l
  induction l with
  | nil => intro q _; rfl
  | cons x rest ih =>
    intro q apart
    rw [List.foldl_cons, ih _ fun y member => apart y (List.mem_cons_of_mem _ member), inserts,
      Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i same
      exact absurd (Std.LawfulEqOrd.eq_of_compare same) (apart x (List.mem_cons_self ..))
    · rfl

/-- What a `write` unit leaves, from a quiet state, under `WaitingHooks`: every held item, no new occurrence, and the
queue without the `write`, with the Conditional firings it queued under keys of its own batch. -/
structure WriteLeaves (key : UnitKey) (s after : State) : Prop where
  holds : ∀ o, HoldsItem s o → HoldsItem after o
  occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ s.occurrences
  found : ∀ k' signal, after.queuedSignals[k']? = some signal →
    (k' ≠ key ∧ s.queuedSignals[k']? = some signal) ∨
      (batchOf k' = key ∧ ((∃ item fired, signal = .fire item fired) ∨ ∃ occurrence, signal = .release occurrence))
  kept : ∀ k', k' ≠ key → batchOf k' ≠ key → after.queuedSignals[k']? = s.queuedSignals[k']?

/-- **The `write` unit keeps every waiting Task's item** (DC18 (D)): its body only keeps the frame and queues nothing
to absorb, it noted no cancellation (`Quiet`), and its write notice keeps the frame and queues Conditional firings, and
the conclusion the releases behind them (`Offers`), which it keys under the unit, since they are neither completions nor
readinesses (`GroupsRoots`). -/
theorem writeUnit_waits {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx} {key batch key' : UnitKey}
    {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer} {s after : State} (quiet : Quiet s)
    (ran : runEnabled hooks ctx (.signal key (.write scope writes writer) batch) s = .ok (key', after)) :
    key' = key ∧ WriteLeaves key s after := by
  obtain ⟨same, stepped⟩ := runEnabled_signal ran
  subst key'
  refine ⟨rfl, ?_⟩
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
  have items : written.openItems = offered.openItems := by rw [shape]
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
  refine ⟨fun o held => ?_, fun occurrence member => ?_, fun k' signal found => ?_, fun k' other apart => ?_⟩
  · refine HoldsItem.of_items (by simp [queueBatch_grouped_eq]) (HoldsItem.of_items items
      (notice.holds o (heard.holds o (HoldsItem.of_items rfl (frame.holds o ?_)))))
    exact HoldsItem.of_items rfl held
  · exact occurrences_of_map rfl (frame.occurrences _ (heard.occurrences _ (notice.occurrences _
      (occurrences_of_map occurrenceMap (occurrences_of_map (by simp [queueBatch_grouped_eq]) member)))))
  · simp only [queueBatch_grouped_eq] at found
    rcases fold_insert_found (f := batchKey key grouped) (fun _ _ => rfl) _ _ found with old | ⟨x, member, keyed, named⟩
    · rw [queue, Std.ExtTreeMap.getElem?_erase] at old
      split at old
      · cases old
      · rename_i apart
        exact .inl ⟨fun same => apart (by rw [same]; exact Std.ReflCmp.compare_self), old⟩
    · rw [batchKey_none (ungrouped x member)] at keyed
      subst keyed
      refine .inr ⟨batchOf_signalUnit key _, ?_⟩
      rw [← named]
      exact woken _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member))
  · simp only [queueBatch_grouped_eq]
    rw [fold_insert_other (f := batchKey key grouped) (fun _ _ => rfl) _ _
      fun x member keyed => ?_, queue, Std.ExtTreeMap.getElem?_erase]
    · split
      · rename_i same
        exact absurd (Std.LawfulEqOrd.eq_of_compare same).symm other
      · rfl
    · rw [batchKey_none (ungrouped x member)] at keyed
      exact apart (keyed ▸ batchOf_signalUnit key _)

/-- A `write` unit establishes (E) vacuously: every waiting completion it leaves was queued before, at another key. -/
theorem writeUnit_establishes {waits : Work → Bool} {program : Program} {hooks : Hooks} (obligations : WaitingHooks hooks)
    {ctx : Ctx} {key batch key' : UnitKey} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {writer : Writer} {s after : State} (quiet : Quiet s) (d : Option UnitKey)
    (ran : runEnabled hooks ctx (.signal key (.write scope writes writer) batch) s = .ok (key', after)) :
    Establishes waits program s key' d after := by
  obtain ⟨rfl, leaves⟩ := writeUnit_waits obligations quiet ran
  intro k o queued waiting fresh
  obtain ⟨leave, ws, r, found⟩ := queued
  refine absurd ⟨?_, waiting.of_occurrences leaves.occurrences, ?_⟩ fresh
  · rcases leaves.found k _ found with ⟨_, old⟩ | ⟨_, ⟨_, _, isFire⟩ | ⟨_, isRelease⟩⟩
    · exact ⟨leave, ws, r, old⟩
    · cases isFire
    · cases isRelease
  · rcases leaves.found k _ found with ⟨apart, _⟩ | ⟨_, ⟨_, _, isFire⟩ | ⟨_, isRelease⟩⟩
    · exact apart
    · cases isFire
    · cases isRelease

theorem breadth_shallower {a x : UnitKey} (shallower : a.path.length < x.path.length) : UnitKey.breadth.val a x = .lt := by
  rw [UnitKey.breadth_eq]
  have : compare a.path.length x.path.length = .lt := Nat.compare_eq_lt.mpr shallower
  simp [compareLex, compareOn, this, Ordering.then]

theorem eq_push_of_parent {b P : UnitKey} {st : UnitStep} (up : b.parent? = some (P, st)) : b = P.push st := by
  unfold UnitKey.parent? at up
  split at up
  · cases up
  · rename_i st' rest same
    simp only [Option.some.injEq, Prod.mk.injEq] at up
    obtain ⟨hP, rfl⟩ := up
    subst hP
    refine UnitKey.ext ?_ ?_
    · rfl
    · simpa using same

/-- A key's batch is no deeper than the key, and strictly shallower when the key has a parent. -/
theorem batch_depth (k : UnitKey) : (batchOf k).path.length ≤ k.path.length ∧
    (batchOf k ≠ k → (batchOf k).path.length + 1 = k.path.length) := by
  unfold batchOf
  split
  · rename_i P st up
    rw [eq_push_of_parent up]
    simp
  · exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩

/-- **A `write` keeps `Before`**: what it queues is keyed below it, deeper than the completion, and the rest was queued. -/
theorem before_write {s after : State} {k g : UnitKey} (before : Before s k) (leaves : WriteLeaves g s after)
    (batch : batchOf g = batchOf k) (below : g ≠ batchOf k) : Before after k := by
  intro k' sig found apart lt
  rcases leaves.found k' sig found with ⟨_, old⟩ | ⟨keyed, _⟩
  · exact before k' sig old apart lt
  · exfalso
    have gParent : batchOf g ≠ g := fun same => below (batch ▸ same.symm)
    have gDepth := (batch_depth g).2 gParent
    have k'Parent : batchOf k' ≠ k' := by
      intro same
      rw [same] at keyed
      subst keyed
      exact gParent same
    have k'Depth := (batch_depth k').2 k'Parent
    rw [keyed] at k'Depth
    have kDepth : k.path.length ≤ (batchOf k).path.length + 1 := by
      by_cases kp : batchOf k = k
      · rw [kp]; omega
      · have := (batch_depth k).2 kp; omega
    rw [← batch] at kDepth
    exact breadth_asymm lt (breadth_shallower (by omega))

/-- **(D) at one unit**: a unit `Step.enabledUnits` lists, run while a waiting Task's completion is queued at another key
with its item, in `Shape` and in `Before` (`Pending`) on a quiet state, is an ungrouped `write` of the completion's
batch, so the completion stays queued, the Task holds its item and the completion stays in `Shape` while its batch
drains, and in `Before`. -/
theorem pending_runEnabled {waits : Work → Bool} {program : Program} {hooks : Hooks} (obligations : WaitingHooks hooks)
    {ctx : Ctx} {s after : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {e : Enabled} {key k : UnitKey}
    {o : OccurrenceId} (pending : Pending waits program s d) (quiet : Quiet s) (enabled : e ∈ enabledUnits s d idle)
    (ran : runEnabled hooks ctx e s = .ok (key, after)) (queued : CompletionAt s k o)
    (waiting : WaitingTask waits program s o) (other : k ≠ key) :
    ((∃ signal, e = .signal key signal (batchOf key)) ∧ batchOf key = batchOf k ∧ groupRoot key = false) ∧
      CompletionAt after k o ∧ HoldsItem after o ∧ Shape after (some (batchOf k)) k ∧ Before after k := by
  obtain ⟨holds, shape, before⟩ := pending k o queued waiting
  obtain ⟨⟨scope, ws, r, rfl⟩, sameBatch, below, lt⟩ := enabled_write queued shape enabled ran other
  obtain ⟨-, leaves⟩ := writeUnit_waits obligations quiet ran
  have outside : batchOf k ≠ key := fun same => below same.symm
  have ungrouped : groupRoot key = false := by
    obtain ⟨_, _, _, found⟩ := queued
    obtain ⟨-, -, ungrouped, -⟩ := before key _ (by
      obtain ⟨same, stepped⟩ := runEnabled_signal ran
      exact (mem_enabledUnits enabled : _)) (Ne.symm other) lt
    exact ungrouped
  refine ⟨⟨⟨_, rfl⟩, sameBatch, ungrouped⟩, ?_, leaves.holds o holds, fun k' signal found apart => ?_,
    before_write before leaves sameBatch below⟩
  · obtain ⟨leave, ws', r', old⟩ := queued
    exact ⟨leave, ws', r', by rw [leaves.kept k other outside]; exact old⟩
  · rcases leaves.found k' signal found with ⟨_, old⟩ | ⟨keyed, _⟩
    · rcases shape k' signal old apart with inside | ⟨diff, _⟩
      · exact .inl inside
      · exact .inr ⟨diff, rfl⟩
    · exact .inr ⟨by rw [keyed]; exact below, rfl⟩

end Kernel.Laws.Step
