module

public import Kernel.Laws.State.Initial
public import Kernel.Laws.State.Issuer
public import Kernel.Laws.State.Tokens
public import Kernel.Laws.State.OwnersKept

/-! # Laws of the kernel state: what the operations keep

That the state operations `Step` and the hooks apply keep `WellFormed` under the conditions their callers establish,
composed from what `Kernel.Laws.State` shows each operation does to the fields and the frames of
`Kernel.Laws.State.Frames`, `Kernel.Laws.State.Clear` and `Kernel.Laws.State.Begins`; it reads no body.
`Kernel.Laws.State.Begin` adds the begins and what the closure reads of its heads, `Kernel.Laws.State.RemovalKeeps` the
removal of an occurrence, `Kernel.Laws.State.Opens` the opening of an item and `Kernel.Laws.State.Variables` the
variable writes, and `Kernel.Laws.State.Initial` holds
the fresh instance; `Kernel.Proofs.Step` assembles them into `Laws.Step.Phases` and `Kernel.Proofs.State` into
`Laws.Step.Operations`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-! ## The reference index across a reservation and a begin (DC21, DC29) -/

/-- A reservation puts its occurrence's key unless a record already stands under its identity, which it keeps. -/
theorem reserve_refs {s : State} (indexed : RefsIndexed s) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element)
    (continuation : Continuation := .flow) (released : Option FlowSource := none)
    (apart : KeysApart (key s) (s.reserve element scope role continuation released).1.occurrenceMap) :
    RefsBy (key s) (s.reserve element scope role continuation released).1.refs (s.reserve element scope role continuation released).1.occurrenceMap := by
  obtain ⟨map, refs⟩ := reserve_refs_eq s element scope role continuation released
  rw [refs]
  rw [map] at apart ⊢
  generalize (s.reserve element scope role continuation released).2 = o at apart ⊢
  by_cases present : o.id ∈ s.occurrenceMap
  · have same : ∀ x, (s.occurrenceMap.insertIfNew o.id o)[x]? = s.occurrenceMap[x]? := fun x => by
      rw [Std.ExtTreeMap.getElem?_insertIfNew]
      simp only [present, not_true_eq_false, and_false, ↓reduceIte]
      try rfl
    simp only [Std.ExtTreeMap.contains_iff_mem, present, ↓reduceIte]
    exact indexed.congr same fun _ _ _ => rfl
  · have same : ∀ x, (s.occurrenceMap.insertIfNew o.id o)[x]? = (s.occurrenceMap.insert o.id o)[x]? := fun x => by
      rw [Std.ExtTreeMap.getElem?_insertIfNew, Std.ExtTreeMap.getElem?_insert]; simp [present]
    simp only [Std.ExtTreeMap.contains_iff_mem, present, ↓reduceIte]
    exact (indexed.insert (Std.ExtTreeMap.getElem?_eq_none present) (apart.congr fun x => (same x).symm)).congr same
      fun _ _ _ => rfl

/-- A begin puts its occurrence's key in place of its record's, after a reservation begun elsewhere (DC26) lost its
record. -/
theorem beginOccurrence_refs {s : State} (indexed : RefsIndexed s) (apart : KeysApart (key s) s.occurrenceMap)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String)
    (apartAfter : KeysApart (key s) (s.beginOccurrence request role sourceType).1.occurrenceMap) :
    RefsBy (key s) (s.beginOccurrence request role sourceType).1.refs
      (s.beginOccurrence request role sourceType).1.occurrenceMap := by
  obtain ⟨base, _, _, placed⟩ := beginOccurrence_placed s request role sourceType
  obtain ⟨_, based, made⟩ := placed
  rw [made] at apartAfter ⊢
  generalize (s.beginOccurrence request role sourceType).2 = o at apartAfter ⊢
  dsimp only at apartAfter ⊢
  have keys : base.keyOf = key s := by
    rcases based with rfl | ⟨id, rfl⟩
    · exact keyOf_eq_key _
    · rw [keyOf_eq_key, key_in, key_in]
  have before : RefsBy (key s) base.refs base.occurrenceMap ∧ KeysApart (key s) base.occurrenceMap := by
    rcases based with rfl | ⟨id, rfl⟩
    · exact ⟨indexed, apart⟩
    · refine ⟨?_, apart.erase id⟩
      show RefsBy (key s) (s.refsErase s.refs id) (s.occurrenceMap.erase id)
      rw [refsErase_eq, keyOf_eq_key]
      exact indexed.eraseBy apart (fun _ _ at_ => at_) id
  rw [refsErase_eq, keys]
  exact before.1.put before.2 apartAfter

/-! ## The phases of `Step`

That each phase `Step` runs itself keeps `WellFormed` (`Laws.Step.Phases`, which `Kernel.Proofs.State` assembles). -/

/-- An input's reset keeps no start fact: it empties the journal, the transitions and the draft. -/
theorem starts_reset (s : State) :
    (starts { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder }).Sublist (starts s) := by
  simp [starts]

/-- `Step.onRunning` starts an input from an empty journal, intents, transitions and draft, on a committed state, whose
transitions the commit emptied (`Laws.Step.orderJournal_closed`), so the issue table loses no unit that ran. -/
theorem reset_wellFormed {s : State} (formed : WellFormed program s) (committed : Committed s) :
    WellFormed program { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder } :=
  formed.narrow {
      indexes := fun held => ⟨held.tokensIn, held.calledIn, fun _ => by simp⟩,
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun fact member => (starts_reset s).subset member, slots := .same rfl, issued := rfl,
      issuing := rfl, issueNext := rfl, ran := fun _ held => by simp [committed.closed] at held,
      rounds := fun _ => .empty rfl rfl
      queues := fun keyed => keyed.kept (fun _ => id) (fun _ => id) (fun _ inside => by simp at inside)
        fun _ held => by simp [committed.closed] at held } rfl
    (formed.startedOnce.sublist ((starts_reset s).map _)) (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- `Step.advanceClock` moves the logical time. -/
theorem clock_wellFormed {s : State} (formed : WellFormed program s) (atMs : Nat) : WellFormed program { s with logicalTimeMs := atMs } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- The interruption marks are written beside everything `WellFormed` reads (`State.interrupt`). -/
theorem interrupt_wellFormed {s : State} (formed : WellFormed program s) (interrupted : TreeMap ScopeOccurrenceId Unit compare) :
    WellFormed program { s with interrupted } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- The handled Error is written beside everything `WellFormed` reads (`State.handling`). -/
theorem handling_wellFormed {s : State} (formed : WellFormed program s) (handledError : Option InstanceFailure) :
    WellFormed program { s with handledError } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- A stage or a raise marks the micro-step's writes it offered or carries (`Draft.offered`), in the draft alone. -/
theorem offered_wellFormed {s : State} (formed : WellFormed program s) (count : Nat) :
    WellFormed program { s with draft := { s.draft with offered := count } } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- The journal facts of writes change only the draft's own list of them (`State.recordWrites`). -/
theorem recordWrites_wellFormed {s : State} (formed : WellFormed program s) (facts : List WriteFact) :
    WellFormed program (s.recordWrites facts) := by
  rw [recordWrites_eq]
  exact formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- Holding a variable for the transaction alone changes only the list of them (`State.holdTransient`). -/
theorem holdTransient_wellFormed {s : State} (formed : WellFormed program s) (scope : ScopeOccurrenceId) (name : String) :
    WellFormed program (s.holdTransient scope name) := by
  rw [holdTransient_eq]
  exact formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- The journal facts of dropped firings change only the draft's own list of them (`State.recordDropped`). -/
theorem recordDropped_wellFormed {s : State} (formed : WellFormed program s) (facts : List DroppedFact) :
    WellFormed program (s.recordDropped facts) := by
  rw [recordDropped_eq]
  exact formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- A decision's journal fact changes only the draft's own list of them (`State.recordDecision`). -/
theorem recordDecision_wellFormed {s : State} (formed : WellFormed program s) (fact : DecisionFact) :
    WellFormed program (s.recordDecision fact) := by
  rw [recordDecision_eq]
  exact formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

theorem offerCounted_noZero {s : State} (full : ∀ u : UnitKey, s.offerRounds[u]? ≠ some 0) (unit : UnitKey) :
    ∀ u : UnitKey, (s.offerCounted unit)[u]? ≠ some 0 := by
  rw [offerCounted_def]
  split
  · split
    · exact full
    · intro u found
      rw [Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · have := Option.some.inj found; omega
      · exact full u found
  · exact full

/-- `Step.conclude` journals the draft, whose start facts the transition carries, as the transition of a unit the
closure has not run, and empties the draft and the write log. -/
theorem journal_wellFormed {s : State} (formed : WellFormed program s) {unit : UnitKey} {transition : Transition}
    (fresh : s.transitions[unit]? = none) (started : transition.started = s.draft.started) :
    WellFormed program { s with transitions := s.transitions.insert unit transition, offerRounds := s.offerCounted unit, draft := {}, writes := [] } :=
  have perm : (starts { s with transitions := s.transitions.insert unit transition, offerRounds := s.offerCounted unit, draft := {}, writes := [] }).Perm
      (starts s) := by
    have inserted := (values_insert_perm (value := transition) fresh).flatMap_right (·.started)
    rw [List.flatMap_cons, started] at inserted
    simp only [starts, List.append_nil]
    exact inserted.trans List.perm_append_comm
  formed.permuted {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => perm.mem_iff.mp, slots := .same rfl, issued := rfl, issuing := rfl,
      issueNext := rfl, ran := fun _ held => by simp [Std.ExtTreeMap.contains_insert, held],
      rounds := fun counted => counted.journal rfl rfl
      indexes := fun held => ⟨held.tokensIn, held.calledIn, offerCounted_noZero held.offerRounds unit⟩
      queues := fun keyed => keyed.kept (fun _ => id) (fun _ => id) (fun _ => id)
        fun _ held => by simp [Std.ExtTreeMap.contains_insert, held] } rfl perm (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- `State.recordEnd` journals an end fact. -/
theorem recordEnd_wellFormed {s : State} (formed : WellFormed program s) (key : OccurrenceKey) (terminal : Terminal) :
    WellFormed program (s.recordEnd key terminal) :=
  recordEnd_eq s key terminal ▸ formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- A micro-step's sole completion leaves its running batch (`Step.absorb`). -/
theorem dequeue_wellFormed {s : State} (formed : WellFormed program s) {signals : List Signal} (fewer : signals.Sublist s.batchSignals) :
    WellFormed program { s with batchSignals := signals } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := (Fewer.of_sublist fewer).append_left _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- The closure takes its next signal off the queue. -/
theorem unqueue_wellFormed {s : State} (formed : WellFormed program s) (unit : UnitKey) :
    WellFormed program { s with queuedSignals := s.queuedSignals.erase unit } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := values_erase_fewer.append_right _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl,
      queues := fun keyed => keyed.unqueue unit } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- Taking a token off the queue keeps only queued tokens. -/
theorem allQueuedTokens_untoken {s : State} {unit : UnitKey} :
    ∀ token ∈ allQueuedTokens (s.takeToken unit), token ∈ allQueuedTokens s := by
  intro token inside
  rw [takeToken_eq] at inside
  rcases List.mem_append.mp inside with keyed | batch
  · exact List.mem_append_left _ (mem_values_erase keyed)
  · exact List.mem_append_right _ batch

/-- The closure takes its next token off the queue. -/
theorem untoken_wellFormed {s : State} (formed : WellFormed program s) (unit : UnitKey) :
    WellFormed program (s.takeToken unit) :=
  takeToken_eq s unit ▸ formed.narrow {
      indexes := fun held => ⟨held.tokensIn.tokensReplaced _ _, held.calledIn, held.offerRounds⟩,
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _,
      tokens := values_erase_fewer.append_right _, signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl, tokensIn := fun _ => by have t := takeToken_tokensIn formed.tokensIn unit; rw [takeToken_eq] at t; exact t,
      queues := fun keyed => keyed.untoken unit } rfl
    formed.startedOnce (by have b := takeToken_busy formed.busy unit; rw [takeToken_eq] at b; exact b) (by have c := takeToken_busyCompact formed.busyCompact unit; rw [takeToken_eq] at c; exact c)
    (by have r := takeToken_reach formed.reach unit; rw [takeToken_eq] at r; exact r)

/-- `Step.conclude` moves a micro-step's signals under its unit key (`State.queueBatch`): the queue keeps them, at
most. -/
theorem allSignals_queueBatch (s : State) (unit : UnitKey) (grouped : Nat → Option UnitKey := fun _ => none) :
    Fewer (allSignals (s.queueBatch unit grouped)) (allSignals s) := by
  rw [queueBatch_grouped_eq]
  simpa [allSignals, List.zipIdx_map_fst] using
    foldl_insert_fewer (batchKey unit grouped) s.batchSignals.zipIdx s.queuedSignals

/-- `Step.conclude` moves a micro-step's tokens under its unit key (`State.queueBatch`): the queue keeps them, at
most. -/
theorem allQueuedTokens_queueBatch (s : State) (unit : UnitKey) (grouped : Nat → Option UnitKey := fun _ => none) :
    Fewer (allQueuedTokens (s.queueBatch unit grouped)) (allQueuedTokens s) := by
  rw [queueBatch_grouped_eq]
  simpa [allQueuedTokens, List.zipIdx_map_fst] using foldl_insert_fewer unit.tokenUnit s.batchTokens.zipIdx s.queuedTokens

/-- `Step.conclude` moves a micro-step's batches under its unit key (`State.queueBatch`), which it journalled first, a
body's finish under its finish root, which is no unit's signal step: the queue views keep their entries, at most, and
the queues' keys stay their units' (`queueBatch_queuesKeyed`). -/
theorem queueBatch_wellFormed {s : State} (formed : WellFormed program s) (unit : UnitKey)
    (grouped : Nat → Option UnitKey) (journalled : Journalled s unit)
    (roots : ∀ index root, grouped index = some root → ∀ (other : UnitKey) step, root ≠ other.signalUnit step) :
    WellFormed program (s.queueBatch unit grouped) := by
  have tokens := allQueuedTokens_queueBatch s unit grouped
  have signals := allSignals_queueBatch s unit grouped
  have keyed := queueBatch_queuesKeyed formed.queues journalled roots
  rw [queueBatch_grouped_eq] at tokens signals keyed ⊢
  exact formed.narrow {
      indexes := fun held => ⟨NoEmptyEntries.fold (fun _ _ full => (full.tokensReplaced _ _).tokensAdd _ _) _ held.tokensIn,
        held.calledIn, held.offerRounds⟩,
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens, signals, starts := fun _ => id,
      slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl, tokensIn := fun _ => by have t := queueBatch_tokensIn formed.tokensIn unit grouped; rw [queueBatch_grouped_eq] at t; exact t,
      queues := fun _ => keyed } rfl formed.startedOnce (by have b := queueBatch_busy formed.busy unit grouped; rw [queueBatch_grouped_eq] at b; exact b) (by have c := queueBatch_busyCompact formed.busyCompact unit grouped; rw [queueBatch_grouped_eq] at c; exact c)
    (by have r := queueBatch_reach formed.reach unit grouped; rw [queueBatch_grouped_eq] at r; exact r)

/-- `State.closeOwnItems` closes the items waiting for an occurrence. -/
theorem closeOwnItems_wellFormed {s : State} (formed : WellFormed program s) (occurrence : OccurrenceId) :
    WellFormed program (s.closeOwnItems occurrence) :=
  closeOwnItems_eq s occurrence formed.distinct.items ▸ formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .filter _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl,
      attached := fun indexed => indexed.filter formed.distinct.items _,
      elements := fun indexed => indexed.filter formed.distinct.items _ } rfl
    formed.startedOnce (by
      have b := closeOwnItems_busy formed.busy formed.distinct.items occurrence
      rw [closeOwnItems_eq _ _ formed.distinct.items] at b; exact b) (by
      have c := closeOwnItems_busyCompact formed.busyCompact formed.distinct.items occurrence
      rw [closeOwnItems_eq _ _ formed.distinct.items] at c; exact c) (by
      have r := closeOwnItems_reach formed.reach formed.distinct.items occurrence
      rw [closeOwnItems_eq _ _ formed.distinct.items] at r; exact r)

/-- Replacing what open items wait for, each keeping its identity, element, scope occurrence, occurrence and
attachment, keeps a state well-formed when a start Event's item still waits for a trigger, an item that waited for a
trigger still does and one a firing fits still fits it (`FiredFits`, which a queued firing reads): no other clause reads
what an item waits for. -/
theorem rekind_wellFormed {s : State} (formed : WellFormed program s) {change : OpenItem → OpenItem}
    {index : ReachIndex} {reported : List ScopeOccurrenceId}
    (kept : ∀ item, change item = { item with kind := (change item).kind })
    (waits : ∀ item ∈ itemList s.openItems, ((program.element? item.element).bind (·.start?)).isSome = true →
      AwaitsTrigger (change item).kind)
    (working : ∀ item ∈ itemList s.openItems, AwaitsTrigger item.kind → AwaitsTrigger (change item).kind)
    (signalled : ∀ item ∈ itemList s.openItems, (change item).kind.view.signal.isSome = true → item.kind.view.signal.isSome = true)
    (sited : ∀ item ∈ itemList s.openItems, Sited program (change item).kind item.element ∧
      ∀ job, (change item).kind.view.job = some job → ∃ was, item.kind.view.job = some was ∧ was.phase = job.phase)
    (timed : ∀ item ∈ itemList s.openItems, (change item).kind.view.timer.isSome = true → item.kind.view.timer.isSome = true)
    (fits : ∀ item ∈ itemList s.openItems, SiteFits program item.site (change item).kind item.element)
    (busy : BusyCounted { s with openItems := s.openItems.map fun _ item => change item, reachIn := index, reporting := reported })
    (reach : ReachCounted { s with openItems := s.openItems.map fun _ item => change item, reachIn := index, reporting := reported })
    (fitted : ∀ item ∈ itemList s.openItems, ∀ fired, FiredFits fired item.kind → FiredFits fired (change item).kind) :
    WellFormed program { s with openItems := s.openItems.map fun _ item => change item, reachIn := index, reporting := reported } := by
  have keys : key { s with openItems := s.openItems.map fun _ item => change item, reachIn := index, reporting := reported } = key s :=
    funext fun _ => key_congr (by apply instanceOf_congr <;> rfl)
  have instances : ∀ x, { s with openItems := s.openItems.map fun _ item => change item, reachIn := index, reporting := reported }.instanceOf x = s.instanceOf x :=
    instanceOf_congr rfl rfl
  have back : ∀ item ∈ itemList ({ s with openItems := s.openItems.map fun _ item => change item, reachIn := index, reporting := reported } : State).openItems,
      ∃ old ∈ itemList s.openItems, change old = item := fun _ member => by
    obtain ⟨old, inside, made⟩ := mem_itemList_map.mp (member)
    exact ⟨old, inside, made⟩
  have ids : (fun item => (change item).id) = (·.id) := funext fun item => by rw [kept item]
  have keeps : ∀ x, (change x).id.occurrence = x.id.occurrence ∧ (change x).element = x.element ∧
      (change x).scope = x.scope ∧ (change x).attachedTo = x.attachedTo := fun x => by rw [kept x]; simp [openItem_attachedTo_def]
  refine ⟨?issued, ?distinct, formed.startedOnce, formed.activations.congr rfl, ?reservations,
    ?owned, ?rooted, formed.failure,
    ⟨formed.queue.ends, formed.queue.completes,
      formed.queue.compensates,
      fun raised origin queued => (formed.queue.cancels raised origin queued).keep (.of_same rfl rfl (.refl _)) (fun _ => id) fun _ _ stands => ⟨stands, by apply instanceOf_congr <;> rfl⟩,
      fun id fired queued => ⟨⟨(formed.queue.fires id fired queued).1.1, fun item member named => by
        obtain ⟨old, inside, rfl⟩ := back item member
        have key : old.id = id := by rw [kept old] at named; exact named
        exact fitted old inside fired ((formed.queue.fires id fired queued).1.2 old inside key)⟩,
        (formed.queue.fires id fired queued).2⟩⟩, formed.counted,
    ?occurrencesCounted, formed.ownedBelow, ?claimed,
    formed.settled.transport (.same rfl) (.refl _) (.refl _) (fun _ member _ => .inl member) (fun _ queued => queued)
      (fun _ member => member) (fun _ member => .inl member), ?attachedReserved, ?typed, ?worked, formed.roles,
    formed.raises.same rfl rfl rfl rfl rfl rfl, formed.bodyRoles, ?itemRoles, formed.issuer.same rfl rfl rfl rfl, busy, formed.busyCompact, ⟨formed.indexes.tokensIn, formed.indexes.calledIn, formed.indexes.offerRounds⟩, formed.tokensIn, formed.owners,
    formed.attached.same fun key => by
      simp only [namedIn, Std.ExtTreeMap.getElem?_map]; cases s.openItems[key]? <;> simp [(keeps _).2.2.2],
    formed.elements.same fun key => by
      simp only [namedIn, Std.ExtTreeMap.getElem?_map]; cases s.openItems[key]? <;> simp [Laws.State.byElement_def, keeps],
    formed.holders, formed.registryCompact, formed.retainedIn, formed.resumes, reach, formed.called, (by unfold RefsIndexed; rw [keys]; exact formed.refs), formed.triggers, formed.parkedTargets, formed.parkedArrived, formed.parkedIndexed, formed.rounds, formed.queues,
    formed.covered.reitem (reachIn := index) (reporting := reported) fun item member => by
      obtain ⟨old, inside, rfl⟩ := back item member
      rw [kept old]; exact ⟨old, inside, rfl, rfl, by simp [openItem_attachedTo_def]⟩, ?sited, formed.innerStarted, ?stagedItems, ?startsPlaced, ?instancesStand, formed.exits.same rfl rfl rfl,
      formed.resumesEvent.same rfl rfl⟩
  case startsPlaced =>
    intro item member site
    obtain ⟨old, inside, rfl⟩ := back item member
    obtain ⟨-, element, scope, -⟩ := keeps old
    have oldSite : old.site = .start := by rw [kept old] at site; exact site
    rw [element, scope]
    exact (formed.startsPlaced old inside oldSite).imp fun _ held => ⟨declaredAt_kept (by rfl) (by rfl) held.1, held.2⟩
  case instancesStand => exact formed.instancesStand.congr rfl rfl
  case stagedItems =>
    exact formed.stagedItems.rekind rfl (fun item => by rw [kept item]; exact ⟨rfl, rfl⟩) back
  case sited =>
    intro item member
    obtain ⟨old, inside, rfl⟩ := back item member
    obtain ⟨placed, phased⟩ := sited old inside
    refine ⟨(keeps old).2.1 ▸ placed, fun job found occurrence present named => ?_, fun timer => ?_, ?_⟩
    · obtain ⟨was, held, same⟩ := phased job found
      rw [(keeps old).1] at named
      have anchored := (formed.sited old inside).2.1 was held occurrence present named
      rw [same] at anchored
      have sameSite : (change old).site = old.site := by rw [kept old]
      rw [sameSite]
      exact anchored
    · rw [kept old]
      exact (formed.sited old inside).2.2.1 (timed old inside timer)
    · rw [kept old]
      exact fits old inside
  case itemRoles =>
    refine formed.itemRoles.transport (fun item member => ?_) fun _ _ occurrence present _ => ⟨occurrence, present, rfl, rfl⟩
    obtain ⟨old, inside, rfl⟩ := back item member
    exact ⟨old, inside, (keeps old).1.symm, by rw [kept old]⟩
  case worked =>
    intro item member working' occurrence present named
    obtain ⟨old, inside, rfl⟩ := back item member
    rw [(keeps old).1] at named
    exact formed.worked old inside (working'.imp (fun unwaiting waiting => unwaiting (working old inside waiting))
      fun ⟨waited, signal⟩ => ⟨by rw [kept old] at waited; exact waited, signalled old inside signal⟩) occurrence present named
  case attachedReserved =>
    intro item member attached
    obtain ⟨old, inside, rfl⟩ := back item member
    rw [(keeps old).2.2.2] at attached
    rw [(keeps old).1]
    exact formed.attachedReserved old inside attached
  case typed =>
    intro item member started
    obtain ⟨old, inside, rfl⟩ := back item member
    have same : ∀ x, (change x).id.occurrence = x.id.occurrence ∧ (change x).element = x.element := fun x =>
      ⟨(keeps x).1, (keeps x).2.1⟩
    rw [(same old).2] at started
    obtain ⟨unbegun, alone, uncompleted, _⟩ := formed.typed old inside started
    refine ⟨(same old).1 ▸ unbegun, fun other present named => ?_, (same old).1 ▸ uncompleted, waits old inside started⟩
    obtain ⟨oldOther, otherInside, rfl⟩ := back other present
    rw [(same oldOther).1, (same old).1] at named
    rw [alone oldOther otherInside named]
  case issued =>
    refine ⟨formed.issued.occurrences, fun item member => ?_, formed.issued.scopes, formed.issued.positions,
    formed.issued.occurrencePositions,
      formed.issued.namesKept (fun _ member => member) (.of_eq rfl), formed.issued.slotsKept rfl⟩
    obtain ⟨old, inside, rfl⟩ := back item member
    rw [kept old]
    exact formed.issued.items old inside
  case distinct =>
    refine ⟨formed.distinct.occurrencesKeyed, ?_, formed.distinct.scopesKeyed, keys ▸ formed.distinct.keys⟩
    exact keyedBy_map formed.distinct.items fun item => by rw [kept item]
  case reservations =>
    unfold ReservationsUnstarted
    rw [keys]
    exact formed.reservations
  case owned =>
    refine { formed.owned with
      itemScopes := fun item member => ?_, itemOccurrences := fun item member => ?_, attachments := fun item member => ?_ }
    all_goals obtain ⟨old, inside, rfl⟩ := back item member
    all_goals simp only [keeps]
    · exact formed.owned.itemScopes old inside
    · exact formed.owned.itemOccurrences old inside
    · exact formed.owned.attachments old inside
  case rooted =>
    exact ⟨formed.rooted.1, formed.rooted.2.1, fun scope member =>
      Within.congr (s := s) (t := { s with openItems := s.openItems.map fun _ item => change item, reachIn := index, reporting := reported }) rfl (formed.rooted.2.2 scope member)⟩
  case occurrencesCounted =>
    unfold OccurrencesCounted
    rw [keys]
    exact formed.occurrencesCounted
  case claimed =>
    refine ⟨fun item member attached reserved other inside same => ?_, fun request queued => ?_,
      formed.claimed.signalsApart, formed.claimed.tokensApart, formed.claimed.queuesApart, formed.claimed.uncompleted,
      formed.claimed.scopesIssued, formed.claimed.innerPlaced⟩
    · obtain ⟨old, oldInside, rfl⟩ := back item member
      obtain ⟨oldOther, otherInside, rfl⟩ := back other inside
      simp only [keeps] at attached same reserved
      rw [formed.claimed.attached old oldInside attached reserved oldOther otherInside same]
    · obtain ⟨nodup, beginnable⟩ := formed.claimed.named request queued
      refine ⟨nodup, fun id named => ?_⟩
      obtain ⟨⟨below, facts⟩, fits⟩ := beginnable id named
      refine ⟨⟨below, fun occurrence member same => ?_⟩, fits⟩
      obtain ⟨unbegun, free, instance_, unjob⟩ := facts occurrence member same
      refine ⟨unbegun, fun item inside => ?_, fun present => by rw [instances, instances]; exact instance_ present, unjob⟩
      obtain ⟨old, oldInside, rfl⟩ := back item inside
      simp only [keeps]
      exact free old oldInside

/-- Replacing what the open item under `id` waits for keeps a state well-formed when a kind that awaited a trigger still
does, and the new kind stands where the item does, a job keeping its phase. -/
theorem rekindItem_wellFormed {s : State} (formed : WellFormed program s) (id : ItemKey) (kind : OpenKind)
    (waits : ∀ item ∈ itemList s.openItems, item.id = id → AwaitsTrigger item.kind → AwaitsTrigger kind)
    (sited : ∀ item ∈ itemList s.openItems, item.id = id → Sited program kind item.element ∧
      ∀ job, kind.view.job = some job → ∃ was, item.kind.view.job = some was ∧ was.phase = job.phase)
    (timed : kind.view.timer.isSome = true → ∀ item ∈ itemList s.openItems, item.id = id → item.kind.view.timer.isSome = true)
    (fits : ∀ item ∈ itemList s.openItems, item.id = id → SiteFits program item.site kind item.element)
    (fitted : ∀ item ∈ itemList s.openItems, item.id = id → ∀ fired, FiredFits fired item.kind → FiredFits fired kind)
    (unsignalled : kind.view.signal = none := by simp) :
    WellFormed program (s.rekindItem id kind) := by
  have busy := rekindItem_busy formed.busy formed.distinct.items id kind
  have reach := rekindItem_reach formed.reach formed.distinct.items id kind
  rw [rekindItem_map formed.distinct.items] at busy reach ⊢
  have still : ∀ item ∈ itemList s.openItems, AwaitsTrigger item.kind →
      AwaitsTrigger (if item.id == id then { item with kind } else item).kind := fun item member awaits => by
    split
    · exact waits item member (beq_iff_eq.mp ‹_›) awaits
    · exact awaits
  refine rekind_wellFormed formed (fun _ => by split <;> rfl)
    (fun item member start => still item member (formed.typed item member start).2.2.2) still
    (fun item _ => by split <;> simp [unsignalled]) (fun item member => ?_)
    (fun item member => by split; exact fun timer => timed timer item member (beq_iff_eq.mp ‹_›); exact fun timer => timer)
    (fun item member => by
      split
      · exact fits item member (beq_iff_eq.mp ‹_›)
      · exact (formed.sited item member).2.2.2) busy reach
    (fun item member fired was => by
      split
      · exact fitted item member (beq_iff_eq.mp ‹_›) fired was
      · exact was)
  split
  · exact sited item member (beq_iff_eq.mp ‹_›)
  · exact ⟨(formed.sited item member).1, fun job found => ⟨job, found, rfl⟩⟩

/-- Queuing a signal keeps a state well-formed when the queue stays sound and the claims single, and, should it be a
completion, it completes no start Event's reservation an item holds. -/
theorem signal_wellFormed {s : State} {signal : Signal} (formed : WellFormed program s) (queue : QueueSound (s.signal signal))
    (claimed : ReservationsClaimed (s.signal signal)) (settled : SlotsSettled (s.signal signal))
    (unstarted : ∀ id leave writes rule, signal = .complete id leave writes rule → ∀ item ∈ itemList s.openItems,
      ((program.element? item.element).bind (·.start?)).isSome = true → item.id.occurrence ≠ id)
    (raisable : ∀ raised origin, signal = .raise raised origin → Raisable program s origin)
    (covers : ∀ request, signal = .begin request → BeginCovered s request)
    (exits : ∀ scope, ExitsAt signal scope → ExitLevel s scope)
    (resumed : SignalResumeEvent program signal := by
      exact Kernel.Laws.State.SignalResumeEvent.of_ne fun _ _ _ _ _ same => by cases same)
    (starts : ∀ request, signal = .begin request → InnerStarted program s request := by
      exact fun _ same => by cases same <;> exact Kernel.Laws.State.InnerStarted.none rfl) :
    WellFormed program (s.signal signal) := by
  rw [signal_eq] at *
  have keys : key { s with batchSignals := s.batchSignals ++ [signal] } = key s :=
    funext fun _ => key_congr (by apply instanceOf_congr <;> rfl)
  have sameItems : (itemList ({ s with batchSignals := s.batchSignals ++ [signal] } : State).openItems) = itemList s.openItems := items_congr rfl
  have exitsAfter : ExitsOwned { s with batchSignals := s.batchSignals ++ [signal] } :=
    formed.exits.transport (.of_same rfl rfl (.of_eq rfl)) (fun _ member => .inl member) (fun _ member => .inl member)
      fun queued member => by
        rcases List.mem_append.mp (allSignals_append s _ ▸ member) with old | new
        · exact .inl old
        · exact .inr fun scope at_ => (exits scope (List.mem_singleton.mp new ▸ at_)).transport (.of_same rfl rfl (.of_eq rfl))
            fun _ member => .inl member
  have resumesAfter : ResumesEvent program { s with batchSignals := s.batchSignals ++ [signal] } :=
    formed.resumesEvent.transport (fun _ member => .inl member) fun queued member => by
      rcases List.mem_append.mp (allSignals_append s _ ▸ member) with old | new
      · exact .inl old
      · exact .inr (List.mem_singleton.mp new ▸ resumed)
  refine {
  issued := ⟨formed.issued.occurrences, fun item member => formed.issued.items item (items_same member rfl),
    formed.issued.scopes, formed.issued.positions,
    formed.issued.occurrencePositions,
      formed.issued.namesKept (fun _ member => member) (.of_eq rfl), formed.issued.slotsKept rfl⟩
  distinct := ⟨formed.distinct.occurrencesKeyed, formed.distinct.items, formed.distinct.scopesKeyed, keys ▸ formed.distinct.keys⟩
  startedOnce := formed.startedOnce
  activations := formed.activations.congr rfl
  reservations := by unfold ReservationsUnstarted; rw [keys]; exact formed.reservations
  owned := { formed.owned with
    itemScopes := fun item member => formed.owned.itemScopes item (items_same member rfl), itemOccurrences := fun item member => formed.owned.itemOccurrences item (items_same member rfl),
    attachments := fun item member => formed.owned.attachments item (items_same member rfl) }
  rooted := ⟨formed.rooted.1, formed.rooted.2.1, fun scope member =>
    Within.congr (s := s) (t := { s with batchSignals := s.batchSignals ++ [signal] }) rfl (formed.rooted.2.2 scope member)⟩
  failure := formed.failure
  queue := queue
  counted := formed.counted
  occurrencesCounted := by unfold OccurrencesCounted; rw [keys]; exact formed.occurrencesCounted
  ownedBelow := formed.ownedBelow
  claimed := claimed
  settled := settled
  attachedReserved := by unfold AttachedReserved; rw [sameItems]; exact formed.attachedReserved
  typed := by
    unfold Typed; rw [sameItems]
    exact fun item member started =>
    have ⟨unbegun, alone, uncompleted, waits⟩ := formed.typed item member started
    ⟨unbegun, alone, fun leave writes rule queued => (List.mem_append.mp (allSignals_append s _ ▸ queued)).elim (uncompleted leave writes rule)
      fun new => unstarted _ leave writes rule (List.mem_singleton.mp new).symm item member started rfl, waits⟩
  worked := by unfold Worked; rw [sameItems]; exact formed.worked
  roles := formed.roles
  bodyRoles := formed.bodyRoles
  itemRoles := by unfold ItemRoles; rw [sameItems]; exact formed.itemRoles
  sited := formed.sited.shrink (fun _ member => items_same member rfl) fun _ member => member
  innerStarted := fun request queued => by
    rcases queued with signal' | token
    · rcases List.mem_append.mp (allSignals_append s _ ▸ signal') with old | new
      · exact formed.innerStarted request (.inl old)
      · exact starts request (List.mem_singleton.mp new).symm
    · exact formed.innerStarted request (.inr token)
  stagedItems := formed.stagedItems.shrink (fun _ member => member) fun _ member => items_same member rfl
  startsPlaced := formed.startsPlaced.congr rfl rfl fun _ member => items_same member rfl
  instancesStand := formed.instancesStand.congr rfl rfl, exits := exitsAfter, resumesEvent := resumesAfter
  raises := fun raised origin queued => by
    have carried : Raisable program s origin := by
      rcases List.mem_append.mp (allSignals_append s _ ▸ queued) with old | new
      · exact formed.raises raised origin old
      · exact raisable raised origin (List.mem_singleton.mp new).symm
    exact carried
  issuer := formed.issuer.same rfl rfl rfl rfl
  busy := formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl), busyCompact := formed.busyCompact, indexes := ⟨formed.indexes.tokensIn, formed.indexes.calledIn, formed.indexes.offerRounds⟩, tokensIn := formed.tokensIn, owners := formed.owners, attached := formed.attached, elements := formed.elements, holders := formed.holders, registryCompact := formed.registryCompact, retainedIn := formed.retainedIn
  resumes := formed.resumes, reach := formed.reach.kept rfl rfl rfl rfl rfl rfl, called := formed.called
  refs := by unfold RefsIndexed; rw [keys]; exact formed.refs
  triggers := formed.triggers, parkedTargets := formed.parkedTargets, parkedArrived := formed.parkedArrived,
  parkedIndexed := formed.parkedIndexed, rounds := formed.rounds, queues := formed.queues
  covered := ?covered }
  case covered =>
  exact formed.covered.shrink (runs := fun run member => ⟨member, formed.covered.runsStanding run member⟩)
    (counts := fun _ => id) (fun _ member => member) (fun _ member => member) (fun _ member => items_same member rfl)
    (.refl _) (.of_same rfl rfl (.refl _)) (.of_same rfl rfl rfl (.refl _)) (fun k v found => ⟨found, (formed.covered.held k v found).2.1⟩)
    (fun k v found => ⟨found, (formed.covered.bodies k v found).1⟩) (fun _ mark => mark) (fun request queued => by
      rcases queued with signal | token
      · rcases List.mem_append.mp (allSignals_append s _ ▸ signal) with old | new
        · exact formed.covered.begins request (.inl old)
        · exact covers request (List.mem_singleton.mp new).symm
      · exact formed.covered.begins request (.inr token)) (.same _)

/-- A queued signal other than a begin keeps the slots settled when, should it be a compensation, it may end as it
asks (`Resumable`). Which signal it is, `Kernel.Proofs.Step` tells. -/
theorem signal_settled {s : State} {signal : Signal} (formed : WellFormed program s)
    (notBegin : ∀ request, signal ≠ .begin request)
    (compensates : ∀ scope activity trigger leave resume,
      signal = .compensate scope activity trigger leave (some resume) → Resumable s resume)
    (raised : ∀ raised origin host, signal = .raise raised origin → origin.host = some host → Settled s host) :
    SlotsSettled (s.signal signal) := by
  rw [signal_eq]
  have queuedOld : ∀ request, Queued { s with batchSignals := s.batchSignals ++ [signal] } request → Queued s request :=
    fun request queued => queued.elim (fun queued => .inl ((List.mem_append.mp (allSignals_append s _ ▸ queued)).resolve_right fun new =>
      notBegin request (List.mem_singleton.mp new).symm)) .inr
  have carry : ∀ id, Settled s id → Settled { s with batchSignals := s.batchSignals ++ [signal] } id := fun _ settled =>
    settled.transport (.refl _) (fun _ member _ => .inl member) queuedOld
  refine ⟨fun waiting member => carry _ (formed.settled.parked waiting member),
    fun run member => carry _ (formed.settled.bodies run member),
    fun run member occurrence leave resume => carry _ (formed.settled.resumed run member occurrence leave resume),
    fun scope activity trigger leave occurrence resume member => carry _ ?_, formed.settled.placed,
    formed.settled.coherent, formed.settled.runsPlaced,
    fun raised' origin host member named => carry _ ?_, formed.settled.apart⟩
  · rcases List.mem_append.mp (allSignals_append s _ ▸ member) with old | new
    · exact formed.settled.queued scope activity trigger leave occurrence resume old
    · exact (compensates scope activity trigger leave _ (List.mem_singleton.mp new).symm).1 _ _ rfl
  · rcases List.mem_append.mp (allSignals_append s _ ▸ member) with old | new
    · exact formed.settled.raised raised' origin host old named
    · exact raised raised' origin host (List.mem_singleton.mp new).symm named

/-- A queued signal keeps the queue sound when, should it be an arming, what it names was issued and its host, while it
stands, is begun in the named scope occurrence, and, should it be an instance end, it records a failure exactly when it
fails. Which signal it is, `Kernel.Proofs.Step` tells, since only `Signal`'s owners may tell its constructors apart. -/
theorem signal_queueSound {s : State} {signal : Signal} (formed : WellFormed program s)
    (ends : ∀ status failure, signal = .endInstance status failure → (failure.isSome = true ↔ status = .failed))
    (completes : ∀ id leave writes rule, signal = .complete id leave writes rule → OccurrenceIssued s id ∧
      ∀ occurrence ∈ s.occurrences, occurrence.id = id → ¬ StagedInstance occurrence)
    (compensates : ∀ scope activity trigger leave resume, signal = .compensate scope activity trigger leave resume →
      CompensationQueued s trigger leave resume)
    (cancels : ∀ raised origin, signal = .raise raised origin → CancelCounted s raised origin)
    (fires : ∀ id fired, signal = .fire id fired → FireSound s id fired ∧ ∀ at_, fired ≠ .timer at_) :
    QueueSound (s.signal signal) := by
  rw [signal_eq]
  exact {
  ends status failure queued := by
    rcases List.mem_append.mp (allSignals_append s _ ▸ queued) with old | new
    · exact formed.queue.ends status failure old
    · exact ends status failure (List.mem_singleton.mp new).symm
  completes id leave writes rule queued := by
    rcases List.mem_append.mp (allSignals_append s _ ▸ queued) with old | new
    · exact formed.queue.completes id leave writes rule old
    · exact completes id leave writes rule (List.mem_singleton.mp new).symm
  compensates scope activity trigger leave resume queued := by
    rcases List.mem_append.mp (allSignals_append s _ ▸ queued) with old | new
    · exact formed.queue.compensates scope activity trigger leave resume old
    · exact compensates scope activity trigger leave resume (List.mem_singleton.mp new).symm
  cancels raised origin queued := by
    rcases List.mem_append.mp (allSignals_append s _ ▸ queued) with old | new
    · exact (formed.queue.cancels raised origin old).keep (.of_same rfl rfl (.refl _)) (fun _ => id) fun _ _ stands => ⟨stands, by apply instanceOf_congr <;> rfl⟩
    · exact (cancels raised origin (List.mem_singleton.mp new).symm).keep (.of_same rfl rfl (.refl _)) (fun _ => id) fun _ _ stands => ⟨stands, by apply instanceOf_congr <;> rfl⟩
  fires id fired queued := by
    have sound : FireSound s id fired ∧ ∀ at_, fired ≠ .timer at_ := by
      rcases List.mem_append.mp (allSignals_append s _ ▸ queued) with old | new
      · exact formed.queue.fires id fired old
      · exact fires id fired (List.mem_singleton.mp new).symm
    exact sound.imp_left fun sound => sound.keep (fun _ _ held => held) fun _ member _ => .inl (items_same member rfl) }

/-- Queuing a signal that is no begin, and if a completion, then of an occurrence no queued begin names, keeps the
claims single. Which signal it is, `Kernel.Proofs.Step` tells. -/
theorem signal_claimed {s : State} {signal : Signal} (formed : WellFormed program s)
    (notBegin : ∀ request, signal ≠ .begin request)
    (completes : ∀ id leave writes rule, signal = .complete id leave writes rule →
      ∀ request, Queued s request → id ∉ names request) :
    ReservationsClaimed (s.signal signal) := by
  rw [signal_eq]
  have old : ∀ request, Signal.begin request ∈ allSignals { s with batchSignals := s.batchSignals ++ [signal] } →
      Signal.begin request ∈ allSignals s :=
    fun request queued => (List.mem_append.mp (allSignals_append s _ ▸ queued)).resolve_right fun new =>
      notBegin request (List.mem_singleton.mp new).symm
  have queuedOld : ∀ request, Queued { s with batchSignals := s.batchSignals ++ [signal] } request → Queued s request := fun request queued =>
    queued.elim (fun queued => .inl (old request queued)) .inr
  exact ⟨fun item member attached reserved other inside same => formed.claimed.attached item (items_same member rfl)
      attached reserved other (items_same inside rfl) same,
    fun request queued => (formed.claimed.named request (queuedOld request queued)).imp id
      fun beginnable id named => ⟨(beginnable id named).1.congr (.refl _) rfl (items_congr rfl) rfl fun _ => by
        apply instanceOf_congr <;> rfl, (beginnable id named).2⟩,
    fun first second pair => formed.claimed.signalsApart first second (pair_of_append (allSignals_append s _ ▸ pair) (notBegin second).symm),
    formed.claimed.tokensApart,
    fun first second queued token => formed.claimed.queuesApart first second (old first queued) token,
    fun request id leave writes rule queued named completed => formed.claimed.uncompleted request id leave writes rule
      (queuedOld request queued) named ((List.mem_append.mp (allSignals_append s _ ▸ completed)).resolve_right fun new =>
        completes id leave writes rule (List.mem_singleton.mp new).symm request (queuedOld request queued) named),
    fun request queued => formed.claimed.scopesIssued request (queuedOld request queued),
    fun request queued => formed.claimed.innerPlaced request (queuedOld request queued)⟩

/-- No queued begin names a begun occurrence that stands: what a queued begin names is unbegun while it stands. -/
theorem begun_unnamed {s : State} (formed : WellFormed program s) {occurrence : Occurrence} (member : occurrence ∈ s.occurrences)
    (begun : occurrence.begun = true) : ∀ request, Queued s request → occurrence.id ∉ names request :=
  fun request queued named => by
    have := ((formed.claimed.named request queued).2 _ named).1.2 occurrence member rfl
    simp [begun] at this

/-- No queued begin names the occurrence an open item waits for: a beginnable reservation has no item waiting for it. -/
theorem waited_unnamed {s : State} (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems) :
    ∀ request, Queued s request → item.id.occurrence ∉ names request :=
  fun request queued named => by
    obtain ⟨occurrence, inside, same, _⟩ := formed.owned.itemOccurrences item member
    have := (((formed.claimed.named request queued).2 _ named).1.2 occurrence inside same).2.1 item member
    exact this.1 rfl

/-- A begun occurrence that stands has settled. -/
theorem begun_settled {s : State} (formed : WellFormed program s) {occurrence : Occurrence} (member : occurrence ∈ s.occurrences)
    (begun : occurrence.begun = true) : Settled s occurrence.id :=
  ⟨formed.issued.occurrences occurrence member, fun other inside same => by
    rw [nodup_map_eq formed.distinct.occurrences inside member same]
    exact begun, begun_unnamed formed member begun⟩

/-- An Error exit's re-raise starts at a standing owner, begun since it owns a standing scope occurrence
(`Owned.scopeOwners`): the raise is raisable and its host settled. -/
theorem exitOwner_raisable {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId} {owner : Occurrence}
    (found : s.exitOwner? scope = some owner) (decided : DecidedCatch) :
    Raisable program s (State.exitOrigin owner decided) ∧ Settled s owner.id := by
  obtain ⟨member, rest⟩ := exitOwner?_some found
  obtain ⟨entry, standing, -, owns⟩ := rest
  obtain ⟨other, inside, same, otherBegun⟩ := formed.owned.scopeOwners entry standing owner.id owns
  have begun : owner.begun = true := by
    rw [nodup_map_eq formed.distinct.occurrences member inside same.symm]; exact otherBegun
  have settled := begun_settled formed member begun
  obtain ⟨home, homeIn, homeId⟩ := List.mem_map.mp (formed.owned.occurrenceScopes owner member)
  refine ⟨fun _ => ?_, settled⟩
  rw [exitOrigin_def]
  exact ⟨homeId ▸ formed.issued.scopes home homeIn, fun _ same => Option.some.inj same ▸ settled.1,
    fun o inside same => settled.2.1 o inside (Option.some.inj same).symm⟩

/-- A queued signal other than a begin keeps what has settled. -/
theorem Settled.signal {s : State} {id : OccurrenceId} (settled : Settled s id) {signal : Signal}
    (notBegin : ∀ request, signal ≠ .begin request) : Settled (s.signal signal) id := by
  rw [signal_eq]
  exact settled.transport (.refl _) (fun _ member _ => .inl member) fun request queued =>
    queued.elim (fun queued => .inl ((List.mem_append.mp (allSignals_append s _ ▸ queued)).resolve_right fun new =>
      notBegin request (List.mem_singleton.mp new).symm)) .inr

/-- Replacing the slots, and the busy index beside them, keeps a state well-formed when what they complete has settled:
no other clause reads them, and `t` keeps every field one reads (`SlotsOnly`), so an index added to `State` leaves this
law as it is (DC29). -/
theorem slots_wellFormed {s t : State} (formed : WellFormed program s) (settled : SlotsSettled t) (busy : BusyCounted t)
    (busyCompact : BusyCompact t)
    (reach : ReachCounted t) (holders : HoldersIndexed t.slots.compensation) (registry : RegistryCompact t.slots.compensation) (retainedIn : RetainedIndexed t.slots.compensation)
    (resumes : ResumesCounted t.slots.compensation) (triggers : TriggersCounted t.slots.compensation) (parked : ∀ waiting ∈ t.slots.parked, waiting.occurrence.scope ∈ scopeIds s)
    (targets : ParkedTargets program t.slots.parkedMap) (arrived : ParkedArrived t) (indexed : ParkedIndexed t)
    (slots : SlotsCovered s t.slots) (same : SlotsOnly s t := by exact {})
    (order : s.nextOrder ≤ t.nextOrder := by exact Nat.le_refl _)
    (exitRuns : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨
      ∀ code message decided, run.resume = some (.raise code message decided) → ExitLevel s run.scope := by
      exact fun _ member => .inl member)
    (eventRuns : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨ ResumeEvent program run.resume := by
      exact fun _ member => .inl member) : WellFormed program t := by
  rw [same.eq] at settled busy reach holders registry retainedIn resumes triggers parked targets arrived indexed eventRuns ⊢
  have keys : key (SlotsOnly.onto s t) = key s := funext fun _ => key_congr (by apply instanceOf_congr <;> rfl)
  have sameItems : (itemList (SlotsOnly.onto s t).openItems) = itemList s.openItems := items_congr rfl
  have exitsAfter : ExitsOwned (SlotsOnly.onto s t) :=
    formed.exits.transport (.of_same rfl rfl (.of_eq rfl)) (fun _ member => .inl member)
      (fun run member => (exitRuns run member).imp id fun level code message decided resumed =>
        (level code message decided resumed).transport (.of_same rfl rfl (.of_eq rfl)) fun _ member => .inl member)
      fun _ member => .inl member
  have resumesAfter : ResumesEvent program (SlotsOnly.onto s t) := formed.resumesEvent.transport eventRuns fun _ member => .inl member
  exact {
  issued := ⟨formed.issued.occurrences, fun item member => formed.issued.items item (items_same member rfl),
    formed.issued.scopes, formed.issued.positions,
    formed.issued.occurrencePositions,
      formed.issued.namesKept (fun _ member => member) (.of_eq rfl), formed.issued.slotsKept rfl⟩
  distinct := ⟨formed.distinct.occurrencesKeyed, formed.distinct.items, formed.distinct.scopesKeyed, keys ▸ formed.distinct.keys⟩
  startedOnce := formed.startedOnce
  activations := formed.activations.congr rfl
  reservations := by unfold ReservationsUnstarted; rw [keys]; exact formed.reservations
  owned := { formed.owned with
    itemScopes := fun item member => formed.owned.itemScopes item (items_same member rfl), itemOccurrences := fun item member => formed.owned.itemOccurrences item (items_same member rfl),
    attachments := fun item member => formed.owned.attachments item (items_same member rfl), parkedScopes := parked }
  rooted := ⟨formed.rooted.1, formed.rooted.2.1, fun scope member =>
    Within.congr (s := s) (t := SlotsOnly.onto s t) rfl (formed.rooted.2.2 scope member)⟩
  failure := formed.failure
  queue := ⟨formed.queue.ends, formed.queue.completes,
      formed.queue.compensates,
      fun raised origin queued => (formed.queue.cancels raised origin queued).keep (.of_same rfl rfl (.refl _)) (fun _ => id) fun _ _ stands => ⟨stands, by apply instanceOf_congr <;> rfl⟩,
      fun id fired queued => (formed.queue.fires id fired queued).imp_left fun sound =>
        sound.keep (fun _ _ held => held) fun _ member _ => .inl (items_same member rfl)⟩
  counted := formed.counted
  occurrencesCounted := by unfold OccurrencesCounted; rw [keys]; exact formed.occurrencesCounted
  ownedBelow := formed.ownedBelow
  claimed := formed.claimed.shrink (fun _ member => items_same member rfl) (fun _ member => member) formed.owned.occurrenceScopes
    (fun _ member => member) (fun _ _ => by apply instanceOf_congr <;> rfl) (.refl _) (.refl _) (.refl _) (.refl _)
  settled := settled
  attachedReserved := by unfold AttachedReserved; rw [sameItems]; exact formed.attachedReserved
  typed := by unfold Typed; rw [sameItems]; exact formed.typed
  startsPlaced := formed.startsPlaced.congr rfl same.instances fun _ member => member
  instancesStand := formed.instancesStand.congr rfl same.instances, exits := exitsAfter, resumesEvent := resumesAfter
  worked := by unfold Worked; rw [sameItems]; exact formed.worked
  roles := formed.roles
  bodyRoles := formed.bodyRoles
  itemRoles := by unfold ItemRoles; rw [sameItems]; exact formed.itemRoles
  sited := formed.sited.shrink (fun _ member => items_same member rfl) fun _ member => member
  innerStarted := formed.innerStarted
  stagedItems := formed.stagedItems.shrink (fun _ member => member) fun _ member => items_same member rfl
  raises := formed.raises.same rfl rfl rfl rfl rfl rfl
  issuer := formed.issuer.same rfl rfl rfl rfl
  busy := busy
  busyCompact := busyCompact
  indexes := ⟨formed.indexes.tokensIn, formed.indexes.calledIn, formed.indexes.offerRounds⟩
  tokensIn := formed.tokensIn, owners := formed.owners, attached := formed.attached, elements := formed.elements, holders := holders, registryCompact := registry, retainedIn := retainedIn
  resumes := resumes, reach := reach, called := formed.called, refs := by unfold RefsIndexed; rw [keys]; exact formed.refs, triggers := triggers, parkedTargets := targets,
  parkedArrived := arrived,
  parkedIndexed := indexed
  rounds := formed.rounds
  queues := formed.queues
  covered := ⟨formed.covered.scopes, formed.covered.occurrences, formed.covered.continuations, formed.covered.activations, formed.covered.released,
    formed.covered.itemPositions, formed.covered.items, slots.held, slots.bodies, slots.touched, formed.covered.begins,
    slots.runsStanding, slots.resumesIssued, slots.runTriggers,
    slots.records.keep (.refl _) (.of_same rfl rfl (.refl _)) (.of_same rfl rfl rfl (.refl _)) (fun _ => id) (fun _ _ => id) order,
    slots.committed⟩ }

/-- Holding an occurrence that stands keeps a state well-formed: it stands in its scope occurrence under an issued key. -/
theorem putHeld_wellFormed {s : State} (formed : WellFormed program s) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) : WellFormed program (s.putHeld occurrence) := by
  have keyed := formed.owned.occurrenceKeys occurrence member
  have slots := formed.covered.slots.hold (k := occurrence.id) (by rw [keyed]; exact formed.owned.occurrenceScopes _ member)
    (formed.issued.occurrences _ member)
  rw [keyed] at slots
  rw [putHeld_eq]
  exact slots_wellFormed formed ⟨formed.settled.parked, formed.settled.bodies, formed.settled.resumed, formed.settled.queued,
    formed.settled.placed, formed.settled.coherent, formed.settled.runsPlaced,
    formed.settled.raised, formed.settled.apart⟩
    (by have b := putHeld_busy formed.busy occurrence; rw [putHeld_eq] at b; exact b) (by have c := putHeld_busyCompact formed.busyCompact occurrence; rw [putHeld_eq] at c; exact c)
    (by have r := putHeld_reach formed.reach occurrence; rw [putHeld_eq] at r; exact r) formed.holders formed.registryCompact formed.retainedIn formed.resumes
    formed.triggers formed.owned.parkedScopes formed.parkedTargets formed.parkedArrived formed.parkedIndexed slots

/-- `State.emit` queues its flow tokens after the queued ones. -/
theorem allQueuedTokens_emit (s : State) (flows : List FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    allQueuedTokens (s.emit flows scope source) = allQueuedTokens s ++ flows.map (Token.flow · scope source) := by
  rw [emit_eq]; exact allQueuedTokens_append s _

/-- `State.emit` queues flow tokens in a scope occurrence that stands: no begin, so the claims stay as they were. -/
theorem emit_wellFormed {s : State} (formed : WellFormed program s) (flows : List FlowId) {scope : ScopeOccurrenceId}
    {source : Option FlowSource} (stands : scope ∈ scopeIds s) : WellFormed program (s.emit flows scope source) := by
  have flowsOnly : ∀ request, Token.begin request ∉ flows.map (Token.flow · scope source) := by simp
  have tokens := allQueuedTokens_emit s flows scope source
  have old : ∀ request, Token.begin request ∈ allQueuedTokens (s.emit flows scope source) →
      Token.begin request ∈ allQueuedTokens s := fun request queued =>
    (List.mem_append.mp (tokens ▸ queued)).resolve_right (flowsOnly request)
  have queuedOld : ∀ request, Queued (s.emit flows scope source) request → Queued s request := fun request queued =>
    queued.elim (fun signal => .inl (by rw [emit_eq] at signal; exact signal)) fun queued => .inr (old request queued)
  have keys : key (s.emit flows scope source) = key s :=
    funext fun _ => key_congr (instanceOf_congr (s := s) (t := s.emit flows scope source) (by rw [emit_eq]) (by rw [emit_eq]) _)
  have busy := emit_busy formed.busy flows scope source
  have busyCompact := emit_busyCompact formed.busyCompact flows scope source
  have reach := emit_reach formed.reach flows scope source
  rw [emit_eq] at tokens old queuedOld keys busy busyCompact reach ⊢
  refine ⟨⟨formed.issued.occurrences, (fun item member => formed.issued.items item (items_same member rfl)), formed.issued.scopes,
    formed.issued.positions, formed.issued.occurrencePositions,
      formed.issued.namesKept (fun _ member => member) (.of_eq rfl), formed.issued.slotsKept rfl⟩,
    ⟨formed.distinct.occurrencesKeyed, formed.distinct.items, formed.distinct.scopesKeyed, keys ▸ formed.distinct.keys⟩,
    formed.startedOnce, formed.activations.congr rfl,
    by unfold ReservationsUnstarted; rw [keys]; exact formed.reservations,
    { formed.owned with
      itemScopes := fun item member => formed.owned.itemScopes item (items_same member rfl), itemOccurrences := fun item member => formed.owned.itemOccurrences item (items_same member rfl), attachments := fun item member => formed.owned.attachments item (items_same member rfl), tokenScopes := fun token member => ?_ },
    ⟨formed.rooted.1, formed.rooted.2.1, fun x member => Within.congr (s := s)
      (by rfl) (formed.rooted.2.2 x member)⟩,
    formed.failure,
    ⟨formed.queue.ends, formed.queue.completes,
      formed.queue.compensates,
      fun raised origin queued => (formed.queue.cancels raised origin queued).keep (.of_same rfl rfl (.refl _)) (fun _ => id) fun _ _ stands => ⟨stands, by apply instanceOf_congr <;> rfl⟩,
      fun id fired queued => (formed.queue.fires id fired queued).imp_left fun sound =>
        sound.keep (fun _ _ held => held) fun _ member _ => .inl (items_same member rfl)⟩, formed.counted,
    by unfold OccurrencesCounted; rw [keys]; exact formed.occurrencesCounted, formed.ownedBelow,
    ⟨(fun item member attached reserved other inside same => formed.claimed.attached item
      (items_same member rfl) attached reserved other (items_same inside rfl) same), fun request queued => (formed.claimed.named request (queuedOld request queued)).imp id
      fun beginnable id named => ⟨(beginnable id named).1.congr (.refl _) rfl (items_congr rfl) rfl (instanceOf_congr rfl rfl),
        (beginnable id named).2⟩,
    formed.claimed.signalsApart, fun first second pair => formed.claimed.tokensApart first second ?_,
    fun first second signal token => formed.claimed.queuesApart first second signal (old second token),
    fun request id leave writes rule queued named completed =>
      formed.claimed.uncompleted request id leave writes rule (queuedOld request queued) named completed,
    fun request queued => formed.claimed.scopesIssued request (queuedOld request queued),
    fun request queued => formed.claimed.innerPlaced request (queuedOld request queued)⟩,
    formed.settled.transport (.same rfl) (.refl _) (.refl _) (fun _ member _ => .inl member) queuedOld
      (fun _ member => member) (fun _ member => .inl member), (fun item member => formed.attachedReserved item (items_same member rfl)), (fun item member started => (formed.typed item (items_same member rfl) started).imp id fun rest =>
      ⟨fun other inside => rest.1 other (items_same inside rfl), rest.2⟩), (fun item member => formed.worked item (items_same member rfl)),
    formed.roles, formed.raises.same rfl rfl rfl rfl rfl rfl, formed.bodyRoles, (fun item member => formed.itemRoles item (items_same member rfl)),
    formed.issuer.same rfl rfl rfl rfl, busy, busyCompact, ⟨formed.indexes.tokensIn, formed.indexes.calledIn, formed.indexes.offerRounds⟩, formed.tokensIn, formed.owners, formed.attached, formed.elements, formed.holders, formed.registryCompact,
    formed.retainedIn, formed.resumes, reach, formed.called, (by unfold RefsIndexed; rw [keys]; exact formed.refs), formed.triggers, formed.parkedTargets, formed.parkedArrived, formed.parkedIndexed, formed.rounds, formed.queues,
    formed.covered.within (.same rfl) rfl (fun _ member => member) (fun _ member => items_same member rfl) (.refl _)
      (.of_same rfl rfl (.refl _)) (.of_same rfl rfl rfl (.refl _)) queuedOld fun _ => id,
    formed.sited.shrink (fun _ member => items_same member rfl) fun _ member => member,
    fun request queued => formed.innerStarted request (queuedOld request queued),
    formed.stagedItems.shrink (fun _ member => member) fun _ member => items_same member rfl,
    formed.startsPlaced.congr rfl rfl fun _ member => items_same member rfl, formed.instancesStand.congr rfl rfl,
    formed.exits.same rfl rfl rfl, formed.resumesEvent.same rfl rfl⟩
  · rcases List.mem_append.mp (tokens ▸ member) with old | new
    · exact formed.owned.tokenScopes token old
    · obtain ⟨flow, _, rfl⟩ := List.mem_map.mp new
      rw [busyScope_flow]
      exact stands
  · exact pair_of_append_absent (tokens ▸ pair) (flowsOnly first) (flowsOnly second)

end Kernel.Laws.State
