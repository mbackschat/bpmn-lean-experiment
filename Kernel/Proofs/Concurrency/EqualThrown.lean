module

public import Kernel.Proofs.Concurrency.EqualBirth
public import Kernel.Proofs.Concurrency.EqualThrow
import all Kernel.State
import all Kernel.Step.Idle
import all Kernel.Step.Order

/-! # Spike: what a Signal throw leaves live

The second fan-out: the throw's unit queues a firing for each receiver and its own completion behind them, or, heard by none, the token
it goes on with. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Feature.Propagation Kernel.Feature.Subscriptions Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

/-- The signals a throw queues, in their order. -/
def thrownSignals (occurrence : OccurrenceId) (heard : Heard) : List Signal :=
  heard.receivers.map (fun item => .fire item.id (.signal (thrownFiring heard.address heard.variables))) ++ [.complete occurrence .outgoing [] .outward]

theorem place_plain (i : Nat) : signalPlace (fun _ => none) i = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [signalPlace, ih]

/-- A batch's signals are queued under the unit's keys, in their order. -/
theorem batch_signals {unit : UnitKey} {key : UnitKey} {signal : Signal} :
    ∀ (batch : List Signal) (place : Nat) (queued : TreeMap UnitKey Signal compare),
      ((batch.zipIdx place).foldl (fun held (next : Signal × Nat) => held.insert (batchKey unit (fun _ => none) next.2) next.1) queued)[key]? = some signal →
      queued[key]? = some signal ∨ ∃ i, key = unit.signalUnit (place + i) ∧ batch[i]? = some signal
  | [], _, _, held => .inl held
  | first :: rest, place, queued, held => by
    simp only [List.zipIdx_cons, List.foldl_cons] at held
    rcases batch_signals rest (place + 1) _ held with was | ⟨i, rfl, found⟩
    · rw [Std.ExtTreeMap.getElem?_insert, batchKey_none rfl, place_plain] at was
      split at was
      · next same => exact .inr ⟨0, (Std.LawfulEqCmp.compare_eq_iff_eq.mp same).symm, by simpa using was⟩
      · exact .inl was
    · exact .inr ⟨i + 1, by rw [Nat.add_assoc, Nat.add_comm 1 i], by simpa using found⟩

/-- **What the unit of a Signal throw leaves live**: what was, but itself, and behind a receiver the signals of its broadcast, else the token
on its way out. -/
theorem throw_lives {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) {u : UnitKey} (absorbs : Absorbs ctx u)
    {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow} {out : FlowId}
    (plain : PlainThrow ctx f d header payload record out) {type_ : String} (typed : ctx.program.sourceType? d = some type_) {s t : State}
    (at_ : Settled ctx.program s) (queued : s.queuedTokens[u]? = some (.flow f σ)) (ran : tokenUnit Registry.hooks ctx u (.flow f σ) s = .ok t) :
    ∃ heard : Heard, ¬ Active t (.token u) ∧ ∀ y, Active t y → Active s y ∨
      (heard.receivers.isEmpty = false ∧ ∃ i signal, y = .signal (u.signalUnit i) ∧ (thrownSignals (begunTask u f d σ).id heard)[i]? = some signal ∧ t.queuedSignals[u.signalUnit i]? = some signal) ∨
      (heard.receivers.isEmpty = true ∧ y = .token (u.tokenUnit 0) ∧ t.queuedTokens[u.tokenUnit 0]? = some (.flow out σ)) := by
  obtain ⟨formed', _⟩ := tokenUnit_formed at_.formed at_.between queued ran
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have staged := tokenUnit_throw at_.toResting unmarked unoffered unseeded fresh absorbs plain typed (stands_of at_.formed (queued_stands at_.formed queued))
  have ran' := staged.symm.trans (lift_ok (a := ()).mpr ran)
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
  have untabled := untabled_of at_.formed issuing fresh unseeded
  have absent := absent_record at_.formed untabled (id := (begunTask u f d σ).id) ⟨0, rfl⟩
  obtain ⟨a, _, opened, ran⟩ := andThen_split ran'
  obtain ⟨a', heard, read, ran⟩ := andThen_split ran
  obtain ⟨b, _, notes, ran⟩ := andThen_split ran
  obtain ⟨c, _, leaves, ran⟩ := andThen_split ran
  obtain ⟨e, _, ended, last⟩ := andThen_split ran
  obtain rfl := congrArg Prod.fst (Except.ok.inj opened)
  obtain ⟨rfl, -⟩ := read_split read
  obtain ⟨scopes, _, _, _, items, _, batch', _, _, _, _, slots, _⟩ := openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  obtain ⟨records, tokens, batch, _, signals⟩ := openedTask_maps (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  have batched : s.batchTokens = [] := congrArg (·.2.2.1) at_.running
  have signalled : s.batchSignals = [] := congrArg (·.2.2.2.1) at_.running
  have notes := ok_state notes
  have leaves := ok_state leaves
  have ended := ok_state ended
  have last := ok_state last
  dsimp only at notes leaves ended last
  -- What every way out keeps.
  have scopes_ : e.scopeMap = s.scopeMap := by rw [ended, leaves, notes]; split <;> simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, noted, scopes]
  have slots_ : e.slots = s.slots := by rw [ended, leaves, notes]; split <;> simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, noted, slots]
  have items_ : e.openItems = s.openItems := by rw [ended, leaves, notes]; split <;> simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, noted, items]
  subst last
  have trans_ : ∀ k, s.transitions.contains k = true → e.transitions.contains k = true := by
    intro k h
    rw [ended, leaves, notes]
    split <;> simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, noted,
      openedTask, beginOccurrence_eq, takeToken_eq, h]
  have idles : (∀ (id : OccurrenceId) occurrence, s.occurrenceMap[id]? = some occurrence → e.occurrenceMap[id]? = some occurrence) →
      (∀ (key : UnitKey) token, key ≠ u → s.queuedTokens[key]? = some token → e.queuedTokens[key]? = some token) → σ ∈ ({ e with reporting := [] } : State).busyScopes →
      ∀ scope, Active ({ e with reporting := [] } : State) (.idle scope) → Active s (.idle scope) := by
    rintro kept waits busy scope ⟨⟨checked, listed, named⟩, unrun⟩
    refine ⟨⟨checked, ?_, named⟩, fun u' key => ?_⟩
    rotate_left
    · cases h : s.transitions.contains u' with
      | false => rfl
      | true =>
        have still := unrun u' key
        simp only at still
        rw [trans_ u' h] at still
        cases still
    unfold idleChecks at listed ⊢
    obtain ⟨member, idle⟩ := List.mem_filter.mp listed
    refine List.mem_filter.mpr ⟨by rw [scopes_eq] at member ⊢; exact scopes_ ▸ member, ?_⟩
    simp only [Bool.and_eq_true] at idle ⊢
    refine ⟨⟨idle.1.1, ?_⟩, idle.2⟩
    have still := idle.1.2
    rw [idle_busyScopes formed'.busy] at still
    rw [idle_busyScopes at_.formed.busy]
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at still ⊢
    refine fun held => still (busy_stays (s := s) scopes_ (by rw [show _ = s.slots from slots_]) batched (fun key item held => .inl (show e.openItems[key]? = _ from items_ ▸ held))
      (fun id occurrence held => .inl (kept id occurrence held)) (fun key token held => ?_) _ held)
    by_cases same : key = u
    · subst same
      cases Option.some.inj (held.symm.trans queued)
      exact .inr (by rw [busyScope_flow]; exact busy)
    · exact .inl (waits key token same held)
  refine ⟨heard, ?_⟩
  by_cases alone : heard.receivers.isEmpty = true
  · have tokens_ : e.queuedTokens = (s.queuedTokens.erase u).insert (u.tokenUnit 0) (.flow out σ) := by
      rw [ended, leaves, notes, if_pos alone]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, noted, batch, batched, tokens, begunTask]
    have signals_ : e.queuedSignals = s.queuedSignals := by
      rw [ended, leaves, notes, if_pos alone]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, noted, alone, batch', signalled, signals]
    have records_ : e.occurrenceMap = (s.occurrenceMap.insert (begunTask u f d σ).id (begunTask u f d σ)).erase (begunTask u f d σ).id := by
      rw [ended, leaves, notes, if_pos alone]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, noted, records]
    have out_ : e.queuedTokens[u.tokenUnit 0]? = some (.flow out σ) := by rw [tokens_]; simp
    have busy : σ ∈ ({ e with reporting := [] } : State).busyScopes := by
      unfold State.busyScopes
      simp only [List.mem_append]
      refine .inl (.inl (.inl (.inl (List.mem_map.mpr ⟨.flow out σ, ?_, busyScope_flow _ _⟩))))
      simp only [State.allTokens, List.mem_append]
      exact .inl (List.mem_map.mpr ⟨_, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr out_, rfl⟩)
    have fresh0 : s.queuedTokens[u.tokenUnit 0]? = none := by
      cases held : s.queuedTokens[u.tokenUnit 0]? with
      | none => rfl
      | some token =>
        rcases at_.formed.queues.1 u 0 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [held]; rfl)) with ran | seed
        · rw [fresh] at ran; cases ran
        · exact absurd seed unseeded
    refine ⟨fun ⟨token, held⟩ => ?_, fun y active => ?_⟩
    · have held : e.queuedTokens[u]? = some token := held
      rw [tokens_, Std.ExtTreeMap.getElem?_insert] at held
      split at held
      · next same => rw [Std.LawfulEqCmp.compare_eq_iff_eq.mp same] at fresh0; rw [queued] at fresh0; cases fresh0
      · simp at held
    · cases y with
      | parked => exact active.elim
      | signal key => exact .inl (active.imp fun _ held => signals_ ▸ held)
      | token key =>
        obtain ⟨token, held⟩ := active
        have held : e.queuedTokens[key]? = some token := held
        rw [tokens_, Std.ExtTreeMap.getElem?_insert] at held
        split at held
        · next same => obtain rfl := Std.LawfulEqCmp.compare_eq_iff_eq.mp same; exact .inr (.inr ⟨alone, rfl, out_⟩)
        · rw [Std.ExtTreeMap.getElem?_erase] at held
          split at held
          · cases held
          · exact .inl ⟨token, held⟩
      | idle scope =>
        refine .inl (idles (fun id occurrence held => ?_) (fun key token apart held => ?_) busy scope active)
        · rw [records_, Std.ExtTreeMap.getElem?_erase]
          split
          · next same => rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp same, absent] at held; cases held
          · next apart => rw [Std.ExtTreeMap.getElem?_insert, if_neg apart]; exact held
        · rw [tokens_, Std.ExtTreeMap.getElem?_insert]
          split
          · next same => rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp same, fresh0] at held; cases held
          · rw [Std.ExtTreeMap.getElem?_erase]; simp [Ne.symm apart, held]
  · have heard_ : heard.receivers.isEmpty = false := by simpa using alone
    have tokens_ : e.queuedTokens = s.queuedTokens.erase u := by
      rw [ended, leaves, notes, if_neg alone]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, noted, batch, batched, tokens]
    have records_ : e.occurrenceMap = s.occurrenceMap.insert (begunTask u f d σ).id (begunTask u f d σ) := by
      rw [ended, leaves, notes, if_neg alone]; simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, noted, records]
    have signals_ : e.queuedSignals = (thrownSignals (begunTask u f d σ).id heard).zipIdx.foldl
        (fun held (next : Signal × Nat) => held.insert (batchKey u (fun _ => none) next.2) next.1) s.queuedSignals := by
      rw [ended, leaves, notes, if_neg alone]
      simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq, noted, heard_, batch', signalled, signals, thrownSignals]
    have busy : σ ∈ ({ e with reporting := [] } : State).busyScopes := by
      unfold State.busyScopes
      simp only [List.mem_append]
      refine .inl (.inl (.inr (List.mem_map.mpr ⟨begunTask u f d σ, List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩)))
      rw [occurrences_eq]
      exact mem_occurrenceList.mpr ⟨(begunTask u f d σ).id, by show e.occurrenceMap[_]? = _; rw [records_]; simp⟩
    refine ⟨fun ⟨token, held⟩ => ?_, fun y active => ?_⟩
    · simp [tokens_] at held
    · cases y with
      | parked => exact active.elim
      | signal key =>
        obtain ⟨signal, held⟩ := active
        have held : e.queuedSignals[key]? = some signal := held
        have place := held
        rw [signals_] at place
        rcases batch_signals _ 0 _ place with was | ⟨i, rfl, found⟩
        · exact .inl ⟨signal, was⟩
        · rw [Nat.zero_add] at held ⊢
          exact .inr (.inl ⟨heard_, i, signal, rfl, found, held⟩)
      | token key =>
        obtain ⟨token, held⟩ := active
        have held : e.queuedTokens[key]? = some token := held
        rw [tokens_, Std.ExtTreeMap.getElem?_erase] at held
        split at held
        · cases held
        · exact .inl ⟨token, held⟩
      | idle scope =>
        refine .inl (idles (fun id occurrence held => ?_) (fun key token apart held => ?_) busy scope active)
        · rw [records_, Std.ExtTreeMap.getElem?_insert]
          split
          · next same => rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp same, absent] at held; cases held
          · exact held
        · rw [tokens_, Std.ExtTreeMap.getElem?_erase]; simp [Ne.symm apart, held]

end Kernel.Proofs.Concurrency.Equal
