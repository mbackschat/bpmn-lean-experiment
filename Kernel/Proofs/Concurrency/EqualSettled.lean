module

public import Kernel.Proofs.Concurrency.EqualCompact
public import Kernel.Proofs.Concurrency.EqualApart
public import Kernel.Proofs.Concurrency.EqualBound
public import Kernel.Proofs.Step
public import Kernel.Laws.Data
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Summarized
import all Kernel.State.Token
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Commit
import all Kernel.Step.Context
import all Kernel.Step.Finish
import all Kernel.Feature.Work
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Laws.Step.Keeps

/-! # Spike: what holds between two units, and what a queued token says of its unit

`Settled` is what the frame law asks of the states two units start and end in. The registered hooks' contracts give its
`WellFormed` and `Between`; its two clauses on the indexes come from the stages of each unit. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Hooks (Declared)

/-- What holds between two micro-steps of a closure. -/
structure Settled (program : Program) (s : State) : Prop extends Resting program s where
  between : Between s

/-! ## The premises the registry and the program discharge -/

/-- The registered evaluator reads only the names a text declares, whoever calls and whatever script answers came. -/
theorem declared_issuer (program : Program) (issuer : Option Issuer) (answers : Answers) :
    Declared (issuerContext Registry.hooks program issuer answers) where
  expression := fun {context _ expression} same => by
    have made : ∀ c, (issuerContext Registry.hooks program issuer answers).evaluate c expression =
        Feature.Data.evaluate { c with answers } expression := fun c => by unfold issuerContext Registry.hooks; rfl
    rw [made, made]
    exact Laws.Data.evaluate_reads (context := { context with answers }) same
  construct := fun {context _ nodes} same => by
    have made : ∀ c, (issuerContext Registry.hooks program issuer answers).construct c nodes =
        Feature.Data.construct Feature.Data.evaluate { c with answers } nodes := fun c => by unfold issuerContext Registry.hooks; rfl
    rw [made, made]
    exact Laws.Data.construct_reads (context := { context with answers }) same

/-- The context an input gives its closure evaluates as the registry does. -/
theorem declared_input (program : Program) (before : Option State) (input : Input) : Declared (inputCtx Registry.hooks program before input) := by
  have made := declared_issuer program (inputHead input).2.2.2 (inputAnswers input)
  unfold inputCtx withTakeOrder
  cases input <;> dsimp only <;> (try split) <;> exact ⟨made.expression, made.construct⟩

/-- A program that subscribes to no condition is offered no write. -/
theorem unoffered_of {ctx : Ctx} (none_ : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) : Unoffered Registry.hooks ctx := by
  intro writes t
  have no : ∀ (s : State) write, Feature.Subscriptions.writeCandidates ctx s write = [] := fun s write => by
    unfold Feature.Subscriptions.writeCandidates
    refine List.filterMap_eq_nil_iff.mpr fun key _ => ?_
    cases s.openItems[key]? with
    | none => rfl
    | some item => simp [Feature.Subscriptions.offer, Feature.Subscriptions.itemCondition?, none_]
  rw [Laws.Registry.hooks_written]
  unfold Feature.Subscriptions.offerWrites
  have walk : ∀ writes : List WriteEvent, writes.foldlM (m := Except Failure) (fun ((state, earlier) : State × List OpenItem) write => do
      let offered := Feature.Subscriptions.writeCandidates ctx state write
      let ordered := offered.mergeSort fun (left, _) (right, _) =>
        Feature.Subscriptions.depth state left < Feature.Subscriptions.depth state right ||
          (Feature.Subscriptions.depth state left == Feature.Subscriptions.depth state right && ctx.positionLe left.position right.position)
      let (state, fired) ← ordered.foldlM (fun (state, fired) (item, trigger) => do
        let (state, fires) ← Feature.Subscriptions.evaluateItem ctx item trigger state
        pure (state, if fires then fired ++ [item] else fired)) (state, [])
      let firings ← Feature.Subscriptions.resolveContests ctx state earlier fired
      pure (Feature.Subscriptions.fireAll (some write) firings state, earlier ++ firings)) (t, []) = .ok (t, []) := by
    intro writes
    induction writes with
    | nil => rfl
    | cons write rest ih =>
      rw [List.foldlM_cons]
      have quiet : Feature.Subscriptions.resolveContests ctx t [] [] = .ok [] := by
        simp [Feature.Subscriptions.resolveContests, Feature.Subscriptions.overtakes, bind, Except.bind, pure, Except.pure]
      simp only [no, List.mergeSort_nil, List.foldlM_nil, quiet, bind, Except.bind, pure, Except.pure, Feature.Subscriptions.fireAll, List.foldl_nil,
        List.append_nil] at ih ⊢
      exact ih
  rw [walk writes]
  rfl

/-- A queued token's unit is no join firing's. -/
theorem absorbs_token (ctx : Ctx) (unit : UnitKey) (index : Nat) : Absorbs ctx (unit.tokenUnit index) := by
  intro t issuing
  unfold offerFiring
  rw [issuing]
  cases ctx.program.options.branchSchedule with
  | declarationDepthFirst => rfl
  | orderInvariant => simp

/-! ## What a queued token's unit is -/

section Queued

variable {program : Program} {s : State}

theorem ran_fresh {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {token : Token} {t : State} (ran : tokenUnit hooks ctx unit token s = .ok t) :
    s.transitions.contains unit = false ∧ unit ≠ .ofRoot .seed := by
  unfold tokenUnit at ran
  cases moved : moveToken hooks ctx unit token (s.takeToken unit) with
  | error e => rw [moved] at ran; cases ran
  | ok a =>
    have fresh := moveToken_fresh moved
    rw [takeToken_eq] at fresh
    exact fresh

/-- Two queued tokens' units, neither run: neither queued the other. -/
theorem queued_unrelated (formed : WellFormed program s) {p q : UnitKey} {i j : Nat} (distinct : p.tokenUnit i ≠ q.tokenUnit j)
    {a b : Token} (queued : s.queuedTokens[p.tokenUnit i]? = some a) (queued' : s.queuedTokens[q.tokenUnit j]? = some b)
    (fresh : s.transitions.contains (p.tokenUnit i) = false ∧ p.tokenUnit i ≠ .ofRoot .seed)
    (fresh' : s.transitions.contains (q.tokenUnit j) = false ∧ q.tokenUnit j ≠ .ofRoot .seed) :
    Unrelated (p.tokenUnit i) (q.tokenUnit j) := by
  have inside : p.tokenUnit i ∈ s.queuedTokens := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [queued]; rfl)
  have inside' : q.tokenUnit j ∈ s.queuedTokens := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [queued']; rfl)
  refine ⟨distinct, fun index => ⟨fun same => ?_, fun same => ?_, fun same => ?_, fun same => ?_⟩⟩
  · exact (formed.queues.absent fresh'.1 fresh'.2).1 index (same ▸ inside)
  · exact UnitKey.signalUnit_ne_tokenUnit _ _ _ _ same.symm
  · exact (formed.queues.absent fresh.1 fresh.2).1 index (same ▸ inside')
  · exact UnitKey.signalUnit_ne_tokenUnit _ _ _ _ same.symm

theorem queued_stands (formed : WellFormed program s) {unit : UnitKey} {f : FlowId} {σ : ScopeOccurrenceId}
    (queued : s.queuedTokens[unit]? = some (.flow f σ)) : σ ∈ s.scopeMap :=
  scopeMap_of_ids formed.distinct (by simpa [Token.busyScope] using formed.owned.tokenScopes (.flow f σ) (mem_allQueuedTokens_of queued))

theorem stands_of (formed : WellFormed program s) {σ : ScopeOccurrenceId} (inside : σ ∈ s.scopeMap) : s.stands σ = true := by
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
  have keyed := formed.distinct.scopesKeyed _ _ found
  simp [State.stands, State.scopeOf?, found, keyed]

end Queued

/-! ## Each unit leaves what it found between units -/

/-- A queued token's unit keeps the state's invariant, under hooks that keep it. -/
def Forms (hooks : Hooks) (ctx : Ctx) : Prop :=
  ∀ {s t : State}, WellFormed ctx.program s → Between s → ∀ {unit : UnitKey} {token : Token}, s.queuedTokens[unit]? = some token →
    tokenUnit hooks ctx unit token s = .ok t → WellFormed ctx.program t ∧ Between t

/-- The registered contracts: a queued token's unit keeps the state's invariant. -/
theorem tokenUnit_formed {ctx : Ctx} {s t : State} (formed : WellFormed ctx.program s) (between : Between s) {unit : UnitKey} {token : Token}
    (queued : s.queuedTokens[unit]? = some token)
    (ran : tokenUnit Registry.hooks ctx unit token s = .ok t) : WellFormed ctx.program t ∧ Between t := by
  unfold tokenUnit at ran
  cases moved : moveToken Registry.hooks ctx unit token (s.takeToken unit) with
  | error e => rw [moved] at ran; cases ran
  | ok a =>
    rw [moved] at ran
    cases ran
    have contract := Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts
    obtain ⟨kept, beside⟩ := fireStep_carries contract Proofs.Step.phases.toClosurePhases Proofs.State.stateFacts
      (complete_keeps contract Proofs.Step.bodyPhases Proofs.Step.pipelinePhases Proofs.State.stateFacts) Proofs.Step.registered_framing
      (fun _ _ held => held) formed between (.token (nomatch ·) queued moved)
    exact ⟨Proofs.Step.phases.unreport _ _ kept, beside.untabled, beside.seed, beside.seeded⟩

theorem tokenUnit_unreported {hooks : Hooks} {ctx : Ctx} {s t : State} {unit : UnitKey} {token : Token}
    (ran : tokenUnit hooks ctx unit token s = .ok t) : t.reporting = [] := by
  unfold tokenUnit at ran
  cases moved : moveToken hooks ctx unit token (s.takeToken unit) with
  | error e => rw [moved] at ran; cases ran
  | ok a => rw [moved] at ran; cases ran; rfl

theorem writeEnded_running {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {s : State} (written : Written s) : runningOf (writeEnded ctx unit cause element owner s) = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  simp [runningOf, writeEnded, queueBatch_grouped_eq, journalDraft_eq, written.intents]

theorem writeEnded_bound {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {s : State} (bound : VarsBound s) : VarsBound (writeEnded ctx unit cause element owner s) :=
  bound.frame (by simp [writeEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [writeEnded, queueBatch_grouped_eq, journalDraft_eq])

/-- A stage that ran ran its parts. -/
theorem andThen_split {α β : Type} {f : State → Except Failure (State × α)} {g : α → State → Except Failure (State × β)} {s u : State} {b : β}
    (ran : andThen f g s = .ok (u, b)) : ∃ t a, f s = .ok (t, a) ∧ g a t = .ok (u, b) := by
  unfold andThen at ran
  cases made : f s with
  | error e => rw [made] at ran; cases ran
  | ok x => rw [made] at ran; exact ⟨x.1, x.2, rfl, ran⟩

theorem ok_state {α : Type} {x : State × α} {t : State} {a : α} (ran : (.ok x : Except Failure (State × α)) = .ok (t, a)) : t = x.1 :=
  (congrArg Prod.fst (Except.ok.inj ran)).symm

/-- `Compact` reads six parts of a state. -/
theorem Compact.congr {s t : State} (at_ : Compact s) (busy : t.busyCount = s.busyCount) (called : t.calledIn = s.calledIn)
    (rounds : t.offerRounds = s.offerRounds) (tokens : t.tokensIn = s.tokensIn) (reach : t.reachIn = s.reachIn)
    (registry : t.slots.compensation = s.slots.compensation := by rfl) : Compact t :=
  ⟨busy ▸ at_.busyCount, called ▸ at_.calledIn, rounds ▸ at_.offerRounds, tokens ▸ at_.tokensIn, reach ▸ at_.reachIn, registry ▸ at_.registry⟩

theorem read_split {α : Type} {r : Except Failure α} {s t : State} {a : α} (ran : r.map (s, ·) = .ok (t, a)) : t = s ∧ r = .ok a := by
  cases made : r with
  | error e => rw [made] at ran; cases ran
  | ok x => rw [made] at ran; cases ran; exact ⟨rfl, rfl⟩

end Kernel.Proofs.Concurrency.Equal
