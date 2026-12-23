module

public import Kernel.Proofs.Concurrency.Metered

/-! # Proofs: the kernel's schedule of the metered relation is the executable (P6)

`settle_metered`: what `Step.settle` returns is exactly the outcome of the metered run that follows the kernel's own order
(`Metered.kernelSched`), capacity stops included, so a statement over metered runs speaks of the kernel. `accounting` is
what the meter and the charges of a run say of each other. Nothing executable imports this module.
-/

public section

namespace Kernel.Proofs.Concurrency.Metered

open Kernel Kernel.Proofs.Concurrency

/-- A complete metered run after one more move in front. -/
theorem MRuns.cons {hooks : Hooks} {S : Sched} {m m' : Metered} {a : Action} {trace : List Action}
    {outcome : Except Failure (State × Step.RunLog)} (moved : Moves hooks S m a m') (run : MRuns hooks S m' trace outcome) :
    MRuns hooks S m (a :: trace) outcome := by
  cases run with
  | settled reach settled => exact .settled (.step moved reach) settled
  | finished reach running finishes spend ran => exact .finished (.step moved reach) running finishes spend ran
  | failed reach fails => exact .failed (.step moved reach) fails
  | stopped reach stops => exact .stopped (.step moved reach) stops

/-- What `Step.settle` returns from any entry, a round outstanding or not,
is the outcome of a complete metered run in the kernel's order from the metered state of that entry, whatever batch it
names as draining and whatever prefix it carries. -/
theorem settle_sound (hooks : Hooks) (ctx : Ctx) : ∀ (fuel work : Nat) (log : Step.RunLog) (round : List SlotKey)
    (entered : State) (draining : Option UnitKey) (charges : List Nat) (outcome : Except Failure (State × Step.RunLog)),
    Step.settle hooks ctx fuel work log round entered = outcome →
    ∃ trace, MRuns hooks (kernelSched ctx)
      { draining, round, log, charges, fuel, work, state := { entered with reporting := [] } } trace outcome := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
  intro work log round entered draining charges outcome ran
  rw [Laws.Step.settle_eq] at ran
  generalize emptied : ({ entered with reporting := [] } : State) = state at ran ⊢
  have unreported : { state with reporting := [] } = state := by rw [← emptied]
  dsimp only at ran
  split at ran
  · subst ran
    have stopped : state.status ≠ .running := by
      intro running; simp_all
    exact ⟨[], .settled (.refl _) (.inl stopped)⟩
  have running : state.status = .running := by simpa using ‹¬(!state.status.isRunning) = true›
  -- one move charged by the meter, then the rest of the closure
  have go : ∀ {a : Action} {key : UnitKey} {after : State} {d : Option UnitKey} {later : List SlotKey} {k : Nat},
      fuel = k + 1 → state.entryCount ≤ work →
      Moves hooks (kernelSched ctx) { draining, round, log, charges, fuel, work, state } a
        (Metered.charge { draining, round, log, charges, fuel, work, state } key d later { after with reporting := [] }) →
      Step.settle hooks ctx k (work - state.entryCount) (log.record key) later after = outcome →
      ∃ trace, MRuns hooks (kernelSched ctx) { draining, round, log, charges, fuel, work, state } trace outcome := by
    intro a key after d later k succ _ moved rest
    obtain ⟨trace, run⟩ := ih k (by omega) _ _ _ _ d (state.entryCount :: charges) _ rest
    refine ⟨a :: trace, MRuns.cons moved ?_⟩
    simp only [Metered.charge, succ, Nat.add_sub_cancel] at run ⊢
    exact run
  -- the meter refuses an offered action
  have stop : ∀ {a : Action}, Offered hooks (kernelSched ctx) { draining, round, log, charges, fuel, work, state } a →
      (fuel = 0 ∨ work < state.entryCount) →
      ∃ trace, MRuns hooks (kernelSched ctx) { draining, round, log, charges, fuel, work, state } trace
        (.error (.unsupported "closure-bound")) := by
    intro a offered spent
    refine ⟨[], .stopped (.refl _) ⟨running, ⟨a, offered⟩, ?_⟩⟩
    simp only [Spendable]; omega
  split at ran
  · -- a round outstanding: its next join
    rename_i slot later
    have next : JoinNext hooks (kernelSched ctx) { draining, round := slot :: later, log, charges, fuel, work, state } slot later :=
      .inl rfl
    cases fuel with
    | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop (a := .join slot) ⟨later, next⟩ (.inl rfl)
    | succ k =>
      rw [Laws.Step.spend_some] at ran
      split at ran
      · rename_i spent
        subst ran; exact stop (a := .join slot) ⟨later, next⟩ (.inr spent)
      · rename_i paid
        have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
        have spend : Spendable { draining, round := slot :: later, log, charges, fuel := k + 1, work, state } := by
          simp only [Spendable]; omega
        cases fired : Step.fireJoin hooks (Step.settleCtx ctx log state) slot state with
        | error failure =>
          simp only [fired, bind, Except.bind] at ran; subst ran
          exact ⟨[], .failed (.refl _) (.join running next spend fired)⟩
        | ok pair =>
          obtain ⟨key, after⟩ := pair
          simp only [fired, bind, Except.bind] at ran
          exact go rfl paid (.join running next spend fired) ran
  · -- no round outstanding: a signal, a token, an idle check, a ready round, the completion, or rest
    have meter : ∀ {k : Nat}, fuel = k + 1 → state.entryCount ≤ work →
        Spendable { draining, round := [], log, charges, fuel, work, state } := fun succ paid => by
      simp only [Spendable, succ]; omega
    split at ran
    · rename_i unit next first
      have picked : Offered hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state }
          (.unit (.signal unit next (Step.batchOf unit))) := ⟨rfl, rfl, first⟩
      cases fuel with
      | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop picked (.inl rfl)
      | succ k =>
        rw [Laws.Step.spend_some] at ran
        split at ran
        · rename_i spent; subst ran; exact stop picked (.inr spent)
        · rename_i paid
          have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
          cases stepped : Step.microStep hooks (Step.settleCtx ctx log state) unit (Cause.signal (Step.signalName next)) none
              State.root (Step.dispatchSignal hooks (Step.settleCtx ctx log state) next)
              { state with queuedSignals := state.queuedSignals.erase unit } with
          | error failure =>
            simp only [stepped, bind, Except.bind] at ran; subst ran
            exact ⟨[], .failed (.refl _) (.unit running rfl picked.2 (meter rfl paid)
              (by simp [kernelSched, Laws.Step.runEnabled_eq, stepped, bind, Except.bind]))⟩
          | ok after =>
            simp only [stepped, bind, Except.bind] at ran
            exact go rfl paid (.unit running rfl picked.2 (meter rfl paid)
              (by simp [kernelSched, Laws.Step.runEnabled_eq, stepped, bind, Except.bind, pure, Except.pure])) ran
    · rename_i unsignalled
      split at ran
      · rename_i unit token tokened
        have picked : Offered hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state }
            (.unit (.token unit token)) := ⟨rfl, unsignalled, tokened⟩
        cases fuel with
        | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop picked (.inl rfl)
        | succ k =>
          rw [Laws.Step.spend_some] at ran
          split at ran
          · rename_i spent; subst ran; exact stop picked (.inr spent)
          · rename_i paid
            have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
            cases moved : Step.moveToken hooks (Step.settleCtx ctx log state) unit token (state.takeToken unit) with
            | error failure =>
              simp only [moved, bind, Except.bind] at ran; subst ran
              exact ⟨[], .failed (.refl _) (.unit running rfl picked.2 (meter rfl paid)
                (by simp [kernelSched, Laws.Step.runEnabled_eq, moved, bind, Except.bind]))⟩
            | ok after =>
              simp only [moved, bind, Except.bind] at ran
              exact go rfl paid (.unit running rfl picked.2 (meter rfl paid)
                (by simp [kernelSched, Laws.Step.runEnabled_eq, moved, bind, Except.bind, pure, Except.pure])) ran
      · rename_i untokened
        split at ran
        · rename_i scope idle
          have picked : Offered hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state }
              (.unit (.idle scope)) := ⟨rfl, unsignalled, untokened, idle⟩
          cases fuel with
          | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop picked (.inl rfl)
          | succ k =>
            rw [Laws.Step.spend_some] at ran
            split at ran
            · rename_i spent; subst ran; exact stop picked (.inr spent)
            · rename_i paid
              have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
              cases keyed : UnitKey.idleUnit? scope.id with
              | none =>
                simp only [keyed] at ran; subst ran
                exact ⟨[], .failed (.refl _) (.unit running rfl picked.2 (meter rfl paid) (by simp [kernelSched, Laws.Step.runEnabled_eq, keyed]))⟩
              | some unit =>
                simp only [keyed] at ran
                cases stepped : Step.microStep hooks (Step.settleCtx ctx log state) unit (.idle scope.id) scope.element scope.id
                    (Step.completeIdleScope hooks (Step.settleCtx ctx log state) scope) state with
                | error failure =>
                  simp only [stepped, bind, Except.bind] at ran; subst ran
                  exact ⟨[], .failed (.refl _) (.unit running rfl picked.2 (meter rfl paid)
                    (by simp [kernelSched, Laws.Step.runEnabled_eq, keyed, stepped, bind, Except.bind]))⟩
                | ok after =>
                  simp only [stepped, bind, Except.bind] at ran
                  exact go rfl paid (.unit running rfl picked.2 (meter rfl paid)
                    (by simp [kernelSched, Laws.Step.runEnabled_eq, keyed, stepped, bind, Except.bind, pure, Except.pure])) ran
        · rename_i unidle
          have rest : (kernelSched ctx).rest { draining, round := [], log, charges, fuel, work, state } :=
            ⟨unsignalled, untokened, unidle⟩
          cases ready : Step.readyJoins hooks (Step.settleCtx ctx log state) state with
          | error failure =>
            simp only [ready, bind, Except.bind] at ran; subst ran
            exact ⟨[], .failed (.refl _) (.ready running rfl rest ready)⟩
          | ok slots =>
            simp only [ready, bind, Except.bind] at ran
            split at ran
            · rename_i slot later
              have next : JoinNext hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state } slot later :=
                .inr ⟨rfl, rest, ready⟩
              cases fuel with
              | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop (a := .join slot) ⟨later, next⟩ (.inl rfl)
              | succ k =>
                rw [Laws.Step.spend_some] at ran
                split at ran
                · rename_i spent; subst ran; exact stop (a := .join slot) ⟨later, next⟩ (.inr spent)
                · rename_i paid
                  have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
                  cases fired : Step.fireJoin hooks (Step.settleCtx ctx log state) slot state with
                  | error failure =>
                    simp only [fired, bind, Except.bind] at ran; subst ran
                    exact ⟨[], .failed (.refl _) (.join running next (meter rfl paid) fired)⟩
                  | ok pair =>
                    obtain ⟨key, after⟩ := pair
                    simp only [fired, bind, Except.bind] at ran
                    exact go rfl paid (.join running next (meter rfl paid) fired) ran
            · split at ran
              · rename_i quiet
                simp only [Bool.and_eq_true] at quiet
                have finishes : Finishes hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state } :=
                  ⟨rfl, rest, ready, quiet.1, quiet.2⟩
                cases fuel with
                | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop (a := .finish) finishes (.inl rfl)
                | succ k =>
                  rw [Laws.Step.spend_some] at ran
                  split at ran
                  · rename_i spent; subst ran; exact stop (a := .finish) finishes (.inr spent)
                  · rename_i paid
                    have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
                    cases ended : completion hooks (Step.settleCtx ctx log state) state with
                    | error failure =>
                      simp only [completion] at ended
                      simp only [ended, bind, Except.bind] at ran; subst ran
                      exact ⟨[], .failed (.refl _) (.finish running finishes (meter rfl paid) ended)⟩
                    | ok after =>
                      have ended' := ended
                      simp only [completion] at ended'
                      simp only [ended', bind, Except.bind, pure, Except.pure] at ran; subst ran
                      exact ⟨[.finish], .finished (.refl _) running finishes (meter rfl paid) ended⟩
              · rename_i busy
                subst ran
                exact ⟨[], .settled (.refl _) (.inr ⟨rfl, rest, ready, by simpa using busy⟩)⟩

/-- `Step.settle`'s pick is unique. -/
theorem picked_unique {ctx : Ctx} {log : Step.RunLog} {s : State} {e e' : Step.Enabled}
    (p : Laws.Step.Picked ctx log s e) (q : Laws.Step.Picked ctx log s e') : e = e' := by
  cases e <;> cases e' <;> simp_all [Laws.Step.Picked]

/-- Where `Step.settle` picks a unit, something is left before the joins. -/
theorem picked_not_rest {ctx : Ctx} {m : Metered} {e : Step.Enabled} (p : (kernelSched ctx).picks m e) :
    ¬ (kernelSched ctx).rest m := by
  simp only [kernelSched] at p ⊢
  cases e <;> simp_all [Laws.Step.Picked]

/-- The kernel's next join is unique. -/
theorem joinNext_unique {hooks : Hooks} {ctx : Ctx} {m : Metered} {slot slot' : SlotKey} {later later' : List SlotKey}
    (p : JoinNext hooks (kernelSched ctx) m slot later) (q : JoinNext hooks (kernelSched ctx) m slot' later') :
    slot = slot' ∧ later = later' := by
  rcases p with p | ⟨pe, _, pr⟩ <;> rcases q with q | ⟨qe, _, qr⟩
  · rw [p] at q; simpa using q
  · rw [p] at qe; cases qe
  · rw [q] at pe; cases pe
  · rw [pr] at qr; simpa using qr

/-- A unit the kernel picks excludes its next join. -/
theorem picked_not_join {hooks : Hooks} {ctx : Ctx} {m : Metered} {e : Step.Enabled} {slot : SlotKey}
    {later : List SlotKey} (empty : m.round = []) (p : (kernelSched ctx).picks m e)
    (q : JoinNext hooks (kernelSched ctx) m slot later) : False := by
  rcases q with q | ⟨_, rested, _⟩
  · rw [q] at empty; cases empty
  · exact picked_not_rest p rested

/-- Where the completion is next, the kernel picks no unit and fires no join. -/
theorem finishes_excludes {hooks : Hooks} {ctx : Ctx} {m : Metered} (finishes : Finishes hooks (kernelSched ctx) m) :
    (∀ e, ¬ (kernelSched ctx).picks m e) ∧ ∀ slot later, ¬ JoinNext hooks (kernelSched ctx) m slot later := by
  obtain ⟨empty, rested, ready, _⟩ := finishes
  refine ⟨fun e p => picked_not_rest p rested, fun slot later q => ?_⟩
  rcases q with q | ⟨_, _, ready'⟩
  · rw [q] at empty; cases empty
  · rw [ready] at ready'; cases ready'

/-- Each kernel move is a function of the state it runs from. -/
theorem moves_functional {hooks : Hooks} {ctx : Ctx} {m m₁ m₂ : Metered} {a a' : Action}
    (p : Moves hooks (kernelSched ctx) m a m₁) (q : Moves hooks (kernelSched ctx) m a' m₂) : a = a' ∧ m₁ = m₂ := by
  cases p with
  | unit _ empty picked _ ran =>
    cases q with
    | unit _ _ picked' _ ran' =>
      cases picked_unique picked picked'
      rw [ran] at ran'; cases ran'; exact ⟨rfl, rfl⟩
    | join _ next' _ _ => exact (picked_not_join empty picked next').elim
  | join _ next _ fired =>
    cases q with
    | unit _ empty' picked' _ _ => exact (picked_not_join empty' picked' next).elim
    | join _ next' _ fired' =>
      obtain ⟨same, same'⟩ := joinNext_unique next next'
      subst same same'
      rw [fired] at fired'; cases fired'; exact ⟨rfl, rfl⟩

/-- How a kernel run ends where it stands, with its outcome. -/
inductive Ends (hooks : Hooks) (ctx : Ctx) (m : Metered) : Except Failure (State × Step.RunLog) → Prop where
  | settled : Settled hooks (kernelSched ctx) m → Ends hooks ctx m (.ok (m.state, m.log))
  | finished {after : State} : m.state.status = .running → Finishes hooks (kernelSched ctx) m → Spendable m →
      completion hooks ((kernelSched ctx).body m) m.state = .ok after →
      Ends hooks ctx m (.ok (after, m.log.record (.ofRoot (.idle []))))
  | failed {failure : Failure} : MFails hooks (kernelSched ctx) m failure → Ends hooks ctx m (.error failure)
  | stopped : Stops hooks (kernelSched ctx) m → Ends hooks ctx m (.error (.unsupported "closure-bound"))

/-- A complete kernel run is moves, then an end. -/
theorem MRuns.ends {hooks : Hooks} {ctx : Ctx} {m : Metered} {trace : List Action}
    {outcome : Except Failure (State × Step.RunLog)} (run : MRuns hooks (kernelSched ctx) m trace outcome) :
    ∃ trace' m', MReaches hooks (kernelSched ctx) m trace' m' ∧ Ends hooks ctx m' outcome := by
  cases run with
  | settled reach settled => exact ⟨_, _, reach, .settled settled⟩
  | finished reach running finishes spend ran => exact ⟨_, _, reach, .finished running finishes spend ran⟩
  | failed reach fails => exact ⟨_, _, reach, .failed fails⟩
  | stopped reach stops => exact ⟨_, _, reach, .stopped stops⟩

/-- The kernel's offered action at a running state that settles: none. -/
theorem settled_not_offered {hooks : Hooks} {ctx : Ctx} {m : Metered} (settled : Settled hooks (kernelSched ctx) m)
    (running : m.state.status = .running) (a : Action) : ¬ Offered hooks (kernelSched ctx) m a := by
  rcases settled with stopped | ⟨empty, rested, ready, busy⟩
  · exact absurd running stopped
  · cases a with
    | unit e => exact fun ⟨_, p⟩ => picked_not_rest p rested
    | join slot =>
      rintro ⟨later, q | ⟨_, _, ready'⟩⟩
      · rw [q] at empty; cases empty
      · rw [ready] at ready'; cases ready'
    | finish =>
      rintro ⟨_, _, _, idle, quiet⟩
      simp [idle, quiet] at busy

/-- A kernel move excludes every end where it stands. -/
theorem moves_not_ends {hooks : Hooks} {ctx : Ctx} {m m₁ : Metered} {a : Action}
    {outcome : Except Failure (State × Step.RunLog)} (moved : Moves hooks (kernelSched ctx) m a m₁)
    (ends : Ends hooks ctx m outcome) : False := by
  have offered : ∃ a, Offered hooks (kernelSched ctx) m a ∧ Spendable m ∧ m.state.status = .running := by
    cases moved with
    | @unit e _ _ running empty picked spend _ => exact ⟨.unit e, ⟨empty, picked⟩, spend, running⟩
    | @join slot later _ _ running next spend _ => exact ⟨.join slot, ⟨later, next⟩, spend, running⟩
  obtain ⟨b, isOffered, spend, running⟩ := offered
  cases ends with
  | settled settled => exact settled_not_offered settled running b isOffered
  | finished _ finishes _ _ =>
    obtain ⟨noPick, noJoin⟩ := finishes_excludes finishes
    cases moved with
    | unit _ _ picked _ _ => exact noPick _ picked
    | join _ next _ _ => exact noJoin _ _ next
  | stopped stops => exact stops.2.2 spend
  | failed fails =>
    cases fails with
    | ready _ empty rested ready =>
      cases moved with
      | unit _ _ picked _ _ => exact picked_not_rest picked rested
      | join _ next _ _ =>
        rcases next with q | ⟨_, _, ready'⟩
        · rw [q] at empty; cases empty
        · rw [ready] at ready'; cases ready'
    | unit _ empty picked' _ ran' =>
      cases moved with
      | unit _ _ picked _ ran => cases picked_unique picked picked'; rw [ran] at ran'; cases ran'
      | join _ next _ _ => exact picked_not_join empty picked' next
    | join _ next' _ fired' =>
      cases moved with
      | unit _ empty picked _ _ => exact picked_not_join empty picked next'
      | join _ next _ fired =>
        obtain ⟨same, _⟩ := joinNext_unique next next'
        subst same; rw [fired] at fired'; cases fired'
    | finish _ finishes _ _ =>
      obtain ⟨noPick, noJoin⟩ := finishes_excludes finishes
      cases moved with
      | unit _ _ picked _ _ => exact noPick _ picked
      | join _ next _ _ => exact noJoin _ _ next

/-- Where reading the rest's round fails, the kernel has no unit, join or completion to run. -/
theorem ready_excludes {hooks : Hooks} {ctx : Ctx} {m : Metered} {failure : Failure} (empty : m.round = [])
    (rested : (kernelSched ctx).rest m) (ready : Step.readyJoins hooks ((kernelSched ctx).body m) m.state = .error failure) :
    ∀ a, ¬ Offered hooks (kernelSched ctx) m a := by
  intro a
  cases a with
  | unit e => exact fun ⟨_, p⟩ => picked_not_rest p rested
  | join slot =>
    rintro ⟨later, q | ⟨_, _, ready'⟩⟩
    · rw [q] at empty; cases empty
    · rw [ready] at ready'; cases ready'
  | finish => rintro ⟨_, _, ready', _⟩; rw [ready] at ready'; cases ready'

/-- A failure that pays for its action offered that action. -/
theorem MFails.offered {hooks : Hooks} {ctx : Ctx} {m : Metered} {failure : Failure}
    (fails : MFails hooks (kernelSched ctx) m failure) :
    m.state.status = .running ∧ ((∃ a, Offered hooks (kernelSched ctx) m a ∧ Spendable m) ∨
      m.round = [] ∧ (kernelSched ctx).rest m ∧ ∃ f, Step.readyJoins hooks ((kernelSched ctx).body m) m.state = .error f) := by
  cases fails with
  | ready running empty rested ready => exact ⟨running, .inr ⟨empty, rested, _, ready⟩⟩
  | @unit e _ running empty picked spend _ => exact ⟨running, .inl ⟨.unit e, ⟨empty, picked⟩, spend⟩⟩
  | @join slot later _ running next spend _ => exact ⟨running, .inl ⟨.join slot, ⟨later, next⟩, spend⟩⟩
  | finish running finishes spend _ => exact ⟨running, .inl ⟨.finish, finishes, spend⟩⟩

/-- The kernel fails at most one way where it stands. -/
theorem mfails_unique {hooks : Hooks} {ctx : Ctx} {m : Metered} {failure failure' : Failure}
    (p : MFails hooks (kernelSched ctx) m failure) (q : MFails hooks (kernelSched ctx) m failure') : failure = failure' := by
  cases p with
  | ready _ empty rested ready =>
    cases q with
    | ready _ _ _ ready' => rw [ready] at ready'; cases ready'; rfl
    | unit _ _ picked _ _ => exact (picked_not_rest picked rested).elim
    | join _ next _ _ => exact (ready_excludes empty rested ready (.join _) ⟨_, next⟩).elim
    | finish _ finishes _ _ => exact (ready_excludes empty rested ready .finish finishes).elim
  | unit _ empty picked _ ran =>
    cases q with
    | ready _ _ rested _ => exact (picked_not_rest picked rested).elim
    | unit _ _ picked' _ ran' => cases picked_unique picked picked'; rw [ran] at ran'; cases ran'; rfl
    | join _ next _ _ => exact (picked_not_join empty picked next).elim
    | finish _ finishes _ _ => exact ((finishes_excludes finishes).1 _ picked).elim
  | join _ next _ fired =>
    cases q with
    | ready _ empty rested ready => exact (ready_excludes empty rested ready (.join _) ⟨_, next⟩).elim
    | unit _ empty picked _ _ => exact (picked_not_join empty picked next).elim
    | join _ next' _ fired' =>
      obtain ⟨same, _⟩ := joinNext_unique next next'
      subst same; rw [fired] at fired'; cases fired'; rfl
    | finish _ finishes _ _ => exact ((finishes_excludes finishes).2 _ _ next).elim
  | finish _ finishes _ ended =>
    cases q with
    | ready _ empty rested ready => exact (ready_excludes empty rested ready .finish finishes).elim
    | unit _ _ picked _ _ => exact ((finishes_excludes finishes).1 _ picked).elim
    | join _ next _ _ => exact ((finishes_excludes finishes).2 _ _ next).elim
    | finish _ _ _ ended' => rw [ended] at ended'; cases ended'; rfl

/-- Where the kernel settles it neither fails nor stops nor completes the instance. -/
theorem settled_excludes {hooks : Hooks} {ctx : Ctx} {m : Metered} (settled : Settled hooks (kernelSched ctx) m) :
    (∀ failure, ¬ MFails hooks (kernelSched ctx) m failure) ∧ ¬ Stops hooks (kernelSched ctx) m ∧
      (m.state.status = .running → ¬ Finishes hooks (kernelSched ctx) m) := by
  refine ⟨fun failure fails => ?_, fun ⟨running, ⟨a, offered⟩, _⟩ => settled_not_offered settled running a offered,
    fun running finishes => settled_not_offered settled running .finish finishes⟩
  obtain ⟨running, ⟨a, offered, _⟩ | ⟨_, _, f, ready⟩⟩ := fails.offered
  · exact settled_not_offered settled running a offered
  · rcases settled with stopped | ⟨_, _, ready', _⟩
    · exact stopped running
    · rw [ready] at ready'; cases ready'

/-- Where the meter stops the kernel, it does not fail. -/
theorem stops_not_fails {hooks : Hooks} {ctx : Ctx} {m : Metered} {failure : Failure}
    (stops : Stops hooks (kernelSched ctx) m) (fails : MFails hooks (kernelSched ctx) m failure) : False := by
  obtain ⟨_, ⟨a, offered, spend⟩ | ⟨empty, rested, f, ready⟩⟩ := fails.offered
  · exact stops.2.2 spend
  · obtain ⟨b, offeredB⟩ := stops.2.1
    exact ready_excludes empty rested ready b offeredB

/-- Two ends where a kernel run stands agree. -/
theorem ends_functional {hooks : Hooks} {ctx : Ctx} {m : Metered} {outcome outcome' : Except Failure (State × Step.RunLog)}
    (p : Ends hooks ctx m outcome) (q : Ends hooks ctx m outcome') : outcome = outcome' := by
  cases p with
  | settled settled =>
    cases q with
    | settled => rfl
    | finished running finishes _ _ => exact ((settled_excludes settled).2.2 running finishes).elim
    | failed fails => exact ((settled_excludes settled).1 _ fails).elim
    | stopped stops => exact ((settled_excludes settled).2.1 stops).elim
  | finished running finishes spend ended =>
    cases q with
    | settled settled => exact ((settled_excludes settled).2.2 running finishes).elim
    | finished _ _ _ ended' => rw [ended] at ended'; cases ended'; rfl
    | failed fails =>
      cases fails with
      | ready _ empty rested ready => exact (ready_excludes empty rested ready .finish finishes).elim
      | unit _ _ picked _ _ => exact ((finishes_excludes finishes).1 _ picked).elim
      | join _ next _ _ => exact ((finishes_excludes finishes).2 _ _ next).elim
      | finish _ _ _ ended' => rw [ended] at ended'; cases ended'
    | stopped stops => exact (stops.2.2 spend).elim
  | failed fails =>
    cases q with
    | settled settled => exact ((settled_excludes settled).1 _ fails).elim
    | finished running finishes spend ended =>
      cases fails with
      | ready _ empty rested ready => exact (ready_excludes empty rested ready .finish finishes).elim
      | unit _ _ picked _ _ => exact ((finishes_excludes finishes).1 _ picked).elim
      | join _ next _ _ => exact ((finishes_excludes finishes).2 _ _ next).elim
      | finish _ _ _ ended' => rw [ended] at ended'; cases ended'
    | failed fails' => rw [mfails_unique fails fails']
    | stopped stops => exact (stops_not_fails stops fails).elim
  | stopped stops =>
    cases q with
    | settled settled => exact ((settled_excludes settled).2.1 stops).elim
    | finished _ _ spend _ => exact (stops.2.2 spend).elim
    | failed fails => exact (stops_not_fails stops fails).elim
    | stopped => rfl

/-- The kernel's metered relation is functional: its pick is unique (`Laws.Step.Picked`
reads three functions in order, `JoinNext` the outstanding round or `readyJoins`), each move is a function of its
action, and its four ends exclude each other and a move. -/
theorem kernel_functional {hooks : Hooks} {ctx : Ctx} {m : Metered} {trace trace' : List Action}
    {outcome outcome' : Except Failure (State × Step.RunLog)} (run : MRuns hooks (kernelSched ctx) m trace outcome)
    (run' : MRuns hooks (kernelSched ctx) m trace' outcome') : outcome = outcome' := by
  obtain ⟨_, m₁, reach, ends⟩ := run.ends
  obtain ⟨tr₂, m₂, reach', ends'⟩ := run'.ends
  clear run run'
  induction reach generalizing tr₂ m₂ with
  | refl m =>
    cases reach' with
    | refl => exact ends_functional ends ends'
    | step moved _ => exact (moves_not_ends moved ends).elim
  | step moved _ ih =>
    cases reach' with
    | refl => exact (moves_not_ends moved ends').elim
    | step moved' rest' =>
      obtain ⟨_, same⟩ := moves_functional moved moved'
      subst same
      exact ih ends _ _ rest' ends'

/-- **The kernel's schedule is the executable**: `Step.settle` from a state with no round outstanding returns `outcome` exactly when the kernel's metered
run from there, with the same fuel, work and log, ends in `outcome`. No premise: it is the executable read as a relation
(`Laws.Step.settle_entry`'s cases, `Step.spend`'s two refusals). -/
theorem settle_metered (hooks : Hooks) (ctx : Ctx) (fuel work : Nat) (log : Step.RunLog) (state : State)
    (outcome : Except Failure (State × Step.RunLog)) :
    Step.settle hooks ctx fuel work log [] state = outcome ↔
      ∃ trace, MRuns hooks (kernelSched ctx)
        { draining := none, round := [], log, charges := [], fuel, work, state := { state with reporting := [] } } trace outcome := by
  constructor
  · exact settle_sound hooks ctx fuel work log [] state none [] outcome
  · rintro ⟨trace, run⟩
    obtain ⟨_, run'⟩ := settle_sound hooks ctx fuel work log [] state none [] _ rfl
    exact kernel_functional run' run

/-- The kernel refuses `closure-bound` exactly where its metered run stops, or where one of its
actions itself fails with that code: a hook is a parameter, so nothing excludes the second without a hook obligation,
which this design does not add. -/
theorem settle_bound_iff (hooks : Hooks) (ctx : Ctx) (fuel work : Nat) (log : Step.RunLog) (state : State) :
    Step.settle hooks ctx fuel work log [] state = .error (.unsupported "closure-bound") ↔
      let m₀ : Metered := { draining := none, round := [], log, charges := [], fuel, work, state := { state with reporting := [] } }
      (∃ trace m, MReaches hooks (kernelSched ctx) m₀ trace m ∧ Stops hooks (kernelSched ctx) m) ∨
        ∃ trace m, MReaches hooks (kernelSched ctx) m₀ trace m ∧ MFails hooks (kernelSched ctx) m (.unsupported "closure-bound") := by
  rw [settle_metered]
  constructor
  · rintro ⟨trace, run⟩
    cases run with
    | stopped reach stops => exact .inl ⟨_, _, reach, stops⟩
    | failed reach fails => exact .inr ⟨_, _, reach, fails⟩
  · rintro (⟨trace, m, reach, stops⟩ | ⟨trace, m, reach, fails⟩)
    · exact ⟨trace, .stopped reach stops⟩
    · exact ⟨trace, .failed reach fails⟩

/-! ## Accounting: what the prefix records -/

/-- The meter and the prefix agree: each action took one unit of fuel and the entry count it recorded, so the fuel left
is the bound less the actions run and the work left the bound less the prefix's sum. -/
theorem accounting {hooks : Hooks} {S : Sched} {m m' : Metered} {trace : List Action}
    (run : MReaches hooks S m trace m') :
    m'.charges.length = trace.length + m.charges.length ∧ m'.fuel + trace.length = m.fuel ∧
      m'.work + m'.charges.sum = m.work + m.charges.sum := by
  induction run with
  | refl m => simp
  | step moved rest ih =>
    obtain ⟨counted, fueled, worked⟩ := ih
    cases moved with
    | unit _ _ _ spend _ =>
      simp only [Spendable] at spend
      simp only [Metered.charge, List.length_cons, List.sum_cons] at counted fueled worked ⊢
      omega
    | join _ _ spend _ =>
      simp only [Spendable] at spend
      simp only [Metered.charge, List.length_cons, List.sum_cons] at counted fueled worked ⊢
      omega

end Kernel.Proofs.Concurrency.Metered
