import Lean
import Kernel.Proofs.Concurrency
import Kernel.Proofs.Concurrency.EqualSchedule
import Kernel.Proofs.Concurrency.EqualComposed
import Kernel.Run

/-! # Spike (K5b gate 3, piece 1): B8's square at a reached configuration

Gate 2b's checker classified 12 of B8's 14 offered pairs (`b8-waitZ-YZW-plain`, stimulus 6) as common tails. This file
takes one, at the configuration after the first compensation readiness ran (checker node 1): `x` begins the handler
`HX1` (unit `R0/signal0`), `y` is the second readiness root `R1`, and the tail `w` is the third handler begin and the
last readiness (`R1/signal0`, `R2`). The checker's graph shows why it is a common tail and not a disjoint square: the
two orders reach configurations whose states are equal and whose draining batches differ (`R0` against none), with a
signal still queued, so `Inert` does not relate them; one more step relates them.

What is proved here (no `sorry`, standard axioms; `native_decide` only for marked concrete readings of the witness):

- `keys_ne_of_offered`: two distinct offered signal units have distinct unit keys, hence distinct issuers (unit
  construction: the queue holds one signal per key), never from the swapped order.
- `run_unit_state`: under `orderInvariant` a unit's run reads the configuration's state only, not its draining batch
  or log; `Drained` (equal state and round, drainings equal or both spent) is a simulation (`drained_sim`).
- `back_of_stateSquare`: the reverse leg of `SquareAt.ofCommonTail` from the two orders' equal states.
- `b8_square`: the actual pair's square through `SquareAt.ofCommonTail`, its premises read off the reached
  configurations except the three facts about the two units' runs at that state that stay open, stated as hypotheses:
  `StateSquare` (the two orders leave one state), and the two queue frames (each unit's run keeps the other's queue
  entry). -/

/-! Derived `Repr` for the agreement check only (copied from gate 2b's `FullState.lean`). -/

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

namespace K5bGate3

/-! ## Part 1: gate 2's abstract induction, the cases used (copied: a spike is not importable) -/

structure Sys (γ α : Type) where
  offered : γ → α → Prop
  run : α → γ → Option γ

variable {γ α : Type} {S : Sys γ α}

inductive Runs (S : Sys γ α) : γ → List α → γ → Prop where
  | nil {c} : Runs S c [] c
  | cons {c a c' as m} : S.offered c a → S.run a c = some c' → Runs S c' as m → Runs S c (a :: as) m

def Guided (S : Sys γ α) : γ → List α → Prop
  | _, [] => True
  | c, a :: as => S.offered c a ∧ ∀ c', S.run a c = some c' → Guided S c' as

def SquareAt (S : Sys γ α) (Close : γ → γ → Prop) (c : γ) (x y : α) : Prop :=
  ∀ {a}, S.run x c = some a → ∃ ps, Guided S a ps ∧ ∀ m, Runs S a ps m →
    ∃ b, S.run y c = some b ∧ ∃ qs m', Runs S b qs m' ∧ qs.length = ps.length ∧ Close m m'

/-- `CommonTail.lean`'s adapter, verbatim. -/
theorem SquareAt.ofCommonTail {Close : γ → γ → Prop} {c : γ} {x y : α} (w : List α)
    (stands : ∀ {a}, S.run x c = some a → S.offered a y)
    (tail : ∀ {a a'}, S.run x c = some a → S.run y a = some a' → Guided S a' w)
    (back : ∀ {a a' m}, S.run x c = some a → S.run y a = some a' → Runs S a' w m →
      ∃ b, S.run y c = some b ∧ S.offered b x ∧ ∃ b', S.run x b = some b' ∧ ∃ m', Runs S b' w m' ∧ Close m m') :
    SquareAt S Close c x y := by
  intro a ranX
  refine ⟨y :: w, ⟨stands ranX, fun a' ranY => tail ranX ranY⟩, fun m run => ?_⟩
  cases run with
  | cons _ ranY rest =>
    obtain ⟨b, ranYc, offX, b', ranXb, m', run', close⟩ := back ranX ranY rest
    exact ⟨b, ranYc, x :: w, m', .cons offX ranXb run', rfl, close⟩

/-- `Induction.lean`'s disjoint case, verbatim. -/
theorem SquareAt.ofDisjoint {Close : γ → γ → Prop} {c : γ} {x y : α}
    (stands : ∀ {a}, S.run x c = some a → S.offered a y)
    (back : ∀ {a m}, S.run x c = some a → S.run y a = some m → ∃ b, S.run y c = some b ∧ S.offered b x ∧
      ∃ m', S.run x b = some m' ∧ Close m m') : SquareAt S Close c x y := by
  intro a ranX
  refine ⟨[y], ⟨stands ranX, fun _ _ => trivial⟩, fun m run => ?_⟩
  cases run with
  | cons _ ranY rest =>
    cases rest
    obtain ⟨b, ranY', offX, m', ranX', close⟩ := back ranX ranY
    exact ⟨b, ranY', [x], m', .cons offX ranX' .nil, rfl, close⟩

/-! ## Part 2: gate 2's system at `Kernel.Step` actions (copied from `Induction.lean`'s `Concrete`) -/

open Kernel Kernel.Step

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

def units (c : Cl) : List Step.Enabled :=
  Step.enabledUnits c.state c.draining (Step.idleChecks c.state) ++ Proofs.Concurrency.rootFirst c.state

abbrev body (ctx : Ctx) (c : Cl) : Ctx := Step.settleCtx ctx c.log c.state

def offers (hooks : Hooks) (ctx : Ctx) (c : Cl) : List Action :=
  if c.state.status.isRunning then
    match c.round with
    | slot :: _ => [.slot slot]
    | [] =>
      match units c with
      | _ :: _ => (units c).map .unit
      | [] =>
        match Step.readyJoins hooks (body ctx c) c.state with
        | .error _ => [.read]
        | .ok (slot :: _) => [.slot slot]
        | .ok [] => if c.state.idle State.root && c.state.queuedSignals.isEmpty then [.finish] else []
  else []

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

def sys (hooks : Hooks) (ctx : Ctx) : Sys Cl Action where
  offered c a := a ∈ offers hooks ctx c
  run := run hooks ctx

theorem body_log (ctx : Ctx) (invariant : ctx.program.options.branchSchedule = .orderInvariant) (c c' : Cl) :
    body ctx c = body ctx c' := by
  simp only [body, Step.settleCtx, Step.unitCtx, Step.issuerOrder, Step.issueRanks, Step.scheduledRuns, invariant]

def LogFree (c c' : Cl) : Prop := c.draining = c'.draining ∧ c.round = c'.round ∧ c.state = c'.state

def Quiet (c : Cl) : Prop := ∀ k : UnitKey, c.state.queuedSignals[k]? = none

/-- Gate 2's `Close` (`Induction.lean`'s `Inert`, verbatim). -/
def Inert (c c' : Cl) : Prop := c.round = c'.round ∧ c.state = c'.state ∧ (c.draining = c'.draining ∨ Quiet c)

/-! ## Part 3: general lemmas (structural) -/

/-- An offered unit action is one of the configuration's units. -/
theorem mem_units_of_offered {hooks : Hooks} {ctx : Ctx} {c : Cl} {e : Step.Enabled}
    (offered : Action.unit e ∈ offers hooks ctx c) : e ∈ units c := by
  unfold offers at offered
  split at offered
  · split at offered
    · simp at offered
    · split at offered
      · obtain ⟨e', member, same⟩ := List.mem_map.mp offered
        cases same; exact member
      · split at offered
        · simp at offered
        · simp at offered
        · split at offered <;> simp at offered
  · simp at offered

/-- **Distinct issuers from unit construction.** Two distinct offered signal units run under distinct unit keys: the
queue holds one signal per key and the batch is the key's (`Equal.offered_signal`), so one key names one action. No
premise about the swapped order. -/
theorem keys_ne_of_offered {hooks : Hooks} {ctx : Ctx} {c : Cl} {k k' : UnitKey} {sig sig' : Signal} {b b' : UnitKey}
    (offX : Action.unit (.signal k sig b) ∈ offers hooks ctx c) (offY : Action.unit (.signal k' sig' b') ∈ offers hooks ctx c)
    (apart : Action.unit (.signal k sig b) ≠ Action.unit (.signal k' sig' b')) : k ≠ k' := by
  intro same
  subst same
  obtain ⟨q, bq⟩ := Proofs.Concurrency.Equal.offered_signal (mem_units_of_offered offX)
  obtain ⟨q', bq'⟩ := Proofs.Concurrency.Equal.offered_signal (mem_units_of_offered offY)
  rw [q] at q'
  cases q'
  subst bq; subst bq'
  exact apart rfl

/-- **A unit's run reads the state only** (under `orderInvariant`): not the draining batch, not the log. -/
theorem run_unit_state {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    {c c' t : Cl} (same : c.state = c'.state) {e : Step.Enabled} (ran : run hooks ctx (.unit e) c = some t) :
    ∃ t', run hooks ctx (.unit e) c' = some t' ∧ LogFree t t' := by
  have hb := body_log ctx invariant c c'
  simp only [run] at ran ⊢
  rw [← hb, ← same]
  split at ran
  · cases ran; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · cases ran

/-- No queued signal lies in the draining batch: the batch selects nothing (`Step.enabledUnits`'s `find?` fails). -/
def SpentD (c : Cl) : Prop := ∀ b, c.draining = some b → ∀ k sig, c.state.queuedSignals[k]? = some sig → Step.batchOf k ≠ b

/-- Equal state and round, the drainings equal or both selecting nothing. -/
def Drained (c c' : Cl) : Prop := c.round = c'.round ∧ c.state = c'.state ∧ (c.draining = c'.draining ∨ (SpentD c ∧ SpentD c'))

theorem enabledUnits_spent {s : State} {b : UnitKey} {idle : List ScopeOccurrence}
    (spent : ∀ k sig, s.queuedSignals[k]? = some sig → Step.batchOf k ≠ b) :
    Step.enabledUnits s (some b) idle = Step.enabledUnits s none idle := by
  rw [Laws.Step.enabledUnits_eq, Laws.Step.enabledUnits_eq]
  have none_ : (Laws.Step.signalsOf (Laws.Step.headsOf s)).find? (·.batch? == some b) = none := by
    apply List.find?_eq_none.mpr
    intro e member
    obtain ⟨p, pIn, rfl⟩ := Laws.Step.mem_signalsOf.mp member
    have inList := (Laws.Step.headsOf_spec s).within p pIn
    have queued := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inList
    have := spent p.1 p.2 queued
    simp [Step.Enabled.batch?, this]
  unfold Laws.Step.enabledTail
  simp only [Option.bind_some, none_, Option.bind_none]

theorem units_spent {c : Cl} (spent : SpentD c) : units c = units { c with draining := none } := by
  unfold units
  cases d : c.draining with
  | none => rfl
  | some b =>
    have := enabledUnits_spent (idle := Step.idleChecks c.state) (spent b d)
    simp only [this]

theorem offers_drained {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    {c c' : Cl} (same : Drained c c') : offers hooks ctx c = offers hooks ctx c' := by
  obtain ⟨r, st, d⟩ := same
  have hb := body_log ctx invariant c c'
  have hu : units c = units c' := by
    rcases d with d | ⟨sc, sc'⟩
    · unfold units; rw [d, st]
    · rw [units_spent sc, units_spent sc']; unfold units; simp only [st]
  unfold offers
  rw [hb, r, hu, st]

theorem run_drained {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    {c c' t : Cl} (same : Drained c c') {a : Action} (ran : run hooks ctx a c = some t) :
    ∃ t', run hooks ctx a c' = some t' ∧ LogFree t t' := by
  obtain ⟨r, st, -⟩ := same
  have hb := body_log ctx invariant c c'
  cases a with
  | unit e => exact run_unit_state invariant st ran
  | slot s =>
    simp only [run] at ran ⊢
    have hl : later hooks ctx c = later hooks ctx c' := by unfold later; rw [hb, r, st]
    rw [← hb, ← st, ← hl]
    split at ran
    · cases ran; exact ⟨_, rfl, rfl, rfl, rfl⟩
    · cases ran
  | read => simp [run] at ran
  | finish =>
    simp only [run] at ran ⊢
    rw [← hb, ← st]
    split at ran
    · cases ran; exact ⟨_, rfl, rfl, rfl, rfl⟩
    · cases ran

theorem LogFree.drained {c c' : Cl} (same : LogFree c c') : Drained c c' := ⟨same.2.1, same.2.2, .inl same.1⟩

/-- A run along `Drained` configurations: the same actions run on the other side, ending `LogFree`, or `Drained` for
the empty run. -/
theorem runs_drained {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant) :
    ∀ {as : List Action} {c c' m : Cl}, Drained c c' → Runs (sys hooks ctx) c as m →
      ∃ m', Runs (sys hooks ctx) c' as m' ∧ Drained m m' ∧ (as ≠ [] → LogFree m m')
  | [], _, c', _, same, .nil => ⟨c', .nil, same, fun h => absurd rfl h⟩
  | a :: as, _, c', _, same, .cons offered ran rest => by
    obtain ⟨t', ran', lf⟩ := run_drained invariant same ran
    have offered' : a ∈ offers hooks ctx c' := by
      show a ∈ offers hooks ctx c'
      rw [← offers_drained invariant same]; exact offered
    obtain ⟨m', rest', d, lfm⟩ := runs_drained invariant lf.drained rest
    refine ⟨m', .cons offered' ran' rest', d, fun _ => ?_⟩
    cases as with
    | nil =>
      cases rest
      cases rest'
      exact lf
    | cons => exact lfm (by simp)

/-- **The reverse leg of the common tail, from the two orders' equal states.** If `y` then `x` from `c` run (to `b`,
then `b'`), the state after `x;y` equals the state after `y;x`, and both drainings select nothing (or agree), then the
tail `w` that ran after `x;y` runs after `y;x` too and the two ends are `LogFree`, hence `Inert`, once `w` is
nonempty. -/
theorem back_of_stateSquare {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    {c a' b b' m : Cl} {x y : Action} {w : List Action} (nonempty : w ≠ [])
    (ranYc : run hooks ctx y c = some b) (offX : x ∈ offers hooks ctx b) (ranXb : run hooks ctx x b = some b')
    (stateSquare : a'.state = b'.state) (rounds : a'.round = b'.round) (spent : a'.draining = b'.draining ∨ (SpentD a' ∧ SpentD b'))
    (tailRan : Runs (sys hooks ctx) a' w m) :
    ∃ b, run hooks ctx y c = some b ∧ x ∈ offers hooks ctx b ∧ ∃ b', run hooks ctx x b = some b' ∧ ∃ m',
      Runs (sys hooks ctx) b' w m' ∧ Inert m m' := by
  obtain ⟨m', run', -, lf⟩ := runs_drained invariant ⟨rounds, stateSquare, spent⟩ tailRan
  obtain ⟨d, r, st⟩ := lf nonempty
  exact ⟨b, ranYc, offX, b', ranXb, m', run', r, st, .inl d⟩

/-! ### The draining batch is the only reason B8's pairs are common tails

Under `Drained` the reverse leg needs no tail: a pair whose two orders leave one state with spent drainings is a
disjoint square. `Drained` is a simulation, so it could serve as `Close` (see the report). -/

theorem square_disjoint_drained {hooks : Hooks} {ctx : Ctx} {c a b m m' : Cl} {x y : Action}
    (ranXc : run hooks ctx x c = some a) (ranYa : run hooks ctx y a = some m)
    (ranYc : run hooks ctx y c = some b) (offX : x ∈ offers hooks ctx b) (ranXb : run hooks ctx x b = some m')
    (stateSquare : m.state = m'.state) (rounds : m.round = m'.round) (spent : m.draining = m'.draining ∨ (SpentD m ∧ SpentD m')) :
    (∃ b, run hooks ctx y c = some b ∧ x ∈ offers hooks ctx b ∧ ∃ m', run hooks ctx x b = some m' ∧ Drained m m') := by
  have := ranXc; have := ranYa
  exact ⟨b, ranYc, offX, m', ranXb, rounds, stateSquare, spent⟩


/-! ## Part 4: sound readings of a reached configuration (key-level, decidable) -/

/-- The signal unit queued under `k`, as the configuration offers it. -/
def sigAct (c : Cl) (k : UnitKey) : Action :=
  match c.state.queuedSignals[k]? with
  | some sig => .unit (.signal k sig (Step.batchOf k))
  | none => .read

/-- `k` heads its batch: no queued signal of its batch comes before it in breadth order. -/
def headB (s : State) (k : UnitKey) : Bool :=
  s.queuedSignals.keys.all fun k' => Step.batchOf k' != Step.batchOf k || UnitKey.breadth.val k' k != .lt

def spentB (s : State) (b : UnitKey) : Bool := s.queuedSignals.keys.all fun k => Step.batchOf k != b

def drainOkB (c : Cl) (k : UnitKey) : Bool :=
  match c.draining with
  | none => true
  | some b => spentB c.state b || Step.batchOf k == b

def offeredSigB (c : Cl) (k : UnitKey) : Bool :=
  c.state.status.isRunning && c.round.isEmpty && c.state.queuedSignals.contains k && headB c.state k && drainOkB c k

def spentDB (c : Cl) : Bool :=
  match c.draining with
  | none => true
  | some b => spentB c.state b

theorem key_of_queued {s : State} {k : UnitKey} {sig : Signal} (queued : s.queuedSignals[k]? = some sig) :
    k ∈ s.queuedSignals.keys :=
  Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by rw [queued]; rfl))

theorem spentB_sound {s : State} {b : UnitKey} (spent : spentB s b = true) :
    ∀ k sig, s.queuedSignals[k]? = some sig → Step.batchOf k ≠ b := by
  intro k sig queued
  have := List.all_eq_true.mp spent k (key_of_queued queued)
  simpa using this

theorem spentDB_sound {c : Cl} (spent : spentDB c = true) : SpentD c := by
  intro b d
  unfold spentDB at spent
  rw [d] at spent
  exact spentB_sound spent

/-- A running configuration with no round and some unit offers exactly its units. -/
theorem offers_units {hooks : Hooks} {ctx : Ctx} {c : Cl} (running : c.state.status.isRunning = true) (noRound : c.round = [])
    (some_ : units c ≠ []) : offers hooks ctx c = (units c).map .unit := by
  unfold offers
  simp only [running, ↓reduceIte, noRound]
  split
  · rfl
  · rename_i heq; exact absurd heq some_

/-- **A sound reading of "offered"**: a running configuration with no round outstanding offers the signal unit queued
under `k` when `k` heads its batch and the draining batch is spent or `k`'s. -/
theorem offeredSig_sound {hooks : Hooks} {ctx : Ctx} {c : Cl} {k : UnitKey} (reading : offeredSigB c k = true) :
    sigAct c k ∈ offers hooks ctx c := by
  simp only [offeredSigB, Bool.and_eq_true] at reading
  obtain ⟨⟨⟨⟨running, noRound⟩, contains⟩, head⟩, drain⟩ := reading
  obtain ⟨sig, queued⟩ : ∃ sig, c.state.queuedSignals[k]? = some sig := by
    have := Std.ExtTreeMap.contains_eq_isSome_getElem? (t := c.state.queuedSignals) (a := k)
    rw [contains] at this
    exact Option.isSome_iff_exists.mp this.symm
  have act : sigAct c k = .unit (.signal k sig (Step.batchOf k)) := by unfold sigAct; rw [queued]
  have heads : Proofs.Concurrency.Equal.Heads c.state k sig := by
    refine ⟨queued, fun k' other queued' same => ?_⟩
    have := List.all_eq_true.mp head k' (key_of_queued queued')
    simp only [same, bne_self_eq_false, Bool.false_or, bne_iff_ne, ne_eq] at this
    exact this
  have listed : Enabled.signal k sig (Step.batchOf k) ∈ Step.enabledUnits c.state c.draining (Step.idleChecks c.state) := by
    refine (Proofs.Concurrency.Equal.mem_enabled_signal queued).mpr ⟨k, sig, rfl, heads, fun b d unspent => ?_⟩
    unfold drainOkB at drain
    rw [d] at drain
    simp only [Bool.or_eq_true, beq_iff_eq] at drain
    rcases drain with spent | same
    · exact absurd (spentB_sound spent) unspent
    · exact same
  have inUnits : Enabled.signal k sig (Step.batchOf k) ∈ units c := List.mem_append_left _ listed
  rw [act, offers_units running (List.isEmpty_iff.mp noRound) (List.ne_nil_of_mem inUnits)]
  exact List.mem_map_of_mem inUnits

/-- What `sigAct` names is a signal unit under `k` once `k` is queued. -/
theorem sigAct_eq {c c' : Cl} {k : UnitKey} (same : c'.state.queuedSignals[k]? = c.state.queuedSignals[k]?) :
    sigAct c' k = sigAct c k := by
  unfold sigAct; rw [same]

/-- A run of a unit leaves no round. -/
theorem run_unit_round {hooks : Hooks} {ctx : Ctx} {c t : Cl} {e : Step.Enabled} (ran : run hooks ctx (.unit e) c = some t) :
    t.round = [] := by
  simp only [run] at ran
  split at ran
  · cases ran; rfl
  · cases ran

theorem sigAct_unit {c : Cl} {k : UnitKey} (contains : c.state.queuedSignals.contains k = true) :
    ∃ e, sigAct c k = .unit e := by
  obtain ⟨sig, queued⟩ : ∃ sig, c.state.queuedSignals[k]? = some sig := by
    have := Std.ExtTreeMap.contains_eq_isSome_getElem? (t := c.state.queuedSignals) (a := k)
    rw [contains] at this
    exact Option.isSome_iff_exists.mp this.symm
  exact ⟨_, by unfold sigAct; rw [queued]⟩

/-! ## Part 5: the B8 witness, its pair and the square -/

namespace B8

def programText : String := include_str "../k5b-induction/fixtures/b8-waitZ-YZW-plain.program.json"
def scenarioText : String := include_str "../k5b-induction/fixtures/b8-waitZ-YZW-plain.scenario.json"

/-- The compensation throw `E`'s committed occurrence, the readiness roots' trigger. -/
def trigger : CommittedOccurrence := { scope := [], element := ⟨"E"⟩, ordinal := 0 }

/-- The `n`th readiness root of `E`'s compensation run. -/
def R (n : Nat) : UnitKey := .ofRoot (.ready [] (some trigger) n)

/-- `x`: the begin of the handler `HX1` the first readiness queued. -/
def kx : UnitKey := (R 0).signalUnit 0
/-- `y`: the second readiness. -/
def ky : UnitKey := R 1
/-- The tail: the begin of `HX2` the second readiness queues, then the third readiness. -/
def kw1 : UnitKey := (R 1).signalUnit 0
def kw2 : UnitKey := R 2

/-- The last stimulus's closure as `Step.step` opens a command (`Step.onRunning` before `settleFrom`; the
transcription is gate 2b's `K5bCheck.opened`), with its context, and `Step.step`'s own answer for the same input. -/
def opening : Except String (Ctx × Cl × Outcome × State) := do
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

/-- The transcription's check (evidence, compared by derived representation): `Step.onRunning`'s remaining steps from
the opened state commit what `Step.step` commits. -/
def agrees : Bool :=
  match opening with
  | .ok (ctx, c0, kernel, start) =>
    let rest := boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<<
      orderJournal ctx.program.options.branchSchedule start
        (settleFrom Registry.hooks ctx (closureBound ctx) (closureWorkBound ctx) (UnitKey.ofRoot .input) start c0.state)
    match rest, kernel with
    | .ok mine, .ok theirs => (repr mine).pretty 1000000 == (repr theirs).pretty 1000000
    | _, _ => false
  | .error _ => false

/-- Every reading the square needs at the reached configurations, as one Boolean the compiled kernel evaluates: the
first readiness `R 0` is offered at the opening and runs to `c1`; at `c1` the pair is offered and each order runs; the
tail is offered on the `x;y` side; both orders' ends have spent drainings. -/
def facts (ctx : Ctx) (c0 : Cl) : Bool :=
  let hooks := Registry.hooks
  decide (ctx.program.options.branchSchedule = .orderInvariant) &&
  offeredSigB c0 (R 0) &&
  match run hooks ctx (sigAct c0 (R 0)) c0 with
  | none => false
  | some c1 =>
    let x := sigAct c1 kx
    let y := sigAct c1 ky
    offeredSigB c1 kx && offeredSigB c1 ky && decide (kx ≠ ky) &&
    match run hooks ctx x c1, run hooks ctx y c1 with
    | some a, some b =>
      offeredSigB a ky && offeredSigB b kx &&
      match run hooks ctx y a, run hooks ctx x b with
      | some a', some b' =>
        spentDB a' && spentDB b' && offeredSigB a' kw1 &&
        match run hooks ctx (sigAct a' kw1) a' with
        | some n4 => offeredSigB n4 kw2
        | none => false
      | _, _ => false
    | _, _ => false

/-- The readings, evaluated by the compiled kernel (spike evidence: `native_decide` reads the witness only). -/
theorem facts_hold : (match opening with
    | .ok (ctx, c0, _, _) => facts ctx c0
    | .error _ => false) = true := by
  native_decide


/-! ### Controls: the readings are not constant

Each must be `false`, through the very readers `facts` uses: the tail's first begin is not yet queued at `c1`; `x` is
gone once it ran; with `R 0`'s batch draining at `c1` (where `x` still lies in it) the batch is not spent and `y`, of
another batch, is not offered; and the agreement check fails for an opening whose instance is renamed. -/
def controls : List Bool :=
  match opening with
  | .ok (ctx, c0, _, _) =>
    match run Registry.hooks ctx (sigAct c0 (R 0)) c0 with
    | some c1 =>
      let a? := run Registry.hooks ctx (sigAct c1 kx) c1
      [offeredSigB c1 kw1, a?.any (offeredSigB · kx), spentDB { c1 with draining := some (R 0) },
        offeredSigB { c1 with draining := some (R 0) } ky]
    | none => [true]
  | .error _ => [true]

def renamedAgrees : Bool :=
  match opening with
  | .ok (ctx, c0, kernel, start) =>
    let start := { start with instanceId := start.instanceId ++ "-renamed" }
    let rest := boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<<
      orderJournal ctx.program.options.branchSchedule start
        (settleFrom Registry.hooks ctx (closureBound ctx) (closureWorkBound ctx) (UnitKey.ofRoot .input) start
          { c0.state with instanceId := start.instanceId })
    match rest, kernel with
    | .ok mine, .ok theirs => (repr mine).pretty 1000000 == (repr theirs).pretty 1000000
    | _, _ => false
  | .error _ => false

/-- The queue frame of `x`'s run: it keeps `y`'s queue entry. Open (see the report). -/
def FrameY (ctx : Ctx) (c1 : Cl) : Prop :=
  ∀ a, run Registry.hooks ctx (sigAct c1 kx) c1 = some a → a.state.queuedSignals[ky]? = c1.state.queuedSignals[ky]?

/-- The queue frame of `y`'s run: it keeps `x`'s queue entry. Open. -/
def FrameX (ctx : Ctx) (c1 : Cl) : Prop :=
  ∀ b, run Registry.hooks ctx (sigAct c1 ky) c1 = some b → b.state.queuedSignals[kx]? = c1.state.queuedSignals[kx]?

/-- The two orders leave one state. Open: the pair's state-level commutation. -/
def StateSquare (ctx : Ctx) (c1 : Cl) : Prop :=
  ∀ a a' b b', run Registry.hooks ctx (sigAct c1 kx) c1 = some a → run Registry.hooks ctx (sigAct c1 ky) a = some a' →
    run Registry.hooks ctx (sigAct c1 ky) c1 = some b → run Registry.hooks ctx (sigAct c1 kx) b = some b' → a'.state = b'.state

/-- **B8's square at the reached configuration `c1`** (after the first readiness), through `SquareAt.ofCommonTail` with
the tail `[begin HX2, readiness R 2]` and gate 2's `Close := Inert`: `c1` is reached from the opening by an offered
action, the pair is offered and distinct, its issuers are distinct (derived from the two offered units, not from the
swapped order), and given the two queue frames and the state-level commutation, the square holds. -/
theorem b8_square : match opening with
    | .ok (ctx, c0, _, _) => ∃ c1, sigAct c0 (R 0) ∈ offers Registry.hooks ctx c0 ∧
        run Registry.hooks ctx (sigAct c0 (R 0)) c0 = some c1 ∧
        sigAct c1 kx ∈ offers Registry.hooks ctx c1 ∧ sigAct c1 ky ∈ offers Registry.hooks ctx c1 ∧
        sigAct c1 kx ≠ sigAct c1 ky ∧
        (∀ kx' ky' sx sy bx by_, sigAct c1 kx = .unit (.signal kx' sx bx) → sigAct c1 ky = .unit (.signal ky' sy by_) → kx' ≠ ky') ∧
        (FrameY ctx c1 → FrameX ctx c1 → StateSquare ctx c1 →
          SquareAt (sys Registry.hooks ctx) Inert c1 (sigAct c1 kx) (sigAct c1 ky))
    | .error _ => False := by
  have computed := facts_hold
  rcases opened : opening with _ | ⟨ctx, c0, kernel, start⟩
  · rw [opened] at computed; cases computed
  · rw [opened] at computed
    simp only at computed ⊢
    simp only [facts, Bool.and_eq_true, decide_eq_true_eq] at computed
    obtain ⟨⟨invariant, off0⟩, rest⟩ := computed
    split at rest
    · cases rest
    · rename_i c1 ran0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at rest
      obtain ⟨⟨⟨offX, offY⟩, kne⟩, rest⟩ := rest
      have offX' := offeredSig_sound (hooks := Registry.hooks) (ctx := ctx) offX
      have offY' := offeredSig_sound (hooks := Registry.hooks) (ctx := ctx) offY
      have containsX : c1.state.queuedSignals.contains kx = true := by
        simp only [offeredSigB, Bool.and_eq_true] at offX; exact offX.1.1.2
      have containsY : c1.state.queuedSignals.contains ky = true := by
        simp only [offeredSigB, Bool.and_eq_true] at offY; exact offY.1.1.2
      obtain ⟨ex, hx⟩ := sigAct_unit containsX
      obtain ⟨ey, hy⟩ := sigAct_unit containsY
      have keyOf : ∀ {c : Cl} {k k' : UnitKey} {s : Signal} {b : UnitKey}, sigAct c k = .unit (.signal k' s b) → k' = k := by
        intro c k k' s b h
        unfold sigAct at h
        split at h
        · cases h; rfl
        · cases h
      have apart : sigAct c1 kx ≠ sigAct c1 ky := by
        intro same
        rcases ex with ⟨kx', sx, bx⟩ | ⟨_, _⟩ | ⟨_⟩
        · have k1 := keyOf hx
          rw [same] at hx
          exact kne (k1.symm.trans (keyOf hx))
        all_goals (unfold sigAct at hx; split at hx <;> cases hx)
      refine ⟨c1, offeredSig_sound off0, ran0, offX', offY', apart, ?_, ?_⟩
      · -- distinct issuers, from the two offered units (`keys_ne_of_offered`)
        intro kx' ky' sx sy bx by_ ex' ey'
        rw [ex'] at offX' apart; rw [ey'] at offY' apart
        exact keys_ne_of_offered offX' offY' apart
      · intro frameY frameX square
        split at rest
        · rename_i a b ranX ranY
          simp only [Bool.and_eq_true] at rest
          obtain ⟨⟨offYa, offXb⟩, rest⟩ := rest
          split at rest
          · rename_i a' b' ranYa ranXb
            simp only [Bool.and_eq_true] at rest
            obtain ⟨⟨⟨spentA, spentB'⟩, offW1⟩, rest⟩ := rest
            split at rest
            · rename_i n4 ranW1
              have offW2 := offeredSig_sound (hooks := Registry.hooks) (ctx := ctx) rest
              have offW1' := offeredSig_sound (hooks := Registry.hooks) (ctx := ctx) offW1
              -- the stands: `y` is offered after `x`, by `x`'s queue frame
              have yAtA : sigAct a ky = sigAct c1 ky := sigAct_eq (frameY a ranX)
              have xAtB : sigAct b kx = sigAct c1 kx := sigAct_eq (frameX b ranY)
              have offYa' := offeredSig_sound (hooks := Registry.hooks) (ctx := ctx) offYa
              have offXb' := offeredSig_sound (hooks := Registry.hooks) (ctx := ctx) offXb
              rw [yAtA] at offYa'
              rw [xAtB] at offXb'
              apply SquareAt.ofCommonTail [sigAct a' kw1, sigAct n4 kw2]
              · intro a0 ran0'
                change run Registry.hooks ctx (sigAct c1 kx) c1 = some a0 at ran0'
                rw [ranX] at ran0'; cases ran0'; exact offYa'
              · intro a0 a0' ran0' ranY0
                change run Registry.hooks ctx (sigAct c1 kx) c1 = some a0 at ran0'
                change run Registry.hooks ctx (sigAct c1 ky) a0 = some a0' at ranY0
                rw [ranX] at ran0'; cases ran0'
                rw [ranYa] at ranY0; cases ranY0
                refine ⟨offW1', fun c' ranC => ?_⟩
                change run Registry.hooks ctx (sigAct a' kw1) a' = some c' at ranC
                rw [ranC] at ranW1
                cases ranW1
                exact ⟨offW2, fun _ _ => trivial⟩
              · intro a0 a0' m ran0' ranY0 tailRan
                change run Registry.hooks ctx (sigAct c1 kx) c1 = some a0 at ran0'
                change run Registry.hooks ctx (sigAct c1 ky) a0 = some a0' at ranY0
                rw [ranX] at ran0'; cases ran0'
                rw [ranYa] at ranY0; cases ranY0
                have roundA : a'.round = [] := by rw [hy] at ranYa; exact run_unit_round ranYa
                have roundB : b'.round = [] := by rw [hx] at ranXb; exact run_unit_round ranXb
                exact back_of_stateSquare invariant (by simp) ranY offXb' ranXb (square a a' b b' ranX ranYa ranY ranXb)
                  (roundA.trans roundB.symm) (.inr ⟨spentDB_sound spentA, spentDB_sound spentB'⟩) tailRan
            · cases rest
          · cases rest
        · cases rest

end B8
end K5bGate3

#print axioms K5bGate3.keys_ne_of_offered
#print axioms K5bGate3.run_unit_state
#print axioms K5bGate3.offers_drained
#print axioms K5bGate3.runs_drained
#print axioms K5bGate3.back_of_stateSquare
#print axioms K5bGate3.offeredSig_sound
#print axioms K5bGate3.B8.b8_square
#guard K5bGate3.B8.agrees
#guard K5bGate3.B8.controls == [false, false, false, false]
#guard !K5bGate3.B8.renamedAgrees
