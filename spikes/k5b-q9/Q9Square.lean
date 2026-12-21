import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Proofs.Concurrency
import Kernel.Laws.Step.Ran

/-! # Spike (K5b Q9 calibration): Propagation's cancel-catch `clearInside` against a queued `write`

Q9 is #393's class: no removal takes a target another pending batch queued. This file measures one pair, the remover
`State.clearInside` at the Cancel catch (`Feature.Propagation.leaveOccurrence`'s Cancel branch, rolling back `ρ`) against
the producer `Signal.write`, stated as the gate half of a square of the charged-prefix induction (`spikes/k5b-induction`):
running the remover first leaves a queued write's micro-step gate (`Step.stale`, `Step.gone`) as it was, so the write's
outcome after the remover is not `queued-work-scope-gone` unless it was before.

Part 1 is general: the gate of a write reads only whether its target stands (`write_gate`); `clearInside ρ` keeps standing
exactly what stood outside `ρ`'s strict interior (`stands_clearInside`); so where the remover's run clears as
`clearInside` does (`Clears`), a write whose target lies outside the interior keeps its gate (`write_gate_kept`). The
premise that remains, the *exclusion* (`Outside`), is what Q9 has to supply per remover; `outside_of_apart'` is its
co-offered route through the diamond's premise. Part 2 applies Part 1 on the admitted witness `q9w`, where it finds the
remover forced: at its run it is the only enabled unit and the only queued signal, so no other batch is pending. Part 3 is
the negative control on the refused model `q9c`, where an injected write into the interior loses its gate.

`native_decide` reads the witnesses only. -/

namespace K5bQ9

open Kernel Kernel.Step Kernel.Proofs.Concurrency

/-! ## Part 1: the square's gate half, general -/

/-- The work of a queued write to `τ`. -/
abbrev writeWork (hooks : Hooks) (ctx : Ctx) (τ : ScopeOccurrenceId) (writes : List (String × Value)) (writer : Writer) :
    SignalWork :=
  signalWork hooks ctx (.write τ writes writer)

/-- **A write's gate reads only whether its target stands**: it is never stale (it names no begin or `occur` target),
and it is `queued-work-scope-gone` exactly where `τ` does not stand. -/
theorem write_gate (hooks : Hooks) (ctx : Ctx) (τ : ScopeOccurrenceId) (writes : List (String × Value)) (writer : Writer)
    (s : State) :
    stale s (writeWork hooks ctx τ writes writer) = false ∧
      gone s (writeWork hooks ctx τ writes writer) = if s.stands τ then none else some "queued-work-scope-gone" := by
  refine ⟨by simp [writeWork, signalWork, stale], ?_⟩
  cases h : s.stands τ <;> simp [writeWork, signalWork, gone, h]

/-- **`clearInside ρ` keeps standing exactly what stood outside `ρ`'s strict interior** (`ρ` itself included). -/
theorem stands_clearInside (le : Issue → Issue → Bool) (s : State) (ρ τ : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le ρ keep).stands τ = (s.stands τ && !State.below ρ.segments τ.segments) := by
  obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) s ρ keep
  rw [made]
  simp only [State.stands, State.scopeOf?, Std.ExtTreeMap.getElem?_filter']
  cases h : s.scopeMap[τ]? with
  | none => simp
  | some entry =>
    cases b : State.below ρ.segments τ.segments <;> simp [Option.filter]

/-- The remover's run `a → b` clears `ρ`'s strict interior at `τ` as `clearInside ρ` does: `τ` stands after it exactly
where it stood and lies outside the interior. The remover's own footprint fact, per target. -/
def Clears (a b : State) (ρ τ : ScopeOccurrenceId) : Prop :=
  b.stands τ = (a.stands τ && !State.below ρ.segments τ.segments)

theorem clears_clearInside (le : Issue → Issue → Bool) (s : State) (ρ τ : ScopeOccurrenceId) (keep : List OccurrenceId) :
    Clears s (s.clearInside le ρ keep) ρ τ :=
  stands_clearInside le s ρ τ keep

/-- **The exclusion**: the write's target lies outside the remover's interior. What Q9 supplies per remover. -/
def Outside (ρ τ : ScopeOccurrenceId) : Prop := State.below ρ.segments τ.segments = false

/-- **Q9's square, gate half, for (cancel-catch `clearInside`, `write`)**: where the remover clears as `clearInside` does
and the write's target lies outside its interior, the write's gate after the remover is its gate before it. -/
theorem write_gate_kept {hooks : Hooks} {ctx : Ctx} {a b : State} {ρ τ : ScopeOccurrenceId}
    {writes : List (String × Value)} {writer : Writer} (clears : Clears a b ρ τ) (outside : Outside ρ τ) :
    stale b (writeWork hooks ctx τ writes writer) = stale a (writeWork hooks ctx τ writes writer) ∧
      gone b (writeWork hooks ctx τ writes writer) = gone a (writeWork hooks ctx τ writes writer) := by
  have stands : b.stands τ = a.stands τ := by
    unfold Clears at clears; unfold Outside at outside; rw [clears, outside]; simp
  refine ⟨by rw [(write_gate hooks ctx τ writes writer b).1, (write_gate hooks ctx τ writes writer a).1], ?_⟩
  rw [(write_gate hooks ctx τ writes writer b).2, (write_gate hooks ctx τ writes writer a).2, stands]

/-- **The co-offered route to the exclusion**: the diamond's premise (`Bridge.Apart'`) for the remover's effect, whose
removal is the interior's places, and the write's effect, whose work lies at its target, gives `Outside`. Unexercised
here: on admitted models the cancel catch is never co-offered with a write (Part 2). -/
theorem outside_of_apart' {ex ey : Bridge.Effect} {ρ τ : ScopeOccurrenceId} {element : ElementId}
    (apart : Bridge.Apart' ex ey) (removes : ex.removes fun place => State.below ρ.segments place.scope.segments = true)
    (placed : ey.places ⟨τ, element⟩) : Outside ρ τ := by
  unfold Outside
  cases b : State.below ρ.segments τ.segments with
  | false => rfl
  | true => exact absurd ⟨removes, placed, b⟩ ((apart.withdraws _ ⟨τ, element⟩).1)

/-! ## Part 2: the admitted witness `q9w`

The start enters the Transaction `TX`, whose start enters the Sub-Process `SP` (`SPS → U`, a User Task that waits).
Completing `U` ends `SP` (its idle check), whose outflow reaches the Cancel End `CE` (the token `kT`); `CE`'s arrival
queues its completion and its Cancel raise `[complete, raise]` (`Feature.Propagation.arriveThrow`); `TX`'s Cancel boundary
`BX` catches the raise, whose catch clears `TX`'s interior (`State.clearInside ρ`) and queues the rollback. -/

def programText : String := include_str "fixtures/q9w.program.json"
def scenarioText : String := include_str "fixtures/q9w.scenario.json"

theorem get_ok {ε α : Type} {e : Except ε α} (h : e.toOption.isSome = true) : e = .ok (e.toOption.get h) := by
  cases e with
  | error _ => simp [Except.toOption] at h
  | ok a => rfl

/-- A unit's run, its after-state when it runs to completion. -/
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

theorem parsedOk : (parse programText scenarioText).toOption.isSome = true := by native_decide
def P : Program := ((parse programText scenarioText).toOption.get parsedOk).1
def stimulus? : Option (Input × CommandInput) :=
  match ((parse programText scenarioText).toOption.get parsedOk).2 with
  | [first, .command data] => some (first, data)
  | _ => none
theorem stimulusOk : stimulus?.isSome = true := by native_decide
def i0 : Input := (stimulus?.get stimulusOk).1
def data : CommandInput := (stimulus?.get stimulusOk).2
abbrev i1 : Input := .command data

theorem bOk : (Step.step Registry.hooks P none i0).toOption.isSome = true := by native_decide
/-- The committed state the start stimulus leaves: `U` waits in `SP` in `TX`. -/
def B : State := (Step.step Registry.hooks P none i0).toOption.get bOk

abbrev ctx : Ctx := Laws.Step.inputCtx Registry.hooks P (some B) i1

def clockE : Except Failure State :=
  advanceClock (inputHead i1).2.1 { B with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := B.nextOrder }
theorem clockOk : clockE.toOption.isSome = true := by native_decide
def C : State := clockE.toOption.get clockOk

def startE : Except Failure State :=
  microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead i1).1) none State.root (command Registry.hooks ctx data) C
theorem startOk : startE.toOption.isSome = true := by native_decide
/-- The closure's start: the command's micro-step completed `U`, queuing the token into `SPE`. -/
def start : State := startE.toOption.get startOk

/-! ### The units, read off the states -/

def headToken (s : State) : Option UnitKey := s.queuedTokens.toList.head?.map (·.1)
def headIdle (s : State) : Option ScopeOccurrenceId := (Step.idleChecks s).head?.map (·.id)
def signalKey (s : State) (p : Signal → Bool) : Option UnitKey := (s.queuedSignals.toList.find? (p ·.2)).map (·.1)
def isComplete : Signal → Bool | .complete .. => true | _ => false
def isCancelRaise : Signal → Bool | .raise .cancel _ => true | _ => false
def scopeOf (s : State) (element : String) : Option ScopeOccurrenceId :=
  (s.scopes.find? (·.element == some ⟨element⟩)).map (·.id)

theorem k0Ok : (headToken start).isSome = true := by native_decide
/-- The token into `SPE`. -/
def k0 : UnitKey := (headToken start).get k0Ok
theorem ran1 : (after? (fire Registry.hooks ctx none (.token k0) start)).isSome = true := by native_decide
def a1 : State := (after? (fire Registry.hooks ctx none (.token k0) start)).get ran1

theorem spOk : (headIdle a1).isSome = true := by native_decide
/-- `SP`'s scope occurrence, idle once `SPE` ran. -/
def σSP : ScopeOccurrenceId := (headIdle a1).get spOk
theorem ran2 : (after? (fire Registry.hooks ctx none (.idle σSP) a1)).isSome = true := by native_decide
def a2 : State := (after? (fire Registry.hooks ctx none (.idle σSP) a1)).get ran2

theorem kTOk : (headToken a2).isSome = true := by native_decide
/-- `SP`'s outflow, the token into the Cancel End `CE`: the token unit whose batch the remover drains. -/
def kT : UnitKey := (headToken a2).get kTOk
theorem ran3 : (after? (fire Registry.hooks ctx none (.token kT) a2)).isSome = true := by native_decide
def a3 : State := (after? (fire Registry.hooks ctx none (.token kT) a2)).get ran3

theorem kcOk : (signalKey a3 isComplete).isSome = true := by native_decide
/-- `CE`'s completion, the head of `kT`'s batch. -/
def kc : UnitKey := (signalKey a3 isComplete).get kcOk
theorem ran4 : (after? (fire Registry.hooks ctx none (.signal kc) a3)).isSome = true := by native_decide
/-- **The state the remover runs on.** -/
def a : State := (after? (fire Registry.hooks ctx none (.signal kc) a3)).get ran4
/-- The batch draining at `a`: `kT`'s. -/
abbrev dA : Option UnitKey := (ClosureUnit.signal kc).draining

theorem kxOk : (signalKey a isCancelRaise).isSome = true := by native_decide
/-- **The remover**: `CE`'s Cancel raise, the tail of `kT`'s batch. -/
def kx : UnitKey := (signalKey a isCancelRaise).get kxOk
theorem ran5 : (after? (fire Registry.hooks ctx dA (.signal kx) a)).isSome = true := by native_decide
/-- The state after the remover. -/
def b : State := (after? (fire Registry.hooks ctx dA (.signal kx) a)).get ran5

theorem ρOk : (scopeOf a "TX").isSome = true := by native_decide
/-- `TX`'s scope occurrence, the one the Cancel catch rolls back (`Feature.Propagation.cancelledScope`). -/
def ρ : ScopeOccurrenceId := (scopeOf a "TX").get ρOk

/-! ### Admission and reachability -/

/-- **Admission's verdict**: the witness is admitted, under `orderInvariant`. -/
theorem admitted : AdmissionRegistry.admit ctx.program = none := by native_decide
theorem scheduled : ctx.program.options.branchSchedule = .orderInvariant := by
  have h : (match ctx.program.options.branchSchedule with | .orderInvariant => true | _ => false) = true := by native_decide
  split at h <;> simp_all

theorem fire1 : ∃ keys, fire Registry.hooks ctx none (.token k0) start = some (.ok (keys, a1)) :=
  fire_of_after (Option.some_get ran1).symm
theorem fire2 : ∃ keys, fire Registry.hooks ctx none (.idle σSP) a1 = some (.ok (keys, a2)) :=
  fire_of_after (Option.some_get ran2).symm
theorem fire3 : ∃ keys, fire Registry.hooks ctx none (.token kT) a2 = some (.ok (keys, a3)) :=
  fire_of_after (Option.some_get ran3).symm
theorem fire4 : ∃ keys, fire Registry.hooks ctx none (.signal kc) a3 = some (.ok (keys, a)) :=
  fire_of_after (Option.some_get ran4).symm
theorem fire5 : ∃ keys, fire Registry.hooks ctx dA (.signal kx) a = some (.ok (keys, b)) :=
  fire_of_after (Option.some_get ran5).symm

/-- **`a` and `b` are reached by the closure relation from the closure's start.** -/
theorem reach_b (log : RunLog) : ∃ d log', Reaches Registry.hooks ctx none log start d log' b := by
  obtain ⟨k1, f1⟩ := fire1; obtain ⟨k2, f2⟩ := fire2; obtain ⟨k3, f3⟩ := fire3; obtain ⟨k4, f4⟩ := fire4
  obtain ⟨k5, f5⟩ := fire5
  exact ⟨_, _, .step (running_of (by native_decide)) f1 (.step (running_of (by native_decide)) f2
    (.step (running_of (by native_decide)) f3 (.step (running_of (by native_decide)) f4
    (.step (running_of (by native_decide)) f5 (.refl _ _ _)))))⟩

/-! ### What the remover meets: forced, alone, a Cancel catch -/

/-- **The remover is forced**: at `a`, with `kT`'s batch draining, it is the only unit the closure relation offers, a
group root included (`rootFirst`), so no schedule orders another unit before it. -/
theorem forced : (Step.enabledUnits a dA (Step.idleChecks a) ++ rootFirst a).length = 1 := by native_decide

/-- **No other batch is pending at the remover's run**: the remover is the only queued signal at `a`, so `CE`'s
completion (`kc`) queued none and no write of another batch can be in the queue. -/
theorem alone : a.queuedSignals.toList.map (·.1) = [kx] := by native_decide

/-- The remover's run is the Cancel catch: it queued the rollback of `ρ` (`Signal.compensate ρ …`). -/
theorem caught : (b.queuedSignals.toList.any fun (_, signal) => match signal with
    | .compensate scope _ _ _ _ => scope == ρ | _ => false) = true := by native_decide

/-! ### The square's gate half applied at the reachable pair `a → b`

The remover's whole run (`Hooks.raise` through `leaveOccurrence`, `conclude`) clears as `clearInside ρ` does at every
target the witness names: the root, `ρ` itself, and `SP`'s key strictly inside `ρ` (gone already: `SP` completed before
`CE`'s token, as admission's `flow.concurrentInterference` forces, Part 3). -/

theorem clears_root : Clears a b ρ State.root := by unfold Clears; native_decide
theorem clears_ρ : Clears a b ρ ρ := by unfold Clears; native_decide
theorem clears_sp : Clears a b ρ σSP := by unfold Clears; native_decide
theorem outside_root : Outside ρ State.root := by unfold Outside; native_decide
theorem outside_ρ : Outside ρ ρ := by unfold Outside; native_decide
theorem inside_sp : ¬ Outside ρ σSP := by unfold Outside; native_decide
/-- `SP`'s scope occurrence no longer stands where the remover runs: the interior is empty on the admitted witness. -/
theorem sp_gone : a.stands σSP = false := by native_decide

/-- **The square's gate half at the reachable pair**: a write to the root or to `ρ` keeps its gate across the remover. -/
theorem gate_root (writes : List (String × Value)) (writer : Writer) :
    stale b (writeWork Registry.hooks ctx State.root writes writer) = stale a (writeWork Registry.hooks ctx State.root writes writer) ∧
      gone b (writeWork Registry.hooks ctx State.root writes writer) = gone a (writeWork Registry.hooks ctx State.root writes writer) :=
  write_gate_kept clears_root outside_root
theorem gate_ρ (writes : List (String × Value)) (writer : Writer) :
    stale b (writeWork Registry.hooks ctx ρ writes writer) = stale a (writeWork Registry.hooks ctx ρ writes writer) ∧
      gone b (writeWork Registry.hooks ctx ρ writes writer) = gone a (writeWork Registry.hooks ctx ρ writes writer) :=
  write_gate_kept clears_ρ outside_ρ

/-! ## Part 3: the negative control, on the refused model `q9c`

`q9c` is `q9w` with `TS` forking at the Parallel Gateway `F` into `SP` and `CE`, so the Cancel catch runs while `SP`
stands: admission refuses it (`flow.concurrentInterference`, the IL form of `Laws.Flow.Apart`). The closure relation is run
on it anyway, `SP`'s branch first (`drive`), to the state `a'` where the Cancel raise is enabled, and a write into `SP`'s
scope occurrence is injected there under a key of another batch (`aI`). The square without the exclusion premise is
refuted at that pair: the remover clears the write's target, and the write's gate goes from open to
`queued-work-scope-gone`; where the two are offered together (no batch draining), the write first succeeds. -/

def programText' : String := include_str "fixtures/q9c.program.json"
def scenarioText' : String := include_str "fixtures/q9c.scenario.json"

theorem parsedOk' : (parse programText' scenarioText').toOption.isSome = true := by native_decide
def P' : Program := ((parse programText' scenarioText').toOption.get parsedOk').1
def stimulus?' : Option (Input × CommandInput) :=
  match ((parse programText' scenarioText').toOption.get parsedOk').2 with
  | [first, .command data] => some (first, data)
  | _ => none
theorem stimulusOk' : stimulus?'.isSome = true := by native_decide
def data' : CommandInput := (stimulus?'.get stimulusOk').2
theorem bOk' : (Step.step Registry.hooks P' none (stimulus?'.get stimulusOk').1).toOption.isSome = true := by native_decide
def B' : State := (Step.step Registry.hooks P' none (stimulus?'.get stimulusOk').1).toOption.get bOk'
abbrev ctx' : Ctx := Laws.Step.inputCtx Registry.hooks P' (some B') (.command data')
def startE' : Except Failure State := do
  let clocked ← advanceClock (inputHead (.command data')).2.1 { B' with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := B'.nextOrder }
  microStep Registry.hooks ctx' (UnitKey.ofRoot .input) (.input (inputHead (.command data')).1) none State.root (command Registry.hooks ctx' data') clocked
theorem startOk' : startE'.toOption.isSome = true := by native_decide
def start' : State := startE'.toOption.get startOk'

/-- **Admission refuses the control's model**, as Concurrent work beside a removal of its region. -/
theorem refused : AdmissionRegistry.admit ctx'.program = some "flow.concurrentInterference" := by native_decide

def candidates (s : State) : List ClosureUnit :=
  s.queuedSignals.toList.map (fun (k, _) => .signal k) ++ s.queuedTokens.toList.map (fun (k, _) => .token k) ++
    (Step.idleChecks s).map (fun scope => .idle scope.id)

/-- The token into `CE` (flow `f4`), which `drive` holds back. -/
def intoCE (s : State) : ClosureUnit → Bool
  | .token k => match s.queuedTokens[k]? with | some (.flow flow _ _) => flow == ⟨"f4"⟩ | _ => false
  | _ => false

/-- Run the first unit the closure relation offers other than the token into `CE`, until none is left. -/
def drive (c : Ctx) : Nat → Option UnitKey → State → Option UnitKey × State
  | 0, d, s => (d, s)
  | n + 1, d, s =>
    match (candidates s).find? (fun u => !intoCE s u && (after? (fire Registry.hooks c d u s)).isSome) with
    | none => (d, s)
    | some u =>
      match after? (fire Registry.hooks c d u s) with
      | some next => drive c n u.draining next
      | none => (d, s)

def driven : Option UnitKey × State := drive ctx' 40 none start'
def kCE : Option UnitKey := ((candidates driven.2).find? (intoCE driven.2)).bind fun | .token k => some k | _ => none
theorem kCEOk : kCE.isSome = true := by native_decide
def c1 : Option State := after? (fire Registry.hooks ctx' driven.1 (.token (kCE.get kCEOk)) driven.2)
theorem c1Ok : c1.isSome = true := by native_decide
theorem kc'Ok : (signalKey (c1.get c1Ok) isComplete).isSome = true := by native_decide
def kc' : UnitKey := (signalKey (c1.get c1Ok) isComplete).get kc'Ok
theorem a'Ok : (after? (fire Registry.hooks ctx' none (.signal kc') (c1.get c1Ok))).isSome = true := by native_decide
/-- The control's remover state: the Cancel raise enabled, `SP` standing with `U` waiting. -/
def a' : State := (after? (fire Registry.hooks ctx' none (.signal kc') (c1.get c1Ok))).get a'Ok
abbrev dA' : Option UnitKey := (ClosureUnit.signal kc').draining
theorem kx'Ok : (signalKey a' isCancelRaise).isSome = true := by native_decide
def kx' : UnitKey := (signalKey a' isCancelRaise).get kx'Ok
theorem ρ'Ok : (scopeOf a' "TX").isSome = true := by native_decide
def ρ' : ScopeOccurrenceId := (scopeOf a' "TX").get ρ'Ok
theorem σ'Ok : (scopeOf a' "SP").isSome = true := by native_decide
/-- `SP`'s scope occurrence, standing in `TX`'s interior where the remover runs. -/
def σSP' : ScopeOccurrenceId := (scopeOf a' "SP").get σ'Ok

/-- The injected write into `SP`'s scope occurrence, under a key of another batch (the input's). -/
def writer' : Writer := { rule := .outward, source := a'.scopeSource σSP' }
def kInj : UnitKey := (UnitKey.ofRoot .input).signalUnit 7
def aI : State := { a' with queuedSignals := a'.queuedSignals.insert kInj (.write σSP' [] writer') }
theorem bIOk : (after? (fire Registry.hooks ctx' dA' (.signal kx') aI)).isSome = true := by native_decide
def bI : State := (after? (fire Registry.hooks ctx' dA' (.signal kx') aI)).get bIOk

theorem injected_other_batch : Step.batchOf kInj ≠ Step.batchOf kx' := by
  intro h; have : (Step.batchOf kInj == Step.batchOf kx') = false := by native_decide
  simp [h] at this
theorem sp_stands' : aI.stands σSP' = true := by native_decide
theorem inside' : ¬ Outside ρ' σSP' := by unfold Outside; native_decide
theorem clears' : Clears aI bI ρ' σSP' := by unfold Clears; native_decide
theorem gate_before : gone aI (writeWork Registry.hooks ctx' σSP' [] writer') = none := by native_decide
theorem gate_after : gone bI (writeWork Registry.hooks ctx' σSP' [] writer') = some "queued-work-scope-gone" := by
  native_decide

/-- **The control**: the square without the exclusion premise is false, at the injected pair. -/
theorem square_needs_outside :
    ¬ ∀ (a b : State) (ρ τ : ScopeOccurrenceId), Clears a b ρ τ →
      gone b (writeWork Registry.hooks ctx' τ [] writer') = gone a (writeWork Registry.hooks ctx' τ [] writer') := by
  intro square
  have kept := square aI bI ρ' σSP' clears'
  rw [gate_before, gate_after] at kept
  cases kept

def failsGone (o : Option (Except Failure (List UnitKey × State))) : Bool :=
  match o with
  | some (.error (.semanticFailure .invariant "queued-work-scope-gone")) => true
  | _ => false

/-- The injected write, run after the remover, fails as `queued-work-scope-gone`. -/
theorem write_after_fails : failsGone (fire Registry.hooks ctx' (ClosureUnit.signal kx').draining (.signal kInj) bI) = true := by
  native_decide
/-- Where no batch drains, the remover and the write are offered together, and the write first succeeds: the split the
exclusion rules out. -/
theorem both_offered : (fire Registry.hooks ctx' none (.signal kx') aI).isSome = true ∧
    (after? (fire Registry.hooks ctx' none (.signal kInj) aI)).isSome = true := by native_decide

end K5bQ9

#print axioms K5bQ9.write_gate_kept
#print axioms K5bQ9.stands_clearInside
#print axioms K5bQ9.outside_of_apart'
#print axioms K5bQ9.reach_b
#print axioms K5bQ9.forced
#print axioms K5bQ9.alone
#print axioms K5bQ9.gate_ρ
#print axioms K5bQ9.refused
#print axioms K5bQ9.square_needs_outside
#print axioms K5bQ9.write_after_fails
#print axioms K5bQ9.both_offered
