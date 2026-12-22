import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Proofs.Concurrency.Paired
import Kernel.Proofs.Concurrency.EqualGroups
import Kernel.Proofs.Concurrency.EqualTerminate
import Kernel.Proofs.Concurrency.EqualCatch
import Kernel.Laws.Step.Nested
import Kernel.Laws.Scopes
import Kernel.Proofs.Step

/-! # Spike (K5b Q4 calibration): one co-offered pair's disjoint-square applicability on an admitted witness

The witness `q4w` (`fixtures/`, profile `bpmn-2.0.2`, `orderInvariant`): completing the User Task `A` forks at the
Parallel Gateway `F` into the Sub-Process `SP`, whose start runs into the Terminate End `ST` (a removal inside `SP`), the
Timer catch `C1`, and the compensation throw `CT`, whose run begins `A`'s handler `H` and whose readiness root
(`input/r0.0.t2.t0`, a group key) queues `CT`'s continuation (a queued descendant of a regrouped signal).

The pair: at the state `s3` the closure relation reaches from the closure's start by the split's token, `SP`'s entry and
`SPS`'s begin, the token into `ST` (`k5`) and the token into `C1` (`k3`) are enabled together. For them this file builds,
under the lineage's own ghost rule (`Equal.gathered`), the closure-start invariant (`Paired.StartHolds`), the derived
lineages at `s3`, the pair's parting with its covers (`Bridge.Sound` of each unit's run-time effect against its branch
account), the pair's `Unordered` instance, both `ExposedApart` directions, and from admission's `Apart`
(`AdmissionRegistry.apart_of_admit`) the diamond's premise `Bridge.Apart'` for the two effects.

`native_decide` reads the witness only: the concrete readings of the program and the reached states (`facts`). -/

namespace K5bQ4

open Kernel Kernel.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

def programText : String := include_str "fixtures/q4w.program.json"
def scenarioText : String := include_str "fixtures/q4w.scenario.json"

/-- The last stimulus's closure start as `Step.step` opens a command (`Step.onRunning` before `settleFrom`, as gate 3's
`B8.opening`), with its closure context `Laws.Step.inputCtx … none …`, the context `OpensAttempt` names. -/
def opening : Except String (Ctx × State) := do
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
    let ctx : Ctx := Laws.Step.inputCtx hooks program none last
    let (tag, at?, _, _, transients) := inputHead last
    let cleared : State := { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }
    (do
      let start ← advanceClock at? cleared
      admitHead hooks ctx tag transients
      let s ← microStep hooks ctx (UnitKey.ofRoot .input) (.input tag) none State.root (command hooks ctx data) start
      pure (ctx, s) : Except Failure _).mapError fun _ => "the opening failed"
  | _ => .error "a command expected"

/-! ## The units and elements of the witness -/

/-- The split's token (`A → F`), the input's only birth. -/
def k0 : UnitKey := (UnitKey.ofRoot .input).tokenUnit 0
/-- `F`'s tokens: into `SP`, into `C1`, into `CT`. -/
def k2 : UnitKey := k0.tokenUnit 0
def k3 : UnitKey := k0.tokenUnit 1
def k4 : UnitKey := k0.tokenUnit 2
/-- `SP`'s entry queues the begin of its start `SPS`. -/
def ks : UnitKey := k2.signalUnit 0
/-- `SPS`'s outflow, the token into the Terminate End `ST`. -/
def k5 : UnitKey := ks.tokenUnit 0

def eF : ElementId := ⟨"F"⟩
def eSP : ElementId := ⟨"SP"⟩
def eSPS : ElementId := ⟨"SPS"⟩
def eST : ElementId := ⟨"ST"⟩
def eC1 : ElementId := ⟨"C1"⟩
def f2 : FlowId := ⟨"f2"⟩
def f3 : FlowId := ⟨"f3"⟩
def f4 : FlowId := ⟨"f4"⟩
def f5 : FlowId := ⟨"f5"⟩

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

/-- The closure from its start: the split's token, `SP`'s entry, `SPS`'s begin. -/
def s1 (ctx : Ctx) (start : State) : Option State := after? (fire Registry.hooks ctx none (.token k0) start)
def s2 (ctx : Ctx) (s : State) : Option State := after? (fire Registry.hooks ctx none (.token k2) s)
def s3 (ctx : Ctx) (s : State) : Option State := after? (fire Registry.hooks ctx none (.signal ks) s)

def tokenB (s : State) (k : UnitKey) : Bool := (s.queuedTokens[k]?).isSome
def signalB (s : State) (k : UnitKey) : Bool := (s.queuedSignals[k]?).isSome


def runningB (s : State) : Bool := match s.status with | .running => true | _ => false

theorem running_of {s : State} (b : runningB s = true) : s.status = .running := by
  unfold runningB at b; split at b <;> simp_all

/-! ## The witness, read once by the compiled kernel -/

theorem opened : opening.toOption.isSome = true := by native_decide

/-! The same opening in pieces, each read off once, so that `OpensAttempt` (`Proofs.Concurrency`) names them: the start
stimulus commits `B`, and the command's transition micro-step on `B`, cleared and clocked, leaves `start`. -/

theorem get_ok {ε α : Type} {e : Except ε α} (h : e.toOption.isSome = true) : e = .ok (e.toOption.get h) := by
  cases e with
  | error _ => simp [Except.toOption] at h
  | ok a => rfl

def parsed : Except String (Program × List Input) := do
  let program ← Codec.programFromJson (← Codec.parseStrict programText)
  let stimuli ← Run.stimuliFromJson (← Codec.parseStrict scenarioText)
  pure (program, stimuli.map (·.2.1))

theorem parsedOk : parsed.toOption.isSome = true := by native_decide
def P : Program := (parsed.toOption.get parsedOk).1
def stimulus? : Option (Input × CommandInput) :=
  match (parsed.toOption.get parsedOk).2 with
  | [first, .command data] => some (first, data)
  | _ => none
theorem stimulusOk : stimulus?.isSome = true := by native_decide
def i0 : Input := (stimulus?.get stimulusOk).1
def data : CommandInput := (stimulus?.get stimulusOk).2
abbrev i1 : Input := .command data

theorem bOk : (Step.step Registry.hooks P none i0).toOption.isSome = true := by native_decide
/-- The committed state the start stimulus leaves. -/
def B : State := (Step.step Registry.hooks P none i0).toOption.get bOk

abbrev ctx : Ctx := Laws.Step.inputCtx Registry.hooks P (some B) i1

def clockE : Except Failure State :=
  advanceClock (inputHead i1).2.1 { B with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := B.nextOrder }
theorem clockOk : clockE.toOption.isSome = true := by native_decide
def C : State := clockE.toOption.get clockOk

def startE : Except Failure State :=
  microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead i1).1) none State.root (command Registry.hooks ctx data) C
theorem startOk : startE.toOption.isSome = true := by native_decide
def start : State := startE.toOption.get startOk

theorem bRunning : runningB B = true := by native_decide

theorem ran1 : (s1 ctx start).isSome = true := by native_decide
def a1 : State := (s1 ctx start).get ran1
theorem ran2 : (s2 ctx a1).isSome = true := by native_decide
def a2 : State := (s2 ctx a1).get ran2
theorem ran3 : (s3 ctx a2).isSome = true := by native_decide
def a3 : State := (s3 ctx a2).get ran3

theorem fire1 : ∃ keys, fire Registry.hooks ctx none (.token k0) start = some (.ok (keys, a1)) :=
  fire_of_after (Option.some_get ran1).symm
theorem fire2 : ∃ keys, fire Registry.hooks ctx none (.token k2) a1 = some (.ok (keys, a2)) :=
  fire_of_after (Option.some_get ran2).symm
theorem fire3 : ∃ keys, fire Registry.hooks ctx none (.signal ks) a2 = some (.ok (keys, a3)) :=
  fire_of_after (Option.some_get ran3).symm

/-- **Admission's verdict**: the witness is admitted, under `orderInvariant`. -/
theorem admitted : AdmissionRegistry.admit ctx.program = none := by native_decide
theorem scheduled : ctx.program.options.branchSchedule = .orderInvariant := by
  have b : (match ctx.program.options.branchSchedule with | .orderInvariant => true | _ => false) = true := by native_decide
  split at b <;> simp_all

theorem running0 : start.status = .running := running_of (by native_decide)
theorem running1 : a1.status = .running := running_of (by native_decide)
theorem running2 : a2.status = .running := running_of (by native_decide)

/-- The draining batch after `SPS`'s begin: its own batch. -/
abbrev d3 : Option UnitKey := (ClosureUnit.signal ks).draining

/-- **The pair is enabled together at `a3`**: the token into `ST` and the token into `C1`. -/
theorem enabled5 : (fire Registry.hooks ctx d3 (.token k5) a3).isSome = true := by native_decide
theorem enabled3 : (fire Registry.hooks ctx d3 (.token k3) a3).isSome = true := by native_decide

theorem together : Together Registry.hooks ctx d3 a3 (.token k5) (.token k3) := by
  refine ⟨by simp [k5, k3, ks, k2, k0], ?_, ?_⟩
  · obtain ⟨o, h⟩ := Option.isSome_iff_exists.mp enabled5; exact ⟨_, o, h, rfl⟩
  · obtain ⟨o, h⟩ := Option.isSome_iff_exists.mp enabled3; exact ⟨_, o, h, rfl⟩

/-! ## Which items are active along the run (the derived lineages read nothing else) -/

theorem token_active {s : State} {k : UnitKey} (b : tokenB s k = true) : Active s (.token k) := by
  unfold tokenB at b; exact Option.isSome_iff_exists.mp b
theorem token_inactive {s : State} {k : UnitKey} (b : tokenB s k = false) : ¬ Active s (.token k) := by
  unfold tokenB at b; rintro ⟨t, h⟩; rw [h] at b; cases b
theorem signal_active {s : State} {k : UnitKey} (b : signalB s k = true) : Active s (.signal k) := by
  unfold signalB at b; exact Option.isSome_iff_exists.mp b
theorem signal_inactive {s : State} {k : UnitKey} (b : signalB s k = false) : ¬ Active s (.signal k) := by
  unfold signalB at b; rintro ⟨t, h⟩; rw [h] at b; cases b


/-! ## The split's fan-out (`splitFan`) at `F`, from the program -/

def parallelB (el : Element) : Bool :=
  match el.gateway? with
  | some (_, p) => match p.kind with | .parallel => true | _ => false
  | none => false

/-- No Parallel join has as many incoming flows as `F` has targets, so none closes its block. -/
def noJoinB (program : Program) (n : Nat) : Bool :=
  program.elements.all fun j => match j.gateway? with
    | some (_, p) => match p.kind with | .parallel => p.incoming.length != n | _ => true
    | none => true

def resolvedB (program : Program) (el : Element) : Bool :=
  el.outgoing.all fun id => program.flows.any fun fl => fl.id == id && fl.source == eF

def fB (program : Program) : Bool :=
  match program.element? eF with
  | some el => parallelB el && noJoinB program (el.outgoing.filterMap program.target?).length && resolvedB program el &&
      el.outgoing.contains f2 && el.outgoing.contains f3 && el.outgoing.contains f4
  | none => false

theorem f_facts : ∃ el h p, ctx.program.element? eF = some el ∧ el.gateway? = some (h, p) ∧ p.kind = .parallel ∧
    noJoinB ctx.program (el.outgoing.filterMap ctx.program.target?).length = true ∧ resolvedB ctx.program el = true ∧
    f2 ∈ el.outgoing ∧ f3 ∈ el.outgoing ∧ f4 ∈ el.outgoing := by
  have b : fB ctx.program = true := by native_decide
  unfold fB at b
  split at b
  · rename_i el found
    simp only [Bool.and_eq_true, List.contains_iff_mem] at b
    obtain ⟨⟨⟨⟨⟨par, nj⟩, res⟩, m2⟩, m3⟩, m4⟩ := b
    unfold parallelB at par
    split at par
    · rename_i h p gw
      split at par
      · rename_i kind; exact ⟨el, h, p, found, gw, kind, nj, res, m2, m3, m4⟩
      · cases par
    · cases par
  · cases b

theorem forks : Laws.Flow.Forks ctx.program eF := by
  obtain ⟨el, h, p, found, gw, kind, -⟩ := f_facts
  exact .inr ⟨el, found, .inr ⟨h, p, gw, .inl kind⟩⟩

theorem closes : Laws.Flow.SplitClosing ctx.program eF none := by
  obtain ⟨el, -, -, found, -, -, nj, -⟩ := f_facts
  intro join regions closing
  rcases closing with ⟨el', found', -, depth, at_⟩ | ⟨none_, -⟩
  · rw [found] at found'
    cases found'
    cases depth with
    | zero => exact at_
    | succ depth =>
      obtain ⟨j, h, p, member, -, gw, kind, incoming, -⟩ := at_
      have all := List.all_eq_true.mp nj j member
      simp only [gw, kind, bne_iff_ne, ne_eq] at all
      exact all incoming
  · rw [found] at none_; cases none_

theorem resolved : ∀ id, Laws.Flow.Leaving ctx.program eF id → ∃ flow ∈ ctx.program.flows, flow.id = id ∧ flow.source = eF := by
  obtain ⟨el, -, -, found, -, -, -, res, -⟩ := f_facts
  intro id leaving
  rcases leaving with ⟨el', found', member⟩ | ⟨none_, -⟩
  · rw [found] at found'
    cases found'
    obtain ⟨fl, inFlows, named⟩ := List.any_eq_true.mp (List.all_eq_true.mp res id member)
    simp only [Bool.and_eq_true, beq_iff_eq] at named
    exact ⟨fl, inFlows, named.1, named.2⟩
  · rw [found] at none_; cases none_

/-- The split's fan-out at `F`, with no join closing its block. -/
def fan : FanOut ctx.program := splitFan ctx.program eF none forks closes resolved

theorem leaving {f : FlowId} (member : ∀ el, ctx.program.element? eF = some el → f ∈ el.outgoing) :
    Laws.Flow.Leaving ctx.program eF f := by
  obtain ⟨el, -, -, found, -⟩ := f_facts
  exact .inl ⟨el, found, member el found⟩

theorem leaving2 : Laws.Flow.Leaving ctx.program eF f2 := leaving fun el found => by
  obtain ⟨el', -, -, found', -, -, -, -, m, -⟩ := f_facts; rw [found] at found'; cases found'; exact m
theorem leaving3 : Laws.Flow.Leaving ctx.program eF f3 := leaving fun el found => by
  obtain ⟨el', -, -, found', -, -, -, -, -, m, -⟩ := f_facts; rw [found] at found'; cases found'; exact m
theorem leaving4 : Laws.Flow.Leaving ctx.program eF f4 := leaving fun el found => by
  obtain ⟨el', -, -, found', -, -, -, -, -, -, m⟩ := f_facts; rw [found] at found'; cases found'; exact m

/-- The branches the split's token queued, one fan-out instance named by its unit `k0`. -/
def bSP : Branch ctx.program := { fan := fan, origin := k0, tag := .flow f2, queued := leaving2 }
def bC1 : Branch ctx.program := { fan := fan, origin := k0, tag := .flow f3, queued := leaving3 }
def bCT : Branch ctx.program := { fan := fan, origin := k0, tag := .flow f4, queued := leaving4 }


/-! ## The ghost rule: the lineage's `gathered` rule, each item the split queued on its branch -/

/-- The branch each item a unit queues is: the split's token puts `F`'s three tokens on their branches; every other
unit queues on no new fan-out (`SP`'s entry and `SPS`'s begin extend nothing). -/
def extOf : Option UnitKey → ClosureUnit → State → State → Item → List (Branch ctx.program)
  | _, .token k, _, _, .token y =>
    if k = k0 then (if y = k2 then [bSP] else if y = k3 then [bC1] else if y = k4 then [bCT] else []) else []
  | _, _, _, _, _ => []

def fans : Equal.Fans ctx.program := { ext := extOf, own := fun _ _ _ _ tail => tail = [], goes := fun _ _ _ _ => ⟨[], rfl⟩ }

/-- The closure starts with every lineage empty: its only active item is the input's birth (`start_active`). -/
def base : Rule ctx.program where
  start _ _ l := l = []
  birth _ _ _ _ _ := { born := fun _ => False, keep := fun _ _ => 0, ext := fun _ => [], rerooted := fun _ => False, roots := fun _ _ => False }
  rest _ _ _ g := g

def rule : Rule ctx.program := Equal.gathered fans base

/-- A born item takes its parent's lineages, extended by its branch. -/
theorem born_next {d : Option UnitKey} {unit : ClosureUnit} {s after : State} {g : Lineage ctx.program} {p y : Item}
    (named : itemOf unit = some p) (now : Active after y) (fresh : ¬ Active s y) (ends : ¬ Equal.Ends y) (l : List (Branch ctx.program)) :
    rule.next d unit s after g y l ↔ ∃ lu, g p lu ∧ l = lu ++ extOf d unit s after y := by
  rw [rule, Equal.next_gathered named]
  simp only [Birth.lineage, Equal.gathered, fans, List.take_length]
  constructor
  · rintro (⟨re, -⟩ | ⟨-, -, rest⟩ | ⟨-, born, -⟩)
    · exact absurd ⟨now, .inr ends⟩ re
    · exact rest
    · exact absurd ⟨now, fresh, ends⟩ born
  · intro rest
    exact .inr (.inl ⟨fun re => re ⟨now, .inr ends⟩, ⟨now, fresh, ends⟩, rest⟩)

/-- An item live before and after keeps its lineages. -/
theorem kept_next {d : Option UnitKey} {unit : ClosureUnit} {s after : State} {g : Lineage ctx.program} {p y : Item}
    (named : itemOf unit = some p) (now : Active after y) (was : Active s y) (l : List (Branch ctx.program)) :
    rule.next d unit s after g y l ↔ g y l := by
  rw [rule, Equal.next_gathered named]
  simp only [Birth.lineage, Equal.gathered]
  constructor
  · rintro (⟨re, -⟩ | ⟨-, born, -⟩ | ⟨-, -, kept⟩)
    · exact absurd ⟨now, .inl was⟩ re
    · exact absurd was born.2.1
    · exact kept
  · intro kept
    exact .inr (.inr ⟨fun re => re ⟨now, .inl was⟩, fun born => born.2.1 was, kept⟩)

abbrev g0 : Lineage ctx.program := rule.start start
abbrev g1 : Lineage ctx.program := rule.next none (.token k0) start a1 g0
abbrev g2 : Lineage ctx.program := rule.next (ClosureUnit.token k0).draining (.token k2) a1 a2 g1
abbrev g3 : Lineage ctx.program := rule.next (ClosureUnit.token k2).draining (.signal ks) a2 a3 g2

theorem ks_ungrouped : ¬ Equal.Ends (.signal ks) := by
  simp [Equal.Ends, GroupKey, ks, k2, k0, UnitKey.signalUnit, UnitKey.tokenUnit, UnitKey.push, UnitKey.ofRoot]

theorem lineage_k2 (l : List (Branch ctx.program)) : g1 (.token k2) l ↔ l = [bSP] := by
  dsimp only [g1]
  rw [born_next rfl (token_active (by native_decide)) (token_inactive (by native_decide)) (by simp [Equal.Ends])]
  simp [g0, rule, Equal.gathered, base, extOf, k2, k0, UnitKey.tokenUnit, UnitKey.push]

theorem lineage_k3_1 (l : List (Branch ctx.program)) : g1 (.token k3) l ↔ l = [bC1] := by
  dsimp only [g1]
  rw [born_next rfl (token_active (by native_decide)) (token_inactive (by native_decide)) (by simp [Equal.Ends])]
  simp [g0, rule, Equal.gathered, base, extOf, k3, k2, k0, UnitKey.tokenUnit, UnitKey.push]

theorem lineage_ks (l : List (Branch ctx.program)) : g2 (.signal ks) l ↔ l = [bSP] := by
  dsimp only [g2]
  rw [born_next rfl (signal_active (by native_decide)) (signal_inactive (by native_decide)) ks_ungrouped]
  simp [extOf, lineage_k2]

theorem lineage_k3_2 (l : List (Branch ctx.program)) : g2 (.token k3) l ↔ l = [bC1] := by
  dsimp only [g2]
  rw [kept_next rfl (token_active (by native_decide)) (token_active (by native_decide))]
  exact lineage_k3_1 l

/-- **The derived lineages at `a3`**: the token into `ST` descends from `SP`'s branch, the token into `C1` is on its own. -/
theorem lineage_k5 (l : List (Branch ctx.program)) : g3 (.token k5) l ↔ l = [bSP] := by
  dsimp only [g3]
  rw [born_next rfl (token_active (by native_decide)) (token_inactive (by native_decide)) (by simp [Equal.Ends])]
  simp [extOf, lineage_ks]

theorem lineage_k3 (l : List (Branch ctx.program)) : g3 (.token k3) l ↔ l = [bC1] := by
  dsimp only [g3]
  rw [kept_next rfl (token_active (by native_decide)) (token_active (by native_decide))]
  exact lineage_k3_2 l


/-! ## The units' run-time effects and the covers

A unit's effect is what K5b's footprint-soundness lemmas read off its micro-step, here for the two unit kinds the pair
runs (a token into a Terminate End, `Equal.terminateEffect`; a token into a plain catch, `Equal.catchEffect`), and none
for the rest. The cover of an item by an account is the soundness of its effect against it (`Bridge.Sound`), the cover
`Paired.apart'_enabled` takes. -/

def noEffect : Bridge.Effect :=
  { opens := fun _ => False, uses := fun _ => False, ends := fun _ => False, reads := fun _ => False,
    writes := fun _ => False, removes := fun _ => False, places := fun _ => False }

def effectOf (s : State) : Item → Bridge.Effect
  | .token k => match s.queuedTokens[k]? with
    | some (.flow f σ _) => match ctx.program.target? f with
      | some id => match ctx.program.element? id with
        | some (.event _ p) => match p.role with
          | .throw .terminate => match s.scopeMap[σ]? with
            | some entry => Equal.terminateEffect σ id entry s
            | none => noEffect
          | .catch sub => Equal.catchEffect σ id (armingReads sub.trigger)
          | _ => noEffect
        | _ => noEffect
      | none => noEffect
    | _ => noEffect
  | _ => noEffect

def cover (s : State) (account : Laws.Flow.Account) (item : Item) : Prop :=
  Bridge.Sound ctx.program (Removal.RunRemoves ctx.program s) account (effectOf s item)

/-! ## The closure-start invariant (`StartHolds`) -/

theorem start_active (x : Item) (active : Active start x) : x = .token k0 := by
  have signals : start.queuedSignals.toList = [] := by native_decide
  have tokens : start.queuedTokens.toList.map Prod.fst = [k0] := by native_decide
  have idle : Step.idleChecks start = [] := by native_decide
  cases x with
  | signal k =>
    obtain ⟨sig, queued⟩ := active
    have := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued
    rw [signals] at this; cases this
  | token k =>
    obtain ⟨tok, queued⟩ := active
    have member := List.mem_map_of_mem (f := Prod.fst) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued)
    rw [tokens] at member
    simp only [List.mem_singleton] at member
    rw [member]
  | idle scope =>
    obtain ⟨⟨checked, listed, _⟩, -⟩ := active
    rw [idle] at listed; cases listed
  | parked => exact active.elim

/-- **`StartHolds` at the witness's closure start**: the input's micro-step queued one token, the split's, so every
active item has the empty lineage and no two active items need a parting. -/
theorem started : StartHolds ctx cover rule start where
  holds := {
    rooted := fun _ _ => ⟨[], rfl⟩
    parted := fun x y activeX activeY apart => absurd ((start_active x activeX).trans (start_active y activeY).symm) apart }

/-- **The closure relation reaches `a3` from the start, carrying the derived lineages `g3`.** -/
theorem derived : ∃ log3, Derived Registry.hooks ctx rule none (RunLog.record {} (.ofRoot .input)) start g0 d3 log3 a3 g3 := by
  obtain ⟨keys1, one⟩ := fire1
  obtain ⟨keys2, two⟩ := fire2
  obtain ⟨keys3, three⟩ := fire3
  exact ⟨_, .step running0 one (.step running1 two (.step running2 three (.refl _ _ _ _)))⟩

/-! ## The pair's two units, read off the program and `a3` -/

def tok5B : Bool :=
  match a3.queuedTokens[k5]? with
  | some (.flow f σ _) => f == f5 && σ != State.root &&
      (match a3.scopeMap[σ]? with | some entry => entry.id == σ && entry.element == some eSP | none => false)
  | _ => false

theorem tok5 : ∃ σ src entry, a3.queuedTokens[k5]? = some (.flow f5 σ src) ∧ σ ≠ State.root ∧
    a3.scopeMap[σ]? = some entry ∧ entry.id = σ ∧ entry.element = some eSP := by
  have b : tok5B = true := by native_decide
  unfold tok5B at b
  split at b
  · rename_i f σ src queued
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at b
    obtain ⟨⟨same, apart⟩, rest⟩ := b
    subst same
    split at rest
    · rename_i entry found
      simp only [Bool.and_eq_true, beq_iff_eq] at rest
      exact ⟨σ, src, entry, queued, apart, found, rest.1, rest.2⟩
    · cases rest
  · cases b

def tok3B : Bool :=
  match a3.queuedTokens[k3]? with
  | some (.flow f σ _) => f == f3 && σ == State.root
  | _ => false

theorem tok3 : ∃ src, a3.queuedTokens[k3]? = some (.flow f3 State.root src) := by
  have b : tok3B = true := by native_decide
  unfold tok3B at b
  split at b
  · rename_i f σ src queued
    simp only [Bool.and_eq_true, beq_iff_eq] at b
    obtain ⟨rfl, rfl⟩ := b
    exact ⟨src, queued⟩
  · cases b

def stB : Bool :=
  ctx.program.target? f5 == some eST &&
    match ctx.program.element? eST with
    | some (.event h p) => (match p.role with | .throw .terminate => true | _ => false) && h.parent == some eSP && h.id == eST
    | _ => false

theorem st_el : ∃ h p, ctx.program.target? f5 = some eST ∧ ctx.program.element? eST = some (.event h p) ∧
    p.role = .throw .terminate ∧ h.parent = some eSP ∧ h.id = eST := by
  have b : stB = true := by native_decide
  unfold stB at b
  simp only [Bool.and_eq_true, beq_iff_eq] at b
  obtain ⟨target, b⟩ := b
  split at b
  · rename_i h p found
    simp only [Bool.and_eq_true, beq_iff_eq] at b
    obtain ⟨⟨role, parent⟩, id⟩ := b
    split at role
    · rename_i same; exact ⟨h, p, target, found, same, parent, id⟩
    · cases role
  · cases b

def c1B : Bool :=
  ctx.program.target? f3 == some eC1 &&
    match ctx.program.element? eC1 with
    | some (.event _ p) => match p.role with | .catch _ => true | _ => false
    | _ => false

theorem c1_el : ∃ h p sub, ctx.program.target? f3 = some eC1 ∧ ctx.program.element? eC1 = some (.event h p) ∧
    p.role = .catch sub := by
  have b : c1B = true := by native_decide
  unfold c1B at b
  simp only [Bool.and_eq_true, beq_iff_eq] at b
  obtain ⟨target, b⟩ := b
  split at b
  · rename_i h p found
    split at b
    · rename_i sub same; exact ⟨h, p, sub, target, found, same⟩
    · cases b
  · cases b

def spB : Bool :=
  ctx.program.target? f2 == some eSP &&
    (match ctx.program.element? eSP with | some (.scope h _) => h.id == eSP | _ => false) &&
    (ctx.program.children (some eSP)).any fun el => match el with | .start _ p => p.outgoing.contains f5 | _ => false

theorem sp_el : ∃ h p hs ps, ctx.program.target? f2 = some eSP ∧ ctx.program.element? eSP = some (.scope h p) ∧
    h.id = eSP ∧ Element.start hs ps ∈ ctx.program.children (some eSP) ∧ f5 ∈ ps.outgoing := by
  have b : spB = true := by native_decide
  unfold spB at b
  simp only [Bool.and_eq_true, beq_iff_eq] at b
  obtain ⟨⟨target, b⟩, child⟩ := b
  split at b
  · rename_i h p found
    simp only [beq_iff_eq] at b
    obtain ⟨el, member, starts⟩ := List.any_eq_true.mp child
    split at starts
    · rename_i hs ps
      exact ⟨h, p, hs, ps, target, found, b, member, List.contains_iff_mem.mp starts⟩
    · cases starts
  · cases b

end K5bQ4

namespace K5bQ4

open Kernel Kernel.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

/-! ## Each unit within its branch's account (the covers) -/

/-- The work unit of `F`'s flow `f`: its branch, no join closing the block. -/
abbrev unitOf (f : FlowId) : Laws.Flow.WorkUnit := Laws.Flow.branch ctx.program eF none f

theorem against_sp : bSP.against bC1 = (unitOf f2).account ctx.program := rfl
theorem against_c1 : bC1.against bSP = (unitOf f3).account ctx.program := rfl

/-- `SP`'s start runs through: it awaits no stimulus. -/
theorem sps_runs {hs : Header} {ps : StartPayload} : ¬ Laws.Flow.Stops (unitOf f2).walk (.start hs ps) := by
  rintro ⟨stop, -⟩
  simp only [unitOf, Laws.Flow.branch, Laws.Flow.stoppingAt, Laws.Flow.AwaitsStimulus, Laws.Flow.WaitsGateway,
    Element.activity?, Element.event?, Element.gateway?] at stop
  simp at stop

/-- **The walk of `SP`'s branch reaches `ST`**: it enters `SP`, `SP`'s entry begins its start `SPS`, which goes on to `ST`. -/
theorem walked_st : ∃ h p, ctx.program.element? eST = some (.event h p) ∧ p.role = .throw .terminate ∧
    h.parent = some eSP ∧ h.id = eST ∧ Laws.Flow.Walked ctx.program (unitOf f2) (.enters (.event h p)) [] := by
  obtain ⟨h, p, target, found, role, parent, id⟩ := st_el
  obtain ⟨hp, pp, hs, ps, targetSP, foundSP, idSP, child, out⟩ := sp_el
  refine ⟨h, p, found, role, parent, id, ?_⟩
  have enterSP : Laws.Flow.Walked ctx.program (unitOf f2) (.enters (.scope hp pp)) [] := .start ⟨_, ⟨eSP, targetSP, foundSP⟩, rfl⟩
  have enterSPS : Laws.Flow.Walked ctx.program (unitOf f2) (.enters (.start hs ps)) [] :=
    .enters enterSP (.inl ⟨.child rfl ⟨idSP ▸ child, .inl rfl⟩, rfl⟩)
  exact .enters enterSPS (.inr (.inr ⟨sps_runs, .inl (.blind (.next ⟨f5, .inl out, eST, target, found⟩))⟩))

theorem walked_c1 : ∃ h p sub, ctx.program.element? eC1 = some (.event h p) ∧ p.role = .catch sub ∧
    Laws.Flow.Walked ctx.program (unitOf f3) (.enters (.event h p)) [] := by
  obtain ⟨h, p, sub, target, found, role⟩ := c1_el
  exact ⟨h, p, sub, found, role, .start ⟨_, ⟨eC1, target, found⟩, rfl⟩⟩


theorem effect5 : ∃ σ entry h p, effectOf a3 (.token k5) = Equal.terminateEffect σ eST entry a3 ∧ σ ≠ State.root ∧
    a3.scopeMap[σ]? = some entry ∧ entry.id = σ ∧ entry.element = some eSP ∧
    ctx.program.element? eST = some (.event h p) ∧ p.role = .throw .terminate ∧ h.parent = some eSP ∧ h.id = eST ∧
    Laws.Flow.Walked ctx.program (unitOf f2) (.enters (.event h p)) [] := by
  obtain ⟨σ, src, entry, queued, apart, found, keyed, element⟩ := tok5
  obtain ⟨h, p, found', role, parent, id, walked⟩ := walked_st
  obtain ⟨-, -, target, -⟩ := st_el
  refine ⟨σ, entry, h, p, ?_, apart, found, keyed, element, found', role, parent, id, walked⟩
  simp only [effectOf, queued, target, found', role, found]

theorem effect3 : ∃ h p sub, effectOf a3 (.token k3) = Equal.catchEffect State.root eC1 (armingReads sub.trigger) ∧
    ctx.program.element? eC1 = some (.event h p) ∧ p.role = .catch sub ∧
    Laws.Flow.Walked ctx.program (unitOf f3) (.enters (.event h p)) [] := by
  obtain ⟨src, queued⟩ := tok3
  obtain ⟨h, p, sub, found, role, walked⟩ := walked_c1
  obtain ⟨-, -, -, target, -⟩ := c1_el
  refine ⟨h, p, sub, ?_, found, role, walked⟩
  simp only [effectOf, queued, target, found, role]

/-- **The Terminate End's unit stays within `SP`'s branch account**: it removes what the region of `ST` removes, anchored
at `SP`'s scope occurrence (`Equal.terminate_sound`'s proof, with the one fact of the state it reads, that the scope
occurrence's entry is keyed by its id, read off `a3` instead of `WellFormed`). -/
theorem sound5 : cover a3 (bSP.against bC1) (.token k5) := by
  obtain ⟨σ, entry, h, p, same, -, found, keyed, element, foundST, role, parent, -, walked⟩ := effect5
  obtain ⟨hp, pp, -, -, -, foundSP, -⟩ := sp_el
  have anchors : Removal.Anchors ctx.program (Equal.terminated h) entry :=
    .root (root := eSP) (element := .scope hp pp) parent element foundSP fun _ => rfl
  unfold cover
  rw [same, against_sp]
  exact {
    reads := fun _ read => read.elim
    writes := fun _ written => written.elim
    opens := fun _ opened => opened.elim
    uses := fun _ used => used.elim
    ends := fun _ ended => ended.elim
    withdraws := fun removed removes => by
      cases removes
      refine ⟨Equal.terminated h, ⟨_, _, walked, .inl ⟨.inr ⟨.terminate, ⟨h, p, Laws.IL.event?_event h p,
        by simp only [EventPayload.throw?, role]⟩, by simp only [throwView]⟩, by rw [Laws.IL.header_event]; rfl⟩⟩,
        .inr fun place reached => .inr ⟨entry, ?_⟩⟩
      exact ⟨by rw [Laws.State.scopes_eq]; exact Laws.State.mem_scopeList.mpr ⟨_, found⟩, anchors, keyed ▸ reached.1,
        fun same => absurd same reached.2⟩ }

/-- **The catch's unit stays within `C1`'s branch account** (`Equal.catch_sound`). -/
theorem sound3 : cover a3 (bC1.against bSP) (.token k3) := by
  obtain ⟨h, p, sub, same, found, role, walked⟩ := effect3
  unfold cover
  rw [same, against_c1]
  exact Equal.catch_sound role walked (Laws.IL.element?_header found) State.root

/-! ## The pair's parting, its `Unordered` instance, its exposure and the diamond's premise -/

theorem sibling : bSP.Sibling bC1 := ⟨rfl, rfl, by simp [bSP, bC1, f2, f3]⟩

/-- **The pair parts at `F`'s two branches** under the derived lineages at `a3`, each covered by its branch's account. -/
def parting : Parting ctx.program (cover a3) g3 (.token k5) (.token k3) where
  left := [bSP]
  right := [bC1]
  a := bSP
  b := bC1
  inLeft := (lineage_k5 _).mpr rfl
  inRight := (lineage_k3 _).mpr rfl
  parts := ⟨sibling, [], ⟨[], rfl⟩, [], rfl⟩
  coverLeft := sound5
  coverRight := sound3

/-- **`Unordered` at the pair**: whatever lineages the derivation gives the two items, where they part their fan-out
orders nothing (a split orders no pair). -/
theorem unordered_pair : ∀ lx ly (a b : Branch ctx.program), Together Registry.hooks ctx d3 a3 (.token k5) (.token k3) →
    g3 (.token k5) lx → g3 (.token k3) ly → Parts lx ly a b → ¬ a.Ordered b := by
  intro lx ly a b _ inX _ parts
  rw [lineage_k5] at inX
  subst inX
  obtain ⟨-, common, ⟨rest, split⟩, -⟩ := parts
  have member : a ∈ [bSP] := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
  rw [List.mem_singleton] at member
  subst member
  simp [Branch.Ordered, bSP, fan, splitFan]

/-- **The Terminate End's removal reaches no place of the catch's work**: it removes within `SP`'s scope occurrence,
and the catch lies at the root, which lies within no other scope occurrence. -/
theorem exposed5 : Bridge.ExposedApart ctx.program (Removal.RunRemoves ctx.program a3) (bSP.against bC1) (bC1.against bSP)
    (effectOf a3 (.token k5)) (effectOf a3 (.token k3)) := by
  intro region removed place _ removes _ lies reached
  obtain ⟨σ, entry, h, p, same, apart, -⟩ := effect5
  obtain ⟨h', p', sub, same', -⟩ := effect3
  rw [same] at removes
  rw [same'] at lies
  cases removes
  cases lies
  have rooted := Laws.State.Within.parentless (fun _ _ named => by simp [ScopeOccurrence.parent, named]; rfl) reached.1
  exact absurd rooted.symm apart

/-- The catch removes nothing. -/
theorem exposed3 : Bridge.ExposedApart ctx.program (Removal.RunRemoves ctx.program a3) (bC1.against bSP) (bSP.against bC1)
    (effectOf a3 (.token k3)) (effectOf a3 (.token k5)) := by
  intro _ removed _ _ removes
  obtain ⟨h, p, sub, same, -⟩ := effect3
  rw [same] at removes
  exact removes.elim

theorem headed : Laws.Admission.Flow.ScopesHeaded ctx.program := by
  intro element _ header payload isScope
  cases element <;> simp [Element.scope?] at isScope
  obtain ⟨rfl, rfl⟩ := isScope
  rfl

/-- Admission's order-invariance premise for the witness. -/
theorem apart : Laws.Flow.Apart ctx.program :=
  Laws.AdmissionRegistry.apart_of_admit admitted (Laws.AdmissionRegistry.grounded_of_admit admitted headed) scheduled

/-- **The diamond's premise for the pair** (Q4's claim at one co-offered pair): admission's `Apart`, through the
`Concurrent` pair the ghost's parting names, the two units' soundness against their branch accounts and both exposure
directions, gives `Apart'` of the two units' run-time effects at `a3`. -/
theorem apart'_pair : Bridge.Apart' (effectOf a3 (.token k5)) (effectOf a3 (.token k3)) := by
  rcases parting.paired (unordered_pair _ _ _ _ together parting.inLeft parting.inRight parting.parts) with c | c
  · exact Bridge.apart'_of_concurrent apart c parting.coverLeft parting.coverRight exposed5 exposed3
  · exact (Bridge.apart'_of_concurrent apart c parting.coverRight parting.coverLeft exposed3 exposed5).symm


/-! ## Negative controls

Each must fail where the evidence holds, through the very predicates the evidence uses:
- `control_ordered`: the same `Unordered` premise at the same reachable pair is false for a rule that parts the pair at an
  ordered fan-out (`Paired.degenerate`), so `unordered_pair` reads the split's derived lineages, not a vacuous form;
- `control_reaches`: the Terminate End's removal is not empty: it reaches every place inside `SP`'s scope occurrence
  but `SP`'s own, so a partner placed inside `SP` (`SPS`) would falsify the step of `exposed5` that the catch's
  placement at the root discharges;
- `control_apart`: the pair is not enabled together at `a1`, before `SP`'s entry queued the token into `ST`. -/

theorem control_ordered :
    ¬ Unordered Registry.hooks ctx (degenerate ctx.program) (RunLog.record {} (.ofRoot .input)) start := by
  intro unordered
  obtain ⟨_, chain⟩ := derived
  exact degenerate_refutes unordered chain.reaches together

theorem control_reaches : ∃ σ, σ ≠ State.root ∧ ∃ removed, (effectOf a3 (.token k5)).removes removed ∧
    removed (⟨σ, eSPS⟩ : Bridge.Place) ∧ ¬ removed (⟨State.root, eC1⟩ : Bridge.Place) := by
  obtain ⟨σ, entry, -, -, same, apart, -, -, element, -⟩ := effect5
  refine ⟨σ, apart, fun place => Laws.State.Within a3 place.scope σ ∧ entry.element ≠ some place.element,
    by rw [same]; rfl, ⟨.refl σ, by rw [element]; simp [eSP, eSPS]⟩, fun ⟨within, _⟩ => ?_⟩
  exact apart (Laws.State.Within.parentless (fun _ _ named => by simp [ScopeOccurrence.parent, named]; rfl) within).symm

theorem control_apart : ¬ Together Registry.hooks ctx none a1 (.token k5) (.token k3) := by
  have none_ : fire Registry.hooks ctx none (.token k5) a1 = none := by
    have b : (fire Registry.hooks ctx none (.token k5) a1).isNone = true := by native_decide
    exact Option.isNone_iff_eq_none.mp b
  rintro ⟨-, ⟨unit, outcome, fired, named⟩, -⟩
  cases unit <;> simp [itemOf] at named
  subst named
  rw [none_] at fired; cases fired

end K5bQ4

namespace K5bQ4

open Kernel Kernel.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

/-! ## `NestedInv` at `a3`

`WellFormed` from the registered state-invariant lane: `Concurrency.opensAttempt_settles` at the command's opening
(`OpensAttempt`, its committed-state disjunct, from the pieces read above), then `Kernel.Proofs.Step.reaches_wellFormed` along
the three `fire` steps. `Nests` by a decidable restatement (`NestsCheck.nestsB`) that implies it (`NestsCheck.nests_of`),
evaluated on `a3`. -/

theorem opens : Kernel.Proofs.Concurrency.OpensAttempt Registry.hooks P i1 start :=
  .inr ⟨B, i1, command Registry.hooks ctx data, C, .start (get_ok bOk), running_of bRunning, .inl ⟨data, rfl⟩,
    get_ok clockOk, get_ok startOk⟩

theorem formed_start : Kernel.Laws.State.WellFormed P start ∧ Kernel.Laws.Step.Between start :=
  have contract := Kernel.Proofs.Step.registered_contract Kernel.Proofs.Step.registeredOps_wellFormed Kernel.Proofs.State.stateFacts
  (Kernel.Proofs.Concurrency.opensAttempt_settles contract Kernel.Proofs.Step.phases.toClosurePhases Kernel.Proofs.State.stateFacts
    (Laws.Step.complete_keeps contract Kernel.Proofs.Step.bodyPhases Kernel.Proofs.Step.pipelinePhases Kernel.Proofs.State.stateFacts)
    Kernel.Proofs.Step.registered_framing (fun _ run => Kernel.Proofs.Step.committed_atRest run)
    (fun _ _ _ => ⟨Kernel.Proofs.Step.initial_wellFormed _ _ _ _, (Kernel.Proofs.State.initial_between _ _ _).1⟩) opens).1

theorem formed_a3 : Kernel.Laws.State.WellFormed ctx.program a3 := by
  obtain ⟨_, chain⟩ := derived
  have formed : Kernel.Laws.State.WellFormed ctx.program start := by rw [Laws.Step.inputCtx_program]; exact formed_start.1
  exact (Kernel.Proofs.Step.reaches_wellFormed chain.reaches formed formed_start.2).1

end K5bQ4

namespace K5bQ4.NestsCheck

open Kernel Kernel.Laws.State

def rootProcB (program : Program) (id : ElementId) : Bool :=
  match placeHeader? program id with
  | some header => (program.processOf header).isNone
  | none => true

def liesB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  (holder.element.isNone && (ilParent program id).isNone && rootProcB program id) ||
  (holder.element.isNone && (program.children none).any (·.header.id == id)) ||
  (match holder.element with | some x => ilParent program id == some x | none => false) ||
  holder.element == some id

theorem lies_of {program : Program} {holder : ScopeOccurrence} {id : ElementId} (b : liesB program holder id = true) :
    LiesIn program holder id := by
  unfold liesB at b
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true, beq_iff_eq] at b
  rcases b with ((⟨⟨none_, parent⟩, process⟩ | ⟨none_, el, member, named⟩) | inside) | self
  · refine .root none_ parent fun header found => ?_
    unfold rootProcB at process
    rw [found] at process
    exact Option.isNone_iff_eq_none.mp process
  · exact .top none_ ⟨el, member, named⟩
  · split at inside
    · rename_i x held; exact .inside held (by simpa using inside)
    · cases inside
  · exact .self self

def placedB (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Bool :=
  liesB program holder id || match ilParent program id with
    | some sub => liesB program holder sub
    | none => false

theorem placed_of {program : Program} {holder : ScopeOccurrence} {id : ElementId} (b : placedB program holder id = true) :
    PlacedIn program holder id := by
  unfold placedB at b
  rcases Bool.or_eq_true_iff.mp b with lies | below
  · exact .lies (lies_of lies)
  · split at below
    · rename_i sub up; exact .below up (lies_of below)
    · cases below

def placedAtB (program : Program) (s : State) (scope : ScopeOccurrenceId) (id : ElementId) : Bool :=
  s.scopes.all fun holder => holder.id != scope || placedB program holder id

theorem placedAt_of {program : Program} {s : State} {scope : ScopeOccurrenceId} {id : ElementId}
    (b : placedAtB program s scope id = true) : PlacedAt program s scope id := fun holder held named => by
  have one := List.all_eq_true.mp b holder held
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
  exact placed_of (one.resolve_left (fun ne => ne named))

def beginB (program : Program) (s : State) (request : BeginRequest) : Bool :=
  placedAtB program s request.scope request.element &&
    s.occurrences.all fun o => request.reserved != some o.id || o.element == request.element

theorem begin_of {program : Program} {s : State} {request : BeginRequest} (b : beginB program s request = true) :
    BeginPlaced program s request := by
  unfold beginB at b
  simp only [Bool.and_eq_true] at b
  refine ⟨placedAt_of b.1, fun o member named => ?_⟩
  have one := List.all_eq_true.mp b.2 o member
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at one
  exact one.resolve_left (fun ne => ne named)

def nestsB (program : Program) (s : State) : Bool :=
  (s.scopes.all fun child => s.scopes.all fun holder => child.parent != some holder.id ||
    match child.element with
    | some id => (program.element? id).isSome && placedB program holder id
    | none => false) &&
  (s.scopes.all fun holder => holder.id != State.root || holder.element.isNone) &&
  (s.occurrences.all fun o => placedAtB program s o.scope o.element) &&
  ((allQueuedTokens s).all fun token => match token with
    | .flow flow scope _ => match program.target? flow with
      | some target => placedAtB program s scope target
      | none => true
    | .begin request => beginB program s request
    | _ => true) &&
  ((allSignals s).all fun signal => match signal with
    | .begin request => beginB program s request
    | .occur element scope _ _ _ _ => placedAtB program s scope element
    | _ => true)

theorem nests_of {program : Program} {s : State} (b : nestsB program s = true) : Nests program s := by
  unfold nestsB at b
  simp only [Bool.and_eq_true] at b
  obtain ⟨⟨⟨⟨key, root⟩, occurrences⟩, tokens⟩, signals⟩ := b
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder held named => ?_, fun o member => ?_,
    fun flow scope source member target found => ?_, fun request queued => ?_,
    fun element scope leave writes rule offers member => ?_⟩⟩
  · have one := List.all_eq_true.mp (List.all_eq_true.mp key child inside) holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at one
    have rest := one.resolve_left (fun ne => ne linked)
    split at rest
    · rename_i id named
      simp only [Bool.and_eq_true] at rest
      exact .intro named rest.1 (placed_of rest.2)
    · cases rest
  · have one := List.all_eq_true.mp root holder held
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at one
    exact one.resolve_left (fun ne => ne named)
  · exact placedAt_of (List.all_eq_true.mp occurrences o member)
  · have one := List.all_eq_true.mp tokens _ member
    simp only [found] at one
    exact placedAt_of one
  · rcases queued with signalled | token
    · have one := List.all_eq_true.mp signals _ signalled
      exact begin_of one
    · have one := List.all_eq_true.mp tokens _ token
      exact begin_of one
  · exact placedAt_of (List.all_eq_true.mp signals _ member)

end K5bQ4.NestsCheck

namespace K5bQ4

open Kernel

theorem nests_a3 : Laws.State.Nests ctx.program a3 :=
  NestsCheck.nests_of (by native_decide)

/-- **`NestedInv` holds at the reachable state `a3`.** -/
theorem nestedInv_a3 : Laws.Step.NestedInv ctx.program a3 := ⟨formed_a3, nests_a3⟩

end K5bQ4

namespace K5bQ4


open Kernel Kernel.Laws.State

/-! ## The `ScopesOps.begin` gap at the witness (step 2's finding)

`Laws.Scopes.ScopesOps.begin`'s premises hold at `a3` for a begin of `E2` (the target of `SP`'s outflow `f6`) in `SP`'s
scope occurrence: `Laws.Flow.BeginAnchored` anchors it at `SP` by the flow `SP` lists. Yet `E2`'s work does not lie
there (`BeginPlaced` fails), so `Nests` after that begin fails: the record for `NestedInv` is false at a reachable state
where `NestedInv` holds, and its `begin` premise must change, not only be filled. -/

def eE2 : ElementId := ⟨"E2"⟩
def f6 : FlowId := ⟨"f6"⟩

def spEntryB : Bool :=
  match a3.queuedTokens[k5]? with
  | some (.flow _ σ _) => match a3.scopeMap[σ]? with
    | some entry => entry.id == σ && entry.element == some eSP && entry.calledInstance.isNone
    | none => false
  | _ => false

theorem sp_entry : ∃ (σ : ScopeOccurrenceId) (entry : ScopeOccurrence), a3.scopeMap[σ]? = some entry ∧ entry.id = σ ∧ entry.element = some eSP ∧
    entry.calledInstance = none := by
  have b : spEntryB = true := by native_decide
  unfold spEntryB at b
  split at b
  · rename_i f σ src _
    split at b
    · rename_i entry found
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at b
      exact ⟨σ, entry, found, b.1.1, b.1.2, b.2⟩
    · cases b
  · cases b

def flowB : Bool :=
  ctx.program.target? f6 == some eE2 && (ilParent ctx.program eE2).isNone &&
    match ctx.program.element? eSP with
    | some element => element.outgoing.contains f6
    | none => false

theorem flow_facts : ctx.program.target? f6 = some eE2 ∧ ilParent ctx.program eE2 = none ∧
    Laws.Flow.Lists ctx.program eSP f6 := by
  have b : flowB = true := by native_decide
  unfold flowB at b
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at b
  obtain ⟨⟨target, parent⟩, listed⟩ := b
  refine ⟨target, parent, ?_⟩
  split at listed
  · rename_i element found
    exact .inl ⟨element, found, .inl (List.contains_iff_mem.mp listed)⟩
  · cases listed

theorem begin_gap (inv : State → Prop) : ∃ request : BeginRequest,
    request.scope ∈ scopeIds a3 ∧ request.inner = none ∧ request.continuation = .flow ∧
    (∀ id, request.reserved = some id → ∃ entry ∈ a3.scopes, entry.id = request.scope ∧ entry.occurrence.isSome) ∧
    (names request).Nodup ∧ (∀ id ∈ names request, Beginnable a3 request.scope id ∧ Unclaimed a3 id) ∧
    Laws.Flow.BeginAnchored inv ctx.program a3 request ∧ ¬ BeginPlaced ctx.program a3 request := by
  obtain ⟨σ, entry, found, keyed, element, uncalled⟩ := sp_entry
  obtain ⟨target, parent, listed⟩ := flow_facts
  have member : entry ∈ a3.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  refine ⟨{ element := eE2, scope := σ }, List.mem_map.mpr ⟨entry, member, keyed⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ none_; cases none_
  · simp [names]
  · intro _ inside; simp [names] at inside
  · exact ⟨⟨eSP, .inr (.inr (.inr (.inr (.inl ⟨f6, listed, target⟩)))),
      .inl (.inr (.inl ⟨entry, member, element, .inr ⟨keyed, uncalled⟩⟩))⟩,
      fun _ _ none_ => (by cases none_), fun _ none_ => (by cases none_)⟩
  rintro ⟨placed, -⟩
  rcases placed entry member keyed with lies | ⟨below, _⟩
  · cases lies with
    | root none_ => rw [element] at none_; cases none_
    | top none_ => rw [element] at none_; cases none_
    | inside held up => rw [element] at held; cases held; rw [parent] at up; cases up
    | self held => rw [element] at held; simp [eSP, eE2] at held
    | called isCalled => rw [uncalled] at isCalled; cases isCalled
  · rw [parent] at below; cases below

/-- **`ScopesOps` for `NestedInv` is false wherever `NestedInv` holds at `a3`**: its `begin` field would place `E2`'s
begin in `SP`'s scope occurrence. -/
theorem scopesOps_nested_false (holds : Laws.Step.NestedInv ctx.program a3) :
    ¬ Laws.Scopes.ScopesOps ctx.program (Laws.Step.NestedInv ctx.program) := by
  intro ops
  obtain ⟨request, stands, inner, flow, owned, nodup, admitted, anchored, unplaced⟩ := begin_gap (Laws.Step.NestedInv ctx.program)
  have after := ops.begin a3 request holds stands inner flow owned nodup admitted anchored
  have queued : Queued (a3.signal (.begin request)) request := by
    left; rw [signal_eq]; simp [allSignals]
  exact unplaced ((after.2.2.queued request queued).shrink (fun _ inside => by rw [signal_eq]; exact inside)
    fun _ inside => by rw [signal_eq]; exact inside)

/-- **No `ScopesOps` for `NestedInv` exists for the witness's program**, unconditionally. -/
theorem scopesOps_nested_none : ¬ Laws.Scopes.ScopesOps ctx.program (Laws.Step.NestedInv ctx.program) :=
  scopesOps_nested_false nestedInv_a3

end K5bQ4

#print axioms K5bQ4.started
#print axioms K5bQ4.apart'_pair
#print axioms K5bQ4.unordered_pair
#print axioms K5bQ4.exposed5
#print axioms K5bQ4.control_ordered
#print axioms K5bQ4.control_reaches
#print axioms K5bQ4.control_apart
#print axioms K5bQ4.scopesOps_nested_false
#print axioms K5bQ4.nestedInv_a3
#print axioms K5bQ4.scopesOps_nested_none
