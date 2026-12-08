module

public import Kernel.Proofs.Concurrency

/-! # Proofs: the ghost pairing over the closure relation (KD8)

P6's provenance-pairing lemma over the real closure relation (`Proofs.Concurrency.fire`, `Reaches`): the ghost invariant
(`Ghost.Holds`) over a state's live items (`Live`: queued signals and tokens, idle checks, parked arrivals) holds at every
state the closure relation reaches from where it held, whichever enabled unit runs at each step (`holds_reachable`), so
two distinct units enabled together there part at two siblings of one fan-out (`paired_enabled`), a `Concurrent` pair of
its mechanism, and under `Laws.Flow.Apart` what they do meets the diamond's premise (`apart'_enabled`).

The ghost is derived from the derivation (T4e): `holds_reachable` builds each state's lineages from the previous
state's along `Reaches`, with no second step function. What a unit's micro-step queues and removes is a hook body's
fact, so it enters as one obligation per unit kind of `fire` (`GhostSteps`), each that the step is a ghost `Birth`, which
K5b discharges per `Hooks` field from the hooks each kind runs: a signal its `Step.signalWork` hook, a token `begin`'s
dispatch to the element's `arrive*` hook and the completion pipeline (`leave`, `select`, `writeOutputs`, `completed`,
`outflow`), an idle check `completeScope`, `completeCall` or `completeBody`, an offer the join's firing, the finish
`endInstance`. The cover each lineage branch gives an item is K5b's footprint-soundness bound (`Bridge.Sound`) of the
item's run-time effect (`effect`), a parked arrival's being its arrival's, since its join's firing is the offer unit's.
The pairs a fan-out orders never run together (`Unordered`, K5b: signals run before tokens and a batch in breadth
order; a preempting resumption's first visit removes the continuation it orders; the input ranks a contest).

A re-rooted item's partings are given directly (`Ghost.Birth.rerooted`): an idle scope's completion, which no single
lineage covers when Signal throws in two of its regions resume catchers outside it, since each region's branch
account stops below the Scope while each thrower's continuation ascends into its completion.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Paired

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Bridge

/-- A unit of work one closure holds: a queued signal or token by its key, a scope occurrence's idle check, a parked
arrival by its occurrence. -/
inductive Item where
  | signal (key : UnitKey)
  | token (key : UnitKey)
  | idle (scope : ScopeOccurrenceId)
  | parked (occurrence : OccurrenceId)

/-- The items `state` holds. -/
def Live (ctx : Ctx) (state : State) : Item → Prop
  | .signal key => ∃ signal, state.queuedSignals[key]? = some signal
  | .token key => ∃ token, state.queuedTokens[key]? = some token
  | .idle scope => ∃ checked ∈ Step.idleChecks ctx state, checked.id = scope
  | .parked occurrence => ∃ waiting ∈ state.slots.parked, waiting.occurrence = occurrence

/-- The item a unit of the closure relation runs on `state`: none for the instance's completion. -/
def itemOf (state : State) : ClosureUnit → Option Item
  | .signal key => some (.signal key)
  | .token key => some (.token key)
  | .idle scope => some (.idle scope)
  | .offer index => (state.slots.parked[index]?).map fun waiting => .parked waiting.occurrence
  | .finish => none

theorem itemOf_signal (state : State) (key : UnitKey) : itemOf state (.signal key) = some (.signal key) := rfl

theorem itemOf_token (state : State) (key : UnitKey) : itemOf state (.token key) = some (.token key) := rfl

/-- **The item a unit enabled on `state` runs is live there.** -/
theorem live_of_fire {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {state : State}
    {outcome : Except Failure (UnitKey × State)} {item : Item} (fired : fire hooks ctx d unit state = some outcome)
    (named : itemOf state unit = some item) : Live ctx state item := by
  cases unit with
  | offer index =>
    simp only [itemOf, Option.map_eq_some_iff] at named
    obtain ⟨waiting, found, rfl⟩ := named
    exact ⟨waiting, List.mem_of_getElem? found, rfl⟩
  | finish => cases named
  | signal key =>
    cases named
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := Laws.Step.mem_enabledUnits (List.mem_of_find?_eq_some found)
    have names := List.find?_some found
    cases e with
    | signal other next _ =>
      simp only [ClosureUnit.names, beq_iff_eq] at names
      subst names
      exact ⟨next, listed⟩
    | token => simp [ClosureUnit.names] at names
    | idle => simp [ClosureUnit.names] at names
  | token key =>
    cases named
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := Laws.Step.mem_enabledUnits (List.mem_of_find?_eq_some found)
    have names := List.find?_some found
    cases e with
    | token other token =>
      simp only [ClosureUnit.names, beq_iff_eq] at names
      subst names
      exact ⟨token, listed.1⟩
    | signal => simp [ClosureUnit.names] at names
    | idle => simp [ClosureUnit.names] at names
  | idle scope =>
    cases named
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := Laws.Step.mem_enabledUnits (List.mem_of_find?_eq_some found)
    have names := List.find?_some found
    cases e with
    | idle checked =>
      simp only [ClosureUnit.names, beq_iff_eq] at names
      exact ⟨checked, listed, names.symm⟩
    | signal => simp [ClosureUnit.names] at names
    | token => simp [ClosureUnit.names] at names

variable (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop)

/-- A body's finish root or a compensation run's readiness root (`UnitKey.finishUnit?`, `UnitKey.readyUnit?`), where
DC30 keys a signal the closure queues in whichever unit completes the group last. -/
def GroupKey (key : UnitKey) : Prop :=
  (key.path = [] ∧ ((∃ scope element ordinal, key.root = .finish scope element ordinal) ∨
    ∃ scope trigger ordinal, key.root = .ready scope trigger ordinal)) ∨
  (∃ index ordinal rest, key.path = .finish index ordinal :: rest) ∨
    ∃ index ordinal rest, key.path = .ready index ordinal :: rest

/-- What a signal's or a token's birth in a token's drain keeps for the idle gate's cascade (`Idle.GroupDrains`): every
idle check live before it survives it, and it re-roots a signal only at a group key. It constrains `Birth`'s `born` and
`rerooted` of idle checks and `rerooted` of signals, never `keep`: a run may cut a born item's lineage, as one that
leaves a Scope idle does for its idle check, since a split's branch walk stops below the Scope (`Laws.Flow.branchWalk`). -/
structure Keeps {program : Program} (birth : Birth program Item) (live : Item → Prop) : Prop where
  idles : ∀ scope, live (.idle scope) → birth.Survives (.idle scope)
  signals : ∀ key, birth.rerooted (.signal key) → GroupKey key

/-- **The ghost's step obligations, one per unit kind of `fire`** (K5b, per `Hooks` field of the hooks the kind runs):
each committed unit run where the invariant holds is a ghost `Birth` consuming the unit's item; the instance's completion
leaves the invariant holding. A `Birth.Valid`'s `kept` clause is #163's provenance obligation (`Birth.Provenance`), met
by every kind but a closing join's offer by `Birth.provenance_whole`. What the idle gate's cascade reads beyond it, in a
token's drain only, is `Idle.GroupDrains`. -/
structure GhostSteps : Prop where
  signal : ∀ d key state k after (lineage : Item → List (Branch ctx.program) → Prop), state.status = .running →
    fire hooks ctx d (.signal key) state = some (.ok (k, after)) → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ birth : Birth ctx.program Item,
      birth.Valid (Live ctx state) (Live ctx after) (cover state) (cover after) lineage (.signal key)
  token : ∀ d key state k after (lineage : Item → List (Branch ctx.program) → Prop), state.status = .running →
    fire hooks ctx d (.token key) state = some (.ok (k, after)) → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ birth : Birth ctx.program Item,
      birth.Valid (Live ctx state) (Live ctx after) (cover state) (cover after) lineage (.token key)
  idle : ∀ d scope state k after (lineage : Item → List (Branch ctx.program) → Prop), state.status = .running →
    fire hooks ctx d (.idle scope) state = some (.ok (k, after)) → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ birth : Birth ctx.program Item,
      birth.Valid (Live ctx state) (Live ctx after) (cover state) (cover after) lineage (.idle scope)
  offer : ∀ d index state k after waiting (lineage : Item → List (Branch ctx.program) → Prop),
    state.status = .running → fire hooks ctx d (.offer index) state = some (.ok (k, after)) →
    state.slots.parked[index]? = some waiting → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ birth : Birth ctx.program Item,
      birth.Valid (Live ctx state) (Live ctx after) (cover state) (cover after) lineage (.parked waiting.occurrence)
  finish : ∀ d state k after (lineage : Item → List (Branch ctx.program) → Prop), state.status = .running →
    fire hooks ctx d .finish state = some (.ok (k, after)) → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ lineage' : Item → List (Branch ctx.program) → Prop, Holds ctx.program (Live ctx after) (cover after) lineage'

variable {hooks ctx cover}

/-- **One unit of the closure relation carries the ghost invariant**, for every unit kind, from its obligation. -/
theorem fire_holds (steps : GhostSteps hooks ctx cover) {d : Option UnitKey} {unit : ClosureUnit} {state after : State}
    {k : UnitKey} {lineage : Item → List (Branch ctx.program) → Prop} (running : state.status = .running)
    (fired : fire hooks ctx d unit state = some (.ok (k, after)))
    (holds : Holds ctx.program (Live ctx state) (cover state) lineage) :
    ∃ lineage' : Item → List (Branch ctx.program) → Prop, Holds ctx.program (Live ctx after) (cover after) lineage' := by
  cases unit with
  | signal key =>
    obtain ⟨birth, valid⟩ := steps.signal d key state k after lineage running fired holds
    exact ⟨_, valid.carries holds⟩
  | token key =>
    obtain ⟨birth, valid⟩ := steps.token d key state k after lineage running fired holds
    exact ⟨_, valid.carries holds⟩
  | idle scope =>
    obtain ⟨birth, valid⟩ := steps.idle d scope state k after lineage running fired holds
    exact ⟨_, valid.carries holds⟩
  | offer index =>
    cases found : state.slots.parked[index]? with
    | none =>
      dsimp only [fire] at fired
      split at fired
      · rw [found] at fired
        cases fired
      · cases fired
    | some waiting =>
      obtain ⟨birth, valid⟩ := steps.offer d index state k after waiting lineage running fired found holds
      exact ⟨_, valid.carries holds⟩
  | finish => exact steps.finish d state k after lineage running fired holds

/-- **The ghost invariant at every state the closure relation reaches** (KD8's derivation-derived ghost), whichever
enabled unit runs at each step, from where it held. -/
theorem holds_reachable (steps : GhostSteps hooks ctx cover) {d d' : Option UnitKey} {log log' : Step.RunLog}
    {start state : State} (reach : Reaches hooks ctx d log start d' log' state)
    {lineage : Item → List (Branch ctx.program) → Prop}
    (holds : Holds ctx.program (Live ctx start) (cover start) lineage) :
    ∃ lineage' : Item → List (Branch ctx.program) → Prop, Holds ctx.program (Live ctx state) (cover state) lineage' := by
  induction reach generalizing lineage with
  | refl => exact ⟨lineage, holds⟩
  | step running fired _ ih =>
    obtain ⟨lineage', holds'⟩ := fire_holds steps running fired holds
    exact ih holds'

/-- A unit enabled on `state` runs the item `x`. -/
def Enabled (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x : Item) : Prop :=
  ∃ unit outcome, fire hooks ctx d unit state = some outcome ∧ itemOf state unit = some x

theorem live_of_enabled {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {state : State} {x : Item}
    (enabled : Enabled hooks ctx d state x) : Live ctx state x := by
  obtain ⟨_, _, fired, named⟩ := enabled
  exact live_of_fire fired named

/-- Two units enabled together on `state` that run distinct items. -/
def Together (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x y : Item) : Prop :=
  x ≠ y ∧ Enabled hooks ctx d state x ∧ Enabled hooks ctx d state y

/-- The pairs a fan-out orders never run together (K5b): two items enabled together at a state the closure relation
reaches never part at siblings their fan-out orders. -/
def Unordered (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop) (log : Step.RunLog) (start : State) :
    Prop :=
  ∀ d log' state (lineage : Item → List (Branch ctx.program) → Prop) x y lx ly (a b : Branch ctx.program),
    Reaches hooks ctx none log start d log' state → Holds ctx.program (Live ctx state) (cover state) lineage →
    Together hooks ctx d state x y → lineage x lx → lineage y ly → Parts lx ly a b → ¬ a.Ordered b

/-- **P6's provenance-pairing lemma**: two units enabled together at a state the closure relation reaches from where
the ghost invariant held run items that part at two siblings of one fan-out, whose accounts against each other cover
them, a `Concurrent` pair of the fan-out's mechanism, in one orientation. -/
theorem paired_enabled (steps : GhostSteps hooks ctx cover) {log : Step.RunLog} {start : State}
    {lineage : Item → List (Branch ctx.program) → Prop}
    (holds : Holds ctx.program (Live ctx start) (cover start) lineage) (unordered : Unordered hooks ctx cover log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) :
    ∃ a b : Branch ctx.program, (cover state (a.against b) x ∧ cover state (b.against a) y) ∧
      (Concurrent ctx.program a.fan.mechanism (a.against b) (b.against a) ∨
        Concurrent ctx.program a.fan.mechanism (b.against a) (a.against b)) := by
  obtain ⟨lineage', holds'⟩ := holds_reachable steps reach holds
  obtain ⟨parting⟩ :=
    holds'.parted x y (live_of_enabled together.2.1) (live_of_enabled together.2.2) together.1
  exact ⟨parting.a, parting.b, ⟨parting.coverLeft, parting.coverRight⟩, parting.paired
    (unordered d log' state lineage' x y parting.left parting.right parting.a parting.b reach holds' together
      parting.inLeft parting.inRight parting.parts)⟩

/-- The `exposed` half of the `withdraws` bridge for every pair of live items at a state the closure relation reaches
(K5b, from the scope tree's agreement with the IL nesting, `Removal.removes_of_run`): for two items whose lineages part
at siblings `a` and `b` their fan-out leaves unordered, a removal the first makes within a region its account against
`b` withdraws reaches the second's work only at an element the second's account exposes. It is read of live items, not
of units enabled together, since a signal drain runs while the idle check it is held against is live but not enabled
(`idle_drains`); and only of unordered siblings, whose accounts are a `Concurrent` pair, since `FanOut` leaves an
ordered pair's accounts free and `Sound` bounds no account's `exposed`, so an ordered parting exposing nothing would
falsify it where one item removes the other's work: the Error End of a Sub-Process an interrupting Error boundary
catches queues its completion before its raise (`Feature.Propagation.arriveThrow`), and once the completion has run the
Sub-Process's idle check is live beside the raise that removes it. -/
def ExposedPairs (hooks : Hooks) (ctx : Ctx) (bounded : State → Region → (Place → Prop) → Prop)
    (effect : State → Item → Effect) (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state (lineage : Item → List (Branch ctx.program) → Prop) x y lx ly (a b : Branch ctx.program),
    Reaches hooks ctx none log start d log' state →
    Holds ctx.program (Live ctx state) (fun account item => Sound ctx.program (bounded state) account (effect state item))
      lineage →
    x ≠ y → Live ctx state x → Live ctx state y → lineage x lx → lineage y ly → Parts lx ly a b → ¬ a.Ordered b →
    ExposedApart ctx.program (bounded state) (a.against b) (b.against a) (effect state x) (effect state y)

/-- **The diamond's premise for every pair of units enabled together** (KD8): under `Laws.Flow.Apart`, when each
item's cover is K5b's footprint-soundness bound of its run-time effect, read at the state through `bounded`, and the
pair meets `ExposedPairs`, what two units enabled together at a reachable state do meets `Apart'`, through the seven
`Account` bridges. -/
theorem apart'_enabled {bounded : State → Region → (Place → Prop) → Prop} {effect : State → Item → Effect}
    (steps : GhostSteps hooks ctx fun state account item => Sound ctx.program (bounded state) account (effect state item))
    (apart : Apart ctx.program) {log : Step.RunLog} {start : State}
    {lineage : Item → List (Branch ctx.program) → Prop}
    (holds : Holds ctx.program (Live ctx start)
      (fun account item => Sound ctx.program (bounded start) account (effect start item)) lineage)
    (unordered : Unordered hooks ctx
      (fun state account item => Sound ctx.program (bounded state) account (effect state item)) log start)
    (exposed : ExposedPairs hooks ctx bounded effect log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) : Apart' (effect state x) (effect state y) := by
  obtain ⟨lineage', holds'⟩ := holds_reachable steps reach holds
  obtain ⟨parting⟩ :=
    holds'.parted x y (live_of_enabled together.2.1) (live_of_enabled together.2.2) together.1
  have free := unordered d log' state lineage' x y parting.left parting.right parting.a parting.b reach holds' together
    parting.inLeft parting.inRight parting.parts
  have paired := parting.paired free
  have liveX := live_of_enabled together.2.1
  have liveY := live_of_enabled together.2.2
  have forth := exposed d log' state lineage' x y parting.left parting.right parting.a parting.b reach holds' together.1
    liveX liveY parting.inLeft parting.inRight parting.parts free
  have back := exposed d log' state lineage' y x parting.right parting.left parting.b parting.a reach holds'
    (Ne.symm together.1) liveY liveX parting.inRight parting.inLeft parting.parts.symm
    (parting.parts.sibling.unordered free)
  rcases paired with forward | backward
  · exact apart'_of_concurrent apart forward parting.coverLeft parting.coverRight forth back
  · exact (apart'_of_concurrent apart backward parting.coverRight parting.coverLeft back forth).symm

end Kernel.Proofs.Concurrency.Paired
