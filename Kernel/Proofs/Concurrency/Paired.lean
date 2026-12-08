module

public import Kernel.Proofs.Concurrency
public import Kernel.Proofs.Concurrency.Fans

/-! # Proofs: the ghost pairing over the closure relation (KD8)

P6's provenance-pairing lemma over the real closure relation (`Proofs.Concurrency.fire`, `Reaches`), L0's part: the
ghost invariant (`Ghost.Holds`) over a state's active items (`Active`: queued signals and tokens, idle checks) holds at
every state the closure relation reaches from the closure's start (`StartHolds`, `holds_derived`), so two distinct active
units enabled together there part at two siblings of one fan-out (`paired_enabled`), a `Concurrent` pair of its
mechanism, and under `Laws.Flow.Apart` what they do meets the diamond's premise (`apart'_enabled`).

The ghost is per closure (review F5): a committed state holds no active item, so the start's are the input micro-step's
births, and a parked arrival, which persists across commits, carries no lineage the invariant reads. It is enabled only
once nothing active is live (`quiet_of_offer`), so it never runs beside an active item (`not_together_mixed`), and its
offer is a birth from the arrival alone at the rule's root for it (`Rule.rooted`). Two parked arrivals offered together
are L1's re-offer argument's, paired over the derived ghost too (`ParkedRejoin`, `paired_offered`), with no lineage
carried across commits: a ready Parallel join holds an arrival parked in the closure, and the re-offer fan-out pairs an
Inclusive join.

The ghost is the derivation's own (KD8, T4e), with no second step function: K5b fixes one `Rule` per closure, the
lineages at its start and the ghost `Birth` each committed unit run is, and `Derived` is the closure relation carrying
the lineages the rule derives along it (`derived_of_reaches`). Every ghost premise (`Steps`, `Unordered`,
`ExposedPairs`, `Idle.GroupDrains`) quantifies over derivations and reads only the derived lineages, never a lineage of
its own: a premise over every lineage satisfying `Holds` is false wherever two units run together, since a fan-out
ordering every pair parts any two items (review F1; `degenerate_refutes` is that lineage as a rule, which refutes only
itself, and `unordered_of_free` shows `Unordered` satisfiable). A rule is a proof device: whichever rule meets the
premises, an unordered parting is a `Concurrent` pair of real accounts (`Ghost.FanOut.pairs`).

What a unit's micro-step queues and removes is a hook body's fact, so the rule's births enter as one obligation
(`Steps`) that K5b discharges per unit kind of `fire` and per `Hooks` field from the hooks each kind runs: a signal its
`Step.signalWork` hook, a token `begin`'s dispatch to the element's `arrive*` hook and the completion pipeline (`leave`,
`select`, `writeOutputs`, `completed`, `outflow`), an idle check `completeScope`, `completeCall` or `completeBody`, an
offer the join's firing, the finish `endInstance`. The cover each lineage branch gives an item is K5b's
footprint-soundness bound (`Bridge.Sound`) of the item's run-time effect (`effect`), a parked arrival's being its
arrival's, since its join's firing is the offer unit's. The pairs a fan-out orders never run together (`Unordered`, K5b:
signals run before tokens and a batch in breadth order; a preempting resumption's first visit removes the continuation
it orders; the input ranks a contest).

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

/-- The items the ghost tracks: every live item but a parked arrival, which is enabled only once nothing active is live
(`quiet_of_offer`), so it never runs beside one (`not_together_mixed`) and enters the ghost only when offered, at its
root (`Rule.root`). -/
def Active (ctx : Ctx) (state : State) : Item → Prop
  | .parked _ => False
  | x => Live ctx state x

/-- A ghost: the lineages of each item. -/
abbrev Lineage (program : Program) := Item → List (Branch program) → Prop

/-- **K5b's one ghost choice for a closure**: the lineages at its start, the ghost `Birth` each committed unit run with
an item is (from the draining batch, the unit, the states before and after, and the lineages before), the root lineage
an offered parked arrival enters the ghost with, and the lineages the instance's completion leaves. Fixed once, so every
premise reads the same derived ghost. -/
structure Rule (program : Program) where
  start : State → Lineage program
  birth : Option UnitKey → ClosureUnit → State → State → Lineage program → Birth program Item
  root : State → OccurrenceId → List (Branch program)
  finish : State → State → Lineage program → Lineage program

/-- The ghost an offer consumes from: the offered arrival alone, at its root. -/
def Rule.rooted {program : Program} (rule : Rule program) (state : State) (occurrence : OccurrenceId) :
    Lineage program :=
  fun x l => x = .parked occurrence ∧ l = rule.root state occurrence

/-- The lineages after a unit run on the item it consumes: an offered arrival's birth from its root, another item's
birth from the lineages before, the completion's lineages when it consumes none. -/
def Rule.after {program : Program} (rule : Rule program) (d : Option UnitKey) (unit : ClosureUnit) (state after : State)
    (g : Lineage program) : Option Item → Lineage program
  | some (.parked occurrence) =>
    (rule.birth d unit state after (rule.rooted state occurrence)).lineage (rule.rooted state occurrence)
      (.parked occurrence)
  | some parent => (rule.birth d unit state after g).lineage g parent
  | none => rule.finish state after g

/-- The lineages after a unit run. -/
def Rule.next {program : Program} (rule : Rule program) (d : Option UnitKey) (unit : ClosureUnit) (state after : State)
    (g : Lineage program) : Lineage program :=
  rule.after d unit state after g (itemOf state unit)

/-- **The closure relation carrying the ghost the rule derives along it**: `Reaches` with the lineages `Rule.next`
gives each state. -/
inductive Derived (hooks : Hooks) (ctx : Ctx) (rule : Rule ctx.program) :
    Option UnitKey → Step.RunLog → State → Lineage ctx.program → Option UnitKey → Step.RunLog → State →
      Lineage ctx.program → Prop where
  | refl (draining : Option UnitKey) (log : Step.RunLog) (state : State) (g : Lineage ctx.program) :
      Derived hooks ctx rule draining log state g draining log state g
  | step {draining draining' : Option UnitKey} {log log' : Step.RunLog} {unit : ClosureUnit} {key : UnitKey}
      {state middle after : State} {g g' : Lineage ctx.program} :
      state.status = .running → fire hooks ctx draining unit state = some (.ok (key, middle)) →
      Derived hooks ctx rule unit.draining (log.record key) middle (rule.next draining unit state middle g) draining'
        log' after g' →
      Derived hooks ctx rule draining log state g draining' log' after g'

variable {hooks : Hooks} {ctx : Ctx} {rule : Rule ctx.program}

theorem Derived.reaches {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' : State} {g g' : Lineage ctx.program}
    (derived : Derived hooks ctx rule d log s g d' log' s' g') : Reaches hooks ctx d log s d' log' s' := by
  induction derived with
  | refl => exact .refl _ _ _
  | step running fired _ ih => exact .step running fired ih

/-- **Every run of the closure relation carries the derived ghost**: the lineages are a function of the run. -/
theorem derived_of_reaches {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' : State}
    (reach : Reaches hooks ctx d log s d' log' s') (g : Lineage ctx.program) :
    ∃ g', Derived hooks ctx rule d log s g d' log' s' g' := by
  induction reach generalizing g with
  | refl => exact ⟨g, .refl _ _ _ _⟩
  | step running fired _ ih =>
    obtain ⟨g', rest⟩ := ih (rule.next _ _ _ _ g)
    exact ⟨g', .step running fired rest⟩

/-- A derivation extended by one more unit run. -/
theorem Derived.snoc {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' after : State} {g g' : Lineage ctx.program}
    {unit : ClosureUnit} {key : UnitKey} (derived : Derived hooks ctx rule d log s g d' log' s' g')
    (running : s'.status = .running) (fired : fire hooks ctx d' unit s' = some (.ok (key, after))) :
    Derived hooks ctx rule d log s g unit.draining (log'.record key) after (rule.next d' unit s' after g') := by
  induction derived with
  | refl => exact .step running fired (.refl _ _ _ _)
  | step running' fired' _ ih => exact .step running' fired' (ih running fired)

/-- **The ghost at a closure's start** (K5b, per input kind; review F5): where an attempted input's closure begins
(`OpensAttempt`), the active items part under the rule's start lineages. A committed state queues no token or signal
(`Laws.State.Committed`) and holds no enabled idle check, since its closure stopped, so the active items at the start are
the input micro-step's births alone, and nothing is carried across commits: a parked arrival, which persists, carries no
lineage (`Active`), and compaction renames no lineage. -/
structure StartHolds (ctx : Ctx) (cover : State → Account → Item → Prop) (rule : Rule ctx.program) (start : State) :
    Prop where
  holds : Holds ctx.program (Active ctx start) (cover start) (rule.start start)

/-- **The ghost's step obligations, over the derived ghost** (K5b, per unit kind of `fire` and per `Hooks` field of the
hooks the kind runs): at every state derived from the closure's start, each committed unit run on an active item is the
rule's birth, valid from the derived lineages; an offer, which runs only once nothing active is live
(`quiet_of_offer`), is the rule's birth from the offered arrival alone at its root; a run with no item, the instance's
completion, leaves the invariant holding under the rule's completion lineages. A `Birth.Valid`'s `kept` clause is #163's
provenance obligation (`Birth.Provenance`), met by every kind but an offer by `Birth.provenance_whole`, and by an offer
vacuously: nothing active is live beside it (`quiet_of_offer`), so every active item after it is born or re-rooted. L0's
safety of the shapes #163 widens is that quiescence; the obligation's parked half, an arrival of the closed block left
parked once its join fires, is L1's, paired with a join offered beside it only through `ParkedRejoin`. What the idle gate's
cascade reads beyond it, in a token's drain only, is `Idle.GroupDrains`. -/
structure Steps (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop) (rule : Rule ctx.program)
    (log : Step.RunLog) (start : State) : Prop where
  births : ∀ d log' state g unit k after parent,
    Derived hooks ctx rule none log start (rule.start start) d log' state g → state.status = .running →
    fire hooks ctx d unit state = some (.ok (k, after)) → itemOf state unit = some parent →
    (∀ occurrence, parent ≠ .parked occurrence) → Holds ctx.program (Active ctx state) (cover state) g →
    (rule.birth d unit state after g).Valid (Active ctx state) (Active ctx after) (cover state) (cover after) g parent
  offers : ∀ d log' state g unit k after occurrence,
    Derived hooks ctx rule none log start (rule.start start) d log' state g → state.status = .running →
    fire hooks ctx d unit state = some (.ok (k, after)) → itemOf state unit = some (.parked occurrence) →
    (rule.birth d unit state after (rule.rooted state occurrence)).Valid (· = .parked occurrence) (Active ctx after)
      (cover state) (cover after) (rule.rooted state occurrence) (.parked occurrence)
  finish : ∀ d log' state g unit k after,
    Derived hooks ctx rule none log start (rule.start start) d log' state g → state.status = .running →
    fire hooks ctx d unit state = some (.ok (k, after)) → itemOf state unit = none →
    Holds ctx.program (Active ctx state) (cover state) g →
    Holds ctx.program (Active ctx after) (cover after) (rule.finish state after g)

variable {cover : State → Account → Item → Prop}

/-- An offered arrival alone, at its root, holds the invariant. -/
theorem holds_rooted (state : State) (occurrence : OccurrenceId) :
    Holds ctx.program (· = .parked occurrence) (cover state) (rule.rooted state occurrence) where
  rooted _ live := ⟨_, live, rfl⟩
  parted _ _ left right distinct := absurd (left.trans right.symm) distinct

/-- **The ghost invariant at every derived state** (KD8's derivation-derived ghost), of the lineages the derivation
carries, from the closure's start. -/
theorem holds_derived {log : Step.RunLog} {start : State} (steps : Steps hooks ctx cover rule log start)
    (started : StartHolds ctx cover rule start) {d : Option UnitKey} {log' : Step.RunLog} {state : State}
    {g : Lineage ctx.program} (derived : Derived hooks ctx rule none log start (rule.start start) d log' state g) :
    Holds ctx.program (Active ctx state) (cover state) g := by
  suffices ∀ {d1 log1 s1 g1}, Derived hooks ctx rule none log start (rule.start start) d1 log1 s1 g1 →
      Holds ctx.program (Active ctx s1) (cover s1) g1 →
      ∀ {d2 log2 s2 g2}, Derived hooks ctx rule d1 log1 s1 g1 d2 log2 s2 g2 →
      Holds ctx.program (Active ctx s2) (cover s2) g2 from this (.refl _ _ _ _) started.holds derived
  intro d1 log1 s1 g1 pre h1 d2 log2 s2 g2 suffix
  induction suffix with
  | refl => exact h1
  | @step _ _ _ _ unit _ state _ _ _ _ running fired _ ih =>
    apply ih (pre.snoc running fired)
    unfold Rule.next
    cases named : itemOf state unit with
    | none => exact steps.finish _ _ _ _ _ _ _ pre running fired named h1
    | some parent =>
      cases parent with
      | parked occurrence =>
        exact (steps.offers _ _ _ _ _ _ _ _ pre running fired named).carries (holds_rooted state occurrence)
      | signal | token | idle =>
        exact (steps.births _ _ _ _ _ _ _ _ pre running fired named (fun _ h => nomatch h) h1).carries h1

/-- A unit enabled on `state` runs the item `x`. -/
def Enabled (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x : Item) : Prop :=
  ∃ unit outcome, fire hooks ctx d unit state = some outcome ∧ itemOf state unit = some x

theorem live_of_enabled {d : Option UnitKey} {state : State} {x : Item}
    (enabled : Enabled hooks ctx d state x) : Live ctx state x := by
  obtain ⟨_, _, fired, named⟩ := enabled
  exact live_of_fire fired named

/-- Two units enabled together on `state` that run distinct items. -/
def Together (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x y : Item) : Prop :=
  x ≠ y ∧ Enabled hooks ctx d state x ∧ Enabled hooks ctx d state y

/-! ## Parked arrivals and the active items never run together -/

/-- Nothing active is live where nothing is enabled. -/
theorem quiet_of_empty {d : Option UnitKey} {s : State}
    (empty : (Step.enabledUnits s d (Step.idleChecks ctx s)).isEmpty = true) (x : Item) : ¬ Active ctx s x := by
  intro active
  cases x with
  | parked => exact active
  | signal key =>
    obtain ⟨_, queued⟩ := active
    rw [Laws.Step.unsignalled_of_empty empty key] at queued
    cases queued
  | token key =>
    obtain ⟨token, queued⟩ := active
    rw [Laws.Step.enabledUnits_eq] at empty
    unfold Laws.Step.enabledTail at empty
    cases signals : Laws.Step.signalsOf (Laws.Step.headsOf s) with
    | cons e rest =>
      rw [signals] at empty
      split at empty <;> simp_all
    | nil =>
      rw [signals] at empty
      have listed := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued
      cases d <;> simp_all [Option.bind, List.isEmpty_iff]
  | idle scope =>
    obtain ⟨checked, listed, _⟩ := active
    rw [Laws.Step.enabledUnits_eq] at empty
    unfold Laws.Step.enabledTail at empty
    cases signals : Laws.Step.signalsOf (Laws.Step.headsOf s) with
    | cons e rest =>
      rw [signals] at empty
      split at empty <;> simp_all
    | nil =>
      rw [signals] at empty
      cases d <;> simp_all [Option.bind, List.isEmpty_iff]

/-- `fire` offers a parked arrival again only once no unit is enabled. -/
theorem empty_of_offer {d : Option UnitKey} {s : State} {index : Nat} {outcome : Except Failure (UnitKey × State)}
    (fired : fire hooks ctx d (.offer index) s = some outcome) :
    (Step.enabledUnits s d (Step.idleChecks ctx s)).isEmpty = true := by
  by_cases empty : (Step.enabledUnits s d (Step.idleChecks ctx s)).isEmpty = true
  · exact empty
  · simp [fire, empty] at fired

/-- **An offer runs only where nothing active is live.** -/
theorem quiet_of_offer {d : Option UnitKey} {s : State} {index : Nat} {outcome : Except Failure (UnitKey × State)}
    (fired : fire hooks ctx d (.offer index) s = some outcome) (x : Item) : ¬ Active ctx s x :=
  quiet_of_empty (empty_of_offer fired) x

/-- **No parked arrival runs together with an active item**: an enabled active item's unit is listed, and an enabled
parked arrival's offer fires only where none is. -/
theorem not_together_mixed {d : Option UnitKey} {s : State} {occurrence : OccurrenceId} {y : Item}
    (parked : Enabled hooks ctx d s (.parked occurrence)) (other : Enabled hooks ctx d s y)
    (active : ∀ occurrence', y ≠ .parked occurrence') : False := by
  obtain ⟨unit, outcome, fired, named⟩ := parked
  cases unit with
  | offer index =>
    obtain ⟨unit', outcome', fired', named'⟩ := other
    cases unit' with
    | offer =>
      simp only [itemOf, Option.map_eq_some_iff] at named'
      obtain ⟨waiting, _, same⟩ := named'
      exact active _ same.symm
    | finish => cases named'
    | signal | token | idle =>
      have empty := empty_of_offer fired
      simp only [fire, Option.map_eq_some_iff] at fired'
      obtain ⟨e, found, _⟩ := fired'
      cases listed : Step.enabledUnits s d (Step.idleChecks ctx s) with
      | nil => rw [listed] at found; cases found
      | cons => rw [listed] at empty; cases empty
  | finish => cases named
  | signal => cases named
  | token => cases named
  | idle => cases named

/-! ## L0's pairing, over the active items -/

/-- **The pairs a fan-out orders never run together** (K5b): two items enabled together at a state derived from the
closure's start never part, in the derived lineages, at siblings their fan-out orders. -/
def Unordered (hooks : Hooks) (ctx : Ctx) (rule : Rule ctx.program) (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state g x y lx ly (a b : Branch ctx.program),
    Derived hooks ctx rule none log start (rule.start start) d log' state g →
    Together hooks ctx d state x y → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b

/-- **P6's provenance-pairing lemma** (L0): two active items enabled together at a state the closure relation reaches
from the closure's start part at two siblings of one fan-out, whose accounts against each other cover them, a
`Concurrent` pair of the fan-out's mechanism, in one orientation. Two parked arrivals offered together are L1's
(`paired_offered`), and a parked arrival never runs beside an active item (`not_together_mixed`). -/
theorem paired_enabled {log : Step.RunLog} {start : State} (steps : Steps hooks ctx cover rule log start)
    (started : StartHolds ctx cover rule start) (unordered : Unordered hooks ctx rule log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) (activeX : Active ctx state x)
    (activeY : Active ctx state y) :
    ∃ a b : Branch ctx.program, (cover state (a.against b) x ∧ cover state (b.against a) y) ∧
      (Concurrent ctx.program a.fan.mechanism (a.against b) (b.against a) ∨
        Concurrent ctx.program a.fan.mechanism (b.against a) (a.against b)) := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := rule) reach (rule.start start)
  obtain ⟨parting⟩ := (holds_derived steps started derived).parted x y activeX activeY together.1
  exact ⟨parting.a, parting.b, ⟨parting.coverLeft, parting.coverRight⟩,
    parting.paired (unordered _ _ _ _ _ _ _ _ _ _ derived together parting.inLeft parting.inRight parting.parts)⟩

/-- The `exposed` half of the `withdraws` bridge for every pair of active items at a state derived from the closure's
start (K5b, from the scope tree's agreement with the IL nesting, `Removal.removes_of_run`): for two items whose derived
lineages part at siblings `a` and `b` their fan-out leaves unordered, a removal the first makes within a region its
account against `b` withdraws reaches the second's work only at an element the second's account exposes. It is read of
active items, not of units enabled together, since a signal drain runs while the idle check it is held against is live
but not enabled (`Idle.idle_drains`); and only of unordered siblings, whose accounts are a `Concurrent` pair, since
`FanOut` leaves an ordered pair's accounts free and `Sound` bounds no account's `exposed`, so an ordered parting exposing
nothing would falsify it where one item removes the other's work: the Error End of a Sub-Process an interrupting Error
boundary catches queues its completion before its raise (`Feature.Propagation.arriveThrow`), and once the completion
has run the Sub-Process's idle check is live beside the raise that removes it. -/
def ExposedPairs (hooks : Hooks) (ctx : Ctx) (bounded : State → Region → (Place → Prop) → Prop)
    (effect : State → Item → Effect) (rule : Rule ctx.program) (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state g x y lx ly (a b : Branch ctx.program),
    Derived hooks ctx rule none log start (rule.start start) d log' state g →
    x ≠ y → Active ctx state x → Active ctx state y → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b →
    ExposedApart ctx.program (bounded state) (a.against b) (b.against a) (effect state x) (effect state y)

/-- **The diamond's premise for every pair of active units enabled together** (KD8): under `Laws.Flow.Apart`, when each
item's cover is K5b's footprint-soundness bound of its run-time effect, read at the state through `bounded`, and the
pair meets `ExposedPairs`, what two active units enabled together at a reachable state do meets `Apart'`, through the
seven `Account` bridges. -/
theorem apart'_enabled {bounded : State → Region → (Place → Prop) → Prop} {effect : State → Item → Effect}
    {log : Step.RunLog} {start : State}
    (steps : Steps hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule log start)
    (apart : Apart ctx.program)
    (started : StartHolds ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule start)
    (unordered : Unordered hooks ctx rule log start) (exposed : ExposedPairs hooks ctx bounded effect rule log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) (activeX : Active ctx state x)
    (activeY : Active ctx state y) : Apart' (effect state x) (effect state y) := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := rule) reach (rule.start start)
  obtain ⟨parting⟩ := (holds_derived steps started derived).parted x y activeX activeY together.1
  have free := unordered _ _ _ _ _ _ _ _ _ _ derived together parting.inLeft parting.inRight parting.parts
  have forth := exposed _ _ _ _ _ _ _ _ _ _ derived together.1 activeX activeY parting.inLeft parting.inRight
    parting.parts free
  have back := exposed _ _ _ _ _ _ _ _ _ _ derived (Ne.symm together.1) activeY activeX parting.inRight parting.inLeft
    parting.parts.symm (parting.parts.sibling.unordered free)
  rcases parting.paired free with forward | backward
  · exact apart'_of_concurrent apart forward parting.coverLeft parting.coverRight forth back
  · exact (apart'_of_concurrent apart backward parting.coverRight parting.coverLeft back forth).symm

/-! ## L1's re-offers -/

/-- The join activation a parked arrival belongs to: its join and the scope occurrence it waits in. -/
def activation (occurrence : OccurrenceId) : ElementId × ScopeOccurrenceId := (occurrence.element, occurrence.scope)

/-- **L1's re-offer pairing, over the derived ghost** (K5b, read by L1's re-offer argument, not by L0; review F5, audit
N1): two parked arrivals of distinct join activations offered together at a state derived from the closure's start part,
in the derived lineages, at two siblings their fan-out leaves unordered, whose accounts against each other cover them.
Two arrivals of one activation fire one join, so they are one unit and pair with nothing. K5b discharges it per join kind,
carrying no lineage across commits:
- two Parallel joins through the lineages of their arrivals parked in the closure: a commit holds no ready Parallel join,
  since its offer fires once nothing else is enabled (`fire`, `Complete`), and only a park fills one, so each holds an
  arrival parked in the closure, which the rule's births may give every arrival of its slot, parked arrivals lying
  outside `Active`;
- a pair holding an Inclusive join through the re-offer fan-out (`Ghost.rejoinFan`), since the state that activates an
  Inclusive join need hold no arrival of it: two Inclusive joins through `rejoined`, the identifiers distinct by admission,
  one join in two scope occurrences through `rejoinedItself`, and an Inclusive join and the Parallel join beside it
  through `rejoined`'s Parallel half.

**Risk, costly if it materializes:** an Inclusive join parked in two scope occurrences of a holder `Laws.Flow.JoinHolder`
misses has no `rejoined` pair, and would bring back a history-carrying ghost: lineages carried over committed states, a
birth per input and a compaction renaming lemma (review F5, estimated 8–20 h, unmeasured). -/
def ParkedRejoin (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop) (rule : Rule ctx.program)
    (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state g occurrence occurrence',
    Derived hooks ctx rule none log start (rule.start start) d log' state g →
    Together hooks ctx d state (.parked occurrence) (.parked occurrence') → activation occurrence ≠ activation occurrence' →
    ∃ parting : Parting ctx.program (cover state) g (.parked occurrence) (.parked occurrence'), ¬ parting.a.Ordered parting.b

/-- **L1's pairing of two offers**: two parked arrivals of distinct join activations offered together at a state the
closure relation reaches from the closure's start part at two siblings of one fan-out whose accounts against each other
cover them, a `Concurrent` pair of its mechanism, in one orientation. -/
theorem paired_offered {log : Step.RunLog} {start : State} (rejoin : ParkedRejoin hooks ctx cover rule log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {occurrence occurrence' : OccurrenceId}
    (together : Together hooks ctx d state (.parked occurrence) (.parked occurrence'))
    (distinct : activation occurrence ≠ activation occurrence') :
    ∃ a b : Branch ctx.program,
      (cover state (a.against b) (.parked occurrence) ∧ cover state (b.against a) (.parked occurrence')) ∧
      (Concurrent ctx.program a.fan.mechanism (a.against b) (b.against a) ∨
        Concurrent ctx.program a.fan.mechanism (b.against a) (a.against b)) := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := rule) reach (rule.start start)
  obtain ⟨parting, free⟩ := rejoin _ _ _ _ _ _ derived together distinct
  exact ⟨parting.a, parting.b, ⟨parting.coverLeft, parting.coverRight⟩, parting.paired free⟩

/-! ## Witnesses: a degenerate ghost refutes only itself, and `Unordered` and `ParkedRejoin` are satisfiable

The review's probe (F1) refuted the earlier form, quantified over every lineage satisfying `Holds`, at every state where
two units run together: a fan-out ordering every pair, with the account naming everything, parts any two items. Over
the derived ghost that lineage enters only as a rule, the prover's own choice, and fails `Unordered` itself. The audit's
probe (N1) refuted the earlier re-offer pairing, which named Inclusive joins' tags only, wherever two Parallel joins are
offered together; over the derived ghost any fan-out with two unordered branches, a Parallel split's among them, meets
it (`parkedRejoin_of_fan`). -/

/-- The account naming everything. -/
def Account.full : Account :=
  { footprint := fun _ => True, begins := fun _ => True, completes := fun _ => True, withdraws := fun _ => True,
    resumes := fun _ => True, compensates := fun _ => True, exposed := fun _ => True }

/-- A fan-out ordering every pair, so its `pairs` holds vacuously. -/
def orderedFan (program : Program) : FanOut program where
  mechanism := .split
  tags := fun _ => True
  arm := fun _ _ => Account.full
  ordered := fun _ _ => True
  pairs := fun _ _ _ _ _ ordered _ => absurd trivial ordered

/-- The branch `n` of `orderedFan`. -/
def orderedBranch (program : Program) (n : Nat) : Branch program :=
  { fan := orderedFan program, origin := .ofRoot .seed, tag := .index n, queued := trivial }

/-- Every item has both one-branch lineages through `orderedFan`. -/
def degenerateLineage (program : Program) : Lineage program :=
  fun _ l => l = [orderedBranch program 0] ∨ l = [orderedBranch program 1]

theorem degenerateLineage_both (program : Program) (x : Item) :
    degenerateLineage program x [orderedBranch program 0] ∧ degenerateLineage program x [orderedBranch program 1] :=
  ⟨.inl rfl, .inr rfl⟩

/-- The two one-branch lineages part at their only branches. -/
theorem ordered_parts (program : Program) :
    Parts [orderedBranch program 0] [orderedBranch program 1] (orderedBranch program 0) (orderedBranch program 1) :=
  ⟨⟨rfl, rfl, by simp [orderedBranch]⟩, [], ⟨[], rfl⟩, [], rfl⟩

/-- The probe's lineage as a rule: start on it, and re-root every item onto it at every step. -/
def degenerate (program : Program) : Rule program where
  start _ := degenerateLineage program
  birth _ _ _ _ _ := ⟨fun _ => False, fun _ _ => 0, fun _ => [], fun _ => True, degenerateLineage program⟩
  root _ _ := [orderedBranch program 0]
  finish _ _ _ := degenerateLineage program

theorem degenerate_next (d : Option UnitKey) (unit : ClosureUnit) (s a : State) (g : Lineage ctx.program) (x : Item) :
    (degenerate ctx.program).next d unit s a g x [orderedBranch ctx.program 0] ∧
      (degenerate ctx.program).next d unit s a g x [orderedBranch ctx.program 1] := by
  unfold Rule.next
  cases itemOf s unit with
  | some parent => cases parent <;> exact ⟨.inl ⟨trivial, .inl rfl⟩, .inl ⟨trivial, .inr rfl⟩⟩
  | none => exact ⟨.inl rfl, .inr rfl⟩

theorem degenerate_lineage {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' : State} {g' : Lineage ctx.program}
    (derived : Derived hooks ctx (degenerate ctx.program) d log s (degenerateLineage ctx.program) d' log' s' g')
    (x : Item) : g' x [orderedBranch ctx.program 0] ∧ g' x [orderedBranch ctx.program 1] := by
  suffices ∀ {g}, (∀ x, g x [orderedBranch ctx.program 0] ∧ g x [orderedBranch ctx.program 1]) →
      ∀ {d d' log log' s s' g'}, Derived hooks ctx (degenerate ctx.program) d log s g d' log' s' g' →
      ∀ x, g' x [orderedBranch ctx.program 0] ∧ g' x [orderedBranch ctx.program 1] from
    this (degenerateLineage_both ctx.program) derived x
  intro g hg d d' log log' s s' g' derived
  induction derived with
  | refl => exact hg
  | step _ _ _ ih => exact ih fun x => degenerate_next _ _ _ _ _ x

/-- **The degenerate rule fails `Unordered`** wherever two units run together, so it discharges no premise set that
`paired_enabled` reads. -/
theorem degenerate_refutes {log : Step.RunLog} {start : State}
    (unordered : Unordered hooks ctx (degenerate ctx.program) log start) {d : Option UnitKey} {log' : Step.RunLog}
    {state : State} (reach : Reaches hooks ctx none log start d log' state) {x y : Item}
    (together : Together hooks ctx d state x y) : False := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := degenerate ctx.program) reach (degenerateLineage ctx.program)
  exact unordered _ _ _ _ x y [orderedBranch ctx.program 0] [orderedBranch ctx.program 1] (orderedBranch ctx.program 0)
    (orderedBranch ctx.program 1) derived together (degenerate_lineage derived x).1 (degenerate_lineage derived y).2
    (ordered_parts ctx.program) (.inl trivial)

/-- **`Unordered` is satisfiable**: it holds of every rule whose derived lineages run through fan-outs that order
nothing, whatever the closure does. -/
theorem unordered_of_free {log : Step.RunLog} {start : State}
    (free : ∀ d log' state g x l, Derived hooks ctx rule none log start (rule.start start) d log' state g → g x l →
      ∀ branch ∈ l, ∀ s t, ¬ branch.fan.ordered s t) : Unordered hooks ctx rule log start := by
  intro d log' state g x y lx ly a b derived _ inX _ parts ordered
  obtain ⟨common, ⟨rest, left⟩, _⟩ := parts.splits
  subst left
  rcases ordered with o | o <;> exact free _ _ _ _ _ _ derived inX a (by simp) _ _ o

/-- The branch `tag` of one instance of `fan`. -/
def fanBranch {program : Program} (fan : FanOut program) (origin : UnitKey) (tag : Tag) (tagged : fan.tags tag) :
    Branch program :=
  { fan, origin, tag, queued := tagged }

/-- Every parked arrival has both one-branch lineages through the branches `s` and `t` of one instance of `fan`. -/
def parkedLineage {program : Program} (fan : FanOut program) (origin : UnitKey) {s t : Tag} (ts : fan.tags s)
    (tt : fan.tags t) : Lineage program :=
  fun x l => (∃ occurrence, x = .parked occurrence) ∧ (l = [fanBranch fan origin s ts] ∨ l = [fanBranch fan origin t tt])

/-- Start every parked arrival on `parkedLineage`, and re-root it there at every step. -/
def parkedRule {program : Program} (fan : FanOut program) (origin : UnitKey) {s t : Tag} (ts : fan.tags s)
    (tt : fan.tags t) : Rule program where
  start _ := parkedLineage fan origin ts tt
  birth _ _ _ _ _ := ⟨fun _ => False, fun _ _ => 0, fun _ => [], fun x => ∃ occurrence, x = .parked occurrence,
    parkedLineage fan origin ts tt⟩
  root _ _ := []
  finish _ _ _ := parkedLineage fan origin ts tt

theorem parkedLineage_both {program : Program} (fan : FanOut program) (origin : UnitKey) {s t : Tag} (ts : fan.tags s)
    (tt : fan.tags t) (occurrence : OccurrenceId) :
    parkedLineage fan origin ts tt (.parked occurrence) [fanBranch fan origin s ts] ∧
      parkedLineage fan origin ts tt (.parked occurrence) [fanBranch fan origin t tt] :=
  ⟨⟨⟨occurrence, rfl⟩, .inl rfl⟩, ⟨⟨occurrence, rfl⟩, .inr rfl⟩⟩

theorem parkedRule_next {program : Program} (fan : FanOut program) (origin : UnitKey) {s t : Tag} (ts : fan.tags s)
    (tt : fan.tags t) (d : Option UnitKey) (unit : ClosureUnit) (state after : State) (g : Lineage program)
    (occurrence : OccurrenceId) :
    (parkedRule fan origin ts tt).next d unit state after g (.parked occurrence) [fanBranch fan origin s ts] ∧
      (parkedRule fan origin ts tt).next d unit state after g (.parked occurrence) [fanBranch fan origin t tt] := by
  unfold Rule.next
  cases itemOf state unit with
  | some parent =>
    cases parent <;> exact ⟨.inl ⟨⟨occurrence, rfl⟩, (parkedLineage_both fan origin ts tt occurrence).1⟩,
      .inl ⟨⟨occurrence, rfl⟩, (parkedLineage_both fan origin ts tt occurrence).2⟩⟩
  | none => exact parkedLineage_both fan origin ts tt occurrence

/-- Two branches of one instance of `fan` part at themselves. -/
theorem fanBranch_parts {program : Program} (fan : FanOut program) (origin : UnitKey) {s t : Tag} (distinct : s ≠ t)
    (ts : fan.tags s) (tt : fan.tags t) :
    Parts [fanBranch fan origin s ts] [fanBranch fan origin t tt] (fanBranch fan origin s ts) (fanBranch fan origin t tt) :=
  ⟨⟨rfl, rfl, distinct⟩, [], ⟨[], rfl⟩, [], rfl⟩

theorem parkedRule_lineage {fan : FanOut ctx.program} {origin : UnitKey} {s t : Tag} {ts : fan.tags s}
    {tt : fan.tags t} {d d' : Option UnitKey} {log log' : Step.RunLog} {state state' : State} {g' : Lineage ctx.program}
    (derived : Derived hooks ctx (parkedRule fan origin ts tt) d log state (parkedLineage fan origin ts tt) d' log' state' g')
    (occurrence : OccurrenceId) :
    g' (.parked occurrence) [fanBranch fan origin s ts] ∧ g' (.parked occurrence) [fanBranch fan origin t tt] := by
  suffices ∀ {g}, (∀ o, g (.parked o) [fanBranch fan origin s ts] ∧ g (.parked o) [fanBranch fan origin t tt]) →
      ∀ {d d' log log' state state' g'}, Derived hooks ctx (parkedRule fan origin ts tt) d log state g d' log' state' g' →
      ∀ o, g' (.parked o) [fanBranch fan origin s ts] ∧ g' (.parked o) [fanBranch fan origin t tt] from
    this (parkedLineage_both fan origin ts tt) derived occurrence
  intro g hg d d' log log' state state' g' derived
  induction derived with
  | refl => exact hg
  | step _ _ _ ih => exact ih (parkedRule_next fan origin ts tt _ _ _ _ _)

/-- **`ParkedRejoin` is satisfiable** whatever joins the program has: it holds, under the cover granting every account,
of the rule pairing parked arrivals through two branches one fan-out leaves unordered. -/
theorem parkedRejoin_of_fan {log : Step.RunLog} {start : State} (fan : FanOut ctx.program) (origin : UnitKey)
    {s t : Tag} (distinct : s ≠ t) (ts : fan.tags s) (tt : fan.tags t) (free : ¬ fan.ordered s t ∧ ¬ fan.ordered t s) :
    ParkedRejoin hooks ctx (fun _ _ _ => True) (parkedRule fan origin ts tt) log start := by
  intro d log' state g occurrence occurrence' derived _ _
  refine ⟨⟨[fanBranch fan origin s ts], [fanBranch fan origin t tt], fanBranch fan origin s ts,
    fanBranch fan origin t tt, (parkedRule_lineage derived occurrence).1, (parkedRule_lineage derived occurrence').2,
    fanBranch_parts fan origin distinct ts tt, trivial, trivial⟩, ?_⟩
  rintro (ordered | ordered)
  · exact free.1 ordered
  · exact free.2 ordered

end Kernel.Proofs.Concurrency.Paired
