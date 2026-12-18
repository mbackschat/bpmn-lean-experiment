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
births, and a parked arrival, which persists across commits, carries no lineage the invariant reads. The joins ready at
rest fire as one round, a unit of no item, which runs only once nothing active is live (`quiet_of_rest`), as the
instance's completion does: the rule gives the items it queues their lineages (`Rule.rest`), with none carried across
commits, since a Parallel join of the round holds an arrival parked in the closure, whose lineage the births before it may
give, and the fan-out of the round's joins (`Ghost.rejoinFan`) pairs an Inclusive join's continuation.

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
`select`, `writeOutputs`, `completed`, `outflow`), an idle check `completeScope`, `completeCall` or `completeBody`, a
round the firings of its joins, the finish `endInstance`. The cover each lineage branch gives an item is K5b's
footprint-soundness bound (`Bridge.Sound`) of the item's run-time effect (`effect`). The pairs a fan-out orders never
run together (`Unordered`, K5b: signals run before tokens and a batch in breadth order; a preempting resumption's first
visit removes the continuation it orders; the input ranks a contest).

A re-rooted item's partings are given directly (`Ghost.Birth.rerooted`): an idle scope's completion, which no single
lineage covers when Signal throws in two of its regions resume catchers outside it, since each region's branch
account stops below the Scope while each thrower's continuation ascends into its completion.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Paired

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Bridge

/-- A unit of work one closure holds: a queued signal or token by its key, a scope occurrence's idle check, a parked
arrival by its occurrence, which no unit runs alone (`itemOf`). -/
inductive Item where
  | signal (key : UnitKey)
  | token (key : UnitKey)
  | idle (scope : ScopeOccurrenceId)
  | parked (occurrence : OccurrenceId)

/-- The items `state` holds. -/
def Live (state : State) : Item → Prop
  | .signal key => ∃ signal, state.queuedSignals[key]? = some signal
  | .token key => ∃ token, state.queuedTokens[key]? = some token
  | .idle scope => ∃ checked ∈ Step.idleChecks state, checked.id = scope
  | .parked occurrence => ∃ waiting ∈ state.slots.parked, waiting.occurrence = occurrence

/-- The item a unit of the closure relation runs: none for the round of the joins ready at rest and the instance's
completion. -/
def itemOf : ClosureUnit → Option Item
  | .signal key => some (.signal key)
  | .token key => some (.token key)
  | .idle scope => some (.idle scope)
  | .round | .finish => none

theorem itemOf_signal (key : UnitKey) : itemOf (.signal key) = some (.signal key) := rfl

theorem itemOf_token (key : UnitKey) : itemOf (.token key) = some (.token key) := rfl

/-- **The item a unit enabled on `state` runs is live there.** -/
theorem live_of_fire {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {state : State}
    {outcome : Except Failure (List UnitKey × State)} {item : Item} (fired : fire hooks ctx d unit state = some outcome)
    (named : itemOf unit = some item) : Live state item := by
  cases unit with
  | round => cases named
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
leaves a Scope idle does for its idle check, since a split's branch walk stops below the Scope (`Laws.Flow.branch`). -/
structure Keeps {program : Program} (birth : Birth program Item) (live : Item → Prop) : Prop where
  idles : ∀ scope, live (.idle scope) → birth.Survives (.idle scope)
  signals : ∀ key, birth.rerooted (.signal key) → GroupKey key

/-- The items the ghost tracks: every live item but a parked arrival, which no unit runs alone: its join fires in a round,
once nothing active is live (`quiet_of_rest`). A birth may still give a parked arrival a lineage, for the round to read
(`Rule.rest`). An idle check is active only while its unit has not run: a Multi-Instance body's completion is queued as a
signal its idle check does not absorb (`Step.absorb` skips a body's finish), and an Event Sub-Process start that ends
the instance signals twice (`Feature.Scopes.completeScope`), so the scope occurrence stands idle after its check ran. -/
def Active (state : State) : Item → Prop
  | .parked _ => False
  | .idle scope => Live state (.idle scope) ∧ ∀ unit, UnitKey.idleUnit? scope = some unit → state.transitions.contains unit = false
  | x => Live state x

/-- **An enabled idle check has not run** (K5b, the obligation `Active`'s idle arm adds): a state that lists an idle
check whose unit ran holds the signal that check queued, which runs first (`Step.enabledUnits`). -/
def EnabledUnrun (s : State) (d : Option UnitKey) : Prop :=
  ∀ scope, Kernel.Step.Enabled.idle scope ∈ Step.enabledUnits s d (Step.idleChecks s) → ∀ u, UnitKey.idleUnit? scope.id = some u →
    s.transitions.contains u = false

/-- A ghost: the lineages of each item. -/
abbrev Lineage (program : Program) := Item → List (Branch program) → Prop

/-- **K5b's one ghost choice for a closure**: the lineages at its start, the ghost `Birth` each committed unit run with
an item is (from the draining batch, the unit, the states before and after, and the lineages before), and the lineages a
unit that runs no item leaves, a round of joins or the instance's completion. Fixed once, so every premise reads the same
derived ghost. -/
structure Rule (program : Program) where
  start : State → Lineage program
  birth : Option UnitKey → ClosureUnit → State → State → Lineage program → Birth program Item
  rest : ClosureUnit → State → State → Lineage program → Lineage program

/-- The lineages after a unit run: an item's birth from the lineages before, or what the rule gives where the unit runs
none. -/
def Rule.next {program : Program} (rule : Rule program) (d : Option UnitKey) (unit : ClosureUnit) (state after : State)
    (g : Lineage program) : Lineage program :=
  match itemOf unit with
  | some parent => (rule.birth d unit state after g).lineage g parent
  | none => rule.rest unit state after g

/-- **The closure relation carrying the ghost the rule derives along it**: `Reaches` with the lineages `Rule.next`
gives each state. -/
inductive Derived (hooks : Hooks) (ctx : Ctx) (rule : Rule ctx.program) :
    Option UnitKey → Step.RunLog → State → Lineage ctx.program → Option UnitKey → Step.RunLog → State →
      Lineage ctx.program → Prop where
  | refl (draining : Option UnitKey) (log : Step.RunLog) (state : State) (g : Lineage ctx.program) :
      Derived hooks ctx rule draining log state g draining log state g
  | step {draining draining' : Option UnitKey} {log log' : Step.RunLog} {unit : ClosureUnit} {keys : List UnitKey}
      {state middle after : State} {g g' : Lineage ctx.program} :
      state.status = .running → fire hooks ctx draining unit state = some (.ok (keys, middle)) →
      Derived hooks ctx rule unit.draining (recorded log keys) middle (rule.next draining unit state middle g) draining'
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
    {unit : ClosureUnit} {keys : List UnitKey} (derived : Derived hooks ctx rule d log s g d' log' s' g')
    (running : s'.status = .running) (fired : fire hooks ctx d' unit s' = some (.ok (keys, after))) :
    Derived hooks ctx rule d log s g unit.draining (recorded log' keys) after (rule.next d' unit s' after g') := by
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
  holds : Holds ctx.program (Active start) (cover start) (rule.start start)

/-- **The ghost's step obligations, over the derived ghost** (K5b, per unit kind of `fire` and per `Hooks` field of the
hooks the kind runs): at every state derived from the closure's start, each committed unit run on an item is the rule's
birth, valid from the derived lineages, and a unit that runs none, which runs only once nothing active is live
(`quiet_of_rest`), leaves the invariant holding under the lineages the rule gives. A `Birth.Valid`'s `kept` clause is
#163's provenance obligation (`Birth.Provenance`), met by every birth by `Birth.provenance_whole`.

For a round, `rests` parts the items the firings of its joins queued: those of one join as its outflow's fan-out does, and
those of two joins at two siblings whose accounts cover them, per join kind, carrying no lineage across commits:
- two Parallel joins through the lineages of their arrivals parked in the closure: a commit holds no ready Parallel join,
  since a round fires it once nothing else is enabled (`fire`, `Complete`), and only a park fills one, so each holds an
  arrival parked in the closure, which the rule's births may give every arrival of its slot, parked arrivals lying outside
  `Active`. An arrival of a closed block left parked once its join fired (#163) is paired here too;
- a pair holding an Inclusive join through the fan-out of the round's joins (`Ghost.rejoinFan`), since the state that
  activates an Inclusive join need hold no arrival of it: two Inclusive joins through `rejoined`, the identifiers distinct
  by admission, one join in two scope occurrences through `rejoinedItself`, and an Inclusive join and the Parallel join
  beside it through `rejoined`'s Parallel half.

**Risk, costly if it materializes:** an Inclusive join parked in two scope occurrences of a holder `Laws.Flow.JoinHolder`
misses has no `rejoined` pair, and would bring back a history-carrying ghost: lineages carried over committed states, a
birth per input and a compaction renaming lemma (review F5, estimated 8–20 h, unmeasured). What the idle gate's cascade
reads beyond it, in a token's drain only, is `Idle.GroupDrains`. -/
structure Steps (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop) (rule : Rule ctx.program)
    (log : Step.RunLog) (start : State) : Prop where
  births : ∀ d log' state g unit keys after parent,
    Derived hooks ctx rule none log start (rule.start start) d log' state g → state.status = .running →
    fire hooks ctx d unit state = some (.ok (keys, after)) → itemOf unit = some parent →
    Holds ctx.program (Active state) (cover state) g →
    (rule.birth d unit state after g).Valid (Active state) (Active after) (cover state) (cover after) g parent
  rests : ∀ d log' state g unit keys after,
    Derived hooks ctx rule none log start (rule.start start) d log' state g → state.status = .running →
    fire hooks ctx d unit state = some (.ok (keys, after)) → itemOf unit = none →
    Holds ctx.program (Active state) (cover state) g →
    Holds ctx.program (Active after) (cover after) (rule.rest unit state after g)

variable {cover : State → Account → Item → Prop}

/-- **The ghost invariant at every derived state** (KD8's derivation-derived ghost), of the lineages the derivation
carries, from the closure's start. -/
theorem holds_derived {log : Step.RunLog} {start : State} (steps : Steps hooks ctx cover rule log start)
    (started : StartHolds ctx cover rule start) {d : Option UnitKey} {log' : Step.RunLog} {state : State}
    {g : Lineage ctx.program} (derived : Derived hooks ctx rule none log start (rule.start start) d log' state g) :
    Holds ctx.program (Active state) (cover state) g := by
  suffices ∀ {d1 log1 s1 g1}, Derived hooks ctx rule none log start (rule.start start) d1 log1 s1 g1 →
      Holds ctx.program (Active s1) (cover s1) g1 →
      ∀ {d2 log2 s2 g2}, Derived hooks ctx rule d1 log1 s1 g1 d2 log2 s2 g2 →
      Holds ctx.program (Active s2) (cover s2) g2 from this (.refl _ _ _ _) started.holds derived
  intro d1 log1 s1 g1 pre h1 d2 log2 s2 g2 suffix
  induction suffix with
  | refl => exact h1
  | @step _ _ _ _ unit _ state _ _ _ _ running fired _ ih =>
    apply ih (pre.snoc running fired)
    unfold Rule.next
    cases named : itemOf unit with
    | none => exact steps.rests _ _ _ _ _ _ _ pre running fired named h1
    | some parent => exact (steps.births _ _ _ _ _ _ _ _ pre running fired named h1).carries h1

/-- A unit enabled on `state` runs the item `x`. -/
def Enabled (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x : Item) : Prop :=
  ∃ unit outcome, fire hooks ctx d unit state = some outcome ∧ itemOf unit = some x

theorem live_of_enabled {d : Option UnitKey} {state : State} {x : Item}
    (enabled : Enabled hooks ctx d state x) : Live state x := by
  obtain ⟨_, _, fired, named⟩ := enabled
  exact live_of_fire fired named

/-- Two units enabled together on `state` that run distinct items. -/
def Together (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x y : Item) : Prop :=
  x ≠ y ∧ Enabled hooks ctx d state x ∧ Enabled hooks ctx d state y

/-! ## A round and the completion run only where nothing active is live -/

/-- Nothing active is live where nothing is enabled. -/
theorem quiet_of_empty {d : Option UnitKey} {s : State}
    (empty : (Step.enabledUnits s d (Step.idleChecks s)).isEmpty = true) (x : Item) : ¬ Active s x := by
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
    obtain ⟨⟨checked, listed, _⟩, -⟩ := active
    rw [Laws.Step.enabledUnits_eq] at empty
    unfold Laws.Step.enabledTail at empty
    cases signals : Laws.Step.signalsOf (Laws.Step.headsOf s) with
    | cons e rest =>
      rw [signals] at empty
      split at empty <;> simp_all
    | nil =>
      rw [signals] at empty
      cases d <;> simp_all [Option.bind, List.isEmpty_iff]

/-- **A unit that runs no item runs only where nothing active is live**: `fire` fires a round and completes the instance
only once no unit is enabled. -/
theorem quiet_of_rest {d : Option UnitKey} {s : State} {unit : ClosureUnit}
    {outcome : Except Failure (List UnitKey × State)} (fired : fire hooks ctx d unit s = some outcome)
    (none_ : itemOf unit = none) (x : Item) : ¬ Active s x := by
  refine quiet_of_empty (d := d) ?_ x
  by_cases empty : (Step.enabledUnits s d (Step.idleChecks s)).isEmpty = true
  · exact empty
  · cases unit with
    | round | finish => simp [fire, empty] at fired
    | signal | token | idle => cases none_

/-! ## L0's pairing, over the active items -/

/-- **The pairs a fan-out orders never run together** (K5b): two items enabled together at a state derived from the
closure's start never part, in the derived lineages, at siblings their fan-out orders. -/
def Unordered (hooks : Hooks) (ctx : Ctx) (rule : Rule ctx.program) (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state g x y lx ly (a b : Branch ctx.program),
    Derived hooks ctx rule none log start (rule.start start) d log' state g →
    Together hooks ctx d state x y → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b

/-- **P6's provenance-pairing lemma** (L0): two active items enabled together at a state the closure relation reaches
from the closure's start part at two siblings of one fan-out, whose accounts against each other cover them, a
`Concurrent` pair of the fan-out's mechanism, in one orientation. No unit runs a parked arrival alone (`itemOf`), so every
two items enabled together are active. -/
theorem paired_enabled {log : Step.RunLog} {start : State} (steps : Steps hooks ctx cover rule log start)
    (started : StartHolds ctx cover rule start) (unordered : Unordered hooks ctx rule log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) (activeX : Active state x)
    (activeY : Active state y) :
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
    x ≠ y → Active state x → Active state y → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b →
    ExposedApart ctx.program (bounded state) (a.against b) (b.against a) (effect state x) (effect state y)

/-- **The diamond's premise for every pair of active units enabled together** (KD8): under `Laws.Flow.Apart`, when each
item's cover is K5b's footprint-soundness bound of its run-time effect, read at the state through `bounded`, and the
pair meets `ExposedPairs`, what two active units enabled together at a reachable state do meets `Apart'`, through the
`Account` bridges. -/
theorem apart'_enabled {bounded : State → Region → (Place → Prop) → Prop} {effect : State → Item → Effect}
    {log : Step.RunLog} {start : State}
    (steps : Steps hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule log start)
    (apart : Apart ctx.program)
    (started : StartHolds ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule start)
    (unordered : Unordered hooks ctx rule log start) (exposed : ExposedPairs hooks ctx bounded effect rule log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) (activeX : Active state x)
    (activeY : Active state y) : Apart' (effect state x) (effect state y) := by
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

/-! ## Witnesses: a degenerate ghost refutes only itself, and `Unordered` is satisfiable

The review's probe (F1) refuted the earlier form, quantified over every lineage satisfying `Holds`, at every state where
two units run together: a fan-out ordering every pair, with the account naming everything, parts any two items. Over
the derived ghost that lineage enters only as a rule, the prover's own choice, and fails `Unordered` itself. -/

/-- The account naming everything. -/
def Account.full : Account :=
  { footprint := fun _ => True, withdraws := fun _ => True, opens := fun _ => True, uses := fun _ => True,
    ends := fun _ => True, exposed := fun _ => True }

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
  rest _ _ _ _ := degenerateLineage program

theorem degenerate_next (d : Option UnitKey) (unit : ClosureUnit) (s a : State) (g : Lineage ctx.program) (x : Item) :
    (degenerate ctx.program).next d unit s a g x [orderedBranch ctx.program 0] ∧
      (degenerate ctx.program).next d unit s a g x [orderedBranch ctx.program 1] := by
  unfold Rule.next
  cases itemOf unit with
  | some parent => exact ⟨.inl ⟨trivial, .inl rfl⟩, .inl ⟨trivial, .inr rfl⟩⟩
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

end Kernel.Proofs.Concurrency.Paired
