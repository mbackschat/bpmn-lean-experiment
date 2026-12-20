module

public import Kernel.Proofs.Concurrency.Paired

/-! # Proofs: L0's idle gate over the closure relation

L0's "a unit stays enabled" premise for idle checks, on its hook-free part: an idle check enabled at a state stays
live across any other unit run there whose effect is apart from its own (`Paired.apart'_enabled`), and a queued token
stays queued across a unit apart from it (`token_stays`). A round of joins and the instance's completion never run beside
an enabled unit (`round_blocked`, `finish_blocked`), and no idle check is enabled while a signal is queued
(`idle_not_enabled_of_signal`, K3), so the units an idle check is enabled together with are tokens and other idle
checks.

What a unit's micro-step does to the busy index, the scope tree and the token queue is a hook body's fact, so it enters
as the premise structure `IdleCovers`, one clause per fact, which K5b discharges per unit kind of `fire` from the hooks
each kind runs, as it does `Paired.Steps`. A signal a token queues runs once the token's unit is done, while no
idle check is enabled, so no pair the diamond reads holds it against the idle check: under `orderInvariant`, where the
token's drain keeps every idle check and parts each signal it re-roots at a group key from the idle check where its
consumed item did (`GroupDrains`), every signal of the drain parts from the idle check where the token did, and the idle
check stays live across the token and its whole signal drain (`idle_drains`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Idle

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Bridge
  Kernel.Proofs.Concurrency.Paired

/-- **What a unit's run does to idle checks and queued tokens** (K5b, per unit kind of `fire` from the hooks it runs),
read through the run-time effect `effect` the diamond's premise `Apart'` is stated over: an idle check's work lies in
its scope occurrence, which its run removes; a unit that makes an idle scope occurrence busy places work in it; a unit
that removes a scope occurrence, or changes whether it is an Activity's local scope occurrence, makes a removal reaching
every place in it; a unit that takes away a queued token other than its own makes a removal reaching a place of the
token's work. -/
structure IdleCovers (hooks : Hooks) (ctx : Ctx) (effect : State → Item → Effect) : Prop where
  idleAt : ∀ s scope, Live s (.idle scope) → ∃ element, (effect s (.idle scope)).places ⟨scope, element⟩
  idleRemoves : ∀ s scope, Live s (.idle scope) →
    ∃ removed, (effect s (.idle scope)).removes removed ∧ ∀ element, removed ⟨scope, element⟩
  busy : ∀ d unit s keys after x scope, s.status = .running → fire hooks ctx d unit s = some (.ok (keys, after)) →
    itemOf unit = some x → s.idle scope = true → after.idle scope = false →
    ∃ element, (effect s x).places ⟨scope, element⟩
  stays : ∀ d unit s keys after x, s.status = .running → fire hooks ctx d unit s = some (.ok (keys, after)) →
    itemOf unit = some x → ∀ scope ∈ s.scopes,
      (∃ scope' ∈ after.scopes, scope'.id = scope.id ∧
        scope'.frame = scope.frame) ∨
      ∃ removed, (effect s x).removes removed ∧ ∀ element, removed ⟨scope.id, element⟩
  tokenStays : ∀ d unit s keys after x key token, s.status = .running → fire hooks ctx d unit s = some (.ok (keys, after)) →
    itemOf unit = some x → x ≠ .token key → s.queuedTokens[key]? = some token →
      (∃ token', after.queuedTokens[key]? = some token') ∨
      ∃ removed place, (effect s x).removes removed ∧ (effect s (.token key)).places place ∧ removed place
  /-- A unit that runs another item journals no idle check's unit (`Step.conclude` journals the unit's own key). -/
  unrun : ∀ d unit s keys after x scope u, s.status = .running → fire hooks ctx d unit s = some (.ok (keys, after)) →
    itemOf unit = some x → x ≠ .idle scope → UnitKey.idleUnit? scope = some u → s.transitions.contains u = false →
    after.transitions.contains u = false

variable {hooks : Hooks} {ctx : Ctx} {effect : State → Item → Effect}

/-- **A round of joins never runs beside an enabled unit**: `fire` fires the joins ready only once none is enabled. -/
theorem round_blocked {d : Option UnitKey} {s : State}
    (enabled : (Step.enabledUnits s d (Step.idleChecks s)).isEmpty = false) : fire hooks ctx d .round s = none := by
  simp only [fire, offered_isEmpty, enabled, Bool.false_eq_true, ite_false]

/-- **The instance's completion never runs beside an enabled unit**: `fire` completes it only once none is enabled. -/
theorem finish_blocked {d : Option UnitKey} {s : State}
    (enabled : (Step.enabledUnits s d (Step.idleChecks s)).isEmpty = false) : fire hooks ctx d .finish s = none := by
  simp only [fire, offered_isEmpty, enabled, Bool.false_and, Bool.false_eq_true, ite_false]

/-- **No idle check is enabled while a signal is queued** (K3): an idle check beside a queued signal would complete a
scope occurrence the signal still needs. -/
theorem idle_not_enabled_of_signal {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {key : UnitKey}
    {signal : Signal} (queued : s.queuedSignals[key]? = some signal) (scope : ScopeOccurrence) :
    Step.Enabled.idle scope ∉ Step.enabledUnits s d idle := by
  intro listed
  obtain ⟨_, _, same⟩ := (Laws.Step.enabled_heads (d := d) (idle := idle) queued).1 _ listed
  cases same

/-- **An idle check stays live across another unit apart from it**: the unit removes no place in the idle check's scope
occurrence, since the check's work lies there, so the scope occurrence stands with its Activity-local reading; and it
places no work there, since the check's removal reaches every place in it, so the scope occurrence stays idle. -/
theorem idle_stays (covers : IdleCovers hooks ctx effect) {d : Option UnitKey} {unit : ClosureUnit} {s after : State}
    {keys : List UnitKey} {x : Item} {scope : ScopeOccurrenceId} (running : s.status = .running)
    (fired : fire hooks ctx d unit s = some (.ok (keys, after))) (named : itemOf unit = some x) (other : x ≠ .idle scope)
    (live : Active s (.idle scope)) (apart : Apart' (effect s (.idle scope)) (effect s x)) :
    Active after (.idle scope) := by
  refine ⟨?_, fun u key => covers.unrun d unit s keys after x scope u running fired named other key (live.2 u key)⟩
  obtain ⟨checked, listed, rfl⟩ := live.1
  have listed' := listed
  rw [Laws.Step.idleChecks_eq] at listed'
  obtain ⟨member, keep⟩ := List.mem_filter.mp listed'
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at keep
  obtain ⟨⟨notRoot, idle⟩, local_⟩ := keep
  obtain ⟨element, at_⟩ := covers.idleAt s checked.id ⟨checked, listed, rfl⟩
  obtain ⟨removed, removes, covered⟩ := covers.idleRemoves s checked.id ⟨checked, listed, rfl⟩
  rcases covers.stays d unit s keys after x running fired named checked member with
    ⟨scope', member', same, local'⟩ | ⟨removed', removes', covered'⟩
  · refine ⟨scope', ?_, same⟩
    rw [Laws.Step.idleChecks_eq]
    refine List.mem_filter.mpr ?_
    have idle' : after.idle scope'.id = true := by
      cases busy : after.idle scope'.id with
      | true => rfl
      | false =>
        rw [same] at busy
        obtain ⟨placed, places⟩ := covers.busy d unit s keys after x checked.id running fired named idle busy
        exact absurd ⟨removes, places, covered placed⟩ ((apart.withdraws _ _).1)
    rw [same] at idle'
    simp only [member', same, notRoot, idle', local', local_, Bool.not_false, Bool.and_self, true_and]
  · exact absurd ⟨removes', at_, covered' element⟩ ((apart.withdraws _ _).2)

/-- **A queued token stays queued across another unit apart from it**: a unit taking it away makes a removal reaching
a place of the token's work. -/
theorem token_stays (covers : IdleCovers hooks ctx effect) {d : Option UnitKey} {unit : ClosureUnit} {s after : State}
    {keys : List UnitKey} {key : UnitKey} {x : Item} (running : s.status = .running)
    (fired : fire hooks ctx d unit s = some (.ok (keys, after))) (named : itemOf unit = some x)
    (other : x ≠ .token key) (live : Live s (.token key)) (apart : Apart' (effect s (.token key)) (effect s x)) :
    Live after (.token key) := by
  obtain ⟨token, queued⟩ := live
  rcases covers.tokenStays d unit s keys after x key token running fired named other queued with
    kept | reached
  · exact kept
  · obtain ⟨removed, place, reaches⟩ := reached
    obtain ⟨removes, places, inside⟩ := reaches
    exact absurd ⟨removes, places, inside⟩ ((apart.withdraws _ _).2)

/-- An enabled idle check runs while no signal is queued. -/
theorem unsignalled_of_idle {d : Option UnitKey} {s : State} {scope : ScopeOccurrenceId}
    (enabled : Enabled hooks ctx d s (.idle scope)) (key : UnitKey) : ¬ Live s (.signal key) := by
  obtain ⟨unit, outcome, fired, named⟩ := enabled
  rintro ⟨signal, queued⟩
  cases unit with
  | idle checked =>
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := List.mem_of_find?_eq_some found
    have names := List.find?_some found
    cases e with
    | idle inside =>
      rcases List.mem_append.mp listed with listed | root
      · exact idle_not_enabled_of_signal queued inside listed
      · obtain ⟨_, _, same, -⟩ := mem_rootFirst root
        cases same
    | signal => simp [ClosureUnit.names] at names
    | token => simp [ClosureUnit.names] at names
  | round => cases named
  | signal => cases named
  | token => cases named
  | finish => cases named

/-- The closure relation restricted to signal units: the drain of the signals queued from where it starts. -/
inductive Drains (hooks : Hooks) (ctx : Ctx) :
    Option UnitKey → Step.RunLog → State → Option UnitKey → Step.RunLog → State → Prop where
  | refl (draining : Option UnitKey) (log : Step.RunLog) (state : State) : Drains hooks ctx draining log state draining log state
  | step {draining draining' : Option UnitKey} {log log' : Step.RunLog} {key : UnitKey} {keys : List UnitKey} {state middle after : State} :
      state.status = .running → fire hooks ctx draining (.signal key) state = some (.ok (keys, middle)) →
      Drains hooks ctx (ClosureUnit.signal key).draining (recorded log keys) middle draining' log' after →
      Drains hooks ctx draining log state draining' log' after

/-- A drain extended by one more signal unit. -/
theorem Drains.snoc {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' middle : State} {key : UnitKey} {keys : List UnitKey}
    (drains : Drains hooks ctx d log s d' log' s') (running : s'.status = .running)
    (fired : fire hooks ctx d' (.signal key) s' = some (.ok (keys, middle))) :
    Drains hooks ctx d log s (ClosureUnit.signal key).draining (recorded log' keys) middle := by
  induction drains with
  | refl => exact .step running fired (.refl _ _ _)
  | step running' fired' _ ih => exact .step running' fired' (ih running fired)

/-- A birth parts every signal it re-roots at a group key from the idle check `idle` where the consumed item `parent`
parted from it, at the same siblings, covered by the same account. -/
def GroupParts {program : Program} (birth : Birth program Item) (live' : Item → Prop) (cover cover' : Account → Item → Prop)
    (lineage : Item → List (Branch program) → Prop) (parent idle : Item) : Prop :=
  ∀ key, birth.rerooted (.signal key) → GroupKey key → live' (.signal key) → ∀ lu li (a b : Branch program),
    lineage parent lu → lineage idle li → Parts lu li a b → cover (a.against b) parent →
    ∃ l, birth.roots (.signal key) l ∧ Parts l li a b ∧ cover' (a.against b) (.signal key)

variable {rule : Rule ctx.program}

/-- A signal drain carrying the ghost the rule derives along it (`Paired.Derived` restricted to signal units). -/
inductive GhostDrains (hooks : Hooks) (ctx : Ctx) (rule : Rule ctx.program) :
    Option UnitKey → Step.RunLog → State → Lineage ctx.program → Option UnitKey → Step.RunLog → State →
      Lineage ctx.program → Prop where
  | refl (draining : Option UnitKey) (log : Step.RunLog) (state : State) (g : Lineage ctx.program) :
      GhostDrains hooks ctx rule draining log state g draining log state g
  | step {draining draining' : Option UnitKey} {log log' : Step.RunLog} {key : UnitKey} {keys : List UnitKey} {state middle after : State}
      {g g' : Lineage ctx.program} :
      state.status = .running → fire hooks ctx draining (.signal key) state = some (.ok (keys, middle)) →
      GhostDrains hooks ctx rule (ClosureUnit.signal key).draining (recorded log keys) middle
        (rule.next draining (.signal key) state middle g) draining' log' after g' →
      GhostDrains hooks ctx rule draining log state g draining' log' after g'

/-- A ghost-carrying drain extended by one more signal unit. -/
theorem GhostDrains.snoc {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' middle : State}
    {g g' : Lineage ctx.program} {key : UnitKey} {keys : List UnitKey} (drains : GhostDrains hooks ctx rule d log s g d' log' s' g')
    (running : s'.status = .running) (fired : fire hooks ctx d' (.signal key) s' = some (.ok (keys, middle))) :
    GhostDrains hooks ctx rule d log s g (ClosureUnit.signal key).draining (recorded log' keys) middle
      (rule.next d' (.signal key) s' middle g') := by
  induction drains with
  | refl => exact .step running fired (.refl _ _ _ _)
  | step running' fired' _ ih => exact .step running' fired' (ih running fired)

/-- Every signal drain carries the derived ghost. -/
theorem ghostDrains_of_drains {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' : State}
    (drains : Drains hooks ctx d log s d' log' s') (g : Lineage ctx.program) :
    ∃ g', GhostDrains hooks ctx rule d log s g d' log' s' g' := by
  induction drains generalizing g with
  | refl => exact ⟨g, .refl _ _ _ _⟩
  | step running fired _ ih =>
    obtain ⟨g', rest⟩ := ih (rule.next _ _ _ _ g)
    exact ⟨g', .step running fired rest⟩

/-- A ghost-carrying drain after a derivation is a derivation. -/
theorem GhostDrains.derived {log : Step.RunLog} {start : State} {d0 d : Option UnitKey} {log0 log1 : Step.RunLog}
    {s0 s1 : State} {g0 g1 : Lineage ctx.program}
    (pre : Derived hooks ctx rule none log start (rule.start start) d0 log0 s0 g0)
    (drains : GhostDrains hooks ctx rule d0 log0 s0 g0 d log1 s1 g1) :
    Derived hooks ctx rule none log start (rule.start start) d log1 s1 g1 := by
  induction drains with
  | refl => exact pre
  | step running fired _ ih => exact ih (pre.snoc running fired)

/-- **The births of a token's drain beside an idle check** (K5b, under `orderInvariant`): when a token `key0` runs at
a state derived from the closure's start where the idle check of `scope` is enabled beside it, the rule's birth of it and
of every signal unit of its drain, read from the derived lineages (`GhostDrains`), keep every idle check (`Paired.Keeps`) and part each signal they re-root at a group key from that idle check
where their consumed item did (`GroupParts`). Under `declarationDepthFirst` the settle-agreement says nothing, since that
schedule admits one pick, and a token's run fires a ready join in place (`Feature.Flow.join`).

It is stated of a token's drain, not of every birth, because an idle-unit drain falsifies it: there an idle check that
descends from inside the group can be live when the group's signal is born, parting from the consumed item inside the
group, where no account covers the group's signal (scratch probes, 2026-12-08, admitted under the fixture profile with
`orderInvariant`). M4: the instances of a parallel Multi-Instance Sub-Process throw an Escalation that a non-interrupting
boundary catches into a Sub-Process S2; the finish is born in an instance's idle drain beside two idle S2 checks, one
parting at two instances, whose account (`Laws.Flow.instances`) does not ascend to the body's completion. C5: two
Sub-Process compensation handlers each throw a Signal a non-interrupting Signal Event Sub-Process S2 catches; the run's
end is born in one handler's idle drain beside the other's S2, parting at two handlers (`Laws.Flow.handlerAccount`).

K5b's discharge, per group kind:
- A Multi-Instance body's finish never lies in a token's drain. An admitted body is a User, Receive, Service, Script or
  Call Task, or a Sub-Process (`Admission/Work.lean:47-60,84`); an instance completes in its `.complete` signal
  (`Step.continueAfter`, `Step.lean:130`), which an idle unit queues for a Sub-Process instance or a called root
  (`Step.completeIdleScope`, `Step.lean:270-287`) and an input unit for a Task that waits (`Feature/Work.lean:268-279`);
  an instance of a loop marked `asyncAfter` is counted in its job anchor's `.complete`, which only that job's input unit
  queues (`Feature.Subscriptions.fireJob`, R-04), as every job's;
  an empty collection completes the body with no run record (`Feature/MultiInstance.lean:225-228`), so with no group key
  (`Step.finishOf?`, `Step/Finish.lean:32-41`).
- A compensation readiness in a token's drain has its run's `.compensate` in that drain, by induction over the run's
  joins: a readiness runs once its last awaited handler completes, a none Task handler completes at once, and every other
  handler completes only in an idle or an input unit, so each awaited handler began in the drain, from the run's start or
  from a readiness in it. The idle check beside the token is older than the run, so it parts from the run's start where
  the token did, above the run. The discharge re-roots the readiness at the lineage the ghost gave the run's
  `.compensate` signal, extended by a fresh tag of the compensating fan-out that signal queued, ordered against every
  handler's tag, so `Birth.Valid.rerootParted` holds against the run's own items at an ordered pair, whose accounts
  `Ghost.FanOut` leaves free, and the readiness keeps the parting above the run; it is a re-rooted item, so no
  `Birth.Provenance` obligation reads it, and `Keeps.signals` admits it at its readiness key. The parting's account covers
  the readiness, since the branch walk through the Compensation throw passes its handlers to the thrower's completion
  (`Laws.Flow.Besides.trigger`).

The scratch models C1 (`X → Y → fork → S | Compensation End`, none Task handlers) and C2 (`X | Y → join → fork → S |
Compensation End`) exercise it: the token to the End runs beside S's enabled idle check, and its drain ends in the run's
readiness. -/
def GroupDrains (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop) (rule : Rule ctx.program)
    (log : Step.RunLog) (start : State) : Prop :=
  ctx.program.options.branchSchedule = .orderInvariant →
  ∀ d0 log0 s0 g0 key0 keys0 mid0 scope, Derived hooks ctx rule none log start (rule.start start) d0 log0 s0 g0 →
    s0.status = .running → Together hooks ctx d0 s0 (.token key0) (.idle scope) →
    fire hooks ctx d0 (.token key0) s0 = some (.ok (keys0, mid0)) →
    (Keeps (rule.birth d0 (.token key0) s0 mid0 g0) (Active s0) ∧
      GroupParts (rule.birth d0 (.token key0) s0 mid0 g0) (Active mid0) (cover s0) (cover mid0) g0 (.token key0)
        (.idle scope)) ∧
    ∀ d log' s g key keys after,
      GhostDrains hooks ctx rule none (recorded log0 keys0) mid0 (rule.next d0 (.token key0) s0 mid0 g0) d log' s g →
      s.status = .running → fire hooks ctx d (.signal key) s = some (.ok (keys, after)) →
      Keeps (rule.birth d (.signal key) s after g) (Active s) ∧
        GroupParts (rule.birth d (.signal key) s after g) (Active after) (cover s) (cover after) g (.signal key)
          (.idle scope)

/-- A birth of a token's drain carries the cascade's invariant: every live signal after it parts from the surviving
idle check at the siblings `a` and `b` where every live signal before it and its consumed item did, a born one through
`Ghost.Birth.Valid.bornAt`, a re-rooted one through `GroupParts`. -/
theorem drainParts {program : Program} {birth : Birth program Item} {live live' : Item → Prop}
    {cover cover' : Account → Item → Prop} {lineage : Item → List (Branch program) → Prop} {parent : Item}
    (valid : birth.Valid live live' cover cover' lineage parent) (keeps : Keeps birth live)
    {scope : ScopeOccurrenceId} (grouped : GroupParts birth live' cover cover' lineage parent (.idle scope))
    (wasIdle : live (.idle scope)) (isIdle : live' (.idle scope)) {lu idle : List (Branch program)} {a b : Branch program}
    (inU : lineage parent lu) (inIdle : lineage (.idle scope) idle) (parts : Parts lu idle a b)
    (covered : cover (a.against b) parent)
    (signals : ∀ key, live (.signal key) → ∃ l, lineage (.signal key) l ∧ Parts l idle a b ∧ cover (a.against b) (.signal key))
    (key : UnitKey) (liveY : live' (.signal key)) :
    ∃ l, birth.lineage lineage parent (.signal key) l ∧ Parts l idle a b ∧ cover' (a.against b) (.signal key) := by
  have idleSurvives := keeps.idles scope wasIdle
  by_cases rooted : birth.rerooted (.signal key)
  · obtain ⟨l, inRoots, partsY, coverY⟩ :=
      grouped key rooted (keeps.signals key rooted) liveY lu idle a b inU inIdle parts covered
    exact ⟨l, .inl ⟨rooted, inRoots⟩, partsY, coverY⟩
  by_cases born : birth.born (.signal key)
  · exact valid.bornAt liveY rooted born isIdle idleSurvives inU inIdle parts covered
  · have survives : birth.Survives (.signal key) := ⟨rooted, born⟩
    obtain ⟨was, kept⟩ := valid.survives _ liveY survives
    obtain ⟨l, inY, partsY, coverY⟩ := signals key was
    exact ⟨l, Birth.lineage_survives survives inY, partsY, kept _ coverY⟩

variable {bounded : State → Region → (Place → Prop) → Prop} {log : Step.RunLog} {start : State}

/-- The idle check stays live along a token's drain whose every live signal parts from it at the unordered siblings
`a` and `b`: each is apart from it, and each birth of the drain carries the parting (`drainParts`). -/
theorem drains_idle
    (steps : Steps hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule log start)
    (started : StartHolds ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule start)
    (groups : GroupDrains hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule log start)
    (covers : IdleCovers hooks ctx effect) (apart : Apart ctx.program)
    (exposed : ExposedPairs hooks ctx bounded effect rule log start)
    (scheduled : ctx.program.options.branchSchedule = .orderInvariant) {d0 : Option UnitKey} {log0 : Step.RunLog}
    {s0 mid0 : State} {g0 : Lineage ctx.program} {key0 : UnitKey} {keys0 : List UnitKey} {scope : ScopeOccurrenceId}
    (reach0 : Derived hooks ctx rule none log start (rule.start start) d0 log0 s0 g0)
    (running0 : s0.status = .running) (together0 : Together hooks ctx d0 s0 (.token key0) (.idle scope))
    (fired0 : fire hooks ctx d0 (.token key0) s0 = some (.ok (keys0, mid0)))
    {idle : List (Branch ctx.program)} {a b : Branch ctx.program} (free : ¬ a.Ordered b)
    (concurrent : Concurrent ctx.program a.fan.mechanism (a.against b) (b.against a) ∨
      Concurrent ctx.program a.fan.mechanism (b.against a) (a.against b))
    {d d' : Option UnitKey} {log' log'' : Step.RunLog} {s after : State} {g g' : Lineage ctx.program}
    (drains : GhostDrains hooks ctx rule d log' s g d' log'' after g')
    (before : GhostDrains hooks ctx rule none (recorded log0 keys0) mid0 (rule.next d0 (.token key0) s0 mid0 g0) d log' s g)
    (live : Active s (.idle scope)) (inIdle : g (.idle scope) idle)
    (idleCover : Sound ctx.program (bounded s) (b.against a) (effect s (.idle scope)))
    (signals : ∀ key, Live s (.signal key) → ∃ l, g (.signal key) l ∧ Parts l idle a b ∧
      Sound ctx.program (bounded s) (a.against b) (effect s (.signal key))) :
    Active after (.idle scope) := by
  induction drains with
  | refl => exact live
  | @step d₁ _ log₁ _ key keys s middle _ g _ running fired _ ih =>
    have derived : Derived hooks ctx rule none log start (rule.start start) d₁ log₁ s g :=
      GhostDrains.derived (reach0.snoc running0 fired0) before
    have holds := holds_derived steps started derived
    have liveC : Live s (.signal key) := live_of_fire fired (itemOf_signal key)
    obtain ⟨lc, inC, partsC, coverC⟩ := signals key liveC
    have distinct : Item.signal key ≠ .idle scope := fun same => by cases same
    have forth := exposed _ _ s g _ _ _ _ a b derived distinct liveC live inC inIdle partsC free
    have back := exposed _ _ s g _ _ _ _ b a derived (Ne.symm distinct) live liveC inIdle inC partsC.symm
      (partsC.sibling.unordered free)
    have apartC : Apart' (effect s (.signal key)) (effect s (.idle scope)) := by
      rcases concurrent with forward | backward
      · exact apart'_of_concurrent apart forward coverC idleCover forth back
      · exact (apart'_of_concurrent apart backward idleCover coverC back forth).symm
    have live' := idle_stays covers running fired (itemOf_signal key) distinct live apartC.symm
    have valid := steps.births _ _ _ _ _ _ _ _ derived running fired (itemOf_signal key) holds
    obtain ⟨keeps, grouped⟩ :=
      (groups scheduled d0 log0 s0 g0 key0 keys0 mid0 scope reach0 running0 together0 fired0).2 _ _ s g key keys middle before
        running fired
    have idleSurvives := keeps.idles scope live
    exact ih (before.snoc running fired) live' (Birth.lineage_survives idleSurvives inIdle)
      ((valid.survives (.idle scope) live' idleSurvives).2 _ idleCover)
      (drainParts valid keeps grouped live live' inC inIdle partsC coverC signals)

/-- **An idle check enabled together with a token stays live across the token and its whole signal drain**
(`orderInvariant`): the signals the token's run queues, and those they queue in turn, each part from the idle check
where the token did and are apart from it. -/
theorem idle_drains
    (steps : Steps hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule log start)
    (started : StartHolds ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule start)
    (groups : GroupDrains hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule log start)
    (covers : IdleCovers hooks ctx effect) (apart : Apart ctx.program)
    (unordered : Unordered hooks ctx rule log start) (exposed : ExposedPairs hooks ctx bounded effect rule log start)
    (scheduled : ctx.program.options.branchSchedule = .orderInvariant) {d d' : Option UnitKey}
    {log' log'' : Step.RunLog} {s middle after : State} {key : UnitKey} {keys : List UnitKey} {scope : ScopeOccurrenceId}
    (reach : Reaches hooks ctx none log start d log' s) (together : Together hooks ctx d s (.token key) (.idle scope))
    (running : s.status = .running) (fired : fire hooks ctx d (.token key) s = some (.ok (keys, middle)))
    (drains : Drains hooks ctx none (recorded log' keys) middle d' log'' after)
    (unrun : ∀ u, UnitKey.idleUnit? scope = some u → s.transitions.contains u = false) : Active after (.idle scope) := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := rule) reach (rule.start start)
  have holds := holds_derived steps started derived
  have liveT := live_of_enabled together.2.1
  have liveI : Active s (.idle scope) := ⟨live_of_enabled together.2.2, unrun⟩
  obtain ⟨parting⟩ := holds.parted (.token key) (.idle scope) liveT liveI together.1
  have free := unordered _ _ _ _ _ _ _ _ _ _ derived together parting.inLeft parting.inRight parting.parts
  have concurrent := parting.paired free
  have forth := exposed _ _ _ _ _ _ _ _ _ _ derived together.1 liveT liveI parting.inLeft parting.inRight
    parting.parts free
  have back := exposed _ _ _ _ _ _ _ _ _ _ derived (Ne.symm together.1) liveI liveT parting.inRight parting.inLeft
    parting.parts.symm (parting.parts.sibling.unordered free)
  have apartT : Apart' (effect s (.token key)) (effect s (.idle scope)) := by
    rcases concurrent with forward | backward
    · exact apart'_of_concurrent apart forward parting.coverLeft parting.coverRight forth back
    · exact (apart'_of_concurrent apart backward parting.coverRight parting.coverLeft back forth).symm
  have live' := idle_stays covers running fired (itemOf_token key) (fun same => by cases same) liveI apartT.symm
  have valid := steps.births _ _ _ _ _ _ _ _ derived running fired (itemOf_token key) holds
  obtain ⟨keeps, grouped⟩ := (groups scheduled d log' s g key keys middle scope derived running together fired).1
  have idleSurvives := keeps.idles scope liveI
  obtain ⟨g', ghostDrains⟩ := ghostDrains_of_drains (rule := rule) drains (rule.next d (.token key) s middle g)
  exact drains_idle steps started groups covers apart exposed scheduled derived running together fired free concurrent
    ghostDrains (.refl _ _ _ _) live' (Birth.lineage_survives idleSurvives parting.inRight)
    ((valid.survives (.idle scope) live' idleSurvives).2 _ parting.coverRight)
    (drainParts valid keeps grouped liveI live' parting.inLeft parting.inRight parting.parts parting.coverLeft
      fun key' was => absurd was (unsignalled_of_idle together.2.2 key'))

end Kernel.Proofs.Concurrency.Idle
