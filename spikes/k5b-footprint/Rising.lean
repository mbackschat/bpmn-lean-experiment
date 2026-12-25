module

public import Neighbours
public import Raised
import all Neighbours
import all Raised
import all Queues
import all Kinds
import all Taken
import all Kernel.Feature.Propagation
import all Blending
import all Hearing
import all Overheard
import all Crossing
import all Mixing
import all Waking
import all Offered
import all Offer
import all Bounded
import all Ends
import all Accuracy
import all AccuracyLaws
import all Stands
import all Kernel.Feature.Subscriptions.Conditions
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Kinds
import all Tells
import all Stretch
import all EqualLeave
import all EqualBound
import all EqualIndex
import all Kernel.Proofs.Concurrency.Absence
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
import all Pair
import all Batches
import all Grid
import all Begun
import all Stays
import all Exchange

/-! # Spike (K5b, sixth pilot): a raise, as a whole unit

The raise that a boundary of the Sub-Process it stands in catches, or an interrupting Event Sub-Process of it: `raise_held` gives its body, this module the unit. It
writes nothing (`raise_writes_nothing`), works in a region its host owns, as a firing does, and queues what `decide` answers. So it is a `Neighbour`,
and is exchanged with each of the ten kinds, with a completion conditions hear and with another raise by the theorems there. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes K5bRaised K5bQueues K5bSignalled K5bStages K5bBreaks K5bFires K5bInterrupts K5bFired
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open Kernel.Feature.Propagation (boundariesOf best?)
open K5bWaking (conditionReads)
open K5bBegins (runs_answer)
open K5bAccuracy (Wired Raises)

local instance waitsRising : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {raised : Raised} {origin : Origin} {verdict : Verdict} {h : OccurrenceId}

/-! ## What it queues -/

/-- A signal that completes nothing and changes no variable. -/
inductive Soft : Signal → Prop where
  | cancel (id) : Soft (.cancel id)
  | occur (element scope leave) : Soft (.occur element scope leave [] .outward [])
  | begin (request) : Soft (.begin request)

theorem firing_soft {boundary : Boundary} {host : Option OccurrenceId} {scope : ScopeOccurrenceId} : ∀ signal ∈ firing boundary host scope, Soft signal := fun signal inside => by
  unfold firing at inside
  rcases List.mem_append.mp inside with inside | inside
  · split at inside
    · cases List.mem_singleton.mp inside; exact .cancel _
    · cases inside
    · cases inside
  · cases List.mem_singleton.mp inside; exact .occur _ _ _

/-- **A raise from no Activity that is caught by what interrupts queues only such signals**, all of them behind the withdrawal. -/
theorem decide_soft (hostless : origin.host = none) (decided : K5bRaised.decide ctx raised origin s = .ok verdict) {x : ScopeOccurrenceId} (based : verdict.base = some x) :
    verdict.before = [] ∧ ∀ signal ∈ verdict.after, Soft signal := by
  have leaves : ∀ removed, leaving ctx origin removed s = .ok [] := fun removed => by unfold leaving; rw [hostless]
  have spends : ∀ {made}, spent ctx raised origin s = .ok made → made.base = none := fun {made} ran => by
    unfold spent at ran
    cases raised with
    | error code message =>
      dsimp only at ran
      split at ran
      · rw [leaves] at ran; cases ran; rfl
      · rw [leaves] at ran; simp only [Except.bind] at ran; split at ran <;> cases ran; rfl
    | escalation _ => dsimp only at ran; rw [leaves] at ran; cases ran; rfl
    | cancel => cases ran
  have levels : ∀ {occurrence made}, level ctx raised origin s occurrence = some (.ok made) → made.base = some x → made.before = [] ∧ ∀ signal ∈ made.after, Soft signal := fun {occurrence made} found based => by
    unfold level at found
    split at found
    · rw [leaves] at found
      simp only [Except.map, Option.some.injEq, Except.ok.injEq] at found
      subst found
      have on := based
      dsimp only at on
      split at on
      · rename_i interrupts
        refine ⟨rfl, fun signal inside => ?_⟩
        simp only [interrupts, ite_true] at inside
        cases List.mem_singleton.mp inside; exact .begin _
      · cases on
    · rw [leaves] at found
      simp only [Except.map, Option.some.injEq, Except.ok.injEq] at found
      subst found
      have on := based
      dsimp only at on
      split at on
      · rename_i interrupts
        refine ⟨rfl, fun signal inside => ?_⟩
        simp only [interrupts, ite_true, List.append_nil] at inside
        exact firing_soft signal inside
      · cases on
    · cases found
  have climbs : ∀ fuel current, climb ctx raised origin s fuel current = .ok verdict → verdict.before = [] ∧ ∀ signal ∈ verdict.after, Soft signal := fun fuel => by
    induction fuel with
    | zero => intro current ran; rw [spends (by simpa only [climb] using ran)] at based; cases based
    | succ fuel ih =>
      intro current ran
      cases current with
      | none => rw [spends (by simpa only [climb] using ran)] at based; cases based
      | some current =>
        unfold climb at ran
        split at ran
        · cases ran
        · rename_i occurrence _
          cases at_ : level ctx raised origin s occurrence with
          | none => rw [at_] at ran; exact ih _ ran
          | some made =>
            rw [at_] at ran
            cases (show made = .ok verdict from ran)
            exact levels at_ based
  unfold K5bRaised.decide at decided
  rw [hostless] at decided
  exact climbs _ _ decided

theorem soft_ungrouped {batch : List Signal} (soft : ∀ signal ∈ batch, Soft signal) : Ungrouped ctx (fun _ => True) batch where
  keys t _ signal inside := by
    have none_ : finishOf? ctx t (signalWork Registry.hooks ctx signal) = none := by
      unfold finishOf?
      cases ctx.program.options.branchSchedule with
      | declarationDepthFirst => rfl
      | orderInvariant => cases soft signal inside <;> rfl
    have ready : readyKey? t (signalWork Registry.hooks ctx signal) = .ok none := by cases soft signal inside <;> rfl
    simp only [groupKey?, finishKey?, none_, ready, bind, Except.bind]
  ordered t := by
    induction batch with
    | nil => rfl
    | cons first rest ih =>
      have still : (signalWork Registry.hooks ctx first).changes = false := by cases soft first (.head _) <;> rfl
      simp only [List.map_cons, writeAheadOfEnd, still, Bool.false_and, Bool.false_or]
      exact ih fun signal inside => soft signal (.tail _ inside)

theorem soft_lone {batch : List Signal} (soft : ∀ signal ∈ batch, Soft signal) (t : State) (left : Batched batch t) : absorb Registry.hooks ctx 0 t = .ok t := by
  unfold absorb
  rw [left.signals, List.drop_zero]
  split
  · rename_i sole
    have : (signalWork Registry.hooks ctx sole).completion = false := by cases soft sole (.head _) <;> rfl
    simp only [this, Bool.false_and, Bool.false_eq_true, ite_false]
  · rfl

/-! ## What it starts from -/

/-- What a raise is, whatever the state: thrown by an Event, not by an Activity, and by no handler. -/
structure Throw (ctx : Ctx) (raised : Raised) (origin : Origin) (verdict : Verdict) : Prop where
  uncancelled : raised.isCancel = false
  undecided : origin.decided = none
  bare : origin.offers = []
  hostless : origin.host = none
  critical : Critical ctx raised
  /-- It is caught at the scope occurrence it stands in, by what interrupts. -/
  based : verdict.base = some origin.scope

/-- The states it runs in. -/
structure Rises (ctx : Ctx) (v : UnitKey) (raised : Raised) (origin : Origin) (verdict : Verdict) (u : State) : Prop where
  site : Site ctx v (.raise raised origin) u
  stands : origin.scope ∈ scopeIds u
  runless : u.slots.compensation.runMap = ∅
  decided : K5bRaised.decide ctx raised origin u = .ok verdict

/-- Those of them alike to `s` in what the raise withdraws. -/
structure Risen (ctx : Ctx) (v : UnitKey) (raised : Raised) (origin : Origin) (verdict : Verdict) (s u : State) : Prop where
  rises : Rises ctx v raised origin verdict u
  held : ∀ id : OccurrenceId, atOrBelow origin.scope id.scope = true → u.slots.heldMap[id]? = s.slots.heldMap[id]?

/-- What its body runs in. -/
structure Aloft (ctx : Ctx) (v : UnitKey) (raised : Raised) (origin : Origin) (verdict : Verdict) (s u : State) : Prop where
  raising : Raising ctx raised origin s u
  decided : K5bRaised.decide ctx raised origin u = .ok verdict
  issuing : u.issuing = v
  batches : Batched [] u

theorem Throw.raisable (throw : Throw ctx raised origin verdict) {u : State} (runless : u.slots.compensation.runMap = ∅) (drained : u.draft.offered = u.writes.length) : Raisable ctx raised origin u :=
  ⟨throw.uncancelled, throw.undecided, throw.bare, fun some_ => (by rw [throw.hostless] at some_; cases some_), drained, runless⟩

theorem reads_taken {c : Cell} (read : DecideReads raised origin s c) : c.Agree s (taken v s) := by
  refine taken_agree (fun same => ?_) fun same => ?_ <;> subst same <;> cases read with
  | placed placed => cases placed
  | named _ named => simpa using named_shape named

theorem Rises.taken (throw : Throw ctx raised origin verdict) (rises : Rises ctx v raised origin verdict u) : K5bRaised.decide ctx raised origin (taken v u) = .ok verdict :=
  (decide_seen throw.critical rises.site.rest.formed (taken_formed rises.site) rises.stands rises.stands fun _ read => reads_taken read).trans rises.decided

theorem Risen.aloft (throw : Throw ctx raised origin verdict) (at_ : Rises ctx v raised origin verdict s) (risen : Risen ctx v raised origin verdict s u) : Aloft ctx v raised origin verdict (taken v s) (taken v u) := by
  have run := risen.rises.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  refine ⟨⟨taken_formed risen.rises.site, risen.rises.stands, throw.raisable risen.rises.runless ?_, fun x ⟨made, decided, based⟩ => ?_⟩, risen.rises.taken throw, rfl, ⟨run.2.2.2.1, run.2.2.1, run.2.2.2.2.1, run.2.2.2.2.2.1⟩⟩
  · show u.draft.offered = u.writes.length
    rw [run.2.2.2.2.2.1, run.2.2.2.2.2.2]; rfl
  · cases (at_.taken throw).symm.trans decided
    cases throw.based.symm.trans based
    exact risen.held

/-! ## Its body -/

theorem dispatch_raise (throw : Throw ctx raised origin verdict) (u : State) :
    ∃ place : Failure → Failure, dispatchSignal Registry.hooks ctx (.raise raised origin) u = ((Registry.hooks.raise ctx raised origin u).map (·.1)).mapError place := by
  refine ⟨locate (some origin.element), ?_⟩
  have quiet : ∀ j, Registry.hooks.written ctx [] j = .ok j := fun j => by
    rw [Laws.Registry.hooks_written]
    unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside
    rfl
  unfold dispatchSignal SignalWork.perform
  simp only [signalWork, stale, gone, SignalWork.occurrences, List.any_nil, List.find?_nil, Bool.or_false, Bool.false_eq_true, ite_false, throw.bare, quiet, ite_self]
  cases Registry.hooks.raise ctx raised origin u <;> rfl

/-- The withdrawal touches what is held and the indexes that count it. -/
theorem withdraw_form (wired : Wired ctx) (x : ScopeOccurrenceId) (u : State) (runless : u.slots.compensation.runMap = ∅) (keyed : HeldKeyed u.slots.heldMap) : ∃ heldMap busyCount reachIn reporting idled,
    withdraw Registry.propagationHooks ctx (some x) u = { u with slots := { u.slots with heldMap }, busyCount, reachIn, reporting, idled } ∧ (∀ (id : OccurrenceId) entry, heldMap[id]? = some entry → u.slots.heldMap[id]? = some entry) ∧
      (NoZero u.busyCount → NoZero busyCount) ∧ (NoEmpty u.reachIn → NoEmpty reachIn) := by
  have dropped : Registry.propagationHooks.dropRuns ctx x u = { u with reporting := (u.dropRuns (u.inside x)).reporting } := by
    rw [wired.raises.drops]
    unfold Feature.Compensation.dropWithin
    rw [dropRuns_eq, drop_runless runless]
  unfold withdraw
  dsimp only
  rw [dropped, withdrawHeld_eq_of (s := { u with reporting := (u.dropRuns (u.inside x)).reporting }) keyed]
  refine ⟨_, _, _, _, _, rfl, fun id entry found => ?_, fun full => full.unmark, fun full => full.reachUnmark⟩
  rw [Std.ExtTreeMap.getElem?_filter'] at found
  exact (Option.filter_eq_some_iff.mp found).1

theorem queue_form (signals : List Signal) : ∀ u : State, queue signals u = { u with batchSignals := u.batchSignals ++ signals } := by
  induction signals with
  | nil => intro u; unfold queue; simp
  | cons first rest ih => intro u; show queue rest (u.signal first) = _; rw [ih]; simp [signal_eq]

/-- What the body leaves. -/
theorem raise_left (wired : Wired ctx) (throw : Throw ctx raised origin verdict) (at_ : Aloft ctx v raised origin verdict s u) (ran : dispatchSignal Registry.hooks ctx (.raise raised origin) u = .ok t) :
    ∃ heldMap busyCount reachIn reporting idled draft, t = { u with slots := { u.slots with heldMap }, busyCount, reachIn, reporting, idled, draft, batchSignals := verdict.after } ∧
      (∀ (id : OccurrenceId) entry, heldMap[id]? = some entry → u.slots.heldMap[id]? = some entry) ∧ (NoZero u.busyCount → NoZero busyCount) ∧ (NoEmpty u.reachIn → NoEmpty reachIn) := by
  obtain ⟨place, same⟩ := dispatch_raise throw u
  have eq := raise_eq wired.raises (by rw [wired.options]; rfl) at_.raising.raisable
  rw [at_.decided] at eq
  rw [same, show Registry.hooks.raise ctx raised origin u = _ from (by simpa only [Registry.hooks] using eq)] at ran
  cases ran
  obtain ⟨before, _⟩ := decide_soft throw.hostless at_.decided throw.based
  obtain ⟨heldMap, busyCount, reachIn, reporting, idled, form, fewer, busy, reach⟩ := withdraw_form wired origin.scope u at_.raising.raisable.runless at_.raising.formed.rangeKeyed.held
  dsimp only [enact]
  rw [throw.based, before, form, queue_form]
  unfold carry
  split
  · rw [carryUnoffered_eq, queue_form]
    exact ⟨heldMap, busyCount, reachIn, reporting, idled, { u.draft with offered := u.writes.length }, by simp [at_.batches.signals], fewer, busy, reach⟩
  · rw [queue_form]
    exact ⟨heldMap, busyCount, reachIn, reporting, idled, u.draft, by simp [at_.batches.signals], fewer, busy, reach⟩

theorem raise_works (wired : Wired ctx) (throw : Throw ctx raised origin verdict) (soft : ∀ signal ∈ verdict.after, Soft signal) (s : State) :
    Works ctx v (.raise raised origin) (Aloft ctx v raised origin verdict s) (fun _ => True) verdict.after where
  leaves u t at_ ran := by
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := raise_left wired throw at_ ran
    exact ⟨⟨rfl, at_.batches.tokens, at_.batches.intents, at_.batches.unwritten⟩, at_.issuing, trivial⟩
  lone := soft_lone soft
  journals _ _ _ _ _ _ := trivial
  ungrouped := soft_ungrouped soft

/-! ## The unit -/

/-- What it touches. -/
def riseCells (ctx : Ctx) (v : UnitKey) (raised : Raised) (origin : Origin) (s : State) : Foot := around v (raiseCells ctx raised origin (taken v s))

/-- **A raise's whole unit runs in its cells.** -/
theorem rise_runs (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (throw : Throw ctx raised origin verdict) (at_ : Rises ctx v raised origin verdict s) :
    Runs (Risen ctx v raised origin verdict s) (lift (act ctx v (.raise raised origin))) (riseCells ctx v raised origin s) s := by
  have start : Risen ctx v raised origin verdict s s := ⟨at_, fun _ _ => rfl⟩
  have aloft := start.aloft throw at_
  have soft := (decide_soft throw.hostless at_.decided throw.based).2
  refine signal_unit wired unseeded raise_covers (fun u risen => ⟨risen.rises.site, risen.aloft throw at_⟩) start ?_ (raise_works wired throw soft (taken v s))
  have body := (raise_held wired throw.critical aloft.raising rfl).1
  have fst : Runs (Raising ctx raised origin (taken v s)) (andThen (Registry.hooks.raise ctx raised origin) fun _ u => .ok (u, ())) (raiseCells ctx raised origin (taken v s)) (taken v s) :=
    Runs.next (Then := fun _ => True) raise_covers body aloft.raising (fun t _ _ => runs_answer raise_covers (q := fun _ => ()) fun _ _ _ => rfl) fun _ _ _ _ _ _ => trivial
  refine Runs.relabel (fst.on aloft (fun _ held => held.raising) fun _ _ => rfl) aloft fun u _ => ?_
  obtain ⟨place, same⟩ := dispatch_raise throw u
  refine ⟨place, ?_⟩
  unfold lift andThen
  rw [same]
  cases Registry.hooks.raise ctx raised origin u <;> rfl

/-- What it leaves. -/
theorem rise_left (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (throw : Throw ctx raised origin verdict) (at_ : Rises ctx v raised origin verdict s) (ran : act ctx v (.raise raised origin) s = .ok t) :
    (Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})) ∧ t.scopeMap = s.scopeMap ∧ t.variables = s.variables ∧ t.openItems = s.openItems ∧ t.occurrenceMap = s.occurrenceMap ∧ t.queuedTokens = s.queuedTokens ∧
      ∃ heldMap : TreeMap OccurrenceId HeldEntry compare, t.slots = { s.slots with heldMap } ∧ ∀ (id : OccurrenceId) entry, heldMap[id]? = some entry → s.slots.heldMap[id]? = some entry := by
  have start : Risen ctx v raised origin verdict s s := ⟨at_, fun _ _ => rfl⟩
  have aloft := start.aloft throw at_
  obtain ⟨made, dispatched, -, rfl⟩ := act_ended wired unseeded (raise_works wired throw (decide_soft throw.hostless at_.decided throw.based).2 (taken v s)) at_.site aloft ran
  obtain ⟨heldMap, busyCount, reachIn, reporting, idled, draft, rfl, fewer, busy, reach⟩ := raise_left wired throw aloft dispatched
  have rest := at_.site.rest
  have small : Compact { taken v s with slots := { s.slots with heldMap }, busyCount, reachIn, reporting, idled, draft, batchSignals := verdict.after } :=
    ⟨busy rest.compact.busyCount, rest.compact.calledIn, rest.compact.offerRounds, rest.compact.tokensIn, reach rest.compact.reachIn, rest.compact.registry⟩
  have same := ended_same (v := v) (next := .raise raised origin) (s := { taken v s with slots := { s.slots with heldMap }, busyCount, reachIn, reporting, idled, draft, batchSignals := verdict.after })
  exact ⟨⟨ended_compact small, rfl, ended_running⟩, same.1, (ended_frame (v := v) (next := .raise raised origin)).2, same.2.2.2.1, same.2.2.2.2.1, ended_tokens (by exact aloft.batches.tokens), heldMap, same.2.2.2.2.2.1, fewer⟩

/-! ## As a neighbour -/

/-- What the exchange knows of a pending raise: it stands in a scope occurrence `h` owns. -/
structure Raises' (ctx : Ctx) (v : UnitKey) (raised : Raised) (origin : Origin) (verdict : Verdict) (h : OccurrenceId) (s : State) : Prop where
  throw : Throw ctx raised origin verdict
  unseeded : v ≠ .ofRoot .seed
  rises : Rises ctx v raised origin verdict s
  untokened : s.queuedTokens[v]? = none
  owned : origin.scope ∈ s.owners.getD h ∅
  seated : h.scope ∈ s.scopeMap
  /-- An Escalation's throw stands where it was thrown, and so goes with the region. -/
  thrown : ¬ Errs raised → ∀ id, origin.thrower = some id → id.scope = origin.scope ∧ ∃ o, s.occurrenceMap[id]? = some o
  /-- What waits for the host itself hangs nowhere. -/
  waits : ∀ item : OpenItem, s.openItems[item.id]? = some item → item.id.occurrence = h → item.attachedTo = none
  interior : ∀ y ∈ s.owners.getD h ∅, ∀ entry, s.scopeMap[y]? = some entry → Interior ctx.program entry

/-- It works on its host, as a firing at that host's boundary does. -/
abbrev raiseOwn (h : OccurrenceId) : Own := ⟨h.scope, some h, false⟩
abbrev raiseEffect (ctx : Ctx) (h : OccurrenceId) (s : State) : Effect := hostEffect ctx h.element h (fun _ => h.element) s

/-- Its cells, with those it asks of the state it starts from. -/
def riseWide (ctx : Ctx) (v : UnitKey) (raised : Raised) (origin : Origin) (s : State) : Foot := ⟨fun c => (riseCells ctx v raised origin s).reads c ∨ c = .token v, (riseCells ctx v raised origin s).writes⟩

/-- A step keeps what holds of the whole state. -/
theorem rise_whole (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (rises : Rises ctx v raised origin verdict s) (untokened : s.queuedTokens[v]? = none) (bound : VarsBound t)
    (ran : act ctx v (.raise raised origin) s = .ok t) : Whole ctx t := by
  obtain ⟨raw, step, rfl⟩ := act_steps rises.site.queued ran
  exact ⟨K5bFired.Mixed.unreport wired (whole.mixed.step wired asked (fun _ _ _ _ found => by rw [untokened] at found; cases found) (.fired step)),
    K5bGeneral.unreported_calls (K5bGeneral.calls_mixed ⟨whole.mixed.placed.1, whole.calls⟩ whole.mixed.between (.fired step)), whole.references, whole.apart, bound⟩

/-- **It adds nothing.** -/
theorem rise_adds (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (throw : Throw ctx raised origin verdict) (at_ : Rises ctx v raised origin verdict s) (ran : act ctx v (.raise raised origin) s = .ok t) (p : Own) : Adds p s t := by
  obtain ⟨⟨compact, quiet, running⟩, scopes, variables, items, records, tokens, heldMap, slots, fewer⟩ := rise_left wired unseeded throw at_ ran
  exact {
    compact, quiet, running
    runless := fun none_ => by rw [slots]; exact none_
    bound := fun bound y stands => by rw [variables]; exact bound y (scopes ▸ stands)
    items := fun key item found => .inl ⟨item, items ▸ found, rfl⟩
    records := fun id o found => .inl ⟨o, records ▸ found⟩
    scopes := fun y entry found => .inl (scopes ▸ found)
    steady := fun y entry found => .inl (scopes ▸ found)
    held := fun id entry found => .inl ⟨entry, fewer id entry (by rw [slots] at found; exact found)⟩
    parked := fun id flow found => .inl ⟨flow, by rw [slots] at found; exact found⟩
    tokens := fun unit token found => .inl (tokens ▸ found)
    retained := fun issue record found => .inl ⟨record, by rw [slots] at found; exact found, rfl⟩
    bodies := fun id run found => .inl ⟨run, by rw [slots] at found; exact found, rfl⟩ }

theorem Raises'.told (wired : Wired ctx) (known : Raises' ctx v raised origin verdict h s) : Told (conditionReads ctx) ctx.program v s (raiseEffect ctx h s) (riseCells ctx v raised origin s) := by
  have start : Risen ctx v raised origin verdict s s := ⟨known.rises, fun _ _ => rfl⟩
  have aloft := start.aloft known.throw known.rises
  have formed := known.rises.site.rest.formed
  refine around_told ((raise_held wired known.throw.critical aloft.raising rfl).2 _ {
    placed := ⟨⟨origin.scope, h.element⟩, .inr ⟨origin.scope, known.owned, rfl⟩, rfl⟩
    hosted := fun host hosted => by rw [known.throw.hostless] at hosted; cases hosted
    framed := fun host hosted => by rw [known.throw.hostless] at hosted; cases hosted
    thrown := fun calm id thrown => by
      obtain ⟨lies, o, record⟩ := known.thrown calm id thrown
      have drops := breaking_drops (ctx := ctx) (s := taken v s) (home := (· = ⟨h.scope, h.element⟩)) (acts := (· = h)) (anchor := (· = h.element)) (region := (· ∈ s.owners.getD h ∅)) (element := fun _ => h.element) known.owned (owned_stands formed known.owned) (known.interior _ known.owned)
      exact .removing drops.1 drops.2 (fun no => no) nofun nofun (.record (atOrBelow_suffix.mpr (lies ▸ List.suffix_refl _)) record)
    drops := fun x ⟨made, decided, based⟩ => by
      cases (known.rises.taken known.throw).symm.trans decided
      cases known.throw.based.symm.trans based
      exact breaking_drops (s := taken v s) known.owned (owned_stands formed known.owned) (known.interior _ known.owned) })

/-- **A raise tells its cells**, as a firing does. -/
theorem Raises'.tells (wired : Wired ctx) (known : Raises' ctx v raised origin verdict h s) : Tells (conditionReads ctx) ctx.program v (raiseOwn h) (raiseEffect ctx h s) (riseWide ctx v raised origin s) s := by
  have told := known.told wired
  have plain : ∀ {c}, (riseWide ctx v raised origin s).reads c → (∀ y name, c ≠ .binding y name) ∧ ∀ p, c ≠ .itemsWhere p := fun {c} read => by
    refine ⟨fun y name same => ?_, fun p same => ?_⟩ <;> subst same
    · rcases read with (rim | no | read | ⟨_, _, written, _⟩) | no
      · cases rim
      · cases no
      · cases read with
        | placed placed => cases placed
        | named _ named => exact named_unbound named
      · cases written
      · cases no
    · rcases read with (rim | no | read | ⟨_, _, written, _⟩) | no
      · cases rim
      · cases no
      · cases read with
        | placed placed => cases placed
        | named _ named => exact named_unscanned named
      · cases written
      · cases no
  exact {
    unseeded := known.unseeded
    unrun := known.rises.site.unrun
    seat := fun _ found => by rw [known.untokened] at found; cases found
    unheld := nofun
    waits := fun item stood acts => known.waits item stood (Option.some.inj acts).symm
    calm := Kind.host_calm known.rises.site.rest.formed known.seated known.interior
    writes := fun c written => .inr (told.writes c written)
    reads := fun c read => .inr (read.elim (told.reads c) fun same => same ▸ .own .taken)
    bindings := fun y name _ read => ((plain read).1 y name rfl).elim
    unscanned := fun p read => (plain read).2 p rfl }

/-- **A raise lasts beside any unit apart from it.** -/
theorem Raises'.lasts (known : Raises' ctx v raised origin verdict h s) {p : Own} (sep : Sep s p (raiseOwn h)) (adds : Adds p s t) (whole : Whole ctx t)
    (same : ∀ c, (riseWide ctx v raised origin s).reads c → c ≠ .running → c.Agree s t) : Risen ctx v raised origin verdict s t ∧ t.queuedTokens[v]? = none := by
  have formed := known.rises.site.rest.formed
  have formed' := whole.mixed.placed.1
  have region : (raiseOwn h).region s origin.scope := ⟨h, rfl, known.owned⟩
  have deep : ∀ c, DecideReads raised origin s c → c.Agree s t := fun c read => by
    have there : DecideReads raised origin (taken v s) c := by
      cases read with
      | placed placed => exact .placed (by cases placed with | scope a => exact .scope a | owner a b c => exact .owner a b c | home a b c d e => exact .home a b c d e | instanceId => exact .instanceId | calls a => exact .calls a)
      | named above named => exact .named above named
      | owners hosted => rw [known.throw.hostless] at hosted; cases hosted
      | frame hosted _ => rw [known.throw.hostless] at hosted; cases hosted
      | thrower calm thrown => exact .thrower calm thrown
    refine same c (.inl (.inr (.inr (.inl there)))) fun own => ?_
    subst own
    cases read with
    | placed placed => cases placed
    | named _ named => simpa using named_shape named
  have queued := same (.signal v) (.inl (.inl .taking)) nofun
  have ran := same (.transition v) (.inl (.inl .transition)) nofun
  have token := same (.token v) (.inr rfl) nofun
  have scope := deep (.scope origin.scope) (.placed (.scope (List.suffix_refl _)))
  simp only [Cell.Agree] at queued ran token scope
  have stands' : origin.scope ∈ scopeIds t := by
    have there := scopeMap_of_ids formed.distinct known.rises.stands
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, ← scope] at there
    obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp there
    exact List.mem_map.mpr ⟨e, mem_scopeList.mpr ⟨_, found⟩, formed'.distinct.scopesKeyed _ _ found⟩
  refine ⟨⟨⟨⟨⟨formed', adds.compact, adds.quiet, adds.running⟩, queued.trans known.rises.site.queued, ?_⟩, stands', adds.runless known.rises.runless,
    (decide_seen known.throw.critical formed formed' known.rises.stands stands' deep).trans known.rises.decided⟩, fun id inside => ?_⟩, token.trans known.untokened⟩
  · exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (ran ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans known.rises.site.unrun)
  · refine region_same (fun e found => (adds.held id e found).elim _root_.id fun new => ((sep.clear' _ region).1 (new.1 _ (region_stands formed region).1 (atOrBelow_suffix.mp inside))).elim) fun e stood => ?_
    have := same (.held id) (.inl (.inr (.inr (.inr ⟨origin.scope, ⟨verdict, known.rises.taken known.throw, known.throw.based⟩, .held inside stood, fun no => no⟩)))) nofun
    simpa only [Cell.Agree] using this

/-- **A raise is a unit that writes nothing**: it is exchanged with every other such unit, and with a completion conditions hear. -/
theorem Raises'.neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (known : Raises' ctx v raised origin verdict h s) :
    Neighbour ctx v (raiseOwn h) (raiseEffect ctx h s) (riseCells ctx v raised origin s) (riseWide ctx v raised origin s) (act ctx v (.raise raised origin)) (Risen ctx v raised origin verdict s) s where
  tells := known.tells wired
  reads _ read := .inl read
  writes _ written := written
  runs := rise_runs wired known.unseeded known.throw known.rises
  holds := ⟨known.rises, fun _ _ => rfl⟩
  seat _ same := by cases same; rfl
  adds _ ran := rise_adds wired known.unseeded known.throw known.rises ran _
  whole _ ran := rise_whole wired asked whole known.rises known.untokened ((rise_adds wired known.unseeded known.throw known.rises ran (raiseOwn h)).bound whole.bound) ran
  lasts _ t sep _ adds whole' same := by
    obtain ⟨risen, untokened⟩ := known.lasts sep adds whole' same
    refine ⟨risen, fun y ran => ?_⟩
    have more := rise_adds wired known.unseeded known.throw risen.rises ran (raiseOwn h)
    exact ⟨(rise_whole wired asked whole' risen.rises untokened (more.bound whole'.bound) ran).mixed.placed.1, more.compact, more.quiet, more.running⟩

/-! ## The exchanges -/

variable {raised' : Raised} {origin' : Origin} {verdict' : Verdict} {h' : OccurrenceId}

/-- **Two raises of concurrent branches exchange.** -/
theorem raises_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (a : Raises' ctx v raised origin verdict h s) (b : Raises' ctx w raised' origin' verdict' h' s) (sep : Sep s (raiseOwn h) (raiseOwn h')) (unrelated : Unrelated v w) {y : State}
    (ran : act ctx v (.raise raised origin) s = .ok t) (ran' : act ctx w (.raise raised' origin') t = .ok y) : ∃ u, act ctx w (.raise raised' origin') s = .ok u ∧ act ctx v (.raise raised origin) u = .ok y :=
  neighbours_meet whole a.rises.site.rest (a.neighbour wired asked whole) (b.neighbour wired asked whole) sep unrelated ran ran'

/-- **A raise, then any of the ten kinds.** -/
theorem raise_kind_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (a : Raises' ctx v raised origin verdict h s) {k : Kind} (b : k.Known ctx w s) (sep : Sep s (raiseOwn h) k.own) (unrelated : Unrelated v w) {y : State}
    (ran : act ctx v (.raise raised origin) s = .ok t) (ran' : k.next.run ctx w t = .ok y) : ∃ u, k.next.run ctx w s = .ok u ∧ act ctx v (.raise raised origin) u = .ok y :=
  neighbours_meet whole a.rises.site.rest (a.neighbour wired asked whole) (known_neighbour wired asked whole b) sep unrelated ran ran'

/-- **Any of the ten kinds, then a raise.** -/
theorem kind_raise_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (a : Raises' ctx v raised origin verdict h s) {k : Kind} (b : k.Known ctx w s) (sep : Sep s (raiseOwn h) k.own) (unrelated : Unrelated v w) {y : State}
    (ran : k.next.run ctx w s = .ok t) (ran' : act ctx v (.raise raised origin) t = .ok y) : ∃ u, act ctx v (.raise raised origin) s = .ok u ∧ k.next.run ctx w u = .ok y :=
  neighbours_meet whole a.rises.site.rest (known_neighbour wired asked whole b) (a.neighbour wired asked whole) sep.symm (K5bGeneral.Unrelated.symm unrelated) ran ran'

section
variable [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String}
  {writes : List (String × Value)} {flows : List FlowId} (frame : Frame ctx o header payload type_ writes flows)
include wired asked whole frame

/-- **A completion that writes what conditions hear, then a raise of a concurrent branch.** -/
theorem heard_raise_meet (c : Listened ctx v x entry o s) (b : Raises' ctx w raised origin verdict h s) (blends : Blended ctx v w o writes (raiseOwn h) (raiseEffect ctx h s) s) (draftless : ∀ r, K5bTallied.tally ctx v x entry s = .ok r → r.draft = {})
    (attuned : ∀ r, act ctx w (.raise raised origin) s = .ok r → Attuned ctx r) {y : State} (ran : K5bTallied.tally ctx v x entry s = .ok t) (ran' : act ctx w (.raise raised origin) t = .ok y) :
    ∃ u, act ctx w (.raise raised origin) s = .ok u ∧ K5bTallied.tally ctx v x entry u = .ok y :=
  heard_neighbour_meet wired asked whole frame c (b.neighbour wired asked whole) blends draftless attuned ran ran'

/-- **The raise, then the completion.** -/
theorem raise_heard_meet (c : Listened ctx v x entry o s) (b : Raises' ctx w raised origin verdict h s) (blends : Blended ctx v w o writes (raiseOwn h) (raiseEffect ctx h s) s) (draftless : ∀ r, K5bTallied.tally ctx v x entry s = .ok r → r.draft = {})
    (ran : act ctx w (.raise raised origin) s = .ok t) (attuned : Attuned ctx t) {y : State} (ran' : K5bTallied.tally ctx v x entry t = .ok y) :
    ∃ u, K5bTallied.tally ctx v x entry s = .ok u ∧ act ctx w (.raise raised origin) u = .ok y :=
  neighbour_heard_meet wired asked whole frame c (b.neighbour wired asked whole) blends draftless ran attuned ran'
end

end K5bClosers

#print axioms K5bClosers.rise_runs
#print axioms K5bClosers.rise_left
#print axioms K5bClosers.Raises'.neighbour
#print axioms K5bClosers.raises_meet
#print axioms K5bClosers.heard_raise_meet
#print axioms K5bClosers.raise_heard_meet
