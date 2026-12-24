module

public import Hosts
public import Guarded
public import Arrived
import all Arrived
import all Hosts
import all Guarded
import all Begun
import all Standing
import all Pair
import all Jobs
import all Opens
import all Leads
import all Own
import all Hosted
import all Enters
import all Begins
import all Scoped
import all EqualTask
import all EqualBegin
import all EqualCompact
import all EqualSettled
import all EqualWrite
import all EqualHook
import all EqualBound
import all Kernel.Step.Release
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Commit
import all Kernel.Step.Order
import all Kernel.State.Token
import all Works
import all Removes
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Mixed
import all Lineage
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Registry
import all Kernel.Laws.Step
import all Kernel.Feature.Scopes
import all Kernel.Feature.Flow
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! # Spike (K5b, second trial): a token that begins a Sub-Process

The first unit that works in a scope occurrence it enters itself: an embedded Sub-Process without boundaries, Event Sub-Processes or inputs,
whose start Event's begin it queues there. -/

@[expose] public section

namespace K5bInner

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bStages K5bPlain K5bWaking K5bWipes K5bCarried K5bLeaves K5bOpens K5bSignalled K5bHosts K5bEnters K5bScoped
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil queueReleases_eq)
open K5bAccuracy (Wired)
open K5bArrived (ArriveStart)
open K5bHosted (startOf)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {flow : FlowId} {source : Option FlowSource} {sub start : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ScopePayload} {type_ : String}

/-- A Sub-Process whose begin enters it and begins its start Event, and nothing else. -/
structure PlainScope (ctx : Ctx) (sub : ElementId) (header : Header) (payload : ScopePayload) (start : ElementId) : Prop where
  declared : ctx.program.element? sub = some (.scope header payload)
  embedded : payload.kind = .embedded
  unmapped : payload.envelope.inputs = []
  unbound : payload.envelope.boundaries = []
  single : payload.envelope.multiInstance = none
  level : ∀ child ∈ ctx.program.children (some sub), startOf ctx child = none
  unstood : ctx.program.standingScopeStart? sub = none
  starts : Feature.Scopes.innerStart? ctx sub payload = some start

/-- The scope occurrence the unit enters. -/
abbrev room (sub : ElementId) (host : Occurrence) (u : State) : ScopeOccurrenceId := host.scope.child sub (.fresh u.issuing u.issueNext)

/-- What the begin does behind its record: it enters the Sub-Process, then queues its start's begin there. -/
def nests (sub start : ElementId) (host : Occurrence) (u : State) : State :=
  ((u.recordOwned host []).enterScope sub host.scope [] (some host.id)).1.signal (.begin { element := start, scope := ((u.recordOwned host []).enterScope sub host.scope [] (some host.id)).2 })

theorem recordOwned_nil (host : Occurrence) (u : State) : u.recordOwned host [] = u := by
  have none_ : State.entryFacts (.occurrence (u.keyOf host)) (.occurrence (u.keyOf host)) ∅ (Variables.ofBindings []).toList = [] := by
    simp [State.entryFacts, Variables.ofBindings]
  have : u.draft.writes ++ [] = u.draft.writes := List.append_nil _
  unfold State.recordOwned State.recordWrites
  rw [none_, this]

theorem nests_room (sub start : ElementId) (host : Occurrence) (u : State) :
    ((u.recordOwned host []).enterScope sub host.scope [] (some host.id)).2 = room sub host u := by rw [recordOwned_nil, enterScope_eq]

/-- Inside, no Event Sub-Process start opens, so the begin opens and evaluates nothing. -/
theorem room_children (sub : ElementId) (host : Occurrence) (u : State) :
    (u.enterScope sub host.scope [] (some host.id)).1.childrenOf ctx.program (room sub host u) = ctx.program.children (some sub) := by
  unfold State.childrenOf State.scopeOf?
  have key : (host.scope.child sub (.fresh u.issuing u.issueNext) == room sub host u) = true := by simp
  simp only [enterScope_eq, Std.ExtTreeMap.getElem?_insert_self, Option.filter_some, key, ite_true, Option.bind_some]

theorem startless (level : ∀ child ∈ ctx.program.children (some sub), startOf ctx child = none) (host : Occurrence) (scope : ScopeOccurrenceId) (w : State) (children : w.childrenOf ctx.program scope = ctx.program.children (some sub)) :
    Registry.hooks.openBegun ctx host false (some scope) w = .ok w ∧ Feature.Subscriptions.standingStarts ctx w scope = [] := by
  constructor
  · rw [Laws.Registry.hooks_openBegun]
    unfold Feature.Subscriptions.openBegun Feature.Subscriptions.openHost
    simp only [Bool.not_false, ite_true, bind, Except.bind]
    rw [K5bHosted.openStarts_run, children]
    have none_ : K5bHosted.startsRun ctx scope (ctx.program.children (some sub)) = [] := by
      unfold K5bHosted.startsRun
      exact List.filterMap_eq_nil_iff.mpr fun child inside => by rw [level child inside]; rfl
    rw [none_]; rfl
  · unfold Feature.Subscriptions.standingStarts
    rw [children]
    refine List.filterMap_eq_nil_iff.mpr fun child inside => ?_
    have none_ := level child inside
    unfold startOf at none_
    cases opened : child.scope? with
    | none => rfl
    | some both =>
      obtain ⟨h, p⟩ := both
      rw [opened] at none_
      cases read : ctx.eventStart p with
      | none => simp [bind, Option.bind, read]
      | some found => simp [read] at none_

theorem unevaluated (host : Occurrence) (scope : ScopeOccurrenceId) (w : State) (bare : Feature.Subscriptions.standingStarts ctx w scope = []) :
    ∃ x, Registry.hooks.evaluateBegun ctx host false (some scope) [] w = .ok (x, false) ∧ x = w := by
  rw [Laws.Registry.hooks_evaluateBegun]
  unfold Feature.Subscriptions.evaluateBegun Feature.Subscriptions.offerBeside
  have settled : Feature.Subscriptions.resolveContests ctx w [] [] = .ok ([], []) := rfl
  have kept : w.recordDropped [] = w := by
    have : w.draft.dropped ++ [] = w.draft.dropped := List.append_nil _
    unfold State.recordDropped; rw [this]
  refine ⟨_, ?_, rfl⟩
  simp only [bare, bind, Except.bind, pure, Except.pure, Feature.Subscriptions.evaluateItems, Option.map_some, Option.getD_some, List.nil_append, List.append_nil, List.foldlM_nil, List.isEmpty_nil, ite_true, Bool.false_eq_true, ite_false, List.any_nil, settled, kept]
  rfl

theorem sub_begins (wired : Wired ctx) (plain : PlainScope ctx sub header payload start) (typed : ctx.program.sourceType? sub = some type_) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (site : K5bUnit.Site ctx v flow scope source s) :
    arrive Registry.hooks ctx flow scope source (opened v s) = .ok (nests sub start (begunTask v flow sub scope) (openedTask v flow sub scope type_ s).1) := by
  have open_ := opened_open unseeded site
  have standing : (opened v s).stands scope = true := by
    unfold State.stands State.scopeOf?
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    rw [found]
    simp [Option.filter, (opened_formed unseeded site).distinct.scopesKeyed _ _ found]
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have named : header.id = sub := Laws.IL.element?_header plain.declared
  have unlistened := K5bSilent.silent wired.stage.admitted
  have role : roleOf ctx.program { element := sub, scope, incoming := some flow } = .element := by unfold roleOf; simp [plain.declared, Element.envelope?, plain.single, Continuation.body?]
  have loops : bodyLoop? (.scope header payload) (begunTask v flow sub scope) = none := by unfold bodyLoop?; simp
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have made_ : (opened v s).beginOccurrence { element := sub, scope, incoming := some flow } .element type_ = ((openedTask v flow sub scope type_ s).1, begunTask v flow sub scope) :=
    Prod.ext rfl (openedTask_eq v flow sub scope type_ s)
  unfold arrive takeFlow
  simp only [target, requireScope, standing, ite_true, unlistened.take, bind, Except.bind, pure, Except.pure, unmarked]
  simp only [reduceCtorEq, beq_iff_eq, ite_false, Bool.not_true, Bool.false_eq_true, ite_true, show ((Heard.silent == Heard.raised) = false) from rfl, show ((Heard.silent == Heard.silent) = true) from rfl]
  show begin Registry.hooks ctx { element := sub, scope, incoming := some flow } (opened v s) = _
  unfold begin
  simp only [typed, requireScope, standing, ite_true, role, made_, deferred_, bind, Except.bind]
  unfold dispatch runStages entryOf
  simp only [plain.declared, loops]
  have picked : ∀ c, ctx.evaluateMappings c [] = .ok (some []) := fun _ => by
    unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith
    simp only [bind, Except.bind, List.foldlM_nil, pure, Except.pure, ↓reduceIte, Except.ok.injEq, Option.some.injEq]
    exact List.eq_nil_of_length_eq_zero (by unfold lastWrites; rw [List.length_mergeSort]; rfl)
  obtain ⟨_, _, _, _, _, _, signals, intents, writes, cancelled, issuing, _, _⟩ := openedTask_kept (u := v) (f := flow) (d := sub) (σ := scope) (type_ := type_) s
  have offered : (openedTask v flow sub scope type_ s).1.draft.offered = 0 := by simp [openedTask, beginOccurrence_eq, takeToken_eq, run]
  generalize (openedTask v flow sub scope type_ s).1 = w at *
  have children := room_children (ctx := ctx) sub (begunTask v flow sub scope) w
  obtain ⟨opens, bare⟩ := startless plain.level (begunTask v flow sub scope) _ _ children
  obtain ⟨_, evaluates, rfl⟩ := unevaluated (ctx := ctx) (begunTask v flow sub scope) _ _ bare
  have quiet : (w.enterScope sub scope [] (some (begunTask v flow sub scope).id)).1.writes = [] := by rw [enterScope_eq]; exact writes.trans run.2.2.2.2.2.1
  have none_ : (w.enterScope sub scope [] (some (begunTask v flow sub scope).id)).1.draft.offered = 0 := by rw [enterScope_eq]; exact offered
  have kept : (nests sub start (begunTask v flow sub scope) w) = (w.enterScope sub scope [] (some (begunTask v flow sub scope).id)).1.signal (.begin { element := start, scope := (room sub (begunTask v flow sub scope) w) }) := by
    unfold nests; rw [nests_room sub start, recordOwned_nil]
  have second : (w.enterScope sub scope [] (some (begunTask v flow sub scope).id)).2 = room sub (begunTask v flow sub scope) w := by rw [enterScope_eq]
  unfold scopeEntry
  rw [Laws.Registry.hooks_enterSubProcess]
  unfold Feature.Scopes.enterSubProcess
  simp only [plain.embedded]
  unfold Feature.Scopes.enter
  simp only [plain.unmapped, picked, named, bind, Except.bind, recordOwned_nil, second]
  rw [kept]
  clear kept
  dsimp only at *
  generalize entered : (w.enterScope sub scope [] (some (begunTask v flow sub scope).id)).1 = e at *
  unfold afterEntry openStage opensBoundaries writeStart
  simp only [plain.unbound, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.not_false, Option.isNone_some, Bool.true_and, Bool.and_false, ite_true, unlistened.listen, opens, pure, Except.pure, bind, Except.bind, quiet, none_, List.drop_nil, List.nil_append, evaluates]
  simp only [Bool.false_eq_true, ite_false, show ((Listened.silent == Listened.raised) = true) = False from by decide, quiet, none_, List.drop_nil, evaluates, List.length_nil]
  have e_ : ({ e with writes := [], draft := { e.draft with offered := 0 } } : State) = e := by rw [← quiet, ← none_]
  refine (congrArg (scopeBehave Registry.hooks ctx header payload {} (room sub (begunTask v flow sub scope) w)) e_).trans ?_
  unfold scopeBehave installLocals
  simp only [List.isEmpty_nil, ite_true, plain.unstood, named, Laws.Registry.hooks_behaveSubProcess, bind, Except.bind]
  unfold Feature.Scopes.behaveSubProcess
  simp only [plain.starts, named]

end K5bInner
