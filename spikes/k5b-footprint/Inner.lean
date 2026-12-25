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

/-- With nothing opened, nothing written and no boundaries, a begin's evaluation is idle. -/
theorem evaluates_bare (host : Occurrence) (w : State) : Registry.hooks.evaluateBegun ctx host false none [] w = .ok (w, false) := by
  rw [Laws.Registry.hooks_evaluateBegun]
  unfold Feature.Subscriptions.evaluateBegun Feature.Subscriptions.offerBeside
  have settled : Feature.Subscriptions.resolveContests ctx w [] [] = .ok ([], []) := rfl
  have kept : w.recordDropped [] = w := by
    have : w.draft.dropped ++ [] = w.draft.dropped := List.append_nil _
    unfold State.recordDropped; rw [this]
  simp only [bind, Except.bind, pure, Except.pure, Feature.Subscriptions.evaluateItems, Option.map_none, Option.getD_none, List.append_nil, List.foldlM_nil, Bool.false_eq_true, ite_false, List.any_nil, settled, kept]
  rfl

/-- **The begin of a loop that opens nothing beside its instances is its body's entry, then its behaviour.** -/
theorem body_dispatches (wired : Wired ctx) {host : Occurrence} {owner : Element} {envelope : Envelope} {loop : MultiInstance} {entry : ScopeEntry} {w t : State}
    (declared : ctx.program.element? host.element = some owner) (enveloped : owner.envelope? = some envelope) (looped : envelope.multiInstance = some loop)
    (unbound : envelope.boundaries = []) (role : host.role = .multiInstanceBody) (ran : dispatch Registry.hooks ctx host entry [] w = .ok t) :
    ∃ x inner, Registry.hooks.enterBody ctx owner.header envelope loop host w = .ok (x, inner) ∧ (inner = none ∧ t = x ∨
      ∃ y, inner = some y ∧ (x.writes = [] → x.draft.offered = 0 → Registry.hooks.behaveBody ctx owner.header envelope loop host y x = .ok t)) := by
  have unlistened := K5bSilent.silent wired.stage.admitted
  have loops : bodyLoop? owner host = some (envelope, loop) := by unfold bodyLoop?; simp [enveloped, looped, role]
  unfold dispatch runStages entryOf at ran
  simp only [declared, loops, List.isEmpty_nil, ite_true] at ran
  unfold bodyEntry at ran
  cases entered : Registry.hooks.enterBody ctx owner.header envelope loop host w with
  | error e => rw [entered] at ran; cases ran
  | ok both =>
    obtain ⟨x, inner⟩ := both
    rw [entered] at ran
    refine ⟨x, inner, rfl, ?_⟩
    cases inner with
    | none => cases ran; exact .inl ⟨rfl, rfl⟩
    | some y =>
      refine .inr ⟨y, rfl, fun quiet none_ => ?_⟩
      simp only [bind, Except.bind, Option.map_some] at ran
      unfold afterEntry openStage at ran
      have e_ : ({ x with draft := { x.draft with offered := 0 } } : State) = x := by rw [← none_]
      simpa [unbound, unlistened.listen, bind, Except.bind, pure, Except.pure, show ((Listened.silent == Listened.raised) = true) = False from by decide, evaluates_bare, quiet, none_, e_] using ran

/-! ### An Event Sub-Process's begin with the reservation of its start -/

/-- An Event Sub-Process whose begin enters it and begins its start Event, and nothing else. -/
structure PlainHandler (ctx : Ctx) (sub : ElementId) (header : Header) (payload : ScopePayload) (start : ElementId) (interrupting : Bool) : Prop where
  declared : ctx.program.element? sub = some (.scope header payload)
  handler : ∃ subscription flag, payload.kind = .eventSubProcess subscription flag
  reads : ∃ subscription, ctx.eventStart payload = some (subscription, interrupting)
  unmapped : payload.envelope.inputs = []
  unbound : payload.envelope.boundaries = []
  single : payload.envelope.multiInstance = none
  level : ∀ child ∈ ctx.program.children (some sub), startOf ctx child = none
  unstood : ctx.program.standingScopeStart? sub = none
  starts : Feature.Scopes.innerStart? ctx sub payload = some start

/-- The state the handler enters in: an interrupting one clears the scope occurrence around it first, unless its firing did. -/
def handled (ctx : Ctx) (sub : ElementId) (interrupting : Bool) (host : Occurrence) (inner : Option OccurrenceId) (w : State) : State :=
  if interrupting && !ctx.program.standsParent sub then ctx.interruptInside host.scope (host.id :: inner.toList) none w else w

theorem interrupt_quiet (scope : ScopeOccurrenceId) (keep : List OccurrenceId) (w : State) :
    (ctx.interruptInside scope keep none w).writes = w.writes ∧ (ctx.interruptInside scope keep none w).draft.offered = w.draft.offered ∧
      (ctx.interruptInside scope keep none w).batchSignals = w.batchSignals ∧ (ctx.interruptInside scope keep none w).issuing = w.issuing := by
  have clear : ∀ u : State, (u.clearInside ctx.positionLe scope keep).writes = u.writes ∧ (u.clearInside ctx.positionLe scope keep).draft.offered = u.draft.offered ∧
      (u.clearInside ctx.positionLe scope keep).batchSignals = u.batchSignals ∧ (u.clearInside ctx.positionLe scope keep).issuing = u.issuing := fun u => ⟨rfl, rfl, rfl, rfl⟩
  have host : (w.withdrawHost scope).writes = w.writes ∧ (w.withdrawHost scope).draft.offered = w.draft.offered ∧
      (w.withdrawHost scope).batchSignals = w.batchSignals ∧ (w.withdrawHost scope).issuing = w.issuing := by
    rcases withdrawHost_cases w scope with same | ⟨other, same⟩ <;> rw [same]
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [disarm_def]; exact ⟨rfl, rfl, rfl, rfl⟩
  have both := clear (w.withdrawHost scope)
  rw [host.1, host.2.1, host.2.2.1, host.2.2.2] at both
  rw [Laws.Hooks.interruptInside_eq]
  dsimp only
  split <;> split <;> exact both

theorem interrupt_queued (scope : ScopeOccurrenceId) (keep : List OccurrenceId) (w : State) : (ctx.interruptInside scope keep none w).queuedSignals = w.queuedSignals := by
  have host : (w.withdrawHost scope).queuedSignals = w.queuedSignals := by
    rcases withdrawHost_cases w scope with same | ⟨other, same⟩ <;> rw [same]
    rw [disarm_def]
  have both : ((w.withdrawHost scope).clearInside ctx.positionLe scope keep).queuedSignals = w.queuedSignals := host
  rw [Laws.Hooks.interruptInside_eq]
  dsimp only
  split <;> split <;> exact both

theorem handled_quiet (interrupting : Bool) (host : Occurrence) (inner : Option OccurrenceId) (w : State) :
    (handled ctx sub interrupting host inner w).writes = w.writes ∧ (handled ctx sub interrupting host inner w).draft.offered = w.draft.offered := by
  unfold handled
  split
  · exact ⟨(interrupt_quiet _ _ w).1, (interrupt_quiet _ _ w).2.1⟩
  · exact ⟨rfl, rfl⟩

/-- **The begin of an Event Sub-Process enters it behind its interruption and begins its start with the reservation it was handed.** -/
theorem handler_dispatches (wired : Wired ctx) {interrupting : Bool} (plain : PlainHandler ctx sub header payload start interrupting) {host : Occurrence} (named : host.element = sub) (unflowed : host.incoming = none)
    {inner : Option OccurrenceId} {w t : State} (quiet : w.writes = []) (none_ : w.draft.offered = 0) (ran : dispatch Registry.hooks ctx host { inner } [] w = .ok t) :
    t = ((handled ctx sub interrupting host inner w).enterScope sub host.scope [] (some host.id)).1.signal
      (.begin { element := start, scope := room sub host (handled ctx sub interrupting host inner w), reserved := inner }) := by
  have unlistened := K5bSilent.silent wired.stage.admitted
  have id_ : header.id = sub := Laws.IL.element?_header plain.declared
  obtain ⟨subscription, flag, handler⟩ := plain.handler
  obtain ⟨_, reads⟩ := plain.reads
  have loops : bodyLoop? (.scope header payload) host = none := by unfold bodyLoop?; simp [Element.envelope?, plain.single]
  have picked : ∀ c, ctx.evaluateMappings c [] = .ok (some []) := fun _ => by
    unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith
    simp only [bind, Except.bind, List.foldlM_nil, pure, Except.pure, ↓reduceIte, Except.ok.injEq, Option.some.injEq]
    exact List.eq_nil_of_length_eq_zero (by unfold lastWrites; rw [List.length_mergeSort]; rfl)
  unfold dispatch runStages entryOf at ran
  simp only [named, plain.declared, loops] at ran
  unfold scopeEntry at ran
  rw [Laws.Registry.hooks_enterSubProcess] at ran
  unfold Feature.Scopes.enterSubProcess at ran
  simp only [handler, unflowed, reads, Option.isSome_none, Bool.false_eq_true, ite_false, id_] at ran
  have shape := handled_quiet (ctx := ctx) (sub := sub) interrupting host inner w
  unfold handled at shape ⊢
  revert ran shape
  generalize (if (interrupting && !ctx.program.standsParent sub) = true then ctx.interruptInside host.scope (host.id :: inner.toList) none w else w) = l
  intro ran shape
  unfold Feature.Scopes.enter at ran
  simp only [plain.unmapped, picked, id_, bind, Except.bind, recordOwned_nil] at ran
  have children := room_children (ctx := ctx) sub host l
  obtain ⟨opens, bare⟩ := startless plain.level host _ _ children
  obtain ⟨_, evaluates, rfl⟩ := unevaluated (ctx := ctx) host _ _ bare
  have quiet' : (l.enterScope sub host.scope [] (some host.id)).1.writes = [] := by rw [enterScope_eq]; exact shape.1.trans quiet
  have offered : (l.enterScope sub host.scope [] (some host.id)).1.draft.offered = 0 := by rw [enterScope_eq]; exact shape.2.trans none_
  have second : (l.enterScope sub host.scope [] (some host.id)).2 = room sub host l := by rw [enterScope_eq]
  rw [second] at ran
  generalize (l.enterScope sub host.scope [] (some host.id)).1 = e at *
  unfold afterEntry openStage opensBoundaries writeStart at ran
  simp only [plain.unbound, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.not_false, Option.isNone_some, Bool.true_and, Bool.and_false, ite_true, unlistened.listen, opens, pure, Except.pure, bind, Except.bind, quiet', offered, List.drop_nil, List.nil_append, evaluates,
    Bool.false_eq_true, ite_false, show ((Listened.silent == Listened.raised) = true) = False from by decide, List.length_nil] at ran
  have e_ : ({ e with writes := [], draft := { e.draft with offered := 0 } } : State) = e := by rw [← quiet', ← offered]
  replace ran := (congrArg (scopeBehave Registry.hooks ctx header payload { inner } (room sub host l)) e_).symm.trans ran
  unfold scopeBehave installLocals at ran
  simp only [List.isEmpty_nil, ite_true, plain.unstood, id_, Laws.Registry.hooks_behaveSubProcess, bind, Except.bind] at ran
  unfold Feature.Scopes.behaveSubProcess at ran
  simp only [plain.starts, id_] at ran
  cases ran
  rfl

/-- Where a begin's inner start lies: in the element begun. -/
def Homed (program : Program) (signal : Signal) : Prop :=
  ∀ request, signal = .begin request → ∀ id, request.inner = some id → ilParent program id.element = some request.element

/-- What a start's firing adds behind `p`: signals that complete nothing and whose begins are `Homed`; it writes no variable itself. -/
structure Hands (program : Program) (p t : State) : Prop where
  signals : ∀ signal ∈ t.batchSignals, signal ∈ p.batchSignals ∨ Homed program signal ∧ ∀ id leave writes rule, signal ≠ .complete id leave writes rule
  writes : t.writes = p.writes
  queued : t.queuedSignals = p.queuedSignals

theorem Hands.push {program : Program} {p q : State} (hands : Hands program p q) {signal : Signal} (homed : Homed program signal)
    (other : ∀ id leave writes rule, signal ≠ .complete id leave writes rule := by exact nofun) : Hands program p (q.signal signal) where
  signals x inside := by
    rcases List.mem_append.mp (show x ∈ _ ++ [_] from inside) with old | same
    · exact hands.signals x old
    · exact .inr (List.mem_singleton.mp same ▸ ⟨homed, other⟩)
  writes := hands.writes
  queued := hands.queued

theorem Hands.same {program : Program} {p q t : State} (hands : Hands program p q) (batch : t.batchSignals = q.batchSignals) (writes : t.writes = q.writes) (queued : t.queuedSignals = q.queuedSignals) : Hands program p t :=
  ⟨batch ▸ hands.signals, writes.trans hands.writes, queued.trans hands.queued⟩

theorem after_queued (state : State) (item : OpenItem) : (Feature.Subscriptions.afterFiring state item).1.batchSignals = state.batchSignals ∧
    (Feature.Subscriptions.afterFiring state item).1.writes = state.writes ∧ (Feature.Subscriptions.afterFiring state item).1.queuedSignals = state.queuedSignals ∧ ∀ id, (Feature.Subscriptions.afterFiring state item).2 = some id → id = item.id.occurrence := by
  rcases Laws.Subscriptions.afterFiring_cases state item with same | same | ⟨detail, _, same⟩ <;> rw [same]
  · exact ⟨rfl, rfl, rfl, nofun⟩
  · exact ⟨by rw [closeItem_eq], by rw [closeItem_eq], by rw [closeItem_eq], fun _ is => (Option.some.inj is).symm⟩
  · exact ⟨by rw [closeItem_eq]; rfl, by rw [closeItem_eq]; rfl, by rw [closeItem_eq]; rfl, fun _ is => (Option.some.inj is).symm⟩

/-- What an interrupting start's firing clears queues and writes nothing. -/
theorem withdrawn_quiet (id : ItemKey) (scope : ScopeOccurrenceId) (q : State) :
    ((((q.closeItem id).withdrawHost scope).withdrawInside scope).withdrawHeld scope).batchSignals = q.batchSignals ∧
      ((((q.closeItem id).withdrawHost scope).withdrawInside scope).withdrawHeld scope).writes = q.writes ∧
        ((((q.closeItem id).withdrawHost scope).withdrawInside scope).withdrawHeld scope).queuedSignals = q.queuedSignals := by
  have closed : (q.closeItem id).batchSignals = q.batchSignals ∧ (q.closeItem id).writes = q.writes ∧ (q.closeItem id).queuedSignals = q.queuedSignals := by
    rw [closeItem_eq]; exact ⟨rfl, rfl, rfl⟩
  have host : ((q.closeItem id).withdrawHost scope).batchSignals = q.batchSignals ∧ ((q.closeItem id).withdrawHost scope).writes = q.writes ∧
      ((q.closeItem id).withdrawHost scope).queuedSignals = q.queuedSignals := by
    rcases withdrawHost_cases (q.closeItem id) scope with same | ⟨other, same⟩ <;> rw [same]
    · exact closed
    · rw [disarm_def]; exact closed
  rw [withdrawHeld_eq]
  dsimp only
  rw [withdrawInside_eq]
  exact host

/-- What a firing writes in the scope occurrence it begins in queues no begin. -/
theorem targets_hands {item : OpenItem} {eventSubProcess : ElementId} {fired : Fired} {p q : State}
    (targets : Feature.Subscriptions.eventStartTargets ctx eventSubProcess item fired p = .ok q) : Hands ctx.program p q := by
  unfold Feature.Subscriptions.eventStartTargets at targets
  dsimp only at targets
  repeat' split at targets
  all_goals first
    | (cases targets; done)
    | (cases targets; exact ⟨fun _ => .inl, rfl, rfl⟩)
    | (cases targets; exact Hands.push ⟨fun _ => .inl, rfl, rfl⟩ (fun _ is => by cases is))

/-- Standing an Event Sub-Process as a job queues its values' write alone. -/
theorem stood_hands {item : OpenItem} {eventSubProcess : ElementId} {values : List (String × Value)} {p f t : State} (kept : Hands ctx.program p f)
    (stands : Registry.subscriptionsHooks.standBefore ctx eventSubProcess none item.scope
      (f.signal (.write item.scope values { rule := .outward, source := f.scopeSource item.scope })) = .ok t) : Hands ctx.program p t := by
  rw [Laws.Registry.subscriptionsHooks_standBefore] at stands
  unfold Feature.Flow.standBefore Feature.Flow.openJob at stands
  have kept := kept.push (signal := .write item.scope values { rule := .outward, source := f.scopeSource item.scope }) (fun _ is => by cases is)
  split at stands
  · obtain ⟨_, _, stands⟩ := Laws.ok_bind stands
    cases stands
    exact kept.same rfl rfl rfl
  · cases stands

/-- **Every begin the firing of an Event Sub-Process's start queues names an inner start of its own element**, whatever fired it. -/
theorem firing_homes {item : OpenItem} {eventSubProcess : ElementId} {fired : Fired} {p t : State}
    (parent : ilParent ctx.program item.id.occurrence.element = some eventSubProcess)
    (ran : Feature.Subscriptions.fireEventStart Registry.subscriptionsHooks ctx eventSubProcess item fired p = .ok t) : Hands ctx.program p t := by
  have begins : ∀ {request : BeginRequest}, request.element = eventSubProcess → (∀ id, request.inner = some id → id = item.id.occurrence) → Homed ctx.program (.begin request) :=
    fun same own _ is id inner => by cases is; rw [own id inner, parent, same]
  unfold Feature.Subscriptions.fireEventStart at ran
  dsimp only at ran
  split at ran
  · cases ran
  obtain ⟨⟨state, values⟩, admitted, rest⟩ := Laws.ok_bind ran
  clear ran
  have ran := rest
  clear rest
  obtain rfl := Laws.Subscriptions.admitFiring_state admitted
  dsimp only at ran
  obtain ⟨q, targets, ran⟩ := Laws.ok_bind ran
  have held := targets_hands targets
  have after := after_queued q item
  split at ran
  · unfold Feature.Subscriptions.standFired at ran
    dsimp only at ran
    split at ran
    · cases ran
    split at ran
    · exact stood_hands (held.same (interrupt_quiet _ _ q).2.2.1 (interrupt_quiet _ _ q).1 (interrupt_queued _ _ q)) ran
    · split at ran
      · rename_i same; rw [same] at after; exact stood_hands (held.same after.1 after.2.1 after.2.2.1) ran
      · rename_i same; rw [same] at after; exact stood_hands ((held.same after.1 after.2.1 after.2.2.1).push (fun _ is => by cases is)) ran
  · split at ran
    · cases ran
      have quiet := withdrawn_quiet item.id item.scope q
      exact Hands.push (held.same quiet.1 quiet.2.1 quiet.2.2) (begins rfl fun id is => by dsimp only at is; split at is <;> cases is; rfl)
    · split at ran
      · cases ran
        cases reserved : (Feature.Subscriptions.afterFiring q item).2 with
        | none => exact (held.same after.1 after.2.1 after.2.2.1).push (begins rfl nofun)
        | some id => exact ((held.same after.1 after.2.1 after.2.2.1).push (fun _ is => by cases is)).push (begins rfl nofun)
      · cases ran
        exact (held.same after.1 after.2.1 after.2.2.1).push (begins rfl after.2.2.2)

/-- **What the firing of a start's item queues**, by an input or by a queued signal: `Step.fireItem` is what both run. -/
theorem start_homes (refs : Laws.IL.ReferencesPlaced ctx.program) {item : OpenItem} {fired : Fired} {p t : State} (formed : WellFormed ctx.program p) (openI : item ∈ itemList p.openItems) (site : item.site = .start)
    (ran : fireItem Registry.hooks ctx item fired p = .ok t) : Hands ctx.program p t := by
  have triggered : Registry.hooks.trigger ctx item fired p = .ok t ∨ ∃ found, (ctx.program.element? item.element).bind (·.activity?) = some found := by
    rw [Laws.Step.fireItem_eq] at ran
    split at ran
    · exact .inl ran
    · cases active : (ctx.program.element? item.element).bind (·.activity?) with
      | none => rw [active] at ran; exact .inl ran
      | some found => exact .inr ⟨found, rfl⟩
  have fits := (formed.sited item openI).2.2.2
  rw [site] at fits
  obtain ⟨_, start, inside, named, starts⟩ := fits
  have declared : ctx.program.element? item.element = some start := named ▸ Kernel.Proofs.Former.element?_member refs.ids inside
  obtain ⟨anchor, anchored, id_, element, -⟩ := formed.owned.itemOccurrences item openI
  have same : item.id.occurrence.element = item.element := by rw [← id_, formed.owned.occurrenceElements anchor anchored, element]
  rcases triggered with ran | ⟨found, active⟩
  · rw [Laws.Registry.hooks_trigger] at ran
    unfold Feature.Subscriptions.trigger at ran
    split at ran
    · cases ran
    simp only [site] at ran
    split at ran
    · rename_i eventSubProcess parent
      refine firing_homes ?_ ran
      rw [same]
      obtain ⟨⟨header, typed⟩, begins, under⟩ := Option.bind_eq_some_iff.mp parent
      obtain ⟨element, found, is⟩ := Option.bind_eq_some_iff.mp begins
      unfold ilParent
      rw [found]
      cases element <;> cases is
      exact under
    · cases ran
  · rw [declared] at active
    cases start <;> first | (cases starts; done) | (cases active; done)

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

/-! ## The whole unit -/

theorem opened_sound (unseeded : v ≠ .ofRoot .seed) (start_ : ArriveStart ctx v flow scope source s) : WellFormed ctx.program (openedTask v flow sub scope type_ s).1 := by
  have open_ := opened_open unseeded start_.site
  refine begin_wellFormed (opened_formed unseeded start_.site) (request sub scope flow) .element type_ ?_ (fun id inside => by cases inside) (fun _ => .inl rfl) (fun no => by cases no) ⟨?_, fun no => by cases no⟩
  · obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    exact List.mem_map.mpr ⟨entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, (opened_formed unseeded start_.site).distinct.scopesKeyed _ _ found⟩
  · exact ⟨fun _ no => (by simp at no), fun _ no => (by simp at no)⟩

/-- The begin the unit queues, in the scope occurrence it entered. -/
abbrev inward (sub start : ElementId) (v : UnitKey) (scope : ScopeOccurrenceId) : Signal := .begin { element := start, scope := scope.child sub (.fresh v 2) }

/-- What stands once the Sub-Process is entered. -/
theorem nests_shape (unseeded : v ≠ .ofRoot .seed) (start_ : ArriveStart ctx v flow scope source s) :
    let host := begunTask v flow sub scope
    let t := nests sub start host (openedTask v flow sub scope type_ s).1
    let x := scope.child sub (.fresh v 2)
    Batched [inward sub start v scope] t ∧ t.issuing = v ∧ t.draft.offered = 0 ∧ t.slots = s.slots ∧ t.openItems = s.openItems ∧ t.queuedTokens = s.queuedTokens.erase v ∧ t.queuedSignals = s.queuedSignals ∧
      t.occurrenceMap = s.occurrenceMap.insert host.id host ∧ t.variables = s.variables.insert x (Variables.ofBindings []) ∧
      (∃ entry : ScopeOccurrence, entry.id = x ∧ entry.occurrence = some host.id ∧ entry.element = some sub ∧ entry.calledInstance = none ∧ t.scopeMap = s.scopeMap.insert x entry) ∧ Compact t := by
  intro host t x
  have run := start_.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨scopes, variables, _, _, items, _, signals, intents, writes, _, issuing, slots, _⟩ := openedTask_kept (u := v) (f := flow) (d := sub) (σ := scope) (type_ := type_) s
  obtain ⟨records, tokens, batch, _⟩ := K5bArrived.opened_shape (flow := flow) (type_ := type_) (start_.absent (task := sub) unseeded)
  have offered : (openedTask v flow sub scope type_ s).1.draft.offered = 0 := by simp [openedTask, beginOccurrence_eq, takeToken_eq, run]
  have next : (openedTask v flow sub scope type_ s).1.issueNext = 2 := by simp [openedTask, beginOccurrence_eq, takeToken_eq]
  have queue : (openedTask v flow sub scope type_ s).1.queuedSignals = s.queuedSignals := by simp [openedTask, beginOccurrence_eq, takeToken_eq]
  have compact : Compact (openedTask v flow sub scope type_ s).1 := openedTask_compact start_.site.rest.compact v flow sub scope type_
  have made : t = ((openedTask v flow sub scope type_ s).1.enterScope sub scope [] (some host.id)).1.signal (inward sub start v scope) := by
    show nests sub start host _ = _
    unfold nests
    rw [nests_room sub start, recordOwned_nil]
    show State.signal _ (.begin { element := start, scope := scope.child sub (.fresh _ _) }) = _
    rw [issuing, next]
  have grown := enterScope_compact compact sub scope [] (some host.id)
  rw [made]
  generalize (openedTask v flow sub scope type_ s).1 = w at *
  rw [enterScope_eq] at grown ⊢
  simp only [State.signal, issuing, next] at grown ⊢
  refine ⟨⟨by simp [signals, run], batch.trans run.2.2.1, intents.trans run.2.2.2.2.1, writes.trans run.2.2.2.2.2.1⟩, trivial, offered, slots, items, tokens, queue, records, by rw [variables], ⟨_, rfl, rfl, rfl, rfl, by rw [scopes]⟩, ?_⟩
  exact ⟨grown.busyCount, grown.calledIn, grown.offerRounds, grown.tokensIn, grown.reachIn, grown.registry⟩

theorem inward_ungrouped : Ungrouped ctx (fun _ => True) [inward sub start v scope] where
  keys u _ signal inside := by
    obtain rfl := List.mem_singleton.mp inside
    have none_ : finishOf? ctx u (signalWork Registry.hooks ctx (inward sub start v scope)) = none := by unfold finishOf?; cases ctx.program.options.branchSchedule <;> rfl
    have ready : readyKey? u (signalWork Registry.hooks ctx (inward sub start v scope)) = .ok none := rfl
    simp only [groupKey?, finishKey?, none_, ready, bind, Except.bind]
  ordered u := rfl

/-- **The unit is its stages**: the begin, the Sub-Process entered, the end with the inner begin. -/
theorem nest_stages (wired : Wired ctx) (plain : PlainScope ctx sub header payload start) (typed : ctx.program.sourceType? sub = some type_) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (s : State) (start_ : ArriveStart ctx v flow scope source s) :
    ∃ h : Failure → Failure, lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s =
      (andThen (fun s => .ok ((openedTask v flow sub scope type_ s).1, ())) (fun _ => andThen (fun u => .ok (nests sub start (begunTask v flow sub scope) u, ())) fun _ t => .ok (firesEnded v flow scope sub t, ())) s).mapError h := by
  have site := start_.site
  have unlistened := K5bSilent.silent wired.stage.admitted
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have unrun : (s.takeToken v).transitions.contains v = false := by simpa [takeToken_eq] using site.unrun
  have before : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, run.2.2.2.1]
  have body := sub_begins wired plain typed target unmarked unseeded site
  refine ⟨locate (some sub <|> v.parent?.bind fun (parent, _) => (s.takeToken v).transitions[parent]?.bind (·.element)), ?_⟩
  unfold tokenUnit moveToken microStep
  simp only [target, unrun, beq_eq_false_iff_ne.mpr unseeded, Bool.or_false, Bool.false_eq_true, ite_false, Laws.Step.deferred_unmarked (K5bThrown.unmarked wired), before]
  unfold lift
  dsimp only
  rw [if_neg (by rw [unrun]; exact Bool.false_ne_true)]
  change Except.map _ (Except.map _ (Except.mapError _ ((arrive Registry.hooks ctx flow scope source (opened v s)).bind _))) = _
  rw [body, List.length_eq_zero_iff.mp before]
  obtain ⟨batched, _⟩ := nests_shape (sub := sub) (start := start) (type_ := type_) unseeded start_
  generalize made : nests sub start (begunTask v flow sub scope) (openedTask v flow sub scope type_ s).1 = t at *
  have absorbed : absorb Registry.hooks ctx 0 t = .ok t := by unfold absorb; rw [batched.signals]; rfl
  have concluded := fires_conclude (v := v) (flow := flow) (task := sub) (scope := scope) unlistened (Asks := fun _ => True) (fun _ _ _ _ _ held => held) inward_ungrouped batched.signals batched.unwritten trivial
  cases ends : conclude Registry.hooks ctx v (.arrive flow) (some sub) scope t with
  | error e => rw [ends] at concluded; cases concluded
  | ok w =>
    rw [ends] at concluded
    simp only [Except.map, Except.ok.injEq] at concluded
    simp [andThen, bind, Except.bind, Except.map, Except.mapError, absorbed, ends, concluded, made]

/-- What it touches: its own, for all it enters is its own, and its place. -/
def nestCells (v : UnitKey) (scope : ScopeOccurrenceId) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint := ⟨OpenReads v scope s, Owns v⟩

theorem nest_covers (c : Cell) (written : (nestCells v scope s).writes c) (_ : ¬ c.Scan) : (nestCells v scope s).reads c := .own written

/-- **The whole unit runs in its own cells.** -/
theorem nest_held (wired : Wired ctx) (plain : PlainScope ctx sub header payload start) (typed : ctx.program.sourceType? sub = some type_) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start_ : ArriveStart ctx v flow scope source s) :
    Runs (ArriveStart ctx v flow scope source) (lift (tokenUnit Registry.hooks ctx v (.flow flow scope source))) (nestCells v scope s) s := by
  refine Runs.relabel ?_ start_ fun s' start' => nest_stages wired plain typed target unmarked unseeded s' start'
  refine Runs.next (Then := fun t => ∃ s, ArriveStart ctx v flow scope source s ∧ t = (openedTask v flow sub scope type_ s).1) nest_covers
    (((Runs.mk (openedTask_local (start_.absent unseeded)) (fun _ _ _ e ran => by cases ran) : Runs (ArriveStart ctx v flow scope source) (fun s => .ok (openedTask v flow sub scope type_ s)) _ s).map (fun _ => ()) fun _ => rfl).widen (fun _ => id) (fun _ => id) nest_covers) start_ ?_
    fun u t _ held _ ran => by cases ran; exact ⟨u, held, rfl⟩
  intro t _ ran
  cases ran
  refine Runs.next (Then := fun u => Batched u.batchSignals u ∧ u.issuing = v) nest_covers ?_ ⟨s, start_, rfl⟩ ?_ fun u t _ held _ ran => ?_
  · have issuing : (openedTask v flow sub scope type_ s).1.issuing = v := by obtain ⟨_, _, _, _, _, _, _, _, _, _, issuing, _, _⟩ := openedTask_kept (u := v) (f := flow) (d := sub) (σ := scope) (type_ := type_) s; exact issuing
    have own : Of v (begunTask v flow sub scope).id.ordinal := ⟨0, rfl⟩
    have mine : ∀ c, EnterWrites sub scope (some (begunTask v flow sub scope).id) (openedTask v flow sub scope type_ s).1 c → Owns v c := fun c written =>
      (entered_mine (opened_sound unseeded start_) issuing written).elim id fun same => same ▸ .owners own
    have enters : Runs (fun _ => True) (fun u => .ok (u.enterScope sub scope [] (some (begunTask v flow sub scope).id))) (nestCells v scope s) (openedTask v flow sub scope type_ s).1 :=
      (Runs.mk ((enterScope_local (Holds := fun _ => True) sub scope [] (some (begunTask v flow sub scope).id)).at trivial) (fun _ _ _ _ failed => by cases failed)).widen (fun c read => .own (mine c read)) mine nest_covers
    refine ((Runs.next (Then := fun _ => True) (g := fun x u => .ok (u.signal (.begin { element := start, scope := x }), ())) nest_covers enters trivial (fun t x _ => (K5bScoped.signal_runs _).widen (fun c read => ?_) (fun c same => same ▸ .running) nest_covers)
      fun _ _ _ _ _ _ => trivial).map id fun u => ?_).on ⟨s, start_, rfl⟩ (fun _ _ => trivial) fun _ _ => rfl
    · rcases read with rfl | no
      · exact .own .running
      · cases no
    · unfold nests; rw [recordOwned_nil]; rfl
  · intro t _ ran
    cases ran
    obtain ⟨batched, issuing, _⟩ := nests_shape (sub := sub) (start := start) (type_ := type_) unseeded start_
    exact (fires_end ⟨rfl, batched.tokens, batched.intents, batched.unwritten⟩ issuing).widen (fun _ rim => .own rim.owns) (fun _ rim => rim.owns) nest_covers
  · obtain ⟨s', start', rfl⟩ := held
    cases ran
    obtain ⟨batched, issuing, _⟩ := nests_shape (sub := sub) (start := start) (type_ := type_) unseeded start'
    exact ⟨⟨rfl, batched.tokens, batched.intents, batched.unwritten⟩, issuing⟩

/-- **What the unit leaves**: its record, the scope occurrence it entered and the inner begin new, all else as it was. -/
theorem nest_leaves (wired : Wired ctx) (plain : PlainScope ctx sub header payload start) (typed : ctx.program.sourceType? sub = some type_) (target : ctx.program.target? flow = some sub)
    (unmarked : (ctx.program.element? sub).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start_ : ArriveStart ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    let host := begunTask v flow sub scope
    let x := scope.child sub (.fresh v 2)
    t.slots = s.slots ∧ t.openItems = s.openItems ∧ t.queuedTokens = s.queuedTokens.erase v ∧ t.queuedSignals = s.queuedSignals.insert (v.signalUnit 0) (inward sub start v scope) ∧
      t.occurrenceMap = s.occurrenceMap.insert host.id host ∧ t.variables = s.variables.insert x (Variables.ofBindings []) ∧
      (∃ entry : ScopeOccurrence, entry.id = x ∧ entry.occurrence = some host.id ∧ entry.element = some sub ∧ entry.calledInstance = none ∧ t.scopeMap = s.scopeMap.insert x entry) ∧
      Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  intro host x
  obtain ⟨_, same⟩ := nest_stages wired plain typed target unmarked unseeded s start_
  have whole_ : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [same] at whole_
  simp only [andThen, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole_
  subst whole_
  obtain ⟨batched, _, _, slots, items, tokens, queue, records, variables, entry, compact⟩ := nests_shape (sub := sub) (start := start) (type_ := type_) unseeded start_
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fires_ended (v := v) (flow := flow) (scope := scope) (task := sub) batched.tokens
  refine ⟨f4.trans slots, f2.trans items, f6.trans tokens, ?_, f3.trans records, f5.trans variables, ?_, fires_compact compact, f7, f8⟩
  · rw [← queue]
    simp [firesEnded, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, batched.signals, batchKey_none]
    rfl
  · obtain ⟨e, a, b, c, d, scopes⟩ := entry
    exact ⟨e, a, b, c, d, f1.trans scopes⟩

end K5bInner
