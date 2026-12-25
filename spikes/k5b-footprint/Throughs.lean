module

public import Crossing
import all Closers
import all Arrived
import all Begun
import all Begins
import all Completed
import all Solo
import all Offered
import all Extra
import all Kernel.Feature.Starts
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Work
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

/-! # Spike (K5b, third pilot): an element a token runs through in one unit

A Parallel split, a Sub-Process's start Event and its end Event have one unit each: their occurrence begins and completes in it, and what the unit leaves is
a token on each flow the element leaves by. -/

@[expose] public section

namespace K5bThroughs

open Kernel Kernel.Step Kernel.Feature.Flow Kernel.Proofs.Concurrency.Equal K5bOffered K5bUnit
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bTallied (closing)
open K5bAccuracy (Wired)

local instance waitsThroughs : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {e : ElementId} {type_ : String} {leave : Leave} {flows : List FlowId} {o : Occurrence}

/-- The completion its behaviour queues. -/
abbrev sole (o : Occurrence) (leave : Leave) : Signal := .complete o.id leave (.values []) .outward

/-- **What the model says of such an element**, reached by `via`: its begin opens nothing and queues its completion, and that leaves by `flows`. -/
structure Through (ctx : Ctx) (e : ElementId) (type_ : String) (leave : Leave) (flows : List FlowId) : Prop where
  typed : ctx.program.sourceType? e = some type_
  declared : ∃ element, ctx.program.element? e = some element ∧ element.envelope?.bind (·.multiInstance) = none ∧ (element.envelope?.map (·.compensationHandlers)).getD [] = [] ∧
    (leave = .flows flows ∨ leave = .outgoing ∧ ∀ context, ownFlows ctx element context = .ok flows)
  jobless : ∀ o : Occurrence, o.element = e → leavesByJobs ctx o = false
  ordered : ∀ s id, ctx.takeOrder s id = .declared
  deaf : Unoffered Registry.hooks ctx
  unreleased : ∀ events u, releases ctx events u = []

/-- What its completion makes of the state its occurrence begins in. -/
def left (ctx : Ctx) (o : Occurrence) (flows : List FlowId) (u : State) : State :=
  ((u.withoutRecord o.id).emit (queued ctx false flows) o.scope (leaveSource o)).recordEnd (key u o) .completed

/-- An occurrence just begun: it owns nothing and nothing hangs on it. -/
structure Fresh (ctx : Ctx) (v : UnitKey) (o : Occurrence) (u : State) : Prop where
  record : u.occurrenceMap[o.id]? = some o
  begun : o.begun = true
  role : o.role = .element
  continues : o.continuation = .flow
  items : ∃ s, WellFormed ctx.program s ∧ u.openItems = s.openItems ∧ u.attached = s.attached ∧ ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id
  unowned : u.owners.getD o.id ∅ = ∅
  unlooped : u.slots.multiInstanceMap[o.id]? = none
  signals : u.batchSignals = []
  tokens : u.batchTokens = []
  issuing : u.issuing = v
  unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false

/-- **Its completion runs in the same unit.** -/
theorem Through.absorbs (wired : Wired ctx) (through : Through ctx e type_ leave flows) (named : o.element = e) (fresh : Fresh ctx v o u) : absorb Registry.hooks ctx 0 (u.signal (sole o leave)) = .ok (left ctx o flows u) := by
  obtain ⟨element, declared, unlooped, unhandled, leads⟩ := through.declared
  obtain ⟨base, formed, items, attached, bare⟩ := fresh.items
  have found : u.occurrence? o.id = some o := by simp [State.occurrence?, fresh.record, fresh.begun, Option.filter]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have started : u.startReserved o type_ = (u, o) := by simp [State.startReserved, fresh.begun]
  obtain ⟨closes, disarms⟩ := K5bPasses.bare_same bare formed items attached
  have unowned : u.ownedBy o.id = [] := by simp only [State.ownedBy]; unfold ownedIn; simp [fresh.unowned]
  have run : complete Registry.hooks ctx o.id leave (.values []) .outward [] u = .ok (left ctx o flows u) := by
    unfold complete
    simp only [found, named, through.typed, started, offerCaught, List.isEmpty_nil, ite_true, closes, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
    rw [Laws.Registry.hooks_leave]
    unfold Feature.Subscriptions.leave
    simp only [disarms, K5bLeaves.select_idle wired, listenEnd, unlistened.listen, bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, resolveOutputs, fresh.continues]
    have written : ∀ writer, Registry.hooks.writeOutputs ctx o.scope [] writer u = .ok u := fun writer => by rw [Laws.Registry.hooks_writeOutputs]; rfl
    have calm : u.interruptedIn o.id = false := by simp [State.interruptedIn, State.localScope?, unowned]
    have nothing : Registry.hooks.completed ctx o u = .ok u := by
      rw [Laws.Registry.hooks_completed, K5bCompleted.completed_eq]
      have : K5bCompleted.plan ctx o u = .nothing := by
        unfold K5bCompleted.plan
        cases placed : Feature.Compensation.placement ctx o u with
        | none => rfl
        | some at_ =>
          obtain ⟨handler, target⟩ := at_
          have headless : (element.envelope?.bind (·.compensationHandlers.head?)) = none := by
            cases enveloped : element.envelope? with
            | none => rfl
            | some envelope => rw [enveloped] at unhandled; simp only [Option.map_some, Option.getD_some] at unhandled; simp [unhandled]
          have none_ : handler = none := by
            unfold Feature.Compensation.placement at placed
            simp only [named, declared, Option.bind_some, headless] at placed
            split at placed
            · cases placed
            · split at placed
              · split at placed <;> cases placed; rfl
              · split at placed
                · cases placed
                · split at placed <;> cases placed <;> rfl
          subst none_
          have unowning : Feature.Compensation.ownedScope? ctx o u = none := by
            unfold Feature.Compensation.ownedScope?
            split <;> simp [unowned]
          simp [unowning]
      rw [this]; rfl
    have removed : u.removeOccurrence ctx.positionLe o.id = u.withoutRecord o.id := by
      unfold State.removeOccurrence
      have : (u.withoutRecord o.id).ownedBy o.id = u.ownedBy o.id := by simp only [State.ownedBy, withoutRecord_eq]
      simp only [this, unowned, List.mergeSort_nil]; rfl
    have keys : u.keyOf o = key u o := by rw [keyOf_eq]
    rcases leads with rfl | ⟨rfl, own⟩
    · simp only [written, nothing, calm, Bool.false_eq_true, ite_false, removed, deferred_, keys]
      unfold continueAfter
      simp only [fresh.continues, Bool.false_eq_true, ite_false]
      rw [Laws.Registry.hooks_outflow]
      unfold Feature.Flow.outflow Feature.Flow.leaveBy
      simp only [K5bLeaves.rerun_none wired, Bool.and_false, Bool.false_eq_true, ite_false, through.ordered, through.jobless o named, lastFirst, bind, Except.bind, pure, Except.pure]
      rfl
    · simp only [written, nothing, calm, Bool.false_eq_true, ite_false, removed, deferred_, keys]
      unfold continueAfter
      simp only [fresh.continues, Bool.false_eq_true, ite_false]
      rw [Laws.Registry.hooks_outflow]
      unfold Feature.Flow.outflow Feature.Flow.leaveBy
      simp only [named, declared, own, K5bLeaves.rerun_none wired, Bool.and_false, Bool.false_eq_true, ite_false, through.ordered, through.jobless o named, lastFirst, bind, Except.bind, pure, Except.pure]
      rfl
  have batch : (u.signal (sole o leave)).batchSignals.drop 0 = [sole o leave] := by
    show (u.batchSignals ++ [sole o leave]).drop 0 = _
    rw [fresh.signals]; rfl
  have back : { u.signal (sole o leave) with batchSignals := (u.signal (sole o leave)).batchSignals.take 0 } = u := by
    have same : ∀ l, l = u.batchSignals → { u with batchSignals := l } = u := fun _ is_ => by subst is_; rfl
    exact same [] fresh.signals.symm
  have plain : (finishOf? ctx (u.signal (sole o leave)) (signalWork Registry.hooks ctx (sole o leave))).isNone = true := by
    have none_ : (u.signal (sole o leave)).slots.multiInstanceMap[o.id]? = none := fresh.unlooped
    unfold finishOf?
    simp only [wired.stage.invariant]
    simp only [signalWork, sole, none_, Option.map_none, Option.isNone_none]
  have standing : stale u (signalWork Registry.hooks ctx (sole o leave)) = false := by simp [stale, signalWork, SignalWork.occurrences, sole, found]
  have ungone : gone u (signalWork Registry.hooks ctx (sole o leave)) = none := by simp [gone, signalWork, sole, found]
  unfold absorb
  rw [batch]
  simp only [back, plain, fresh.unoffered _ (show (u.signal (sole o leave)).issuing = v from fresh.issuing)]
  unfold SignalWork.perform
  rw [standing, ungone]
  show (complete Registry.hooks ctx o.id leave (.values []) .outward [] u).mapError _ = _
  rw [run]; rfl

/-! ## The whole unit, reached by a token or by a queued begin -/

/-- Its entry changes nothing and its behaviour queues its completion. -/
def Sends (ctx : Ctx) (leave : Leave) (o : Occurrence) (u : State) : Prop :=
  ∃ behave : State → Outcome, entryOf Registry.hooks ctx o {} [] u = .ok (u, some { behave }) ∧ behave u = .ok (u.signal (sole o leave))

theorem Sends.dispatches (wired : Wired ctx) (sends : Sends ctx leave o u) : dispatch Registry.hooks ctx o {} [] u = .ok (u.signal (sole o leave)) := by
  obtain ⟨behave, enters, does⟩ := sends
  have unlistened := K5bSilent.silent wired.stage.admitted
  unfold dispatch runStages
  simp only [enters, bind, Except.bind]
  unfold afterEntry openStage
  simp only [Bool.not_false, Option.isNone_none, Bool.true_and, ite_true, unlistened.listen, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel), does]

theorem split_sends {header : Header} {payload : GatewayPayload} (declared : ctx.program.element? o.element = some (.gateway header payload)) (kind : payload.kind = .parallel) (few : payload.incoming.length ≤ 1)
    (carried : o.incoming.isSome = true) : Sends ctx (.flows payload.outgoing) o u := by
  obtain ⟨flow, carried⟩ := Option.isSome_iff_exists.mp carried
  have runs : Registry.hooks.opensArms ctx header payload o = false := by
    show Feature.Flow.opensArms ctx header payload o = false
    unfold Feature.Flow.opensArms gatewayRun; simp [kind]
  refine ⟨Registry.hooks.arriveGateway ctx header payload o, ?_, ?_⟩
  · unfold entryOf
    have unlooped : bodyLoop? (.gateway header payload) o = none := by simp [bodyLoop?, Element.envelope?]
    simp only [declared, unlooped, List.isEmpty_nil, ite_true]
    unfold gatewayEntry
    rw [runs]
  · show Feature.Flow.arriveGateway ctx header payload o u = _
    unfold Feature.Flow.arriveGateway gatewayRun join
    simp [kind, carried, few, signalComplete, bind, Except.bind]

theorem end_sends {header : Header} {payload : EventPayload} (declared : ctx.program.element? o.element = some (.event header payload)) (throws : payload.role = .throw .none) (leaves : Feature.Propagation.throwLeave payload = leave)
    (unmapped : payload.envelope.inputs = []) (unframed : ctx.program.framesElement (.event header payload) = false) : Sends ctx leave o u := by
  have enters : Registry.hooks.enterEvent ctx header payload o u = .ok u := by
    rw [Laws.Registry.hooks_enterEvent]; exact Laws.Work.enterEvent_unframed ⟨unmapped, unframed⟩
  refine ⟨Registry.hooks.arriveThrow ctx header payload .none o, ?_, ?_⟩
  · unfold entryOf
    have unlooped : bodyLoop? (.event header payload) o = none := by simp [bodyLoop?, Element.envelope?]
    simp only [declared, unlooped, List.isEmpty_nil, ite_true]
    unfold eventEntry
    simp only [throws, enters, bind, Except.bind]
  · rw [Laws.Registry.hooks_arriveThrow]
    unfold Feature.Propagation.arriveThrow
    simp only [leaves]

theorem start_sends {header : Header} {payload : StartPayload} (declared : ctx.program.element? o.element = some (.start header payload)) (carried : o.incoming = none) (inner : startsInstance u o.scope = false) : Sends ctx .outgoing o u := by
  refine ⟨Registry.hooks.arriveStart ctx header payload o, ?_, by rw [Laws.Registry.hooks_arriveStart]; rfl⟩
  unfold entryOf
  have unlooped : bodyLoop? (.start header payload) o = none := by simp [bodyLoop?, Element.envelope?]
  simp only [declared, unlooped, List.isEmpty_nil, ite_true, carried, Option.isSome_none, Bool.false_eq_true, ite_false]
  unfold startEntry
  simp only [inner, Bool.not_false, ite_true]

theorem left_signals (signals : u.batchSignals = []) : (left ctx o flows u).batchSignals = [] := by
  unfold left; rw [recordEnd_eq, emit_eq, withoutRecord_eq]; exact signals

open K5bArrived (ArriveStart) in
/-- **Reached by a token.** -/
theorem token_through (wired : Wired ctx) (through : Through ctx e type_ leave flows) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} (target : ctx.program.target? flow = some e)
    (unmarked : (ctx.program.element? e).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (site : K5bUnit.Site ctx v flow scope source s) (fresh : Fresh ctx v (begunTask v flow e scope) (openedTask v flow e scope type_ s).1)
    (sends : Sends ctx leave (begunTask v flow e scope) (openedTask v flow e scope type_ s).1) :
    tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok (closing v (.arrive flow) (some e) scope (left ctx (begunTask v flow e scope) flows (openedTask v flow e scope type_ s).1)) := by
  have open_ := opened_open unseeded site
  have standing : (opened v s).stands scope = true := by
    unfold State.stands State.scopeOf?
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    rw [found]
    simp [Option.filter, (opened_formed unseeded site).distinct.scopesKeyed _ _ found]
  have unlistened := K5bSilent.silent wired.stage.admitted
  obtain ⟨element, declared, unlooped, -, -⟩ := through.declared
  have role : roleOf ctx.program { element := e, scope, incoming := some flow } = .element := by unfold roleOf; simp [declared, unlooped, Continuation.body?]
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have made_ : (opened v s).beginOccurrence { element := e, scope, incoming := some flow } .element type_ = ((openedTask v flow e scope type_ s).1, begunTask v flow e scope) :=
    Prod.ext rfl (openedTask_eq v flow e scope type_ s)
  have body : arrive Registry.hooks ctx flow scope source (opened v s) = .ok ((openedTask v flow e scope type_ s).1.signal (sole (begunTask v flow e scope) leave)) := by
    unfold arrive takeFlow
    simp only [target, requireScope, standing, ite_true, unlistened.take, bind, Except.bind, pure, Except.pure, unmarked]
    simp only [reduceCtorEq, beq_iff_eq, ite_false, Bool.not_true, Bool.false_eq_true, ite_true, show ((Heard.silent == Heard.raised) = false) from rfl, show ((Heard.silent == Heard.silent) = true) from rfl]
    show begin Registry.hooks ctx { element := e, scope, incoming := some flow } (opened v s) = _
    unfold begin
    simp only [through.typed, requireScope, standing, ite_true, role, made_, deferred_, bind, Except.bind]
    exact sends.dispatches wired
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have unrun : (s.takeToken v).transitions.contains v = false := by simpa [takeToken_eq] using site.unrun
  have before : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, run.2.2.2.1]
  have after := K5bClosers.closes_written (v := v) unlistened through.deaf through.unreleased (cause := .arrive flow) (element := some e) (owner := scope) (left_signals (ctx := ctx) (o := begunTask v flow e scope) (flows := flows) fresh.signals)
  unfold tokenUnit moveToken microStep
  simp only [target, unrun, beq_eq_false_iff_ne.mpr unseeded, Bool.or_false, Bool.false_eq_true, ite_false, deferred_, before]
  change Except.map _ (Except.mapError _ ((arrive Registry.hooks ctx flow scope source (opened v s)).bind _)) = _
  rw [body]
  simp only [Except.bind, bind, through.absorbs wired rfl fresh]
  cases concluded : conclude Registry.hooks ctx v (.arrive flow) (some e) scope (left ctx (begunTask v flow e scope) flows (openedTask v flow e scope type_ s).1) with
  | error _ => rw [concluded] at after; cases after
  | ok _ => rw [concluded] at after; exact after

open K5bBegun (asks made begun BeginStart) in
open K5bSignalled (act taken) in
/-- **Reached by a queued begin.** -/
theorem signal_through (wired : Wired ctx) (through : Through ctx e type_ leave flows) {scope : ScopeOccurrenceId} (unseeded : v ≠ .ofRoot .seed) (start : BeginStart ctx v e scope s) (fresh : Fresh ctx v (made v e scope) (begun e scope type_ (taken v s)))
    (sends : Sends ctx leave (made v e scope) (begun e scope type_ (taken v s))) :
    act ctx v (.begin (asks e scope)) s = .ok (closing v (.signal (signalName (.begin (asks e scope)))) none State.root (left ctx (made v e scope) flows (begun e scope type_ (taken v s)))) := by
  have formed := start.site.rest.formed
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨element, declared, unlooped, -, -⟩ := through.declared
  have standing : (taken v s).stands scope = true := by
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp start.stands)
    have : (taken v s).scopeOf? scope = some entry := by simp [State.scopeOf?, taken, found, Option.filter, formed.distinct.scopesKeyed _ _ found]
    unfold State.stands; rw [this]; rfl
  have role : roleOf ctx.program (asks e scope) = .element := by unfold roleOf; simp [declared, unlooped, Continuation.body?]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have made_ := K5bBegun.begun_occurrence (type_ := type_) (task := e) (scope := scope) (t := taken v s) (v := v) rfl rfl
  have ran : begin Registry.hooks ctx (asks e scope) (taken v s) = .ok ((begun e scope type_ (taken v s)).signal (sole (made v e scope) leave)) := by
    unfold begin
    simp only [through.typed, requireScope, standing, ite_true, role, made_, deferred_, bind, Except.bind]
    exact sends.dispatches wired
  have unscoped : stale (taken v s) (signalWork Registry.hooks ctx (.begin (asks e scope))) = false := by simp [stale, signalWork, standing, beginActs, Continuation.body?]
  have ungone : gone (taken v s) (signalWork Registry.hooks ctx (.begin (asks e scope))) = none := by simp [gone, signalWork, beginActs, Continuation.body?]
  have dispatched : dispatchSignal Registry.hooks ctx (.begin (asks e scope)) (taken v s) = .ok ((begun e scope type_ (taken v s)).signal (sole (made v e scope) leave)) := by
    unfold dispatchSignal SignalWork.perform
    rw [unscoped, ungone]
    simp only [Bool.false_eq_true, ite_false]
    show (begin Registry.hooks ctx (asks e scope) (taken v s)).mapError _ = _
    rw [ran]; rfl
  have after := K5bClosers.closes_written (v := v) unlistened through.deaf through.unreleased (cause := .signal (signalName (.begin (asks e scope)))) (element := none) (owner := State.root) (left_signals (ctx := ctx) (o := made v e scope) (flows := flows) fresh.signals)
  have before : s.batchSignals.length = 0 := by rw [run.2.2.2.1]; rfl
  unfold act runEnabled
  dsimp only
  unfold microStep
  dsimp only
  rw [ite_eq_right (by rw [start.site.unrun, beq_eq_false_iff_ne.mpr unseeded]; exact Bool.false_ne_true)]
  simp only [deferred_, before]
  change Except.map _ ((Except.mapError _ ((dispatchSignal Registry.hooks ctx (.begin (asks e scope)) (taken v s)).bind _)).bind _) = _
  rw [dispatched]
  simp only [Except.bind, bind, through.absorbs wired rfl fresh]
  cases concluded : conclude Registry.hooks ctx v (.signal (signalName (.begin (asks e scope)))) none State.root (left ctx (made v e scope) flows (begun e scope type_ (taken v s))) with
  | error _ => rw [concluded] at after; cases after
  | ok _ => rw [concluded] at after; exact after

end K5bThroughs
