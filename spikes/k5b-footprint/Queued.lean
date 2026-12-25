module

public import Broods
public import Born
public import Due
import all Broods
import all Born
import all Due
import all Growing
import all Heirs
import all Batch
import all Survive
import all Kinds
import all Bared
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Arrived
import all Begun
import all Mixed
import all Lineage
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Step
import all Kernel.Step.Order

/-! # Spike (K5b, second pilot): what is due, and what each kind leaves queued

`due` speaks of the queue, the exchange of kinds speaks of cells. The heads of the batches come from the draft over the old schedule; new is what each
kind of the case leaves in the queue of signals, exactly. -/

@[expose] public section

namespace K5bTwins

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal
open K5bGeneral K5bSignalled K5bDue
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey}

/-! ## The heads of the batches -/

/-- `key` queues `signal`, and no signal of its batch runs before it. -/
structure Heads (s : State) (key : UnitKey) (signal : Signal) : Prop where
  queued : s.queuedSignals[key]? = some signal
  least : ∀ k other, s.queuedSignals[k]? = some other → batchOf k = batchOf key → UnitKey.breadth.val k key ≠ .lt

theorem mem_heads {p : UnitKey × Signal} : p ∈ headsOf s ↔ Heads s p.1 p.2 := by
  have spec := headsOf_spec s
  constructor
  · exact fun inside => ⟨mem_of_toList (spec.within _ inside), fun k other queued same =>
      spec.least _ inside (k, other) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued) same⟩
  · intro head
    obtain ⟨q, inside, same⟩ := spec.covers p (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr head.queued)
    have queued := mem_of_toList (spec.within _ inside)
    have one := head.least _ _ queued same
    have two := spec.least _ inside p (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr head.queued) same.symm
    have named : q.1 = p.1 := Classical.byContradiction fun apart => (Laws.State.UnitKey.breadth_total apart).elim one two
    have held : s.queuedSignals[p.1]? = some q.2 := by rw [← named]; exact queued
    have whole : q = p := Prod.ext named (Option.some.inj (held.symm.trans head.queued))
    exact whole ▸ inside

/-- **A signal is due** where it heads its batch and no batch it descends from has one queued. -/
theorem due_signal {e : Enabled} {k : UnitKey} {sig : Signal} (queued : s.queuedSignals[k]? = some sig) :
    Due s e ↔ ∃ key signal, e = .signal key signal (batchOf key) ∧ Heads s key signal ∧ Clear s key := by
  constructor
  · intro due
    obtain ⟨p, inside, rfl⟩ := (enabled_heads (d := none) (idle := idleChecks s) queued).1 _ due.1
    exact ⟨p.1, p.2, rfl, mem_heads.mp inside, due.2 _ _ _ rfl⟩
  · rintro ⟨key, signal, rfl, head, clear⟩
    refine ⟨?_, fun _ _ _ same => by cases same; exact clear⟩
    have listed : Enabled.signal key signal (batchOf key) ∈ signalsOf (headsOf s) := mem_signalsOf.mpr ⟨(key, signal), mem_heads.mpr head, rfl⟩
    rw [enabledUnits_eq]
    unfold enabledTail
    simp only [Option.bind_none]
    rw [ite_eq_left (by cases signals : signalsOf (headsOf s) with
      | nil => rw [signals] at listed; cases listed
      | cons => rfl)]
    exact listed

/-- **A token or an idle check is due** where no signal is queued. -/
theorem due_rest (quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none) {e : Enabled} :
    Due s e ↔ (∃ key token, e = .token key token ∧ s.queuedTokens[key]? = some token) ∨ ∃ scope ∈ idleChecks s, e = .idle scope := by
  have unsignalled : firstBreadth s.queuedSignals = none := by
    cases first : firstBreadth s.queuedSignals with
    | none => rfl
    | some p => have := firstBreadth_mem (unit := p.1) (signal := p.2) first; rw [quiet] at this; cases this
  have listed : e ∈ enabledUnits s none (idleChecks s) ↔ (∃ key token, e = .token key token ∧ s.queuedTokens[key]? = some token) ∨ ∃ scope ∈ idleChecks s, e = .idle scope := by
    rw [Kernel.Proofs.Concurrency.enabled_unsignalled unsignalled]
    simp only [List.mem_append, List.mem_map, Prod.exists]
    exact or_congr ⟨fun ⟨k, t, inside, same⟩ => ⟨k, t, same.symm, mem_of_toList inside⟩, fun ⟨k, t, same, queued⟩ => ⟨k, t, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued, same.symm⟩⟩
      ⟨fun ⟨x, inside, same⟩ => ⟨x, inside, same.symm⟩, fun ⟨x, inside, same⟩ => ⟨x, inside, same.symm⟩⟩
  refine ⟨fun due => listed.mp due.1, fun either => ⟨listed.mpr either, fun u sig b same => ?_⟩⟩
  rcases either with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> cases same

/-! ## What each kind leaves queued -/

theorem ended_none {next : Signal} (batch : t.batchSignals = []) : (K5bSignalled.ended v next t).queuedSignals = t.queuedSignals := by
  simp [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq, batch]

/-- A cancellation of an occurrence that owns no scope occurrence takes its own signal and queues none. -/
theorem bare_signals (wired : Wired ctx) {id : OccurrenceId} {o : Occurrence} (known : (Kind.bare id o).Known ctx v s) (ran : (Kind.bare id o).next.run ctx v s = .ok t) :
    t.queuedSignals = s.queuedSignals.erase v := by
  obtain ⟨unseeded, site, baring, _, _⟩ := known
  have start : K5bBared.BareStart ctx v id o s s := ⟨site, baring.bareable⟩
  obtain ⟨left, dispatched, batched, rfl⟩ := act_ended wired unseeded (K5bBared.bare_works baring.keyed (taken v s)) site start.body ran
  have body := start.body.held
  rw [K5bCancels.dispatch_cancel body.record baring.keyed, K5bBared.cancel_eq body.record baring.keyed body.alike.formed body.owned] at dispatched
  rw [ended_none batched.signals]
  cases dispatched
  rw [(K5bBared.withdrawn_leaves body.alike.formed body.owned).1]
  simp [K5bCancels.noted, State.withoutRecord, disarm_def, closeOwnItems_def, taken]

/-- Leaving a scope occurrence drops its tokens, never a signal. -/
theorem leave_signals (le : Issue → Issue → Bool) (x : ScopeOccurrenceId) (u : State) : (u.leaveScope le x).queuedSignals = u.queuedSignals := by
  simp [State.leaveScope, State.clearInside, State.recordCancelled]

theorem withdraw_signals (id : OccurrenceId) (u : State) : (u.withdrawOccurrence id).queuedSignals = u.queuedSignals := by
  have one : ∀ (scopes : List ScopeOccurrence) (u : State), (scopes.foldl (fun t entry => t.withdrawInside entry.id) u).queuedSignals = u.queuedSignals := by
    intro scopes
    induction scopes with
    | nil => exact fun _ => rfl
    | cons first rest ih => intro u; exact (ih _).trans (by simp [State.withdrawInside])
  rw [withdrawOccurrence_def]
  exact (one _ _).trans (by simp [disarm_def, closeOwnItems_def])

/-- A cancellation takes its own signal and queues none, whatever it ends. -/
theorem cancel_signals (wired : Wired ctx) {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence} (known : (Kind.cancel id x o).Known ctx v s) (ran : (Kind.cancel id x o).next.run ctx v s = .ok t) :
    t.queuedSignals = s.queuedSignals.erase v := by
  obtain ⟨unseeded, site, ending, _, _⟩ := known
  have start : K5bCancels.CancelStart ctx v id x o s s := ⟨site, ending.cancelable⟩
  obtain ⟨left, dispatched, batched, rfl⟩ := act_ended wired unseeded (K5bCancels.cancel_works ending.keyed (taken v s)) site start.body ran
  have body := start.body.held
  rw [K5bCancels.dispatch_cancel body.record ending.keyed, K5bCancels.cancel_eq body.record ending.keyed body.alike.formed body.owned] at dispatched
  rw [ended_none batched.signals]
  cases dispatched
  have noted_ : ∀ (marked : Bool) (u : State), (K5bCancels.noted o marked u).queuedSignals = u.queuedSignals := fun _ _ => rfl
  have without : ∀ u : State, (u.withoutRecord id).queuedSignals = u.queuedSignals := fun _ => rfl
  have taken_ : (taken v s).queuedSignals = s.queuedSignals.erase v := rfl
  rw [noted_, leave_signals, without, withdraw_signals, taken_]

/-- A firing takes its own signal and queues the host's cancellation and the boundary's completion. -/
theorem fire_signals (wired : Wired ctx) {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String}
    (known : (Kind.fire item fired host).Known ctx v s) (heir : Heir ctx item host k o b flows type_ s) (ran : (Kind.fire item fired host).next.run ctx v s = .ok t) :
    t.queuedSignals = ((s.queuedSignals.erase v).insert (v.signalUnit 0) (.cancel host)).insert (v.signalUnit 1) (K5bPasses.passes b flows) := by
  obtain ⟨firing, ready⟩ := known
  have start := ready.start
  obtain ⟨owner, boundary, found, interrupts⟩ := firing.found
  obtain ⟨_, _, found', leads⟩ := heir.leads
  rw [found] at found'; cases found'
  have works := K5bFired.fire_works (v := v) wired firing.queued firing.site firing.hangs found interrupts firing.evented (taken v s)
  obtain ⟨made, dispatched, batched, rfl⟩ := act_ended wired firing.unseeded works start.site start.body ran
  obtain rfl := K5bFired.fire_left wired firing.queued firing.site firing.hangs found interrupts firing.evented start.body dispatched
  rw [ended_two batched.signals, ← heir.named, leads]
  have kept : (K5bFired.left item host boundary (taken v s)).queuedSignals = s.queuedSignals.erase v := by
    have held : ((K5bBreaks.interrupted item host (taken v s))).queuedSignals = s.queuedSignals.erase v := by
      unfold K5bBreaks.interrupted
      refine withdrawHeldOf_induction (fun t => t.queuedSignals = s.queuedSignals.erase v) (fun t scope same => by rw [withdrawHeld_def, dropHeld_eq]; exact same) _ host ?_
      exact (withdraw_signals host _).trans rfl
    simp only [K5bFired.left, signal_eq, held]
  rw [kept]

/-- A token that begins a plain User Task queues no signal. -/
theorem enter_signals (wired : Wired ctx) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String}
    (known : (Kind.enter flow scope source task header payload work type_).Known ctx v s) (ran : (Kind.enter flow scope source task header payload work type_).next.run ctx v s = .ok t) :
    t.queuedSignals = s.queuedSignals := by
  obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := known
  obtain ⟨_, stages⟩ := K5bArrived.arrive_stages wired plain typed target unmarked unseeded s start
  have whole : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [stages] at whole
  cases made : K5bArrived.behaves ctx v flow task scope header payload (openedTask v flow task scope type_ s).1 with
  | error e => simp [andThen, lift, made, Except.map, Except.mapError] at whole
  | ok w =>
    have quiet := K5bArrived.Arrives.quiet plain ⟨s, start, rfl⟩ made
    simp only [andThen, lift, made, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole
    subst whole
    have run := start.site.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    obtain ⟨detail, shape⟩ := K5bArrived.behaves_opens plain made
    have shape := shape.trans ((openItem_eq _ _ _).trans (putItem_eq _ _ _))
    have opened : (openedTask v flow task scope type_ s).1.queuedSignals = s.queuedSignals ∧ (openedTask v flow task scope type_ s).1.batchSignals = s.batchSignals := by
      rw [openedTask, beginOccurrence_eq rfl]; constructor <;> simp [takeToken_eq]
    have none_ : releases ctx w.writes w = [] := by rw [quiet.unwritten]; simp [releases]
    have signals : w.batchSignals = [] := by rw [shape]; exact opened.2.trans run.2.2.2.1
    have kept : w.queuedSignals = s.queuedSignals := by rw [shape]; exact opened.1
    exact Eq.trans (by simp [K5bUnit.ended, writeEnded, none_, signals, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]) kept

end K5bTwins
