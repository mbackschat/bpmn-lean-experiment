module
public import Tying
public import Moves

public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing

import all Homing
import all Mingling
import all Passers
import all Neighbours
import all Mixing
import all EqualLeave
import all EqualEffect
import all Tended
import all Broods
import all Meeting
import all Paths
import all Closes
import all Queued
import all Lanes
import all Allots
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
import all Signalled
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
import all Accounts
import all Fork
import all Alone
import all Twins
import all Ties
import all Exchange
import all Growing
import all Due
import all Heirs
import all Tells
import all Bared
import all Arrived
import all Begun
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Step.Order
import all Kernel.Step.Offer
import all Moves
import all Tying

/-!
# Spike (K5b, eleventh pilot): any two waiting units change places

`units_exchange` is one theorem for every pair: a token or a queued begin run through, a Sub-Process entered, an idle Sub-Process completed. Its premises are the
program's (`Laid`) and what a state carries (`Along`); that the first unit ran is asked, that either is offered is not.
-/

@[expose] public section

namespace K5bLanes

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Paired (Item Lineage)
open K5bGeneral K5bClosers K5bTwins K5bDue
open K5bThroughs (queuing Through Sends)
open K5bTallied (tally Less)
open K5bAccuracy (Wired)
open K5bInner (inward)
open K5bTies (ranUnit)
open K5bOffered K5bUnit
open Kernel.Feature.Flow (queued leaveSource)

local instance waitsSwaps : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {R opens : ElementId → Prop} {good : FlowId → Prop} {s t : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence}

/-! ## A unit as the closure runs it -/

theorem token_run {token : Token} : ranUnit Registry.hooks ctx (.token v token) s = some t ↔ tokenUnit Registry.hooks ctx v token s = .ok t := by
  simp only [ranUnit, tokenUnit, runEnabled]
  cases moveToken Registry.hooks ctx v token (s.takeToken v) <;> simp [Except.toOption, Except.map, bind, Except.bind, pure, Except.pure]

theorem signal_run {signal : Signal} {batch : UnitKey} : ranUnit Registry.hooks ctx (.signal v signal batch) s = some t ↔ K5bSignalled.act ctx v signal s = .ok t := by
  simp only [ranUnit, K5bSignalled.act, runEnabled]
  cases microStep Registry.hooks ctx v (.signal (signalName signal)) none State.root (dispatchSignal Registry.hooks ctx signal) { s with queuedSignals := s.queuedSignals.erase v } <;> simp [Except.toOption, Except.map, bind, Except.bind, pure, Except.pure]

/-- Each waiting unit has a key. -/
theorem keyed (flat : Flat ctx R s) {e : Enabled} (waits : Waits s e) : ∃ v, Keyed v e := by
  cases e with
  | token key _ => exact ⟨key, rfl⟩
  | signal key _ _ => exact ⟨key, rfl⟩
  | idle entry => obtain ⟨v, _, _, pends, _⟩ := flat.pends ⟨entry, waits.1, rfl⟩; exact ⟨v, pends.unit⟩

/-- It has it alone. -/
theorem keyed_inj (flat : Flat ctx R s) {e e' : Enabled} (waits : Waits s e) (waits' : Waits s e') (one : Keyed v e) (two : Keyed v e') : e = e' := by
  cases e with
  | token key token =>
    cases one
    obtain ⟨p, i, shape⟩ := flat.tokens _ _ waits
    cases e' with
    | token key' token' => cases two; cases waits.symm.trans waits'; rfl
    | signal key' _ _ => cases two; obtain ⟨q, j, shape'⟩ := flat.signals _ _ waits'.1; exact (unlike (shape.symm.trans shape')).elim
    | idle entry => exact ((idleUnit_other (ctx := ctx) two).2.1 p i shape).elim
  | signal key signal batch =>
    cases one
    obtain ⟨p, i, shape⟩ := flat.signals _ _ waits.1
    cases e' with
    | token key' token' => cases two; obtain ⟨q, j, shape'⟩ := flat.tokens _ _ waits'; exact (unlike (shape'.symm.trans shape)).elim
    | signal key' signal' batch' =>
      cases two
      obtain ⟨queued, rfl⟩ := waits
      obtain ⟨queued', rfl⟩ := waits'
      cases queued.symm.trans queued'; rfl
    | idle entry => exact ((idleUnit_other (ctx := ctx) two).2.2.1 p i shape).elim
  | idle entry =>
    cases e' with
    | token key' _ => cases two; obtain ⟨p, i, shape⟩ := flat.tokens _ _ waits'; exact ((idleUnit_other (ctx := ctx) one).2.1 p i shape).elim
    | signal key' _ _ => cases two; obtain ⟨p, i, shape⟩ := flat.signals _ _ waits'.1; exact ((idleUnit_other (ctx := ctx) one).2.2.1 p i shape).elim
    | idle entry' =>
      have at_ := entry_at flat waits.1
      have at' := entry_at flat waits'.1
      have stands := fun {e : ScopeOccurrence} (found : s.scopeMap[e.id]? = some e) => (List.mem_map.mpr ⟨_, mem_scopeList.mpr ⟨_, found⟩, rfl⟩ : e.id ∈ scopeIds s)
      have same := idleUnit_inj flat.rest.formed (stands at_) (stands at') one two
      rw [same, at'] at at_; cases at_; rfl

/-- What has run now had not before. -/
theorem run_fresh (flat : Flat ctx R s) {e : Enabled} (waits : Waits s e) (key : Keyed v e) (ran : ranUnit Registry.hooks ctx e s = some t) : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed := by
  cases e with
  | token _ token => cases key; exact token_unran (token_run.mp ran)
  | signal _ signal batch => cases key; obtain ⟨_, step, _⟩ := K5bSignalled.act_steps waits.1 (signal_run.mp ran); exact Laws.Step.fireStep_fresh step
  | idle entry =>
    refine ⟨?_, (idleUnit_other (ctx := ctx) key).1⟩
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, flat.unrun _ _ v (entry_at flat waits.1) (idle_free flat.rest.formed ⟨_, waits.1, rfl⟩).2.1 key]; rfl

/-- **Each waiting unit of the class leaves a state of the class.** -/
theorem unit_moves (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good) (along : Along ctx R opens good s) {e : Enabled} (waits : Waits s e) (key : Keyed v e) (ran : ranUnit Registry.hooks ctx e s = some t) :
    Along ctx R opens good t ∧ Shifted v e s t ∧ (Fewer v s t ∨ ∃ begin_, Nests ctx R opens e begin_) := by
  cases e with
  | token _ token =>
    cases key
    obtain ⟨flow, scope, source, rfl, inside⟩ := along.tokens _ _ waits
    obtain ⟨sub, target, ⟨element, type_, leave, flows, passes, unmarked, sends⟩ | ⟨header, payload, start, type_, enters⟩ | ⟨header, payload, work, type_, halts⟩⟩ := laid.onto flow inside
    · obtain ⟨a, b, c⟩ := token_moves wired asked laid along waits target passes unmarked (sends v scope) (token_run.mp ran); exact ⟨a, b, .inl c⟩
    · obtain ⟨a, b, _⟩ := nest_moves wired asked along waits target enters (token_run.mp ran); exact ⟨a, b, .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, target, enters, rfl⟩⟩
    · obtain ⟨a, b, c⟩ := halt_moves wired asked along waits target halts (token_run.mp ran); exact ⟨a, b, .inl c⟩
  | signal _ signal batch =>
    cases key
    obtain ⟨e, scope, rfl, inside⟩ := along.signals _ _ waits.1
    obtain ⟨a, b, c⟩ := begin_moves wired asked laid along waits.1 inside (signal_run.mp ran); exact ⟨a, b, .inl c⟩
  | idle entry => obtain ⟨a, b, c⟩ := idle_moves wired asked laid along waits key ((idle_run key).mp ran); exact ⟨a, b, .inl c⟩

/-- Every other waiting unit still waits. -/
theorem others_wait (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good) (along : Along ctx R opens good s) {e e' : Enabled} (waits : Waits s e) (waits' : Waits s e') (other : e ≠ e') (ran : ranUnit Registry.hooks ctx e s = some t) : Waits t e' := by
  obtain ⟨v, key⟩ := keyed along.flat waits
  obtain ⟨along', shifted, _⟩ := unit_moves wired asked laid along waits key ran
  refine shifted.waits along.flat along'.flat waits' (fun two => other (keyed_inj along.flat waits waits' key two)) fun entry same ⟨entry', is_, ids⟩ => ?_
  subst same; subst is_
  have := entry_at along.flat waits.1
  rw [← ids, entry_at along.flat waits'.1] at this; cases this; exact other rfl

/-! ## Two units apart -/

theorem closer_quiet {writes : List (String × Value)} {place : Place} : Apart' (closerEffect o writes) (K5bLeaves.choosingEffect place {}) := by
  refine ⟨fun cell => ⟨fun no => ?_, fun no => no.1⟩, ⟨fun _ no => no.elim, fun _ no => no.elim⟩, fun removed place' => ⟨fun no => no.1.elim, fun no => no.1.elim⟩⟩
  rcases no.2 with read | no
  · simp [K5bLeaves.choosingEffect, Laws.IL.Holds] at read
  · exact no

/-- And what a User Task's begin reads is nothing a completion writes. -/
theorem closer_halts {e : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (halts : Halts ctx e header payload work type_) {writes : List (String × Value)} {scope : ScopeOccurrenceId} :
    Apart' (closerEffect o writes) (K5bBegun.beginEffect ctx (.activity header payload) e scope) := by
  refine ⟨fun cell => ⟨fun no => ?_, fun no => no.1⟩, ⟨fun _ no => no.elim, fun _ no => no.elim⟩, fun removed place' => ⟨fun no => no.1.elim, fun no => no.1.elim⟩⟩
  rcases no.2 with read | no
  · exact halts.unread _ read
  · exact no

/-- **A token or a queued begin of the class** is a unit any other may stand beside, and it works in no idle Sub-Process. -/
theorem quiet_neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good) (along : Along ctx R opens good s) {e : Enabled} (waits : Waits s e) (key : Keyed v e) (busy : ∀ entry, e ≠ .idle entry) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) :
    ∃ (σ : ScopeOccurrenceId) (effect : Effect) (F W : Foot) (run : State → Outcome) (Holds : State → Prop), Neighbour ctx v ⟨σ, none, false⟩ effect F W run Holds s ∧ (∀ o writes, Apart' (closerEffect o writes) effect) ∧
      (∀ u y, ranUnit Registry.hooks ctx e u = some y ↔ run u = .ok y) ∧ ∀ entry, Waits s (.idle entry) → ¬ Above σ entry.id := by
  have flat := along.flat
  cases e with
  | token _ token =>
    cases key
    obtain ⟨flow, scope, source, rfl, inside⟩ := along.tokens _ _ waits
    have away : ∀ entry, Waits s (.idle entry) → ¬ Above scope entry.id := fun entry idle above => by
      obtain ⟨_, _, _, pends, _⟩ := flat.pends ⟨entry, idle.1, rfl⟩
      exact pends.closes.bare.tokens _ _ waits (atOrBelow_suffix.mpr above)
    have start : K5bArrived.ArriveStart ctx v flow scope source s := ⟨⟨flat.rest, waits, unrun⟩, flat.whole.bound, flat.runless⟩
    obtain ⟨p, i, shape⟩ := flat.tokens _ _ waits
    obtain ⟨sub, target, ⟨element, type_, leave, flows, passes, unmarked, sends⟩ | ⟨header, payload, st, type_, enters⟩ | ⟨header, payload, work, type_, halts⟩⟩ := laid.onto flow inside
    · have unsignalled : s.queuedSignals[v]? = none := by
        cases found : s.queuedSignals[v]? with
        | none => rfl
        | some _ => obtain ⟨q, j, two⟩ := flat.signals _ _ found; exact (unlike (shape.symm.trans two)).elim
      exact ⟨scope, _, _, _, _, _, token_neighbour wired asked flat.whole passes.through target (by rw [passes.passing.declared]; exact unmarked) passes.passing.quiet (sends v scope) unseeded (by rw [shape]; exact tokenUnit_unoffered) ⟨start, unsignalled⟩,
        fun _ _ => closer_quiet, fun _ _ => token_run, away⟩
    · have known : (Kind.nest flow scope source sub header payload st type_).Known ctx v s := ⟨unseeded, target, enters.nesting.unmarked, enters.nesting.plain, enters.nesting.typed, start⟩
      exact ⟨scope, _, _, _, _, _, known_neighbour wired asked flat.whole known, fun _ _ => closer_quiet, fun _ _ => token_run, away⟩
    · have known : (Kind.enter flow scope source sub header payload work type_).Known ctx v s := ⟨unseeded, target, halts.unmarked, halts.plain, halts.typed, start⟩
      exact ⟨scope, _, _, _, _, _, known_neighbour wired asked flat.whole known, fun _ _ => closer_halts halts, fun _ _ => token_run, away⟩
  | signal _ signal batch =>
    cases key
    obtain ⟨el, scope, rfl, inside⟩ := along.signals _ _ waits.1
    obtain ⟨p, i, shape⟩ := flat.signals _ _ waits.1
    obtain ⟨element, type_, leave, flows, passes, sends⟩ := laid.starts el inside
    obtain ⟨rootless, standing, stands⟩ := flat.stands _ _ waits.1
    have untokened : s.queuedTokens[v]? = none := by
      cases found : s.queuedTokens[v]? with
      | none => rfl
      | some _ => obtain ⟨q, j, two⟩ := flat.tokens _ _ found; exact (unlike (two.symm.trans shape)).elim
    refine ⟨scope, _, _, _, _, _, begin_neighbour wired asked flat.whole passes.through (sends v scope) unseeded (by rw [shape]; exact signalUnit_unoffered)
      ⟨⟨⟨flat.rest, waits.1, unrun⟩, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [stands]; rfl), flat.whole.bound, flat.runless⟩, untokened, inner_start flat stands rootless rfl⟩, fun _ _ => closer_quiet, fun _ _ => signal_run, fun entry idle above => ?_⟩
    obtain ⟨_, _, _, pends, _⟩ := flat.pends ⟨entry, idle.1, rfl⟩
    have inside := atOrBelow_suffix.mpr above
    simp only [State.atOrBelow, Bool.or_eq_true, beq_iff_eq] at inside
    rcases inside with same | under
    · exact idle.2 _ _ waits.1 same
    · exact pends.closes.bare.nested _ _ stands under
  | idle entry => exact (busy entry rfl).elim

theorem unparented (flat : Flat ctx R s) {e : Enabled} (waits : Waits s e) (key : Keyed v e) (unrun : s.transitions.contains w = false) (unseeded : w ≠ .ofRoot .seed) : ∀ i, v ≠ w.tokenUnit i ∧ v ≠ w.signalUnit i := fun i => by
  obtain ⟨tokens, signals⟩ := no_child flat unrun unseeded
  cases e with
  | token _ token =>
    cases key
    obtain ⟨p, j, shape⟩ := flat.tokens _ _ waits
    exact ⟨fun same => by subst same; exact (nomatch (tokens i).symm.trans waits), fun same => unlike (shape.symm.trans same)⟩
  | signal _ signal batch =>
    cases key
    obtain ⟨p, j, shape⟩ := flat.signals _ _ waits.1
    exact ⟨fun same => unlike (same.symm.trans shape), fun same => by have := waits.1; rw [same, signals i] at this; cases this⟩
  | idle entry => exact ⟨(idleUnit_other (ctx := ctx) key).2.1 w i, (idleUnit_other (ctx := ctx) key).2.2.1 w i⟩

theorem quiet_sep {σ σ' : ScopeOccurrenceId} : Sep s ⟨σ, none, false⟩ ⟨σ', none, false⟩ := ⟨nofun, fun _ ⟨_, no, _⟩ => (nomatch no), fun _ ⟨_, no, _⟩ => (nomatch no)⟩

theorem closer_sep (closes : Closes ctx v x entry o s) {σ : ScopeOccurrenceId} (away : ¬ Above σ x) : Sep s (closerOwn o) ⟨σ, none, false⟩ :=
  ⟨nofun, fun y inside => by rw [closes.regions inside]; exact ⟨away, fun _ ⟨_, no, _⟩ => (nomatch no)⟩, fun _ ⟨_, no, _⟩ => (nomatch no)⟩

/-- **Any two waiting units change places.** -/
theorem units_exchange (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good) (along : Along ctx R opens good s) {e e' : Enabled} (waits : Waits s e) (waits' : Waits s e') (other : e ≠ e') {y : State}
    (ran : ranUnit Registry.hooks ctx e s = some t) (ran' : ranUnit Registry.hooks ctx e' t = some y) : ∃ u, ranUnit Registry.hooks ctx e' s = some u ∧ ranUnit Registry.hooks ctx e u = some y := by
  have flat := along.flat
  obtain ⟨v, key⟩ := keyed flat waits
  obtain ⟨w, key'⟩ := keyed flat waits'
  obtain ⟨along', shifted, _⟩ := unit_moves wired asked laid along waits key ran
  have apart : v ≠ w := fun same => other (keyed_inj flat waits waits' key (same ▸ key'))
  obtain ⟨unrun, unseeded⟩ := run_fresh flat waits key ran
  obtain ⟨unrun', unseeded'⟩ := run_fresh along'.flat (others_wait wired asked laid along waits waits' other ran) key' ran'
  rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, shifted.ran w apart.symm, ← Std.ExtTreeMap.contains_eq_isSome_getElem?] at unrun'
  have unrelated : Unrelated v w := ⟨apart, fun i => ⟨(unparented flat waits key unrun' unseeded' i).1, (unparented flat waits key unrun' unseeded' i).2, (unparented flat waits' key' unrun unseeded i).1, (unparented flat waits' key' unrun unseeded i).2⟩⟩
  by_cases one : ∃ entry, e = .idle entry <;> by_cases two : ∃ entry, e' = .idle entry
  · obtain ⟨entry, rfl⟩ := one
    obtain ⟨entry', rfl⟩ := two
    obtain ⟨g, lined⟩ := along.lined
    have at_ := entry_at flat waits.1
    have at' := entry_at flat waits'.1
    obtain ⟨v', w', e, e', o, o', _, _, _, _, _, _, _, _, _, _, model, model', pends, pends', bare, bare', pair, apart'⟩ := idles_apart wired asked laid.homes.modelled flat lined ⟨⟨_, waits.1, rfl⟩, waits.2⟩ ⟨⟨_, waits'.1, rfl⟩, waits'.2⟩ fun same => by
      rw [same, at'] at at_; cases at_; exact other rfl
    obtain rfl := Option.some.inj (at_.symm.trans pends.found)
    obtain rfl := Option.some.inj (at'.symm.trans pends'.found)
    obtain ⟨u, a, b⟩ := closers_meet wired asked flat.whole model model' pends pends' pair bare bare' apart' ((idle_run pends.unit).mp ran) ((idle_run pends'.unit).mp ran')
    exact ⟨u, (idle_run pends'.unit).mpr a, (idle_run pends.unit).mpr b⟩
  · obtain ⟨entry, rfl⟩ := one
    obtain ⟨σ, effect, F, W, run, Holds, b, quiet, runs, away⟩ := quiet_neighbour wired asked laid along waits' key' (fun entry same => two ⟨entry, same⟩) unrun' unseeded'
    obtain ⟨v', e, o, pends, room, begun, role, continues, bare⟩ := flat.pends ⟨entry, waits.1, rfl⟩
    obtain rfl := Option.some.inj ((show UnitKey.idleUnit? entry.id = some v from key).symm.trans pends.unit)
    obtain rfl := Option.some.inj ((entry_at flat waits.1).symm.trans pends.found)
    obtain ⟨_, _, _, _, _, model, _⟩ := laid.homes o room begun role continues
    obtain ⟨u, a, c⟩ := closer_neighbour_meet wired asked flat.whole model pends bare b (closer_sep pends.closes (away entry waits)) unrelated (quiet _ _) ((idle_run key).mp ran) ((runs _ _).mp ran')
    exact ⟨u, (runs _ _).mpr a, (idle_run key).mpr c⟩
  · obtain ⟨entry, rfl⟩ := two
    obtain ⟨σ, effect, F, W, run, Holds, b, quiet, runs, away⟩ := quiet_neighbour wired asked laid along waits key (fun entry same => one ⟨entry, same⟩) unrun unseeded
    obtain ⟨v', e, o, pends, room, begun, role, continues, bare⟩ := flat.pends ⟨entry, waits'.1, rfl⟩
    obtain rfl := Option.some.inj ((show UnitKey.idleUnit? entry.id = some w from key').symm.trans pends.unit)
    obtain rfl := Option.some.inj ((entry_at flat waits'.1).symm.trans pends.found)
    obtain ⟨_, _, _, _, _, model, _⟩ := laid.homes o room begun role continues
    obtain ⟨u, a, c⟩ := neighbour_closer_meet wired asked flat.whole model pends bare b (closer_sep pends.closes (away entry waits')) (K5bGeneral.Unrelated.symm unrelated) (quiet _ _) ((runs _ _).mp ran) ((idle_run key').mp ran')
    exact ⟨u, (idle_run key').mpr a, (runs _ _).mpr c⟩
  · obtain ⟨σ, el, F, W, run, Holds, a, _, runs, _⟩ := quiet_neighbour wired asked laid along waits key (fun entry same => one ⟨entry, same⟩) unrun unseeded
    obtain ⟨σ', el', F', W', run', Holds', b, _, runs', _⟩ := quiet_neighbour wired asked laid along waits' key' (fun entry same => two ⟨entry, same⟩) unrun' unseeded'
    obtain ⟨u, c, d⟩ := neighbours_meet flat.whole flat.rest a b quiet_sep unrelated ((runs _ _).mp ran) ((runs' _ _).mp ran')
    exact ⟨u, (runs' _ _).mpr c, (runs _ _).mpr d⟩

end K5bLanes

#print axioms K5bLanes.unit_moves
#print axioms K5bLanes.units_exchange
