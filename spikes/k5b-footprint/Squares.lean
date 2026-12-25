module
public import Swaps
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
import all Swaps
import all Exchange

/-!
# Spike (K5b, eleventh pilot): the closure of a laid program ends in one state whatever the order

A Sub-Process entered queues a begin, which goes before every token and idle check. So where a due unit enters one, the other due unit is not offered next,
and no square of two units closes (`SquareAt.ofUnits` asks that it is). The square closes over the two stretches: a unit and the begin it queues.
`units_exchange` fills the grid; this file says how long a stretch is, that the states between are the class's, and that the two orders are offered.
-/

@[expose] public section

namespace K5bLanes

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open K5bGeneral K5bTwins K5bDue K5bTies
open K5bExchange (SquareAt Part Runs grid)
open K5bAccuracy (Wired)
open K5bInner (inward)

local instance waitsSquares : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {R opens : ElementId → Prop} {good : FlowId → Prop} {s t : State} {v w : UnitKey}

def Silent (s : State) : Prop := ∀ key : UnitKey, s.queuedSignals[key]? = none

/-- At most one signal is queued. -/
def Sole (s : State) : Prop := ∀ (key key' : UnitKey) signal signal', s.queuedSignals[key]? = some signal → s.queuedSignals[key']? = some signal' → key = key'

theorem Silent.fewer (silent : Silent s) (fewer : Fewer v s t) : Silent t := fun key => by
  cases found : t.queuedSignals[key]? with
  | none => rfl
  | some signal => have := (fewer key signal found).2; rw [silent key] at this; cases this

theorem Silent.sole (silent : Silent s) : Sole s := fun key _ _ _ found => by rw [silent key] at found; cases found

/-- **What is due**, of a state with at most one signal queued: that one, or else whatever waits. -/
theorem due_waits (flat : Flat ctx R s) {e : Enabled} (due : Due s e) : Waits s e := by
  by_cases loud : ∃ (k : UnitKey) (sig : Signal), s.queuedSignals[k]? = some sig
  · obtain ⟨k, sig, queued⟩ := loud
    obtain ⟨key, signal, rfl, head, _⟩ := (due_signal queued).mp due
    exact ⟨head.queued, rfl⟩
  · have quiet : Silent s := fun k => by
      cases found : s.queuedSignals[k]? with
      | none => rfl
      | some sig => exact (loud ⟨k, sig, found⟩).elim
    rcases (due_rest quiet).mp due with ⟨key, token, rfl, found⟩ | ⟨scope, inside, rfl⟩
    · exact found
    · exact ⟨inside, fun key _ found => by rw [quiet key] at found; cases found⟩

theorem waits_due (quiet : Silent s) {e : Enabled} (waits : Waits s e) : Due s e := by
  refine (due_rest quiet).mpr ?_
  cases e with
  | token key token => exact .inl ⟨key, token, rfl, waits⟩
  | signal key _ _ => have := waits.1; rw [quiet key] at this; cases this
  | idle entry => exact .inr ⟨entry, waits.1, rfl⟩

theorem sole_due (sole : Sole s) {key : UnitKey} {signal : Signal} (queued : s.queuedSignals[key]? = some signal) : Due s (.signal key signal (batchOf key)) :=
  (due_signal queued).mpr ⟨key, signal, rfl, ⟨queued, fun k other there _ => by rw [sole _ _ _ _ there queued]; simp [Std.ReflCmp.compare_self]⟩, fun k _ there _ ahead => ahead.2 (by rw [sole _ _ _ _ there queued])⟩

abbrev rest_ (s : State) : Config := ⟨[], false, s⟩

theorem waits_offered (quiet : Silent s) (running : s.status = .running) {e : Enabled} (waits : Waits s e) : (closure Registry.hooks ctx).offered (rest_ s) (.unit e) := ⟨rfl, running, rfl, waits_due quiet waits⟩

/-- Where a unit is due, only units are offered. -/
theorem only_units {c : Config} {e : Enabled} (round : c.round = []) (due : Due c.state e) {a : Action} (offered : (closure Registry.hooks ctx).offered c a) : ∃ e', a = .unit e' ∧ Due c.state e' := by
  have busy : ¬ Rests c.state := fun rests => by have := due.1; rw [rests] at this; cases this
  obtain ⟨_, _, offers⟩ := offered
  cases a with
  | unit e' => exact ⟨e', rfl, offers.2⟩
  | join slot =>
    obtain ⟨later, one | ⟨_, rests, _⟩⟩ := offers
    · rw [round] at one; cases one
    · exact (busy rests).elim
  | finish => exact (busy offers.2.1).elim

/-! ## A stretch -/

/-- A waiting unit and the begin it queues, if any. -/
inductive Stretch (ctx : Ctx) (R opens : ElementId → Prop) (s : State) : List Action → Prop where
  | nil : Stretch ctx R opens s []
  | one {e : Enabled} : Waits s e → (∀ b, ¬ Nests ctx R opens e b) → Stretch ctx R opens s [.unit e]
  | two {e b : Enabled} : Waits s e → Nests ctx R opens e b → Stretch ctx R opens s [.unit e, .unit b]

/-- What holds of a state between: work at rest that waits is the class's. -/
def Between_ (ctx : Ctx) (R opens : ElementId → Prop) (good : FlowId → Prop) (c : Config) (P : State → Prop) : Prop := ∃ s, c = rest_ s ∧ Along ctx R opens good s ∧ P s

section
variable (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good)
include wired asked

theorem nest_leaves_begin (along : Along ctx R opens good s) {e b : Enabled} (waits : Waits s e) (nests : Nests ctx R opens e b) (ran : ranUnit Registry.hooks ctx e s = some t) :
    ∃ key signal, b = .signal key signal (batchOf key) ∧ t.queuedSignals = s.queuedSignals.insert key signal := by
  obtain ⟨v, flow, scope, source, sub, header, payload, start, type_, rfl, target, enters, rfl⟩ := nests
  obtain ⟨_, _, signals⟩ := nest_moves (e' := .token v (.flow flow scope source)) wired asked along waits target enters (token_run.mp ran)
  exact ⟨_, _, rfl, signals⟩

theorem nest_waits (along : Along ctx R opens good s) {e b : Enabled} (waits : Waits s e) (nests : Nests ctx R opens e b) (ran : ranUnit Registry.hooks ctx e s = some t) : Waits t b := by
  obtain ⟨key, signal, rfl, signals⟩ := nest_leaves_begin wired asked along waits nests ran
  exact ⟨by rw [signals]; simp, rfl⟩

include laid

theorem Stretch.head (along : Along ctx R opens good s) {a : Action} {as : List Action} (stretch : Stretch ctx R opens s (a :: as)) {c : Config} (ran : (closure Registry.hooks ctx).run a (rest_ s) = some c) :
    ∃ e t, a = .unit e ∧ Waits s e ∧ ranUnit Registry.hooks ctx e s = some t ∧ c = rest_ t ∧ Along ctx R opens good t ∧ Stretch ctx R opens t as ∧ t.status = s.status := by
  cases stretch with
  | @one e waits plain =>
    obtain ⟨t, made, rfl⟩ := unit_run.mp ran
    obtain ⟨v, key⟩ := keyed along.flat waits
    obtain ⟨along', shifted, _⟩ := unit_moves wired asked laid along waits key made
    exact ⟨e, t, rfl, waits, made, rfl, along', .nil, shifted.status⟩
  | @two e b waits nests =>
    obtain ⟨t, made, rfl⟩ := unit_run.mp ran
    obtain ⟨v, key⟩ := keyed along.flat waits
    obtain ⟨along', shifted, _⟩ := unit_moves wired asked laid along waits key made
    refine ⟨e, t, rfl, waits, made, rfl, along', .one (nest_waits wired asked along waits nests made) fun b' ⟨_, _, _, _, _, _, _, _, _, no, _⟩ => ?_, shifted.status⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := nests
    cases no

/-- A stretch still waits beside a unit that is not its first. -/
theorem Stretch.beside (along : Along ctx R opens good s) {as : List Action} (stretch : Stretch ctx R opens s as) {e : Enabled} (waits : Waits s e) (other : ∀ a ∈ as, a ≠ .unit e) (ran : ranUnit Registry.hooks ctx e s = some t) : Stretch ctx R opens t as := by
  cases stretch with
  | nil => exact .nil
  | one waits' plain => exact .one (others_wait wired asked laid along waits waits' (fun same => other _ (.head _) (by rw [same])) ran) plain
  | two waits' nests => exact .two (others_wait wired asked laid along waits waits' (fun same => other _ (.head _) (by rw [same])) ran) nests

/-- **Two stretches change places**, whether or not they are offered. -/
theorem stretches_exchange (along : Along ctx R opens good s) {xs ys : List Action} (stretch : Stretch ctx R opens s xs) (stretch' : Stretch ctx R opens s ys) (apart : ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) {u m : Config}
    (one : K5bExchange.Path (closure Registry.hooks ctx) (rest_ s) xs u) (two : K5bExchange.Path (closure Registry.hooks ctx) u ys m) :
    ∃ b, K5bExchange.Path (closure Registry.hooks ctx) (rest_ s) ys b ∧ K5bExchange.Path (closure Registry.hooks ctx) b xs m := by
  refine grid (At := fun xs ys c => (∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) ∧ ∃ s, c = rest_ s ∧ Along ctx R opens good s ∧ Stretch ctx R opens s xs ∧ Stretch ctx R opens s ys) (fun {as x bs c a} at_ ran => ?_) (fun {as y bs c b} at_ ran => ?_) (fun {as x bs y c} at_ {a m} ran ran' => ?_) ⟨apart, s, rfl, along, stretch, stretch'⟩ one two
  · obtain ⟨apart, s, rfl, along, stretch, stretch'⟩ := at_
    obtain ⟨e, t, rfl, waits, made, rfl, along', rest, _⟩ := stretch.head wired asked laid along ran
    exact ⟨fun a inside b inside' => apart a (.tail _ inside) b inside', t, rfl, along', rest, stretch'.beside wired asked laid along waits (fun b inside same => apart _ (.head _) b inside same.symm) made⟩
  · obtain ⟨apart, s, rfl, along, stretch, stretch'⟩ := at_
    obtain ⟨e, t, rfl, waits, made, rfl, along', rest, _⟩ := stretch'.head wired asked laid along ran
    exact ⟨fun a inside b inside' => apart a inside b (.tail _ inside'), t, rfl, along', stretch.beside wired asked laid along waits (fun a inside same => apart a inside _ (.head _) same) made, rest⟩
  · obtain ⟨apart, s, rfl, along, stretch, stretch'⟩ := at_
    obtain ⟨e, t, rfl, waits, made, rfl, _, _⟩ := stretch.head wired asked laid along ran
    have other := apart _ (.head _) y (.head _)
    have waits' : ∃ e', y = .unit e' ∧ Waits s e' := by cases stretch' with | one w _ => exact ⟨_, rfl, w⟩ | two w _ => exact ⟨_, rfl, w⟩
    obtain ⟨e', rfl, waits'⟩ := waits'
    obtain ⟨y, made', rfl⟩ := unit_run.mp ran'
    obtain ⟨u, a, b⟩ := units_exchange wired asked laid along waits waits' (fun same => other (by rw [same])) made made'
    exact ⟨rest_ u, unit_run.mpr ⟨u, a, rfl⟩, unit_run.mpr ⟨y, b, rfl⟩⟩

/-- **A stretch is offered** from a state with no signal queued, and leaves one. -/
theorem Stretch.runs (along : Along ctx R opens good s) (quiet : Silent s) (running : s.status = .running) {a : Action} {as : List Action} (stretch : Stretch ctx R opens s (a :: as)) {c : Config} (path : K5bExchange.Path (closure Registry.hooks ctx) (rest_ s) (a :: as) c) :
    Runs (closure Registry.hooks ctx) (rest_ s) (a :: as) c ∧ ∃ t, c = rest_ t ∧ Silent t ∧ Along ctx R opens good t ∧ t.status = .running := by
  cases path with
  | @cons _ _ c' _ _ ran rest =>
    have fewer : ∀ {e : Enabled} {s t : State}, Along ctx R opens good s → Waits s e → (∀ b, ¬ Nests ctx R opens e b) → ranUnit Registry.hooks ctx e s = some t → ∃ v, Keyed v e ∧ Fewer v s t := fun along waits plain made => by
      obtain ⟨v, key⟩ := keyed along.flat waits
      obtain ⟨_, _, fewer | ⟨b, nests⟩⟩ := unit_moves wired asked laid along waits key made
      · exact ⟨v, key, fewer⟩
      · exact (plain b nests).elim
    cases stretch with
    | @one e waits plain =>
      obtain ⟨_, t, same, _, made, rfl, along', _, status⟩ := (Stretch.one (ctx := ctx) (R := R) (opens := opens) waits plain).head wired asked laid along ran
      cases same
      cases rest
      obtain ⟨v, _, few⟩ := fewer along waits plain made
      exact ⟨.cons (waits_offered quiet running waits) ran .nil, t, rfl, quiet.fewer few, along', status.trans running⟩
    | @two e b waits nests =>
      obtain ⟨_, t, same, _, made, rfl, along', stretch', status⟩ := (Stretch.two (ctx := ctx) (R := R) (opens := opens) waits nests).head wired asked laid along ran
      cases same
      cases rest with
      | cons ran' rest =>
        cases rest
        obtain ⟨_, t', same, waits', made', rfl, along'', _, status'⟩ := stretch'.head wired asked laid along' ran'
        cases same
        obtain ⟨key, signal, rfl, signals⟩ := nest_leaves_begin wired asked along waits nests made
        have only : ∀ (k : UnitKey) sig, t.queuedSignals[k]? = some sig → k = key := fun k sig found => by
          rw [signals, Std.ExtTreeMap.getElem?_insert] at found
          split at found
          · rename_i same; exact (Std.LawfulEqCmp.eq_of_compare same).symm
          · rw [quiet k] at found; cases found
        have plain : ∀ b, ¬ Nests ctx R opens (.signal key signal (batchOf key)) b := fun _ ⟨_, _, _, _, _, _, _, _, _, no, _⟩ => nomatch no
        obtain ⟨v, at_, few⟩ := fewer along' waits' plain made'
        cases at_
        exact ⟨.cons (waits_offered quiet running waits) ran (.cons ⟨rfl, status.trans running, rfl, sole_due (fun k k' _ _ a b => (only k _ a).trans (only k' _ b).symm) waits'.1⟩ ran' .nil), t', rfl, fun k => by
          cases found : t'.queuedSignals[k]? with
          | none => rfl
          | some _ => have := few k _ found; exact (this.1 (only k _ this.2)).elim, along'', status'.trans (status.trans running)⟩

/-- While a begin is queued, it is what is offered. -/
def Loud (ctx : Ctx) (R opens : ElementId → Prop) (good : FlowId → Prop) (c : Config) : Prop := ∃ s, c = rest_ s ∧ Along ctx R opens good s ∧ s.status = .running ∧ Sole s ∧ ∃ (key : UnitKey) (signal : Signal), s.queuedSignals[key]? = some signal

omit wired asked laid in
theorem Loud.offers {c : Config} (loud : Loud ctx R opens good c) : ∃ a, (closure Registry.hooks ctx).offered c a := by
  obtain ⟨s, rfl, along, running, sole, key, signal, queued⟩ := loud
  exact ⟨.unit _, rfl, running, rfl, sole_due sole queued⟩

/-- **How long a stretch is**: what ran while a begin was queued is that begin, if the unit queued one. -/
theorem stretch_of (along : Along ctx R opens good s) (quiet : Silent s) (running : s.status = .running) {e : Enabled} (waits : Waits s e) {c m : Config} {as : List Action} (ran : (closure Registry.hooks ctx).run (.unit e) (rest_ s) = some c)
    (part : Part (closure Registry.hooks ctx) (Loud ctx R opens good) c as m) (over : ¬ Loud ctx R opens good m) : Stretch ctx R opens s (.unit e :: as) ∧ K5bExchange.Path (closure Registry.hooks ctx) (rest_ s) (.unit e :: as) m := by
  obtain ⟨t, made, rfl⟩ := unit_run.mp ran
  obtain ⟨v, key⟩ := keyed along.flat waits
  obtain ⟨along', shifted, left⟩ := unit_moves wired asked laid along waits key made
  by_cases nests : ∃ b, Nests ctx R opens e b
  · obtain ⟨b, nests⟩ := nests
    obtain ⟨key, signal, same, signals⟩ := nest_leaves_begin wired asked along waits nests made
    have only : ∀ (k : UnitKey) sig, t.queuedSignals[k]? = some sig → k = key ∧ sig = signal := fun k sig found => by
      rw [signals, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · rename_i same; cases found; exact ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, rfl⟩
      · rw [quiet k] at found; cases found
    have loud : Loud ctx R opens good (rest_ t) := ⟨t, rfl, along', shifted.status.trans running, fun k k' _ _ a b => (only k _ a).1.trans (only k' _ b).1.symm, key, signal, by rw [signals]; simp⟩
    have shape : ∀ {as m}, Part (closure Registry.hooks ctx) (Loud ctx R opens good) (rest_ t) as m → (as = [] ∧ m = rest_ t) ∨ as = [.unit b] ∧ ¬ Loud ctx R opens good m ∧ K5bExchange.Path (closure Registry.hooks ctx) (rest_ t) as m := fun part => by
      induction part with
      | nil => exact .inl ⟨rfl, rfl⟩
      | @snoc as m next r part busy offered ran' ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨_, no, _⟩
        · refine .inr ?_
          have queued : t.queuedSignals[key]? = some signal := by rw [signals]; simp
          obtain ⟨e', rfl, due⟩ := only_units rfl (sole_due (fun k k' _ _ a b => (only k _ a).1.trans (only k' _ b).1.symm) queued) offered
          obtain ⟨k, sig, rfl, head, _⟩ := (due_signal queued).mp due
          obtain ⟨rfl, rfl⟩ := only k sig head.queued
          subst same
          refine ⟨rfl, fun ⟨_, is_, _, _, _, k', sig', found⟩ => ?_, .cons ran' .nil⟩
          obtain ⟨t', made', rfl⟩ := unit_run.mp ran'
          cases is_
          obtain ⟨_, _, fewer | ⟨_, _, _, _, _, _, _, _, _, _, no, _⟩⟩ := unit_moves (v := k) wired asked laid along' (e := .signal k sig (batchOf k)) ⟨queued, rfl⟩ rfl made'
          · have := fewer k' sig' found; exact this.1 (only k' sig' this.2).1
          · cases no
        · exact (no busy).elim
    rcases shape part with ⟨rfl, rfl⟩ | ⟨rfl, _, path⟩
    · exact (over loud).elim
    · exact ⟨.two waits nests, .cons ran path⟩
  · have fewer : Fewer v s t := left.resolve_right fun ⟨b, at_⟩ => nests ⟨b, at_⟩
    have still : ¬ Loud ctx R opens good (rest_ t) := fun ⟨_, is_, _, _, _, k, sig, found⟩ => by cases is_; have := (fewer k sig found).2; rw [quiet k] at this; cases this
    have shape : ∀ {as m}, Part (closure Registry.hooks ctx) (Loud ctx R opens good) (rest_ t) as m → as = [] ∧ m = rest_ t := fun part => by
      induction part with
      | nil => exact ⟨rfl, rfl⟩
      | snoc _ busy _ _ ih => obtain ⟨_, rfl⟩ := ih; exact (still busy).elim
    obtain ⟨rfl, rfl⟩ := shape part
    exact ⟨.one waits fun b at_ => nests ⟨b, at_⟩, .cons ran .nil⟩

theorem stretch_lets (along : Along ctx R opens good s) {as : List Action} (stretch : Stretch ctx R opens s as) {e : Enabled} (waits : Waits s e) (other : ∀ a ∈ as, a ≠ .unit e) {c : Config} (path : K5bExchange.Path (closure Registry.hooks ctx) (rest_ s) as c) : ∃ t, c = rest_ t ∧ Waits t e := by
  induction as generalizing s with
  | nil => cases path; exact ⟨s, rfl, waits⟩
  | cons a as ih =>
    cases path with
    | cons ran rest =>
      obtain ⟨e', t, rfl, waits', made, rfl, along', stretch', _⟩ := stretch.head wired asked laid along ran
      exact ih along' stretch' (others_wait wired asked laid along waits' waits (fun same => other _ (.head _) (by rw [same])) made) (fun a inside => other a (.tail _ inside)) rest

/-- **Any two due units of a state of the class exchange.** -/
theorem due_square {c : Config} (along : Along ctx R opens good c.state) (sole : Sole c.state) (over : c.over = false) (running : c.state.status = .running) (round : c.round = []) {e e' : Enabled} (due : Due c.state e) (due' : Due c.state e') (other : e ≠ e') :
    SquareAt (closure Registry.hooks ctx) Eq c (.unit e) (.unit e') := by
  obtain ⟨r, o, s⟩ := c
  cases over; cases round
  simp only at along sole running due due'
  have waits := due_waits along.flat due
  have waits' := due_waits along.flat due'
  rcases Classical.em (∃ (k : UnitKey) (sig : Signal), s.queuedSignals[k]? = some sig) with loud | loud
  · obtain ⟨k, sig, queued⟩ := loud
    obtain ⟨a, one, rfl, head, _⟩ := (due_signal queued).mp due
    obtain ⟨b, two, rfl, head', _⟩ := (due_signal queued).mp due'
    obtain rfl := sole _ _ _ _ head.queued head'.queued
    cases head.queued.symm.trans head'.queued
    exact (other rfl).elim
  have quiet : Silent s := fun k => by
    cases found : s.queuedSignals[k]? with
    | none => rfl
    | some sig => exact (loud ⟨k, sig, found⟩).elim
  -- a unit that waits is no begin a unit that waits queues, and two such begins differ
  have cross : ∀ {e e' : Enabled} {as as' : List Action}, Waits s e → Waits s e' → e ≠ e' → Stretch ctx R opens s (.unit e :: as) → Stretch ctx R opens s (.unit e' :: as') → ∀ a ∈ (Action.unit e :: as), ∀ b ∈ (Action.unit e' :: as'), a ≠ b := fun {e e' as as'} waits waits' other one two a inA b inB same => by
    have unsignalled : ∀ {e b : Enabled}, Waits s e → ∀ {e'}, Nests ctx R opens e' b → e ≠ b := fun waits _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, is_⟩ same => by
      subst same; subst is_
      have := waits.1; rw [quiet] at this; cases this
    cases one with
    | one _ _ =>
      cases inA with
      | tail _ no => cases no
      | head =>
        cases two with
        | one _ _ => cases inB with | head => cases same; exact other rfl | tail _ no => cases no
        | two _ nests' => rcases inB with _ | ⟨_, _ | ⟨_, no⟩⟩; · cases same; exact other rfl
                          · cases same; exact unsignalled waits nests' rfl
                          · cases no
    | two _ nests =>
      rcases inA with _ | ⟨_, _ | ⟨_, no⟩⟩
      · cases two with
        | one _ _ => cases inB with | head => cases same; exact other rfl | tail _ no => cases no
        | two _ nests' => rcases inB with _ | ⟨_, _ | ⟨_, no⟩⟩; · cases same; exact other rfl
                          · cases same; exact unsignalled waits nests' rfl
                          · cases no
      · cases two with
        | one _ _ => cases inB with | head => cases same; exact unsignalled waits' nests rfl | tail _ no => cases no
        | two _ nests' =>
          rcases inB with _ | ⟨_, _ | ⟨_, no⟩⟩
          · cases same; exact unsignalled waits' nests rfl
          · cases same
            obtain ⟨v, _, _, _, _, _, _, _, _, rfl, _, _, one⟩ := nests
            obtain ⟨w, _, _, _, _, _, _, _, _, rfl, _, _, two⟩ := nests'
            rw [one] at two
            have key := (UnitKey.signalUnit_inj.mp (Enabled.signal.inj two).1).1
            subst key
            cases waits.symm.trans waits'
            exact other rfl
          · cases no
      · cases no
  have beside_ : ∀ {as : List Action}, Stretch ctx R opens s (.unit e :: as) → ∀ a ∈ (Action.unit e :: as), a ≠ .unit e' := fun {as} stretch => by
    by_cases nests : ∃ b, Nests ctx R opens e' b
    · obtain ⟨b, nests⟩ := nests
      exact fun a inside => cross waits waits' other stretch (.two waits' nests) a inside _ (.head _)
    · exact fun a inside => cross waits waits' other stretch (.one waits' fun b at_ => nests ⟨b, at_⟩) a inside _ (.head _)
  refine fun {_} => SquareAt.ofStretches (Loud ctx R opens good) Loud.offers (fun {a xs t} ran part over => ?_) (fun {a xs t u ys m} ran part over ran' part' over' => ?_)
  · obtain ⟨stretch, path⟩ := stretch_of wired asked laid along quiet running waits ran part over
    obtain ⟨_, t, rfl, quiet', _, running'⟩ := stretch.runs wired asked laid along quiet running path
    obtain ⟨_, same, waits''⟩ := stretch_lets wired asked laid along stretch waits' (beside_ stretch) path
    cases same; exact waits_offered quiet' running' waits''
  · obtain ⟨stretch, path⟩ := stretch_of wired asked laid along quiet running waits ran part over
    obtain ⟨_, t, rfl, quiet', along', running'⟩ := stretch.runs wired asked laid along quiet running path
    have plain := beside_ stretch
    obtain ⟨_, same, waits''⟩ := stretch_lets wired asked laid along stretch waits' plain path
    cases same
    obtain ⟨stretch'', path'⟩ := stretch_of wired asked laid along' quiet' running' waits'' ran' part' over'
    have stretch' : Stretch ctx R opens s (.unit e' :: ys) := by cases stretch'' with | one _ plain => exact .one waits' plain | two _ nests => exact .two waits' nests
    obtain ⟨b, one, two⟩ := stretches_exchange wired asked laid along stretch stretch' (cross waits waits' other stretch stretch') path path'
    obtain ⟨runs, b, rfl, quietB, alongB, runningB⟩ := stretch'.runs wired asked laid along quiet running one
    have plain' : ∀ a ∈ (Action.unit e' :: ys), a ≠ .unit e := fun a inside same => cross waits waits' other stretch stretch' _ (.head _) a inside same.symm
    obtain ⟨_, same, waitsB⟩ := stretch_lets wired asked laid along stretch' waits plain' one
    cases same
    have stretchB : Stretch ctx R opens b (.unit e :: xs) := by clear plain plain'; cases stretch with | one _ bare => exact .one waitsB bare | two _ nests => exact .two waitsB nests
    obtain ⟨runsB, _⟩ := stretchB.runs wired asked laid alongB quietB runningB two
    cases runs with
    | cons offered ranB rest => exact ⟨_, ranB, m, rest.append runsB, rfl⟩

/-! ## The closure -/

/-- What holds of every configuration the closure of a laid program reaches. -/
def Kept_ (ctx : Ctx) (R opens : ElementId → Prop) (good : FlowId → Prop) (c : Config) : Prop := c.over = true ∨ c.round = [] ∧ Along ctx R opens good c.state ∧ Sole c.state

theorem kept_steps {c c' : Config} {a : Action} (kept : Kept_ ctx R opens good c) (offered : (closure Registry.hooks ctx).offered c a) (ran : (closure Registry.hooks ctx).run a c = some c') : Kept_ ctx R opens good c' := by
  obtain ⟨over, running, offers⟩ := offered
  rcases kept with no | ⟨round, along, sole⟩
  · rw [over] at no; cases no
  cases a with
  | unit e =>
    obtain ⟨t, made, rfl⟩ := unit_run.mp ran
    have waits := due_waits along.flat offers.2
    obtain ⟨v, key⟩ := keyed along.flat waits
    obtain ⟨along', _, left⟩ := unit_moves wired asked laid along waits key made
    refine .inr ⟨rfl, along', ?_⟩
    rcases left with fewer | ⟨b, nests⟩
    · exact fun k k' _ _ one two => sole k k' _ _ (fewer k _ one).2 (fewer k' _ two).2
    · obtain ⟨key, signal, _, signals⟩ := nest_leaves_begin wired asked along waits nests made
      have quiet : Silent c.state := fun k => by
        cases found : c.state.queuedSignals[k]? with
        | none => rfl
        | some sig =>
          obtain ⟨_, _, same, _⟩ := (due_signal found).mp offers.2
          obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := nests
          cases same
      have only : ∀ (k : UnitKey) sig, t.queuedSignals[k]? = some sig → k = key := fun k sig found => by
        rw [signals, Std.ExtTreeMap.getElem?_insert] at found
        split at found
        · rename_i same; exact (Std.LawfulEqCmp.eq_of_compare same).symm
        · rw [quiet k] at found; cases found
      exact fun k k' _ _ one two => (only k _ one).trans (only k' _ two).symm
  | join slot =>
    obtain ⟨later, one | ⟨_, _, ready⟩⟩ := offers
    · rw [round] at one; cases one
    · rw [along.flat.joinless] at ready; cases ready
  | finish =>
    simp only [closure, along.flat.joinless, Option.map_eq_some_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact .inl rfl

/-- **Every schedule of a laid program's closure ends as one does.** -/
theorem agrees_laid {program : Program} (same : ctx.program = program) {clocked start first : State} (along : Along ctx R opens good { start with reporting := [] }) (sole : Sole { start with reporting := [] }) {trace : List Action} {settled : State × RunLog}
    (run : MRuns Registry.hooks (due ctx) (Metered.initial ctx start) trace (.ok settled)) (closed : closing program clocked (.ok settled) = .ok first) : Agreement.Agrees Registry.hooks program ctx clocked start first (due ctx) :=
  agrees_of_square (good := Kept_ ctx R opens good) (same ▸ asked.ordered) (square_of_units fun {c e e'} kept over running round due due' other => by
    rcases kept with no | ⟨_, along, sole⟩
    · rw [over] at no; cases no
    · exact due_square wired asked laid along sole over running round due due' other) (fun kept offered ran => kept_steps wired asked laid kept offered ran) (.inr ⟨rfl, along, sole⟩) run closed
end

end K5bLanes

#print axioms K5bLanes.stretches_exchange
#print axioms K5bLanes.due_square
#print axioms K5bLanes.agrees_laid
