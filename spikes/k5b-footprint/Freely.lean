module

public import Acting
public import Swaps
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
import all Always
import all Swaps
import all Homing
import all Arriving
import all Shifting
import all Queued
import all Mingling
import all Mixing
import all Exchange
import all Ties
import all Due
import all Paths
import all Closes
import all Squares
import all Acting

/-!
# Spike (K5b, twelfth pilot): every schedule of a closure of such a class agrees

`freely` is the closure with every waiting unit offered, a signal as the head of its batch. Where two units are offered there, each is still offered after the other
ran, so its square is of two units. What the kernel's schedule offers, it offers; where the kernel's schedule ends, it ends.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open Kernel.State (atOrBelow below)
open K5bGeneral K5bClosers K5bDue K5bTies K5bExchange K5bUnit K5bTwins
open K5bTallied (tally)
open K5bAccuracy (Wired)
open K5bTwins (Busies)

local instance waitsFreely : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {e e' : Enabled} {c c' : Config}

/-- A signal goes in its batch's order. -/
def Leads (s : State) : Enabled → Prop
  | .signal key signal _ => Heads s key signal
  | _ => True

/-- What may run where whatever waits is offered. -/
def Offered_ (ctx : Ctx) (c : Config) : Action → Prop
  | .unit e => c.round = [] ∧ Waits c.state e ∧ Leads c.state e
  | a => Offers Registry.hooks ctx c a

def freely (ctx : Ctx) : Sys Config Action where
  offered c a := c.over = false ∧ c.state.status = .running ∧ Offered_ ctx c a
  run := (closure Registry.hooks ctx).run

/-! ## The two offer alike -/

theorem head_exists (always : Always ctx s) {key : UnitKey} {signal : Signal} (queued : s.queuedSignals[key]? = some signal) : ∃ k sig, Due s (.signal k sig (batchOf k)) := by
  cases first : firstBreadth s.queuedSignals with
  | none => have inside := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued; rw [firstBreadth_eq_none.mp first] at inside; cases inside
  | some p =>
    obtain ⟨k, sig⟩ := p
    have there := firstBreadth_mem first
    exact ⟨k, sig, (due_signal there).mpr ⟨k, sig, rfl, ⟨there, fun j other at_ _ lt => by
      by_cases same : j = k
      · subst same; simp [Std.ReflCmp.compare_self] at lt
      · exact breadth_asymm lt (firstBreadth_least first at_ same)⟩, first_clear first⟩⟩

/-- Whatever waits keeps the closure from a rest. -/
theorem Waits.restless (always : Always ctx s) (waits : Waits s e) : ∃ e', Due s e' := by
  by_cases loud : ∃ (k : UnitKey) (sig : Signal), s.queuedSignals[k]? = some sig
  · obtain ⟨k, sig, queued⟩ := loud; obtain ⟨k', sig', due⟩ := head_exists always queued; exact ⟨_, due⟩
  · have quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none := fun k => by
      cases found : s.queuedSignals[k]? with
      | none => rfl
      | some sig => exact (loud ⟨k, sig, found⟩).elim
    cases e with
    | token key token => exact ⟨_, (due_rest quiet).mpr (.inl ⟨key, token, rfl, waits⟩)⟩
    | signal key signal batch => exact (loud ⟨key, signal, waits.1⟩).elim
    | idle entry => exact ⟨_, (due_rest quiet).mpr (.inr ⟨entry, waits.1, rfl⟩)⟩

theorem Waits.unrested (always : Always ctx s) (waits : Waits s e) : ¬ Rests s := fun rests => by
  obtain ⟨_, due⟩ := waits.restless always; have := due.1; rw [rests] at this; cases this

theorem due_leads (due : Due s e) : Waits s e ∧ Leads s e := by
  by_cases loud : ∃ (k : UnitKey) (sig : Signal), s.queuedSignals[k]? = some sig
  · obtain ⟨k, sig, queued⟩ := loud
    obtain ⟨key, signal, rfl, head, _⟩ := (due_signal queued).mp due
    exact ⟨⟨head.queued, rfl⟩, head⟩
  · have quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none := fun k => by
      cases found : s.queuedSignals[k]? with
      | none => rfl
      | some sig => exact (loud ⟨k, sig, found⟩).elim
    rcases (due_rest quiet).mp due with ⟨key, token, rfl, found⟩ | ⟨scope, inside, rfl⟩
    · exact ⟨found, trivial⟩
    · exact ⟨⟨inside, fun key _ found => by rw [quiet key] at found; cases found⟩, trivial⟩

theorem offered_freely {a : Action} (offered : (closure Registry.hooks ctx).offered c a) : (freely ctx).offered c a := by
  obtain ⟨over, running, offers⟩ := offered
  refine ⟨over, running, ?_⟩
  cases a with
  | unit e => exact ⟨offers.1, due_leads offers.2⟩
  | _ => exact offers

/-- What is kept along a run: the class, wherever the closure is not over. -/
def Kept (ctx : Ctx) (Cls : State → Thing → Prop) (c : Config) : Prop := c.over = true ∨ Good ctx Cls c.state

theorem ends_freely (kept : Kept ctx Cls c) (stops : Terminal (closure Registry.hooks ctx) c) : Terminal (freely ctx) c := fun a offered => by
  obtain ⟨over, running, offers⟩ := offered
  cases a with
  | unit e =>
    rcases kept with no | good
    · rw [over] at no; cases no
    · obtain ⟨e', due⟩ := offers.2.1.restless good.always
      exact stops (.unit e') ⟨over, running, offers.1, due⟩
  | join slot => exact stops (.join slot) ⟨over, running, offers⟩
  | finish => exact stops .finish ⟨over, running, offers⟩

/-! ## The squares -/

/-- A signal that leads its batch leads it still beside a unit that is not of the batch's own. -/
theorem Leads.moved (always : Always ctx s) {spent : Thing → Prop} {mine : OccurrenceId → Prop} {σ : ScopeOccurrenceId} (moved : Moved Loose Cls spent mine v σ s t) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed)
    (waits : Waits s e') (apart : ¬ Keyed v e') (after : Waits t e') (leads : Leads s e') : Leads t e' := by
  cases e' with
  | signal key signal batch =>
    refine ⟨after.1, fun k other there same => ?_⟩
    rcases moved.signals k other there with was | ⟨⟨i, rfl⟩, _⟩
    · exact leads.least k other was same
    · rw [batchOf_signalUnit] at same
      rcases batchOf_cases key with ⟨_, root⟩ | ⟨step, pushed⟩
      · exact (apart (root.symm.trans same.symm)).elim
      · have hung := always.whole.mixed.rooted.signals key (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [waits.1]; rfl))
        exact ((hung v step (by rw [same]; exact pushed)).elim (fun ran => by rw [unrun] at ran; cases ran) unseeded).elim
  | _ => trivial

/-- What a class owes of the closure's other steps. -/
structure Whole_ (ctx : Ctx) (Loose : ElementId → Prop) (Cls : State → Thing → Prop) : Prop extends Class ctx Loose Cls where
  /-- An idle scope occurrence where nothing is queued is a Sub-Process of the class. -/
  rooms : ∀ {s : State} {entry : ScopeOccurrence}, Good ctx Cls s → Idling s entry → ∃ v o, Room ctx Loose entry.id entry v o s
  /-- A join that fires leaves the class. -/
  fires : ∀ {s : State} {slot : SlotKey} {p : UnitKey × State}, Good ctx Cls s → fireJoin Registry.hooks ctx slot s = .ok p → Good ctx Cls { p.2 with reporting := [] }

variable (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (cls : Whole_ ctx Loose Cls)
include wired asked cls

/-- **One unit of the class ran**: its key, that it was fresh, and what it left. -/
theorem unit_ran (good : Good ctx Cls s) (waits : Waits s e) (ran : ranUnit Registry.hooks ctx e s = some t) :
    ∃ v, Keyed v e ∧ s.transitions.contains v = false ∧ v ≠ .ofRoot .seed ∧ Acts ctx Loose Cls v e s ∧ Good ctx Cls t ∧ ∃ spent mine σ, (∀ e', Waits s e' → thing e' ≠ thing e → ¬ spent (thing e')) ∧ σ ∈ s.scopeMap ∧ Moved Loose Cls spent mine v σ s t := by
  obtain ⟨v, key⟩ := waits.keyed good fun entry idle => have ⟨v, o, room⟩ := cls.rooms good idle; ⟨v, room.unit⟩
  obtain ⟨unrun, unseeded⟩ := ran_fresh key waits (fun entry is_ => by
    subst is_
    obtain ⟨v', o, room⟩ := cls.rooms good waits
    cases (show UnitKey.idleUnit? entry.id = some v from key).symm.trans room.unit; exact room.unrun) ran
  have acts := cls.acts good waits key unrun unseeded
  exact ⟨v, key, unrun, unseeded, acts, acts.leaves wired asked cls.keeps good waits ran⟩

theorem units_square (good : Good ctx Cls c.state) (over : c.over = false) (running : c.state.status = .running) (round : c.round = []) (waits : Waits c.state e) (waits' : Waits c.state e') (leads : Leads c.state e) (leads' : Leads c.state e') (other : e ≠ e') :
    SquareAt (freely ctx) Eq c (.unit e) (.unit e') := by
  obtain ⟨_, _, s⟩ := c
  cases over; cases round
  refine fun {_} => SquareAt.ofUnits (fun {a} ran => ?_) fun {a m} ran ran' => ?_
  all_goals
    obtain ⟨t, made, rfl⟩ := K5bTwins.unit_run.mp ran
    obtain ⟨v, key, unrun, unseeded, acts, goodT, spent, mine, σ, leaves, floor, moved⟩ := unit_ran wired asked cls good waits made
    have there := waits.there good.always
    have there' := waits'.there good.always
    have apart := leaves _ waits' (waits.other waits' other)
    have after : Waits t e' := moved.waits good.always goodT.always floor waits' apart
  · exact ⟨rfl, moved.status.trans running, rfl, after, Leads.moved good.always moved unrun unseeded waits' (moved.others _ there' apart).1 after leads'⟩
  · obtain ⟨y, made', rfl⟩ := K5bTwins.unit_run.mp ran'
    obtain ⟨w, key', unrun', unseeded', _⟩ := unit_ran wired asked cls goodT after made'
    have different : v ≠ w := fun same => (moved.others _ there' apart).1 (same ▸ key')
    have before : s.transitions.contains w = false := by rwa [Std.ExtTreeMap.contains_eq_isSome_getElem?, moved.ran w different.symm, ← Std.ExtTreeMap.contains_eq_isSome_getElem?] at unrun'
    have acts' := cls.acts good waits' key' before unseeded'
    have unrelated : Unrelated v w := ⟨different, fun i => ⟨(unparented good.always waits key before unseeded' i).1, (unparented good.always waits key before unseeded' i).2, (unparented good.always waits' key' unrun unseeded i).1, (unparented good.always waits' key' unrun unseeded i).2⟩⟩
    obtain ⟨u, one, two⟩ := exchange wired asked cls.toClass good waits waits' other key key' acts acts' unrelated made made'
    obtain ⟨goodU, spent', mine', σ', leaves', floor', moved'⟩ := acts'.leaves wired asked cls.keeps good waits' one
    have back := leaves' _ waits (waits'.other waits other.symm)
    have after' : Waits u e := moved'.waits good.always goodU.always floor' waits back
    exact ⟨_, K5bTwins.unit_run.mpr ⟨u, one, rfl⟩, ⟨rfl, moved'.status.trans running, rfl, after', Leads.moved good.always moved' before unseeded' waits (moved'.others _ there back).1 after' leads⟩, _, K5bTwins.unit_run.mpr ⟨y, two, rfl⟩, rfl⟩

/-- **The squares of the freer closure.** A join is offered beside nothing else. -/
theorem freely_square : Square (freely ctx) (Kept ctx Cls) Eq := by
  intro c x y a kept offeredX offeredY other ran
  obtain ⟨over, running, x_⟩ := offeredX
  obtain ⟨-, -, y_⟩ := offeredY
  have good : Good ctx Cls c.state := kept.elim (fun no => by rw [over] at no; cases no) id
  cases x with
  | unit e =>
    cases y with
    | unit e' => exact units_square wired asked cls good over running x_.1 x_.2.1 y_.2.1 x_.2.2 y_.2.2 (fun same => other (by rw [same])) ran
    | join slot =>
      obtain ⟨later, one | ⟨_, rests, _⟩⟩ := y_
      · rw [x_.1] at one; cases one
      · exact (x_.2.1.unrested good.always rests).elim
    | finish => exact (x_.2.1.unrested good.always y_.2.1).elim
  | join slot =>
    obtain ⟨later, one⟩ := x_
    cases y with
    | unit e' =>
      rcases one with one | ⟨_, rests, _⟩
      · rw [y_.1] at one; cases one
      · exact (y_.2.1.unrested good.always rests).elim
    | join slot' =>
      obtain ⟨later', two⟩ := y_
      refine (other ?_).elim
      rcases one with one | ⟨one, _, ready⟩ <;> rcases two with two | ⟨two, _, ready'⟩
      · rw [one] at two; cases two; rfl
      · rw [one] at two; cases two
      · rw [one] at two; cases two
      · rw [ready] at ready'; cases ready'; rfl
    | finish =>
      obtain ⟨empty, _, ends⟩ := y_
      rcases one with one | ⟨_, _, ready⟩
      · rw [empty] at one; cases one
      · rcases ends with ⟨ready', _⟩ | ⟨_, ready'⟩ <;> (rw [ready] at ready'; cases ready')
  | finish =>
    cases y with
    | unit e' => exact (y_.2.1.unrested good.always x_.2.1).elim
    | join slot =>
      obtain ⟨empty, _, ends⟩ := x_
      obtain ⟨later, one | ⟨_, _, ready⟩⟩ := y_
      · rw [empty] at one; cases one
      · rcases ends with ⟨ready', _⟩ | ⟨_, ready'⟩ <;> (rw [ready] at ready'; cases ready')
    | finish => exact (other rfl).elim

/-- **Each step keeps the class.** -/
theorem freely_keeps {a : Action} (kept : Kept ctx Cls c) (offered : (freely ctx).offered c a) (ran : (freely ctx).run a c = some c') : Kept ctx Cls c' := by
  obtain ⟨over, running, offers⟩ := offered
  have good : Good ctx Cls c.state := kept.elim (fun no => by rw [over] at no; cases no) id
  cases a with
  | unit e =>
    obtain ⟨_, _, s⟩ := c
    cases over; cases (show _ = [] from offers.1)
    obtain ⟨t, made, rfl⟩ := K5bTwins.unit_run.mp ran
    obtain ⟨_, _, _, _, _, goodT, _⟩ := unit_ran wired asked cls good offers.2.1 made
    exact .inr goodT
  | join slot =>
    simp only [freely, closure, Option.map_eq_some_iff] at ran
    obtain ⟨p, fired, rfl⟩ := ran
    refine .inr (cls.fires (slot := slot) good ?_)
    cases made : fireJoin Registry.hooks ctx slot c.state with
    | error f => rw [made] at fired; cases fired
    | ok q => rw [made] at fired; cases fired; rfl
  | finish =>
    simp only [freely, closure] at ran
    split at ran
    · cases ran
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran; exact .inl rfl

theorem kept_runs {trace : List Action} (runs : Runs (closure Registry.hooks ctx) c trace c') (kept : Kept ctx Cls c) : Runs (freely ctx) c trace c' ∧ Kept ctx Cls c' := by
  induction runs with
  | nil => exact ⟨.nil, kept⟩
  | cons offered ran _ ih =>
    have free := offered_freely offered
    obtain ⟨rest, last⟩ := ih (freely_keeps wired asked cls kept free ran)
    exact ⟨.cons free ran rest, last⟩

/-- **Every schedule agrees with one that commits**, for any class of kinds: what `ClosuresAgree` says of one input, from a start in the class. -/
theorem agrees_class {program : Program} {clocked start first : State} (ordered : program.options.branchSchedule = .orderInvariant) (begins : Good ctx Cls (at_ (Metered.initial ctx start)).state) {trace : List Action} {settled : State × RunLog}
    (run : MRuns Registry.hooks (due ctx) (Metered.initial ctx start) trace (.ok settled)) (closed : closing program clocked (.ok settled) = .ok first) : Kernel.Proofs.Concurrency.Agreement.Agrees Registry.hooks program ctx clocked start first (due ctx) := by
  have square : Square (freely ctx) (Kept ctx Cls) Eq := freely_square wired asked cls
  have keeps : ∀ {c a c'}, Kept ctx Cls c → (freely ctx).offered c a → (freely ctx).run a c = some c' → Kept ctx Cls c' := fun kept offered ran => freely_keeps wired asked cls kept offered ran
  have sim : Sim (freely ctx) Eq Eq := ⟨fun same => by subst same; exact ⟨.inl fun _ => id, .rfl⟩, fun same ran => by subst same; exact ⟨_, ran, rfl⟩, fun same _ => same⟩
  have eqv : K5bExchange.Equiv (@Eq Config) := ⟨fun _ => rfl, Eq.trans⟩
  have kept : Kept ctx Cls (at_ (Metered.initial ctx start)) := .inr begins
  obtain ⟨e, runs, stops, ends⟩ := settles_completes run
  have free := kept_runs wired asked cls runs kept
  have whole : Completes (freely ctx) (at_ (Metered.initial ctx start)) trace.length e := by simpa using K5bExchange.Runs.completes free.1 (.done (ends_freely free.2 stops))
  have paid : trace.length ≤ (Metered.initial ctx start).fuel := by
    cases run with
    | settled reach _ => have := (accounting reach).2.1; omega
    | finished reach _ _ spend _ => have := (accounting reach).2.1; have := spend.1; simp; omega
  refine ⟨fun trace' m failure reach fails => ?_, fun trace' m reach stops' => ?_, fun trace' settled' run' => ?_⟩
  · obtain ⟨a, offered, failed⟩ := fails_fails fails
    obtain ⟨t, ran⟩ := never_fails square sim eqv keeps kept whole (kept_runs wired asked cls (reaches_runs reach) kept).1 (offered_freely offered)
    rw [show (freely ctx).run = (closure Registry.hooks ctx).run from rfl, failed] at ran; cases ran
  · obtain ⟨running, ⟨a, offered⟩, _⟩ := stops'
    have := offered_shorter square sim eqv keeps kept whole (kept_runs wired asked cls (reaches_runs reach) kept).1 (offered_freely (offered_of running offered))
    have := (accounting reach).2.1
    omega
  · obtain ⟨e', runs', stops', ends'⟩ := settles_completes run'
    have free' := kept_runs wired asked cls runs' kept
    have same := (terminal_length square sim eqv keeps kept whole free'.1 (ends_freely free'.2 stops')).2
    subst same
    obtain ⟨s, log⟩ := settled
    obtain ⟨s', log'⟩ := settled'
    simp only at ends ends'
    subst ends; subst ends'
    exact commits_same ordered closed log'

end K5bAlways

#print axioms K5bAlways.units_square
#print axioms K5bAlways.freely_square
#print axioms K5bAlways.agrees_class
