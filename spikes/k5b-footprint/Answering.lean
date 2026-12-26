module

public import Hears
public import Catching
import all Accounts
import all Accuracy
import all AccuracyLaws
import all Acting
import all Allots
import all Alone
import all Always
import all Arrived
import all Arriving
import all Bared
import all Batch
import all Batches
import all Begins
import all Begun
import all Blending
import all Born
import all Bound
import all Bounded
import all Breaks
import all Broods
import all Cancels
import all Casting
import all Casts
import all Catching
import all Caught
import all Closers
import all Closes
import all Completed
import all Counts
import all Crosses
import all Crossing
import all Disarms
import all Drained
import all Due
import all Ends
import all Enters
import all EqualBegin
import all EqualBound
import all EqualCompact
import all EqualEffect
import all EqualHook
import all EqualIndex
import all EqualLeave
import all EqualNames
import all EqualScan
import all EqualSettled
import all EqualTask
import all EqualWrite
import all Exchange
import all Exits
import all Extra
import all Family
import all Fired
import all Fires
import all Forced
import all Fork
import all Freely
import all Grid
import all Growing
import all Guarded
import all Hearing
import all Hears
import all Heirs
import all Homing
import all Hosted
import all Hosts
import all Inner
import all Jobs
import all Joining
import all Kernel.Feature.Compensation
import all Kernel.Feature.Data
import all Kernel.Feature.Flow
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Starts
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Work
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Hooks
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Proofs.Concurrency.Absence
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.ParkedOrder
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Jobs
import all Kernel.Step.Offer
import all Kernel.Step.Order
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Kinds
import all Lanes
import all Leads
import all Leaves
import all Leaving
import all Lineage
import all Lines
import all Meeting
import all Mingling
import all Mixed
import all Mixing
import all Moves
import all Needs
import all Neighbours
import all Offer
import all Offered
import all Opens
import all Overheard
import all Own
import all Owned
import all Pair
import all Parking
import all Parks
import all Passages
import all Passers
import all Passes
import all Paths
import all Queued
import all Queues
import all Raised
import all Removes
import all Rising
import all Scoped
import all Scribes
import all Settles
import all Shifting
import all Siblings
import all Signalled
import all Solo
import all Squares
import all Stages
import all Standing
import all Stands
import all Stays
import all Strands
import all Strangers
import all Stretch
import all Survive
import all Swaps
import all Taken
import all Tallied
import all Tapping
import all Tells
import all Tended
import all Throughs
import all Thrown
import all Ties
import all Turns
import all Twins
import all Tying
import all Unit
import all Waking
import all Wipes
import all Works
import all Writes

/-! # Spike (K5b, seventeenth pilot): a throw that waiting catches hear

The stretch of a throw whose receivers are intermediate catch Events: the throw, every Event's firing and completion in one unit each, and the throw's own
completion. No kind is asked anything and no shared part grows: each unit of the stretch states its own cells, as `Forces` asks. -/

@[expose] public section

namespace K5bCatching

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bUnit K5bBreaks K5bExchange
open K5bDue K5bTwins K5bGeneral K5bCasting K5bAlways
open K5bAccuracy (Wired)
open K5bClosers (Neighbour)
open K5bThroughs (Through)
open K5bPasses (passes)
open K5bSignalled (act)

local instance waitsAnswering : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {flow flow' : FlowId} {source source' : Option FlowSource} {e : ElementId} {scope scope' : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {record : SignalThrow} {type_ : String}

/-- A unit of the stretch after the throw. -/
inductive Answer where
  | hear (key : UnitKey) (item : OpenItem) (fired : Fired) (o : Occurrence) (type_ : String) (flows : List FlowId)
  | leave (l : Leaver)

namespace Answer

def key : Answer → UnitKey
  | .hear key .. => key
  | .leave l => l.key

def o : Answer → Occurrence
  | .hear _ _ _ o _ _ => o
  | .leave l => l.o

def signal : Answer → Signal
  | .hear _ item fired _ _ _ => .fire item.id fired
  | .leave l => passes l.o l.flows

def Stands (ctx : Ctx) (s : State) : Answer → Prop
  | .hear key item fired o type_ flows => Catches ctx key item fired o type_ flows s
  | .leave l => l.Stands ctx s

theorem Stands.near {a : Answer} (stands : a.Stands ctx s) (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) :
    ∃ e' F W Holds, Neighbour ctx a.key (catchOwn a.o) e' F W (act ctx a.key a.signal) Holds s := by
  cases a with
  | hear => exact ⟨_, _, _, _, Catches.neighbour wired asked whole stands⟩
  | leave => exact ⟨_, _, _, _, Leaver.Stands.near stands wired asked whole⟩

theorem Stands.beside {a : Answer} (stands : a.Stands ctx s) (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) {p : Own} {e' : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop}
    (b : Neighbour ctx w p e' F W run Holds s) (sep : Sep s p (catchOwn a.o)) (unrelated : Unrelated w a.key) (rest : Rested ctx.program s) (ran : run s = .ok t) : a.Stands ctx t := by
  cases a with
  | hear => exact Catches.beside wired asked whole stands b sep unrelated rest ran
  | leave => exact Leaver.Stands.beside stands wired asked whole b sep unrelated rest ran

theorem Stands.bare {a : Answer} (stands : a.Stands ctx s) (x : ScopeOccurrenceId) : ¬ (catchOwn a.o).region s x := fun ⟨_, acts, inside⟩ => by
  cases acts
  have none_ : s.owners.getD a.o.id ∅ = ∅ := by cases a with
    | hear => exact stands.at_.unowning
    | leave => exact stands.at_.1.unowning
  rw [none_] at inside; simp at inside

theorem Stands.rested {a : Answer} (stands : a.Stands ctx s) : Rested ctx.program s := by cases a with
  | hear => exact stands.at_.site.rest
  | leave => exact stands.at_.1.site.rest

/-- Its unit queues nothing. -/
theorem Stands.queue {a : Answer} (stands : a.Stands ctx s) (wired : Wired ctx) (ran : act ctx a.key a.signal s = .ok t) : t.queuedSignals = s.queuedSignals.erase a.key := by
  cases a with
  | hear => exact (catch_leaves wired stands.catch_ stands.at_ ran).2.2.2.2.2.2.2.2.2
  | leave => exact (act_left wired stands.goes stands.unseeded stands.at_.1 (left_fresh stands.own stands.at_.1 stands.unoffered) ran).signals

theorem sep {a b : Answer} (one : a.Stands ctx s) (two : b.Stands ctx s) (other : a.o.id ≠ b.o.id) : Sep s (catchOwn a.o) (catchOwn b.o) :=
  ⟨fun id same same' => other (Option.some.inj (same.trans same'.symm)), fun x inside => (one.bare x inside).elim, fun x inside => (two.bare x inside).elim⟩

end Answer

/-- **All the signals that wait**, each on an occurrence of its own, and none related to the token beside them. -/
structure Answers (ctx : Ctx) (y : Rival) (rest : List Answer) (s : State) : Prop where
  stand : ∀ a ∈ rest, a.Stands ctx s
  apart : rest.Pairwise fun a b => Unrelated a.key b.key ∧ a.o.id ≠ b.o.id
  beside : ∀ a ∈ rest, Unrelated a.key y.key
  signals : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → ∃ a ∈ rest, a.key = k ∧ a.signal = sig

theorem Answers.next (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) {y : Rival} {rest : List Answer} (answers : Answers ctx y rest s) {a : Answer} (inside : a ∈ rest) (ran : act ctx a.key a.signal s = .ok t) : ∃ rest', Answers ctx y rest' t := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
  obtain ⟨stand, apart, beside, signals⟩ := answers
  have mine := stand a inside
  obtain ⟨_, _, _, _, near⟩ := mine.near wired asked whole
  have old : ∀ {b : Answer}, b ∈ before ++ after → b ∈ before ++ a :: after := fun {b} there =>
    (List.mem_append.mp there).elim (List.mem_append_left _) fun two => List.mem_append_right _ (.tail _ two)
  obtain ⟨apartB, apartA, across⟩ := List.pairwise_append.mp apart
  have off : ∀ b ∈ before ++ after, Unrelated a.key b.key ∧ a.o.id ≠ b.o.id := fun b there => by
    rcases List.mem_append.mp there with one | two
    · have := across b one a (.head _); exact ⟨K5bGeneral.Unrelated.symm this.1, this.2.symm⟩
    · exact (List.pairwise_cons.mp apartA).1 b two
  refine ⟨before ++ after, fun b there => ?_, List.pairwise_append.mpr ⟨apartB, (List.pairwise_cons.mp apartA).2, fun b one c two => across b one c (.tail _ two)⟩, fun b there => beside b (old there), fun k sig found => ?_⟩
  · exact (stand b (old there)).beside wired asked whole near (Answer.sep mine (stand b (old there)) (off b there).2) (off b there).1 mine.rested ran
  · rw [mine.queue wired ran, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i differs
      obtain ⟨b, there, key, same⟩ := signals k sig found
      refine ⟨b, ?_, key, same⟩
      rcases List.mem_append.mp there with one | two
      · exact List.mem_append_left _ one
      · rcases List.mem_cons.mp two with rfl | two
        · exact absurd (by rw [key]; exact Std.ReflCmp.compare_self) differs
        · exact List.mem_append_right _ two

/-- **It is an invariant of a stretch** beside a token that goes on with no occurrence. -/
theorem answers_force (wired : Wired ctx) (asked : Asked ctx.program) {y : Rival} (idle : y.own.acts = none) : Forces ctx y fun s => ∃ rest, Answers ctx y rest s where
  aside := by
    intro s key sig ⟨rest, answers⟩ _ whole head _
    obtain ⟨a, inside, rfl, rfl⟩ := answers.signals _ _ head.queued
    have stands := answers.stand a inside
    obtain ⟨_, _, _, _, near⟩ := stands.near wired asked whole
    exact ⟨⟨_, _, _, _, _, near, fun _ _ no => (by rw [idle] at no; cases no), fun x inside => (stands.bare x inside).elim, fun x inside => (regionless idle x inside).elim⟩, answers.beside a inside⟩
  next := by
    intro s t key sig ⟨rest, answers⟩ _ whole head _ ran
    obtain ⟨a, inside, rfl, rfl⟩ := answers.signals _ _ head.queued
    exact answers.next wired asked whole inside ran

/-! ## Where the token waits -/

/-- An intermediate catch Event that hears the throw, before the throw runs. -/
structure Listener (ctx : Ctx) (item : OpenItem) (firing : SignalFiring) (o : Occurrence) (type_ : String) (flows : List FlowId) (s : State) : Prop where
  queued : K5bFires.Queued (.signal firing)
  site : item.site = .wait
  free : item.attachedTo = none
  waits : item.id.occurrence = o.id
  evented : ((ctx.program.element? item.element).bind (·.activity?)) = none
  through : Through ctx o.element type_ .outgoing flows
  own : Settled_ o
  addressed : Addressed UsedAt ctx.program item
  used : ∃ id, UsedAt ctx.program item id
  stands : s.openItems[item.id]? = some item
  record : s.occurrenceMap[o.id]? = some o
  alone : ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = o.id ∨ other.attachedTo = some o.id → key = item.id
  unowning : s.owners.getD o.id ∅ = ∅
  unlooped : s.slots.multiInstanceMap[o.id]? = none
  room : o.scope ∈ s.scopeMap
  unheld : s.slots.heldMap[o.id]? = none

/-- All that hear it wait so, each at an occurrence of its own. -/
structure Listeners (ctx : Ctx) (receivers : List OpenItem) (firing : SignalFiring) (s : State) : Prop where
  hears : ∀ item ∈ receivers, ∃ o type_ flows, Listener ctx item firing o type_ flows s
  separate : receivers.Pairwise fun a b => a.id.occurrence ≠ b.id.occurrence

theorem indexed_pairs {α : Type} {S : α → α → Prop} : ∀ {l : List α} (n : Nat), l.Pairwise S → (l.zipIdx n).Pairwise fun p q => p.2 ≠ q.2 ∧ S p.1 q.1
  | [], _, _ => .nil
  | a :: l, n, pairs => by
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp pairs
    rw [List.zipIdx_cons]
    refine List.pairwise_cons.mpr ⟨fun q inside => ?_, indexed_pairs (n + 1) rest⟩
    have later := List.le_snd_of_mem_zipIdx inside
    exact ⟨fun same => by dsimp only at same; omega, first _ (List.fst_mem_of_mem_zipIdx inside)⟩

/-- What is queued at a place of the batch. -/
theorem shot_at {receivers : List OpenItem} {firing : SignalFiring} {leave sig : Signal} {i : Nat} (place : (shots receivers firing leave)[i]? = some sig) :
    (∃ item, receivers[i]? = some item ∧ sig = .fire item.id (.signal firing)) ∨ i = receivers.length ∧ sig = leave := by
  unfold shots at place
  by_cases less : i < receivers.length
  · rw [List.getElem?_append_left (by simpa using less), List.getElem?_map] at place
    obtain ⟨item, there, same⟩ := Option.map_eq_some_iff.mp place
    exact .inl ⟨item, there, same.symm⟩
  · rw [List.getElem?_append_right (by simpa using less)] at place
    obtain ⟨less', last⟩ := List.getElem?_eq_some_iff.mp place
    simp only [List.length_map, List.length_singleton] at less'
    exact .inr ⟨by omega, by simpa using last.symm⟩

/-- The units of a batch's firings, by the receivers they fire. -/
def Lists (v : UnitKey) (receivers : List OpenItem) (firing : SignalFiring) (answers : List Answer) : Prop :=
  answers.map (fun a => ((a.o.id, a.key), a.signal)) = receivers.zipIdx.map fun p => ((p.1.id.occurrence, v.signalUnit p.2), Signal.fire p.1.id (.signal firing))

section lists
variable {receivers : List OpenItem} {firing : SignalFiring} {answers : List Answer} (listed : Lists v receivers firing answers)
include listed

theorem Lists.placed {a : Answer} (inside : a ∈ answers) : ∃ i, i < receivers.length ∧ a.key = v.signalUnit i := by
  have entry : ((a.o.id, a.key), a.signal) ∈ receivers.zipIdx.map (fun p => ((p.1.id.occurrence, v.signalUnit p.2), Signal.fire p.1.id (.signal firing))) := by rw [← listed]; exact List.mem_map.mpr ⟨a, inside, rfl⟩
  obtain ⟨⟨item, i⟩, there, same⟩ := List.mem_map.mp entry
  exact ⟨i, (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp there)).1, (congrArg (·.1.2) same).symm⟩

theorem Lists.found {i : Nat} {item : OpenItem} (place : receivers[i]? = some item) : ∃ a ∈ answers, a.key = v.signalUnit i ∧ a.signal = .fire item.id (.signal firing) := by
  have entry : ((item.id.occurrence, v.signalUnit i), Signal.fire item.id (.signal firing)) ∈ answers.map fun a => ((a.o.id, a.key), a.signal) := by
    rw [listed]; exact List.mem_map.mpr ⟨(item, i), List.mem_zipIdx_iff_getElem?.mpr place, rfl⟩
  obtain ⟨a, inA, same⟩ := List.mem_map.mp entry
  exact ⟨a, inA, congrArg (·.1.2) same, congrArg (·.2) same⟩

theorem Lists.pairs (separate : receivers.Pairwise fun a b => a.id.occurrence ≠ b.id.occurrence) : answers.Pairwise fun a b => a.key ≠ b.key ∧ a.o.id ≠ b.o.id := by
  have mapped : (answers.map fun a => ((a.o.id, a.key), a.signal)).Pairwise fun p q => p.1.2 ≠ q.1.2 ∧ p.1.1 ≠ q.1.1 := by
    rw [listed]
    exact List.pairwise_map.mpr ((indexed_pairs 0 separate).imp fun {p q} both => ⟨fun same => both.1 (UnitKey.signalUnit_inj.mp same).2, both.2⟩)
  exact List.pairwise_map.mp mapped
end lists

theorem Answer.Stands.queued {a : Answer} (stands : a.Stands ctx s) : s.queuedSignals[a.key]? = some a.signal ∧ s.transitions.contains a.key = false ∧ a.key ≠ .ofRoot .seed := by
  cases a with
  | hear => exact ⟨stands.at_.site.queued, stands.at_.site.unrun, stands.catch_.unseeded⟩
  | leave => exact ⟨stands.at_.1.site.queued, stands.at_.1.site.unrun, stands.unseeded⟩

section
variable (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (known : CastKnown ctx v flow scope source e header payload record type_ s)
  {receivers : List OpenItem} {firing : SignalFiring} (cast : Cast_ v (thrower v flow e scope) receivers firing (passes (thrower v flow e scope) []) s t) (ran : castRun ctx v flow scope source s = .ok t)
include wired asked whole known cast ran

/-- After the throw it waits for its unit. -/
theorem listener_catches {i : Nat} {item : OpenItem} (place : receivers[i]? = some item) {o : Occurrence} {type' : String} {flows : List FlowId} (hears : Listener ctx item firing o type' flows s) :
    Catches ctx (v.signalUnit i) item (.signal firing) o type' flows t := by
  have at_ := known.start.toArriveStart
  have formed := at_.site.rest.formed
  have fresh : s.occurrenceMap[(thrower v flow e scope).id]? = none := at_.absent known.unseeded
  have rest := known.rested wired asked whole ran
  obtain ⟨unrun, untokened⟩ := child_waits asked whole known cast ran i
  have inside : i < receivers.length := (List.getElem?_eq_some_iff.mp place).1
  refine ⟨⟨child_unseeded _, hears.queued, hears.site, hears.free, hears.waits, hears.evented, hears.through, hears.own, K5bLanes.signalUnit_unoffered, hears.addressed, hears.used⟩,
    ⟨⟨rest, cast.queued _ _ ?_, unrun⟩, cast.items ▸ hears.stands, cast.old fresh hears.record, cast.items ▸ hears.alone, ?_, cast.slots ▸ hears.unlooped, untokened⟩, cast.scopes ▸ hears.room, cast.slots ▸ hears.unheld⟩
  · unfold shots; rw [List.getElem?_append_left (by simpa using inside)]; simp [place]
  · refine K5bThroughs.set_empty _ fun x inside => ?_
    have := (owners_same formed rest.formed cast.scopes).mp inside
    rw [hears.unowning] at this; simp at this

/-- The firings, in the order of the batch, each of a unit that stands. -/
theorem answers_made (listeners : Listeners ctx receivers firing s) : ∃ answers : List Answer, Lists v receivers firing answers ∧ ∀ a ∈ answers, a.Stands ctx t ∧ s.occurrenceMap[a.o.id]? = some a.o := by
  unfold Lists
  refine listed_ fun x inside => ?_
  obtain ⟨⟨item, i⟩, there, rfl⟩ := List.mem_map.mp inside
  have place := List.mem_zipIdx_iff_getElem?.mp there
  obtain ⟨o, type', flows, hears⟩ := listeners.hears item (List.mem_of_getElem? place)
  exact ⟨.hear (v.signalUnit i) item (.signal firing) o type' flows, by simp only [Answer.o, Answer.key, Answer.signal, hears.waits], listener_catches wired asked whole known cast ran place hears, hears.record⟩

theorem answers_listed (listeners : Listeners ctx receivers firing s) : ∃ answers : List Answer, (∀ a ∈ answers, a.Stands ctx t ∧ s.occurrenceMap[a.o.id]? = some a.o ∧ ∃ i, i < receivers.length ∧ a.key = v.signalUnit i) ∧
    (answers.Pairwise fun a b => Unrelated a.key b.key ∧ a.o.id ≠ b.o.id) ∧ ∀ i item, receivers[i]? = some item → ∃ a ∈ answers, a.key = v.signalUnit i ∧ a.signal = .fire item.id (.signal firing) := by
  have mixed := (known.whole wired asked whole ran).mixed
  obtain ⟨answers, listed, all⟩ := answers_made wired asked whole known cast ran listeners
  clear cast known whole
  refine ⟨answers, fun a inside => ⟨(all a inside).1, (all a inside).2, listed.placed inside⟩, List.Pairwise.imp_of_mem (fun {a b} inA inB both => ⟨?_, both.2⟩) (listed.pairs listeners.separate), fun i item place => listed.found place⟩
  obtain ⟨i, _, one⟩ := listed.placed inA
  obtain ⟨j, _, two⟩ := listed.placed inB
  obtain ⟨qa, ra, ua⟩ := (all a inA).1.queued
  obtain ⟨qb, rb, ub⟩ := (all b inB).1.queued
  have other := both.1
  rw [one] at qa ra ua other ⊢; rw [two] at qb rb ub other ⊢
  exact bred_unrelated mixed qa qb ra rb ua ub other (.inl rfl) (.inl rfl)

/-- **What the throw leaves is such a stretch.** -/
theorem cast_answers (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) (goes : Goes ctx (thrower v flow e scope) type_ []) (listeners : Listeners ctx receivers firing s) {y : Rival} (waits_ : y.Waits_ ctx w flow' scope' source') (knownY : y.Known t)
    (unrelated : Unrelated v w) : ∃ rest, Answers ctx y rest t := by
  have fresh : s.occurrenceMap[(thrower v flow e scope).id]? = none := known.start.toArriveStart.absent known.unseeded
  have wholeT := known.whole wired asked whole ran
  have waits := child_waits asked whole known cast ran
  have leaves := leaver_stands wired asked whole known cast ran goes
  have queuedY := waits_.queued knownY
  have unseededY := waits_.key ▸ (waits_.lasting.near wholeT knownY).tells.unseeded
  have bred : ∀ i, Unrelated (v.signalUnit i) y.key := fun i => by rw [waits_.key]; exact bred_token wholeT.mixed (waits i).1 (waits i).2 queuedY unseededY unrelated (.inl rfl)
  obtain ⟨answers, all, apart, found_⟩ := answers_listed wired asked whole known cast ran listeners
  generalize sole : leaver v flow e scope type_ receivers.length = l at leaves
  have key : l.key = v.signalUnit receivers.length := by rw [← sole]
  have own : l.o = thrower v flow e scope := by rw [← sole]
  have signal : passes l.o l.flows = passes (thrower v flow e scope) [] := by rw [← sole]
  refine ⟨answers ++ [.leave l], fun a inside => ?_, List.pairwise_append.mpr ⟨apart, List.pairwise_singleton _ _, fun a one b two => ?_⟩, fun a inside => ?_, fun k sig found => ?_⟩
  · rcases List.mem_append.mp inside with there | there
    · exact (all a there).1
    · rw [List.mem_singleton.mp there]; exact leaves
  · rw [List.mem_singleton.mp two]
    obtain ⟨standsA, there, i, less, keyA⟩ := all a one
    have qa := standsA.queued.1
    rw [keyA] at qa ⊢
    have qb : t.queuedSignals[v.signalUnit receivers.length]? = some (passes l.o l.flows) := key ▸ leaves.at_.1.site.queued
    refine ⟨?_, fun same => ?_⟩
    · show Unrelated _ l.key
      rw [key]
      exact bred_unrelated wholeT.mixed qa qb (waits _).1 (waits _).1 (child_unseeded _) (child_unseeded _) (fun same => absurd (UnitKey.signalUnit_inj.mp same).2 (Nat.ne_of_lt less)) (.inl rfl) (.inl rfl)
    · have same : a.o.id = l.o.id := same
      rw [same, own, fresh] at there; cases there
  · rcases List.mem_append.mp inside with there | there
    · obtain ⟨_, _, i, _, keyA⟩ := all a there; rw [keyA]; exact bred i
    · rw [List.mem_singleton.mp there]; show Unrelated l.key _; rw [key]; exact bred _
  · rcases cast.only k sig found with old | ⟨i, rfl, place⟩
    · rw [silent] at old; cases old
    · rcases shot_at place with ⟨item, there, same⟩ | ⟨at_, same⟩
      · obtain ⟨a, inA, keyA, same'⟩ := found_ i item there
        exact ⟨a, List.mem_append_left _ inA, keyA, same'.trans same.symm⟩
      · exact ⟨_, List.mem_append_right _ (.head _), by rw [at_]; exact key, signal.trans same.symm⟩
end

/-- A token whose element is run through, as the unit beside a stretch: an End Event without a trigger, inside a Sub-Process or not. -/
abbrev through_rival (ctx : Ctx) (w : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (e : ElementId) : Rival where
  key := w
  own := ⟨scope, none, false⟩
  effect _ := K5bLeaves.choosingEffect ⟨scope, e⟩ {}
  foot s := K5bClosers.passFoot w scope s
  wide s := K5bClosers.passWide w scope s
  run := tokenUnit Registry.hooks ctx w (.flow flow scope source)
  Known := K5bClosers.TokenAt ctx w flow scope source
  Holds _ := K5bClosers.TokenAt ctx w flow scope source

theorem through_waits (wired : Wired ctx) (asked : Asked ctx.program) {leave : Leave} {flows : List FlowId} (through : Through ctx e type_ leave flows) (target : ctx.program.target? flow = some e) (unmarked : (ctx.program.element? e).any (·.jobBefore) = false)
    (quiet : ¬ K5bAccuracy.Terminates ctx e) (sends : ∀ u, K5bThroughs.Sends ctx leave (begunTask w flow e scope) u) (unseeded : w ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = w → offerFiring ctx s' = false) : (through_rival ctx w flow scope source e).Waits_ ctx w flow scope source := by
  have near := fun {s} (whole : Whole ctx s) (start : K5bClosers.TokenAt ctx w flow scope source s) => K5bClosers.token_neighbour wired asked whole through target unmarked quiet sends unseeded unoffered start
  exact { lasting := ⟨near, fun whole known sep waits adds whole' same => ((near whole known).lasts _ _ sep waits adds whole' same).1⟩, key := rfl, run := rfl, queued := fun known => known.1.site.queued, rest := fun known => known.1.site.rest
          quiet := fun known ran => (K5bClosers.token_passes_ wired through target unmarked unseeded unoffered known.1 known.2 sends ran).signals.trans (Std.ExtTreeMap.ext_getElem? fun k => by
            rw [Std.ExtTreeMap.getElem?_erase]
            split
            · rename_i same; rw [← Std.LawfulEqCmp.eq_of_compare same]; exact known.2.symm
            · rfl) }

/-- **The square of a throw that waiting catch Events hear**, asked where the two tokens wait. -/
theorem caught_square (wired : Wired ctx) (asked : Asked ctx.program) {c : K5bTies.Config} (over : c.over = false) (round : c.round = []) (running : c.state.status = .running) (silent : ∀ k : UnitKey, c.state.queuedSignals[k]? = none) (whole : Whole ctx c.state)
    (known : CastKnown ctx v flow scope source e header payload record type_ c.state) (finish : payload.placement = .finish) (goes : Goes ctx (thrower v flow e scope) type_ [])
    {y : Rival} (waits : y.Waits_ ctx w flow' scope' source') (knownY : y.Known c.state) (beside : Beside_ ctx v flow e scope type_ header payload record w y.own (y.effect c.state) c.state)
    (listeners : ∀ receivers firing, Receives ctx header payload record (thrower v flow e scope) (arrived v flow e scope type_ c.state) receivers firing → Listeners ctx receivers firing c.state) :
    SquareAt (K5bTies.closure Registry.hooks ctx) Eq c (offers v flow scope source) (offers w flow' scope' source') ∧ SquareAt (K5bTies.closure Registry.hooks ctx) Eq c (offers w flow' scope' source') (offers v flow scope source) := by
  have force := answers_force wired asked (y := y) beside.idle
  refine cast_square wired asked (y := y) (J := fun s => y.Known s ∧ Whole ctx s → ∃ rest, Answers ctx y rest s) ⟨over, round, running, silent, whole, known, waits, knownY, beside, ?_, fun t ran both => ?_⟩
  · exact ⟨fun inside knownY whole => force.aside (inside ⟨knownY, whole⟩) knownY whole, fun inside knownY whole head clear ran _ => force.next (inside ⟨knownY, whole⟩) knownY whole head clear ran⟩
  · obtain ⟨item, rest, firing, u, picked, threw, rfl⟩ := cast_leaves wired known.plain known.typed known.target known.unmarked known.unseeded known.start ran
    have leave : K5bThrown.leaving payload (thrower v flow e scope) = passes (thrower v flow e scope) [] := by unfold K5bThrown.leaving Kernel.Feature.Propagation.throwLeave; rw [finish]
    have cast := cast_of (flow := flow) (scope := scope) (e := e) threw
    rw [leave] at cast
    exact cast_answers wired asked whole known cast ran silent goes (listeners _ firing picked) waits both.1 beside.unrelated

end K5bCatching

#print axioms K5bCatching.caught_square
