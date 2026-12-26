module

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

/-!
# Spike (K5b, twelfth pilot): the general record, and what one unit does to what waits

`Always` is the whole record: what the lanes carry of every admitted stage-one program's states, and how the queues' keys look. Nothing in it speaks of
a kind of unit. Every other fact is a claim on one thing that waits (`Thing`), kept beside any unit it is not consumed by (`Moved`).
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bGeneral K5bClosers
open K5bTallied (tally Less Bare Idles)
open K5bAccuracy (Wired)
open K5bTwins (Busies)

local instance waitsAlways : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {σ y : ScopeOccurrenceId} {entry : ScopeOccurrence} {h : Option OccurrenceId}

/-- **The general record.** -/
structure Always (ctx : Ctx) (s : State) : Prop where
  whole : Whole ctx s
  rest : Rested ctx.program s
  tokenKeys : ∀ (key : UnitKey) token, s.queuedTokens[key]? = some token → ∃ (p : UnitKey) (i : Nat), key = p.tokenUnit i
  signalKeys : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → (∀ (p : UnitKey) (i : Nat), key ≠ p.tokenUnit i) ∧ ∀ y : ScopeOccurrenceId, UnitKey.idleUnit? y ≠ some key
  /-- No queued signal waits under an offer, the key a join's firing runs under. -/
  unoffered : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → ∀ s' : State, s'.issuing = key → offerFiring ctx s' = false
  /-- A mark that an interruption leaves is of a scope occurrence that stands. -/
  marks : ∀ z : ScopeOccurrenceId, s.interrupted[z]? = none ∨ ∃ entry, s.scopeMap[z]? = some entry

/-- What a claim is made of: queued work, a scope occurrence that stands below the root, a parked arrival. -/
inductive Thing where
  | token (key : UnitKey) (token : Token)
  | signal (key : UnitKey) (signal : Signal)
  | room (y : ScopeOccurrenceId) (entry : ScopeOccurrence)
  | arrival (id : OccurrenceId) (flow : FlowId)

def There (s : State) : Thing → Prop
  | .token key token => s.queuedTokens[key]? = some token
  | .signal key signal => s.queuedSignals[key]? = some signal
  | .room y entry => s.scopeMap[y]? = some entry ∧ y ≠ State.root
  | .arrival id flow => s.slots.parkedMap[id]? = some flow

/-- The occurrence a queued signal names. -/
def names : Signal → Option OccurrenceId
  | .complete id _ _ _ | .cancel id | .release id => some id
  | .fire item _ => some item.occurrence
  | .raise _ origin => origin.host
  | .compensate _ _ _ leave _ => leave
  | .begin _ | .write .. | .remove .. | .occur .. | .endInstance .. | .compensationReady .. => none

/-- The scope occurrence a queued signal works in. -/
def home : Signal → Option ScopeOccurrenceId
  | .complete id _ _ _ | .cancel id | .release id => some id.scope
  | .fire item _ => some item.occurrence.scope
  | .raise _ origin => some origin.scope
  | .begin request => some request.scope
  | .compensate scope _ _ _ _ | .write scope _ _ | .remove scope _ _ | .occur _ scope _ _ _ _ | .compensationReady scope _ _ => some scope
  | .endInstance _ _ => none

/-- The occurrence a thing rests on: no step but the thing's own accounts for it. -/
def on (s : State) : Thing → Option OccurrenceId
  | .token _ _ => none
  | .signal _ signal => names signal
  | .room _ entry => entry.occurrence
  | .arrival id _ => some id

/-- Where a thing waits. A scope occurrence that stands in another keeps that one from being idle by itself. -/
def sits : Thing → Option ScopeOccurrenceId
  | .token _ token => some token.busyScope
  | .signal _ signal => home signal
  | .room _ _ => none
  | .arrival id _ => some id.scope

/-- The key a thing's unit runs under, where it has one. -/
def KeyOf (v : UnitKey) : Thing → Prop
  | .token key _ | .signal key _ => key = v
  | .room y _ => UnitKey.idleUnit? y = some v
  | .arrival _ _ => False

/-- Idle, and no queued signal works there: a start whose begin still waits holds nothing the kernel counts. -/
def Idling (s : State) (entry : ScopeOccurrence) : Prop := entry ∈ idleChecks s ∧ ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → home signal ≠ some entry.id

/-- That a unit waits, whether or not it is offered. -/
def Waits (s : State) : Enabled → Prop
  | .token key token => s.queuedTokens[key]? = some token
  | .signal key signal batch => s.queuedSignals[key]? = some signal ∧ batch = batchOf key
  | .idle entry => Idling s entry

/-- What a unit is the work of. -/
def thing : Enabled → Thing
  | .token key token => .token key token
  | .signal key signal _ => .signal key signal
  | .idle entry => .room entry.id entry

abbrev Keyed (v : UnitKey) (e : Enabled) : Prop := KeyOf v (thing e)

/-- That all in a scope occurrence counts there. -/
structure Tidy (s : State) (y : ScopeOccurrenceId) : Prop where
  records : ∀ (id : OccurrenceId) o, s.occurrenceMap[id]? = some o → o.scope = y → o.begun = true
  items : ∀ (key : ItemKey) item, s.openItems[key]? = some item → item.scope = y → item.passive = false
  retained : ∀ (issue : Issue) record, s.slots.compensation.retained[issue]? = some record → record.scope ≠ y ∧ ¬ below y.segments record.scope.segments = true

/-- The firing that waits ends the occurrence its item hangs on. -/
def Hosting (s : State) (th : Thing) (id : OccurrenceId) : Prop := ∃ (key : UnitKey) (item : ItemKey) (fired : Kernel.Fired) (one : OpenItem), th = .signal key (.fire item fired) ∧ s.openItems[item]? = some one ∧ one.attachedTo = some id

/-- What a thing rests on, a firing's host included. -/
def Onto (s : State) (th : Thing) (id : OccurrenceId) : Prop := on s th = some id ∨ Hosting s th id

/-- What waits in `x`, or ends it, was told that nothing comes in: it is idle, or its owner goes on by a queued signal. -/
def Shut (s : State) (x : ScopeOccurrenceId) : Prop := (∃ entry, Idling s entry ∧ entry.id = x) ∨
  ∃ (key : UnitKey) (signal : Signal) (r : ScopeOccurrence) (h : OccurrenceId), s.queuedSignals[key]? = some signal ∧ Onto s (.signal key signal) h ∧ s.scopeMap[x]? = some r ∧ r.occurrence = some h

/-- **Where a step that works at `σ` may leave work**: where every scope occurrence around it that stood is around `σ` (at `σ`, in what the step opened there, or further
out), or else where nothing is shut. -/
def Works (s : State) (σ z : ScopeOccurrenceId) : Prop := (∀ y ∈ s.scopeMap, Above z y → Above σ y) ∨ ∀ x, Shut s x → ¬ Above z x

theorem Works.at {σ z : ScopeOccurrenceId} (same : z = σ) : Works s σ z := .inl fun _ _ above => same ▸ above

/-- **What a step does to what waits.** It runs under `v`, works at `σ`, takes the things `spent` and accounts for the occurrences that are `mine`. What it leaves
new is told of itself alone: each has its claim, and none names anything that stood but is not the step's. `Loose` are the Sub-Processes on whose level something
stands that does not count. -/
structure Moved (Loose : ElementId → Prop) (Cls : State → Thing → Prop) (spent : Thing → Prop) (mine : OccurrenceId → Prop) (v : UnitKey) (σ : ScopeOccurrenceId) (s t : State) : Prop where
  ran : ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?
  status : t.status = s.status
  keeps : ∀ th, There s th → ¬ spent th → There t th
  back : ∀ th, There t th → There s th ∧ ¬ spent th ∨ Cls t th
  away : ∀ entry, Idling s entry → ¬ spent (.room entry.id entry) → entry.id ≠ σ
  others : ∀ th, There s th → ¬ spent th → ¬ KeyOf v th ∧ ∀ id, on s th = some id → ¬ mine id
  housed : ∀ th y entry, There s th → ¬ spent th → sits th = some y → There s (.room y entry) → ¬ spent (.room y entry)
  tokens : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token ∨ Works s σ token.busyScope ∧ ∃ i, key = v.tokenUnit i
  signals : ∀ (key : UnitKey) signal, t.queuedSignals[key]? = some signal → s.queuedSignals[key]? = some signal ∨ (∃ i, key = v.signalUnit i) ∧ (∀ id, names signal = some id → mine id ∨ s.occurrenceMap[id]? = none) ∧ ∀ y, home signal = some y → Works s σ y
  held : ∀ (id : OccurrenceId) o, s.occurrenceMap[id]? = some o → ¬ mine id → t.occurrenceMap[id]? = some o
  records : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o ∨ Works s σ o.scope
  scopes : ∀ (z : ScopeOccurrenceId) r, t.scopeMap[z]? = some r → s.scopeMap[z]? = some r ∨ Works s σ z ∧ ∀ o, r.occurrence = some o → mine o ∨ s.occurrenceMap[o]? = none
  items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item ∨
    (mine key.occurrence ∨ s.occurrenceMap[key.occurrence]? = none) ∧ Works s σ item.scope ∧ ∀ o, item.attachedTo = some o → (mine o ∨ s.occurrenceMap[o]? = none) ∨ ∃ before, s.openItems[key]? = some before ∧ before.attachedTo = some o
  parked : ∀ (id : OccurrenceId) flow, t.slots.parkedMap[id]? = some flow → s.slots.parkedMap[id]? = some flow ∨ Works s σ id.scope ∧ (mine id ∨ s.occurrenceMap[id]? = none)
  waiting : ∀ (id : OccurrenceId) r, t.slots.heldMap[id]? = some r → s.slots.heldMap[id]? = some r ∨ Works s σ r.scope ∧ (mine id ∨ s.occurrenceMap[id]? = none)
  bodies : ∀ (id : OccurrenceId) run, t.slots.multiInstanceMap[id]? = some run → (∃ was, s.slots.multiInstanceMap[id]? = some was) ∨ mine id ∨ s.occurrenceMap[id]? = none
  marks : ∀ z : ScopeOccurrenceId, t.interrupted[z]? = none ∨ t.interrupted[z]? = s.interrupted[z]? ∧ ∀ entry, ¬ spent (.room z entry)
  tidies : ∀ z, Tidy s z → Tidy t z ∨ ∃ r sub, s.scopeMap[z]? = some r ∧ r.element = some sub ∧ Loose sub

/-- What lets a step account for an occurrence: a thing it takes rests on it, or on what it hangs on, or it takes the scope occurrence it is in. -/
def Owed (s : State) (spent : Thing → Prop) (id : OccurrenceId) : Prop := ∃ th, There s th ∧ spent th ∧
  (Onto s th id ∨ (∃ (key : ItemKey) (item : OpenItem) (h : OccurrenceId), s.openItems[key]? = some item ∧ Onto s th h ∧ item.attachedTo = some h ∧ key.occurrence = id) ∨ ∃ y entry, th = .room y entry ∧ Above id.scope y)

/-- Or nothing that waits holds it: it is in nothing shut, nothing else rests on it, nor on what it hangs on. -/
def Free (s : State) (spent : Thing → Prop) (id : OccurrenceId) : Prop := (∀ x, Shut s x → ¬ Above id.scope x) ∧ (∀ th, There s th → ¬ spent th → ¬ Onto s th id) ∧
  ∀ (key : ItemKey) (item : OpenItem) h, s.openItems[key]? = some item → item.attachedTo = some h → key.occurrence = id → ∀ th, There s th → ¬ spent th → ¬ Onto s th h

/-- Where a thing is, a scope occurrence where it stands. -/
def lies : Thing → Option ScopeOccurrenceId
  | .room y _ => some y
  | th => sits th

/-- **A step, and where it is.** What it takes says where it works, for what it accounts, and what is beside it: so a claim on what lies elsewhere is kept with no
word on the kind of step. -/
structure Stepped (Loose : ElementId → Prop) (Cls : State → Thing → Prop) (spent : Thing → Prop) (mine : OccurrenceId → Prop) (v : UnitKey) (σ : ScopeOccurrenceId) (s t : State) : Prop extends Moved Loose Cls spent mine v σ s t where
  seat : ∃ th, There s th ∧ spent th ∧ (sits th = some σ ∨ ∃ y entry, th = .room y entry ∧ y.parent? = some σ)
  stands : σ ∈ s.scopeMap
  owed : ∀ id, mine id → Owed s spent id ∨ Free s spent id
  /-- Of a queued signal it takes what the occurrence it goes on with owns. -/
  wholly : ∀ key signal h x r, spent (.signal key signal) → There s (.signal key signal) → Onto s (.signal key signal) h → There s (.room x r) → r.occurrence = some h → spent (.room x r)
  kept : ∀ (key : ItemKey) item, s.openItems[key]? = some item → ¬ mine key.occurrence → (∀ (key' : ItemKey) item' h, s.openItems[key']? = some item' → item'.attachedTo = some h → mine h → key'.occurrence ≠ key.occurrence) → t.openItems[key]? = some item
  /-- It takes a scope occurrence as an idle one's completion, or with nothing shut in it but idle ones it takes too, or because what it goes on with owns that or one around it. -/
  rooms : ∀ y entry, spent (.room y entry) → There s (.room y entry) → (∀ o, entry.occurrence = some o → mine o) ∧
    ((Idling s entry ∨ ∀ x, Shut s x → Above x y → ∃ idle, Idling s idle ∧ idle.id = x ∧ spent (.room x idle)) ∨ ∃ th z r h, There s th ∧ spent th ∧ (∀ y' entry', th ≠ .room y' entry') ∧ Onto s th h ∧ There s (.room z r) ∧ spent (.room z r) ∧ r.occurrence = some h ∧ Above y z)
  /-- What it takes of the tree it takes whole. -/
  outside : ∀ th, There s th → ¬ spent th → ∀ z, lies th = some z → z ∈ s.scopeMap → ∀ y entry, spent (.room y entry) → There s (.room y entry) → ¬ Above z y

/-! ## A Sub-Process that will complete -/

/-- **The claim on a Sub-Process entered by a flow**, from the unit that enters it to its completion: who owns it, that nothing hangs on its owner, that nothing
else names its owner, and that all in it counts. No unit but its own completion ends any of it. -/
structure Room (ctx : Ctx) (Loose : ElementId → Prop) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (v : UnitKey) (o : Occurrence) (s : State) : Prop where
  unit : UnitKey.idleUnit? y = some v
  unrun : s.transitions[v]? = none
  uncalled : entry.calledInstance = none
  owner : entry.occurrence = some o.id
  element : entry.element = some o.element
  record : s.occurrenceMap[o.id]? = some o
  begun : o.begun = true
  role : o.role = .element
  continues : o.continuation = .flow
  strict : ¬ Loose o.element
  unhosted : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id
  unheld : s.slots.heldMap[o.id]? = none
  unlooped : s.slots.multiInstanceMap[o.id]? = none
  unmarked : s.interrupted[y]? = none
  unparked : s.slots.parkedMap[o.id]? = none
  unnamed : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → names signal ≠ some o.id
  alone : ∀ (z : ScopeOccurrenceId) r, s.scopeMap[z]? = some r → r.occurrence = some o.id → z = y
  tidy : Tidy s y

variable {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {spent : Thing → Prop} {mine : OccurrenceId → Prop} {o : Occurrence}

/-- **It is kept by every step but its completion**, whatever kind of step that is. -/
theorem Room.moved (room : Room ctx Loose y entry w o s) (found : s.scopeMap[y]? = some entry) (moved : Moved Loose Cls spent mine v σ s t) (other : w ≠ v) (ends : ¬ mine o.id) : Room ctx Loose y entry w o t := by
  have stood : ∀ {id : OccurrenceId}, mine id ∨ s.occurrenceMap[id]? = none → id ≠ o.id := fun gone same => by
    subst same; exact gone.elim ends fun gone => nomatch gone.symm.trans room.record
  refine ⟨room.unit, (moved.ran w other).trans room.unrun, room.uncalled, room.owner, room.element, moved.held _ _ room.record ends, room.begun, room.role, room.continues, room.strict, fun key item at_ => ?_, ?_, ?_, ?_, ?_, fun key signal at_ same => ?_, fun z r at_ owns => ?_, ?_⟩
  · rcases moved.items key item at_ with there | ⟨new, _, hung⟩
    · exact room.unhosted key item there
    · exact ⟨stood new, fun same => (hung _ same).elim (fun gone => stood gone rfl) fun ⟨before, was, on_⟩ => (room.unhosted key before was).2 on_⟩
  · cases at_ : t.slots.heldMap[o.id]? with
    | none => rfl
    | some r => exact (moved.waiting _ _ at_).elim (fun was => nomatch room.unheld.symm.trans was) fun new => (stood new.2 rfl).elim
  · cases at_ : t.slots.multiInstanceMap[o.id]? with
    | none => rfl
    | some r => exact (moved.bodies _ _ at_).elim (fun ⟨_, was⟩ => nomatch room.unlooped.symm.trans was) fun new => (stood new rfl).elim
  · exact (moved.marks y).elim id fun same => same.1.trans room.unmarked
  · cases at_ : t.slots.parkedMap[o.id]? with
    | none => rfl
    | some r => exact (moved.parked _ _ at_).elim (fun was => nomatch room.unparked.symm.trans was) fun new => (stood new.2 rfl).elim
  · rcases moved.signals key signal at_ with was | ⟨_, new, _⟩
    · exact room.unnamed key signal was same
    · exact stood (new _ same) rfl
  · rcases moved.scopes z r at_ with was | ⟨_, new⟩
    · exact room.alone z r was owns
    · exact (stood (new _ owns) rfl).elim
  · rcases moved.tidies y room.tidy with tidy | ⟨r, sub, at_, named, loose⟩
    · exact tidy
    · cases found.symm.trans at_; rw [room.element] at named; cases named; exact (room.strict loose).elim

theorem parent_ne {y p : ScopeOccurrenceId} (parent : y.parent? = some p) : y ≠ p := fun same => by
  obtain ⟨_, longer⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
  have := congrArg List.length longer
  rw [same] at this; simp at this

theorem above_parent_no {y p : ScopeOccurrenceId} (parent : y.parent? = some p) (above : Above p y) : False := by
  obtain ⟨_, longer⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
  have := above.length_le
  rw [longer] at this; simp at this; omega

/-- The scope occurrence around one that stands, stands. -/
theorem parent_there {program : Program} (formed : WellFormed program s) {z p : ScopeOccurrenceId} {e : ScopeOccurrence} (found : s.scopeMap[z]? = some e) (parent : e.parent = some p) : ∃ e', s.scopeMap[p]? = some e' := by
  have member : e ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  obtain ⟨e', inside, same⟩ := List.mem_map.mp (Laws.State.parent_mem formed.rooted member parent)
  obtain ⟨k, stands⟩ := mem_scopeList.mp (by rwa [scopes_eq] at inside)
  exact ⟨e', by rw [← same, formed.distinct.scopesKeyed _ _ stands]; exact stands⟩

theorem parent_of {program : Program} (formed : WellFormed program s) {z p : ScopeOccurrenceId} {e : ScopeOccurrence} (found : s.scopeMap[z]? = some e) (parent : e.parent = some p) : z.parent? = some p := by
  rw [← formed.distinct.scopesKeyed _ _ found]; exact parent

/-! ## Idle -/

theorem entry_at (always : Always ctx s) {entry : ScopeOccurrence} (inside : entry ∈ idleChecks s) : s.scopeMap[entry.id]? = some entry := by
  rw [Laws.Step.idleChecks_eq] at inside
  obtain ⟨k, stands⟩ := mem_scopeList.mp (by have := (List.mem_filter.mp inside).1; rwa [scopes_eq] at this)
  have := always.rest.formed.distinct.scopesKeyed _ _ stands
  subst this; exact stands

theorem drained (always : Always ctx s) : s.batchTokens = [] := by
  have run := always.rest.running; simp only [runningOf, Prod.mk.injEq] at run; exact run.2.2.1

/-- **An idle scope occurrence stays idle** beside every unit that does not end it. -/
theorem Idling.beyond (always : Always ctx s) (idle : Idling s entry) (floor : σ ∈ s.scopeMap) (away : entry.id ≠ σ) : ¬ Above σ entry.id := fun above => by
  have inside := atOrBelow_suffix.mpr above
  simp only [atOrBelow, Bool.or_eq_true, beq_iff_eq] at inside
  rcases inside with same | under
  · exact away same.symm
  · obtain ⟨_, _, free⟩ := K5bLanes.idle_free always.rest.formed ⟨entry, idle.1, rfl⟩
    exact K5bLanes.idle_leaf always.rest.formed free (Option.some_get (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp floor)).symm under

/-- **Nothing new is in what is shut**, where the step itself is outside. -/
theorem Works.clear {x z : ScopeOccurrenceId} (works : Works s σ z) (shut : Shut s x) (stands : x ∈ s.scopeMap) (out : ¬ Above σ x) : ¬ Above z x := fun above =>
  works.elim (fun near => out (near x stands above)) fun free => free x shut above

theorem Idling.moved (always : Always ctx s) (always' : Always ctx t) (idle : Idling s entry) (floor : σ ∈ s.scopeMap) (moved : Moved Loose Cls spent mine v σ s t) (other : ¬ spent (.room entry.id entry)) : Idling t entry := by
  have found := entry_at always idle.1
  obtain ⟨_, there, plain, free⟩ := (K5bTwins.idle_iff always.rest.formed (drained always)).mp ⟨entry, idle.1, rfl⟩
  cases there.symm.trans found
  have clear : ∀ {z}, Works s σ z → ¬ Above z entry.id := fun works =>
    works.clear (.inl ⟨entry, idle, rfl⟩) (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) (idle.beyond always floor (moved.away entry idle other))
  have apart : ∀ {z}, z = entry.id → Works s σ z → False := fun same works => clear works (same ▸ List.suffix_rfl)
  have rootless : entry.id ≠ State.root := by simp only [Bool.and_eq_true, bne_iff_ne] at plain; exact plain.1
  have stands := (moved.keeps (.room entry.id entry) ⟨found, rootless⟩ other).1
  have still : ∀ c, ¬ Busies t entry.id c := fun c busy => by
    cases busy with
    | token at_ same => rcases moved.tokens _ _ at_ with was | ⟨new, _⟩; exact free _ (.token was same); exact apart same new
    | item at_ waits same =>
      rcases moved.items _ _ at_ with there | ⟨_, new, _⟩
      · exact free _ (.item there waits same)
      · exact apart same new
    | record at_ begun same => rcases moved.records _ _ at_ with was | new; exact free _ (.record was begun same); exact apart same new
    | scope at_ up => rcases moved.scopes _ _ at_ with was | ⟨new, _⟩; exact free _ (.scope was up); exact clear new (K5bCounts.above_of_parent (by rw [← always'.rest.formed.distinct.scopesKeyed _ _ at_]; exact up))
    | parked at_ same => rcases moved.parked _ _ at_ with was | ⟨new, _⟩; exact free _ (.parked was same); exact apart same new
    | held at_ same => rcases moved.waiting _ _ at_ with was | ⟨new, _⟩; exact free _ (.held was same); exact apart same new
  obtain ⟨last, inside, named⟩ := (K5bTwins.idle_iff always'.rest.formed (drained always')).mpr ⟨entry, stands, plain, still⟩
  have at_ := entry_at always' inside
  rw [named, stands] at at_; cases at_
  refine ⟨inside, fun key signal queued same => ?_⟩
  rcases moved.signals key signal queued with was | ⟨_, _, new⟩
  · exact idle.2 key signal was same
  · exact apart rfl (new _ same)

/-- **Every other waiting unit still waits.** -/
theorem Moved.waits (always : Always ctx s) (always' : Always ctx t) (floor : σ ∈ s.scopeMap) (moved : Moved Loose Cls spent mine v σ s t) {e : Enabled} (waits : Waits s e) (other : ¬ spent (thing e)) : Waits t e := by
  cases e with
  | token k token => exact moved.keeps (.token k token) waits other
  | signal k signal batch => exact ⟨moved.keeps (.signal k signal) waits.1 other, waits.2⟩
  | idle entry => exact Idling.moved always always' waits floor moved other

/-- **The record is kept**, whatever kind of step it was. -/
theorem Always.next {v : UnitKey} {σ : ScopeOccurrenceId} (always : Always ctx s) (whole : Whole ctx t) (rest : Rested ctx.program t) (moved : Moved Loose Cls spent mine v σ s t) : Always ctx t where
  whole := whole
  rest := rest
  tokenKeys key token found := (moved.tokens key token found).elim (always.tokenKeys key token) fun ⟨_, i, same⟩ => ⟨v, i, same⟩
  signalKeys key signal found := by
    rcases moved.signals key signal found with was | ⟨⟨i, rfl⟩, _⟩
    · exact always.signalKeys key signal was
    · exact ⟨fun p j same => K5bLanes.unlike same.symm, fun y same => (K5bLanes.idleUnit_other (ctx := ctx) same).2.2.1 v i rfl⟩
  unoffered key signal found := by
    rcases moved.signals key signal found with was | ⟨⟨i, rfl⟩, _⟩
    · exact always.unoffered key signal was
    · exact K5bLanes.signalUnit_unoffered
  marks z := by
    rcases moved.marks z with none_ | ⟨same, open_⟩
    · exact .inl none_
    · rcases always.marks z with none_ | ⟨entry, stands⟩
      · exact .inl (same.trans none_)
      · by_cases root : z = State.root
        · obtain ⟨r, inside, named⟩ := List.mem_map.mp rest.formed.rooted.1
          obtain ⟨k, there⟩ := mem_scopeList.mp inside
          rw [← rest.formed.distinct.scopesKeyed _ _ there, named, ← root] at there
          exact .inr ⟨r, there⟩
        · exact .inr ⟨entry, (moved.keeps (.room z entry) ⟨stands, root⟩ (open_ entry)).1⟩

/-! ## The class of states -/

/-- A claim that every step keeps of what it does not take, whatever the rest of the class is. -/
def Keeps (ctx : Ctx) (Loose : ElementId → Prop) (C : State → Thing → Prop) : Prop :=
  ∀ {s t : State} {Cls : State → Thing → Prop} {spent : Thing → Prop} {mine : OccurrenceId → Prop} {v : UnitKey} {σ : ScopeOccurrenceId} {th : Thing}, Always ctx s → Always ctx t → Stepped Loose Cls spent mine v σ s t → There s th → ¬ spent th → C s th → C t th

theorem Keeps.or {C D : State → Thing → Prop} (one : Keeps ctx Loose C) (two : Keeps ctx Loose D) : Keeps ctx Loose fun s th => C s th ∨ D s th :=
  fun a b moved there other => Or.imp (one a b moved there other) (two a b moved there other)

/-- **A state of the class**: the record, and of each thing its claim. -/
structure Good (ctx : Ctx) (Cls : State → Thing → Prop) (s : State) : Prop where
  always : Always ctx s
  claims : ∀ th, There s th → Cls s th

/-- **A step leaves the class** by what it says of itself. -/
theorem Good.moved (keeps : Keeps ctx Loose Cls) (good : Good ctx Cls s) (whole : Whole ctx t) (rest : Rested ctx.program t) (moved : Stepped Loose Cls spent mine v σ s t) : Good ctx Cls t :=
  have always := good.always.next whole rest moved.toMoved
  ⟨always, fun th there => (moved.back th there).elim (fun old => keeps good.always always moved old.1 old.2 (good.claims th old.1)) id⟩

/-- The claim on a room, `R` being what is known of its owner's element. -/
def Roomed (ctx : Ctx) (Loose R : ElementId → Prop) (s : State) : Thing → Prop
  | .room y entry => ∃ w o, Room ctx Loose y entry w o s ∧ R o.element
  | _ => False

theorem roomed_keeps {R : ElementId → Prop} : Keeps ctx Loose (Roomed ctx Loose R) := fun {s t _ _ _ _ _ th} _ _ moved there other claim => by
  cases th with
  | room y entry =>
    obtain ⟨w, o, room, inside⟩ := claim
    obtain ⟨keyless, ends⟩ := moved.others _ there other
    exact ⟨w, o, room.moved there.1 moved.toMoved (fun same => keyless (by subst same; exact room.unit)) (ends _ room.owner), inside⟩
  | _ => exact claim.elim

/-- What the claim and the record give of an idle Sub-Process: nothing at it or below. -/
theorem Room.bare (always : Always ctx s) (asked : K5bDue.Asked ctx.program) (room : Room ctx Loose entry.id entry v o s) (idle : entry ∈ idleChecks s) : Bare entry.id (some o.id) s := by
  have formed := always.rest.formed
  have found := entry_at always idle
  obtain ⟨_, below_, free⟩ := K5bLanes.idle_free formed ⟨entry, idle, rfl⟩
  have leaf : ∀ {z : ScopeOccurrenceId} {r}, s.scopeMap[z]? = some r → ¬ below entry.id.segments z.segments = true := fun there => K5bLanes.idle_leaf formed free there
  have standing : ∀ {z : ScopeOccurrenceId}, z ∈ Laws.State.standingKeys s → z ∈ scopeIds s := fun {z} stands => by
    exact stands
  have quiet : ∀ c, ¬ Busies s entry.id c := by
    obtain ⟨_, _, _, none_⟩ := (K5bTwins.idle_iff formed (drained always)).mp ⟨entry, idle, rfl⟩; exact none_
  have runless : ∀ key, s.slots.compensation.runMap[key]? = none := Kernel.Proofs.Concurrency.Absence.no_run (always.whole.mixed.absent.2 asked.plain)
  have outside : ∀ {z : ScopeOccurrenceId}, z ∈ scopeIds s → z ≠ entry.id → ¬ atOrBelow entry.id z = true := fun {z} stands other inside => by
    simp only [atOrBelow, Bool.or_eq_true, beq_iff_eq] at inside
    rcases inside with same | under
    · exact other same
    · obtain ⟨r, member, rfl⟩ := List.mem_map.mp stands
      obtain ⟨key, there⟩ := mem_scopeList.mp member
      have := formed.distinct.scopesKeyed _ _ there
      exact leaf (this ▸ there) under
  refine ⟨⟨entry, found, room.owner, room.uncalled⟩, fun z r there => leaf there, fun id r there => ?_, fun key item there => ?_, fun unit token there => ?_, fun id flow there => ?_, fun id r there => ?_, fun id run there => ?_, fun issue r there => ?_, fun key r there => ?_, fun context key member => ?_⟩
  · have among : r ∈ occurrenceList s.occurrenceMap := mem_occurrenceList.mpr ⟨_, there⟩
    have at_ : r.id.scope = r.scope := formed.owned.occurrenceKeys _ among
    rw [← formed.distinct.occurrencesKeyed _ _ there, at_]
    exact outside (formed.owned.occurrenceScopes _ among) fun same => quiet _ (.record there (room.tidy.records _ _ there same) same)
  · have among : item ∈ itemList s.openItems := mem_itemList.mpr ⟨_, there⟩
    rw [← formed.distinct.items _ _ there]
    have at_ : item.id.occurrence.scope = item.scope := by
      obtain ⟨r, inside, same, _, lies⟩ := formed.owned.itemOccurrences _ among
      rw [← same, formed.owned.occurrenceKeys _ inside, lies]
    rw [at_]
    exact outside (formed.owned.itemScopes _ among) fun same => quiet _ (.item there (room.tidy.items _ _ there same) same)
  · exact outside (formed.owned.tokenScopes _ (List.mem_append_left _ (Laws.State.mem_values.mpr ⟨unit, there⟩))) fun same => quiet _ (.token there same)
  · exact outside (formed.owned.parkedScopes ⟨id, flow⟩ (Laws.State.mem_parkedList.mpr there)) fun same => quiet _ (.parked there same)
  · obtain ⟨place, stands, _⟩ := formed.covered.held id r there
    exact outside (standing stands) fun same => quiet _ (.held there (place.trans same))
  · obtain ⟨stands, owned⟩ := formed.covered.bodies id run there
    refine outside (standing stands) fun same => ?_
    have := (owned entry (mem_scopeList.mpr ⟨_, found⟩) same.symm).2
    rw [room.owner] at this; cases this
    rw [room.unlooped] at there; cases there
  · exact room.tidy.retained issue r there
  · rw [runless] at there; cases there
  · obtain ⟨run, there, _⟩ := (formed.holders context key).mp member
    rw [runless] at there; cases there

/-- **An idle Sub-Process's completion is pending**, by its claim and the record. -/
theorem Room.pends (always : Always ctx s) (asked : K5bDue.Asked ctx.program) (room : Room ctx Loose entry.id entry v o s) (idle : entry ∈ idleChecks s) : Pends ctx v entry.id entry o s := by
  have formed := always.rest.formed
  have found := entry_at always idle
  obtain ⟨_, below_, free⟩ := K5bLanes.idle_free formed ⟨entry, idle, rfl⟩
  obtain ⟨unseeded, untoken, -, unoffered⟩ := K5bLanes.idleUnit_other (ctx := ctx) room.unit
  refine ⟨⟨always.rest, ⟨⟨s, always.rest, rfl, rfl, rfl⟩, ?_, unseeded, unoffered, rfl, room.owner, room.element, room.record, fun item inside => ?_, ?_, ?_, ?_, room.unlooped⟩, ?_, always.whole.bound⟩, found, room.unit, room.unheld⟩
  · rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, room.unrun]; rfl
  · obtain ⟨key, there⟩ := mem_itemList.mp inside
    have := formed.distinct.items _ _ there
    exact this ▸ room.unhosted key item there
  · rw [K5bWipes.owned_ids formed]
    have members : ∀ z, z ∈ (s.owners.getD o.id ∅).keys ↔ z = entry.id := fun z => by
      rw [Std.ExtTreeMap.mem_keys, formed.owners.members]
      unfold ownerIn
      constructor
      · intro held
        obtain ⟨r, there, named⟩ := Option.bind_eq_some_iff.mp held
        exact room.alone _ _ there named
      · rintro rfl; rw [found]; exact room.owner
    have once : (s.owners.getD o.id ∅).keys.Nodup := Std.ExtTreeMap.nodup_keys
    generalize (s.owners.getD o.id ∅).keys = l at members once
    match l, members, once with
    | [], members, _ => exact absurd ((members entry.id).mpr rfl) (by simp)
    | [z], members, _ => rw [(members z).mp (.head _)]
    | z :: z' :: rest, members, once =>
      have a := (members z).mp (.head _); have b := (members z').mp (.tail _ (.head _))
      subst a; subst b; simp at once
  · rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, room.unmarked]; rfl
  · rw [Laws.State.retainedWithin_eq (K5bTallied.Indexed.of formed).records]
    simp only [List.mem_singleton, List.filter_eq_nil_iff, decide_eq_true_eq, List.contains_eq_mem]
    intro r member same
    obtain ⟨issue, there⟩ := Laws.State.Keyed.mem_values_iff.mp member
    exact (room.tidy.retained issue r there).1 same
  · exact room.bare always asked idle

end K5bAlways

#print axioms K5bAlways.Room.moved
#print axioms K5bAlways.Moved.waits
#print axioms K5bAlways.Room.pends
