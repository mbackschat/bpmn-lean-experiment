module

public import Kernel.Proofs.Concurrency.Bridge
public import EqualSettled
public import EqualClear
import all Kernel.State
import all Kernel.State.Items

/-! # Spike: from `Apart'` to footprints apart, once for every pair of units

`Bridge.Effect` says what a unit does in the law's vocabulary, a `Footprint` which cells of the state it touches.
`Told unit s effect footprint` is what one unit owes to join them: every cell it touches is its own, or the effect tells of
it. `told_apart` turns `Apart'` of two effects into the two footprints apart, for any two units; nothing here names a
feature. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.Flow (Thing Use Contends)

/-- The element the subscription of `item` hangs on, which the law's `Thing` names it by (`Laws.Flow.Anchors`): the waiting
element, a boundary's host, an arm's gateway. An Event Sub-Process start hangs on the element whose entry opened it, which
`opener` names. -/
inductive HangsOn (program : Program) (item : OpenItem) : ElementId → Prop where
  | wait : item.site = .wait → HangsOn program item item.element
  | boundary {host : OccurrenceId} : item.site = .boundary host → HangsOn program item host.element
  | arm {gateway : OccurrenceId} : item.site = .arm gateway → HangsOn program item gateway.element
  | start {id : ElementId} {element : Element} : item.site = .start → program.element? item.element = some element →
      (∃ scope parent, element.header.parent = some scope ∧ program.element? scope = some parent ∧ parent.header.parent = some id) → HangsOn program item id
  /-- An Event Sub-Process start at a called process's level hangs on every Call that may have entered it, as the law anchors it
  (`Laws.Flow.Anchors`). One at the root process's level hangs on no element: the instance's start opens it, before any unit runs. -/
  | called {element parent call : Element} {scope : ElementId} {process : CalledProcess} : item.site = .start → program.element? item.element = some element →
      element.header.parent = some scope → program.element? scope = some parent → parent.header.parent = none →
      program.processOf parent.header = some process → call ∈ program.elements → Laws.Flow.Calls program call process → HangsOn program item call.header.id

/-- The element a unit that acts on the standing `item` names it by: as `HangsOn`, but an arm's own catch Event, which the law
lets its visit anchor at (`Laws.Flow.Anchors`). That the arm's gateway waits on its arms, and that a flow leads there, only the
unit that opens the arm knows; no law of the state says it. -/
inductive UsedAt (program : Program) (item : OpenItem) : ElementId → Prop where
  | wait : item.site = .wait → UsedAt program item item.element
  | boundary {host : OccurrenceId} : item.site = .boundary host → UsedAt program item host.element
  | arm {gateway : OccurrenceId} : item.site = .arm gateway → UsedAt program item item.element
  | start {id : ElementId} {element : Element} : item.site = .start → program.element? item.element = some element →
      (∃ scope parent, element.header.parent = some scope ∧ program.element? scope = some parent ∧ parent.header.parent = some id) → UsedAt program item id

/-- `item` waits for what the text of its element names: a Signal's item is opened by a subscription that hears the Signal
of its address and anchors where `at_` names the item. Each unit that opens an item owes it of that item where it hangs. -/
def Addressed (at_ : Program → OpenItem → ElementId → Prop) (program : Program) (item : OpenItem) : Prop :=
  ∀ detail, item.kind.view.signal = some detail → ∃ visit signal,
    Laws.Flow.ProgramCatching program (fun subscription => (triggerView subscription.trigger).signal = some signal) visit ∧
      (program.options.signalNames = .identifier → signal.signalRef.map SignalAddress.qualified = some detail.address) ∧
      ∀ id, at_ program item id → Laws.Flow.Anchors program visit id

/-- The element `entry` is an occurrence of is a Scope or an Activity, as every scope occurrence below a process is. -/
def Interior (program : Program) (entry : ScopeOccurrence) : Prop :=
  ∀ id, entry.element = some id → ∃ element, program.element? id = some element ∧ (element.scope?.isSome = true ∨ element.activity?.isSome = true)

/-- The effect removes all that stands within `base` but `base`'s own element. -/
def Reaches (program : Program) (s : State) (effect : Effect) (base : ScopeOccurrenceId) : Prop :=
  ∃ entry removed, s.scopeMap[base]? = some entry ∧ Interior program entry ∧ effect.removes removed ∧
    ∀ place : Place, place.scope ∈ s.scopeMap → Above place.scope base → entry.element ≠ some place.element → removed place

theorem reached_stands {program : Program} {s : State} {effect : Effect} {base : ScopeOccurrenceId} (reaches : Reaches program s effect base) : base ∈ s.scopeMap := by
  obtain ⟨_, _, found, _⟩ := reaches
  exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)

/-- Each standing subscription is used at one element. -/
theorem UsedAt.unique {program : Program} {item : OpenItem} {a b : ElementId} (one : UsedAt program item a) (two : UsedAt program item b) : a = b := by
  cases one with
  | wait site => cases two <;> simp_all
  | boundary site => cases two <;> simp_all
  | arm site => cases two <;> simp_all
  | start site found under =>
    cases two with
    | start _ found' under' =>
      obtain ⟨_, _, a1, a2, a3⟩ := under
      obtain ⟨_, _, b1, b2, b3⟩ := under'
      simp_all
    | _ => simp_all

/-- The effect ends the standing `item`: a use takes it, or it ends with what hangs on an occurrence the unit goes on with, whose
ending reads every name the item's condition reads (`Laws.Flow.Lifetime.completes`). -/
inductive Spends (names : ElementId → String → Prop) (program : Program) (effect : Effect) (item : OpenItem) : Prop where
  | takes {id} : UsedAt program item id → effect.uses { thing := .subscriptions id, takes := true } → Spends names program effect item
  | ends {id} : UsedAt program item id → effect.ends (.subscriptions id) → effect.acts (item.attachedTo.getD item.id.occurrence) →
      (∀ name, names item.element name → ∀ scope, effect.reads (scope, name)) → Spends names program effect item
  /-- The unit's queue entry fired it, or what hangs beside it: the law charges the broadcast or the write that queued the entry with
  the use, not the fired unit (`Laws.Flow.Uses`), so the pair owes that the other uses nothing of it (`Clash`). -/
  | resumes {id} : UsedAt program item id → effect.resumes (.subscriptions id) → effect.acts (item.attachedTo.getD item.id.occurrence) →
      Spends names program effect item
  /-- A job or a Timer that hangs on an occurrence and that no use names, a Signal's scheduled delivery or a User Task's timeout: it goes
  with the occurrence, so the unit that goes on with that ends it. -/
  | hung {host} : item.attachedTo = some host → item.kind.view.job.isSome = true ∨ item.kind.view.timer.isSome = true → (∀ id, ¬ UsedAt program item id) →
      (∀ name, ¬ names item.element name) → effect.acts host → Spends names program effect item

/-- The unit ends the open `item`, which stands and which its effect tells it ends (`Spends`), and with it the occurrence that
waits for it alone and runs nothing. -/
structure Takes (names : ElementId → String → Prop) (program : Program) (s : State) (effect : Effect) (item : OpenItem) (occurrence : Occurrence) : Prop where
  stands : s.openItems[item.id]? = some item
  record : s.occurrenceMap[item.id.occurrence]? = some occurrence
  addressed : Addressed UsedAt program item
  spends : Spends names program effect item
  alone : ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some item.id.occurrence
  placed : ∃ place, effect.places place ∧ place.scope = item.id.occurrence.scope
  /-- What hangs on that occurrence ends with it. -/
  attended : ∀ (key : ItemKey) other, s.openItems[key]? = some other → other.attachedTo = some item.id.occurrence → Spends names program effect other

/-- The unit evaluates the open `item` for the first time: it works alone in the called instance whose start it begins, where an earlier
unit, its Call's, opened the item, which no use names (`UsedAt`). -/
structure First (program : Program) (effect : Effect) (item : OpenItem) : Prop where
  sole : effect.sole item.id.occurrence.scope
  placed : ∃ place, effect.places place ∧ place.scope = item.id.occurrence.scope
  unnamed : ∀ id, ¬ UsedAt program item id
  /-- It is a start's, which hangs on no occurrence. -/
  unhung : item.attachedTo = none

/-- The unit's writes wake the open `item`, or it evaluates it first (`First`): the writes write a name its condition reads (`names`, by the element whose condition it
is), so the unit evaluates the whole condition and uses the item, where it hangs on an element, in a way names order. An effect
says of a name the condition reads that it is read at every scope: admission compares names alone. -/
structure Wakened (names : ElementId → String → Prop) (program : Program) (s : State) (effect : Effect) (item : OpenItem) : Prop where
  stands : s.openItems[item.id]? = some item
  hangs : ∀ id, UsedAt program item id → ∃ takes, effect.uses { thing := .subscriptions id, takes, named := true }
  reads : ∀ name, names item.element name → ∀ scope, effect.reads (scope, name)
  written : (∃ name scope, names item.element name ∧ effect.writes (scope, name)) ∨ First program effect item

/-- The effect reads the names of every condition it ends within `base`, at every scope: a removal ends the subscriptions
within it (`Laws.Flow.Lifetime.removes`). -/
def Ends (names : ElementId → String → Prop) (s : State) (effect : Effect) (base : ScopeOccurrenceId) : Prop :=
  ∀ (key : ItemKey) item, s.openItems[key]? = some item → Above key.occurrence.scope base → ∀ name, names item.element name → ∀ scope, effect.reads (scope, name)

/-- What lies in `scope` ends with a removal of the unit's. -/
def Cleared (names : ElementId → String → Prop) (program : Program) (s : State) (effect : Effect) (scope : ScopeOccurrenceId) : Prop :=
  ∃ base, Reaches program s effect base ∧ Ends names s effect base ∧ Above scope base

/-- The occurrence `item` hangs on owns the scope occurrence `y`, which lies directly within the item's. -/
structure Hosts (s : State) (item : OpenItem) (y : ScopeOccurrenceId) : Prop where
  parent : y.parent? = some item.id.occurrence.scope
  owned : ∃ entry, s.scopeMap[y]? = some entry ∧ entry.occurrence = some (item.attachedTo.getD item.id.occurrence)

/-- What evaluating and resolving a woken item touches of the state: the item, the record it waits for, the scopes the
occurrence it hangs on owns, the scopes around it, and there the names its condition reads. -/
inductive Around (names : ElementId → String → Prop) (s : State) (item : OpenItem) : Cell → Prop where
  | item : Around names s item (.item item.id)
  | record : Around names s item (.record item.id.occurrence)
  | owners : Around names s item (.owners (item.attachedTo.getD item.id.occurrence))
  | scope {base y : ScopeOccurrenceId} : base ∈ s.scopeMap → Above base y → Above item.id.occurrence.scope y ∨ Hosts s item y → Around names s item (.scope y)
  | binding {base y : ScopeOccurrenceId} {name} : base ∈ s.scopeMap → Above base y → Above item.id.occurrence.scope y ∨ Hosts s item y →
      names item.element name → Around names s item (.binding y name)

/-- What the occurrence that waits for `item` holds. -/
inductive Held (s : State) (item : OpenItem) (occurrence : Occurrence) : Cell → Prop where
  | record : Held s item occurrence (.record item.id.occurrence)
  | itemOrdinal : Held s item occurrence (.itemOrdinal item.id.occurrence)
  | owners : Held s item occurrence (.owners item.id.occurrence)
  | attached : Held s item occurrence (.attached item.id.occurrence)
  | body : Held s item occurrence (.body item.id.occurrence)
  | ref : Held s item occurrence (.ref (key s occurrence))
  | item : Held s item occurrence (.item item.id)
  | items : Held s item occurrence (.itemsWhere fun other => other.id.occurrence == item.id.occurrence)
  /-- Whether its end listeners raised, which its record's removal erases (`State.withoutRecord`). -/
  | endRaised : Held s item occurrence (.endRaised item.id.occurrence)

/-- The names whose write may make the InputSet of an occurrence of `id` available (`Kernel.releaseReads`). -/
def Awaits (program : Program) (id : ElementId) (name : String) : Prop :=
  ∃ element, program.element? id = some element ∧ Laws.IL.Holds (releaseReads program element) name

/-- The unit's writes may release the held occurrence `id`: they write a name its InputSet waits for, so the unit's work reaches the
place it is held in, and it waits for no item. -/
structure Releases (program : Program) (s : State) (effect : Effect) (id : OccurrenceId) : Prop where
  placed : ∃ place, effect.places place ∧ place.scope = id.scope
  written : ∃ name scope, Awaits program id.element name ∧ effect.writes (scope, name)
  free : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ id

/-- The unit goes on with the standing occurrence `id`, which an earlier unit issued and its own queue entry names: it begins a
reservation or releases a held occurrence. What waits for it, hangs on it or is owned by it is the unit's own, so nothing is as the
unit starts (`Acting.alone`), and the unit reads every name whose write would release it. -/
structure Acting (program : Program) (unit : UnitKey) (s : State) (effect : Effect) (id : OccurrenceId) : Prop where
  acts : effect.acts id
  stands : ∃ occurrence, s.occurrenceMap[id]? = some occurrence
  placed : ∃ place, effect.places place ∧ place.scope = id.scope
  free : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence = id ∨ item.attachedTo = some id → Of unit key.ordinal
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence = some id →
    ∃ (parent : ScopeOccurrenceId) (name : ElementId) (index : Nat), x = parent.child name (.fresh unit index)
  minds : ∀ name, Awaits program id.element name → ∀ scope, effect.reads (scope, name)

/-- The occurrence `id` is one the unit made or goes on with. -/
def Mine (program : Program) (unit : UnitKey) (s : State) (effect : Effect) (id : OccurrenceId) : Prop :=
  Of unit id.ordinal ∨ Acting program unit s effect id

/-- What a begin or a release touches of the occurrence it goes on with. -/
inductive Acted (id : OccurrenceId) : Cell → Prop where
  | record : Acted id (.record id)
  | itemOrdinal : Acted id (.itemOrdinal id)
  | held : Acted id (.held id)
  | endRaised : Acted id (.endRaised id)
  | owners : Acted id (.owners id)
  | attached : Acted id (.attached id)
  /-- The record of the loop whose body it is. -/
  | body : Acted id (.body id)
  | touchedBody : Acted id (.touchedBody id)

/-- The unit works alone in the standing scope occurrence `x`, which an earlier unit entered for its queue entry: an instance of a loop.
What still waits there no unit works on: the start of an Event Sub-Process stands while the instance completes. -/
structure Solely (s : State) (effect : Effect) (x : ScopeOccurrenceId) : Prop where
  sole : effect.sole x
  stands : x ∈ s.scopeMap
  placed : ∃ place, effect.places place ∧ place.scope = x

/-- Whatever waits in the instance's scope occurrence `x`, or right around it, is the unit's own, so nothing is as the unit starts: an instance
that begins, which may write there. -/
def Bare (unit : UnitKey) (s : State) (x : ScopeOccurrenceId) : Prop :=
  ∀ (key : ItemKey) item, s.openItems[key]? = some item → Above key.occurrence.scope x ∨ x.parent? = some key.occurrence.scope → Of unit key.ordinal

/-- The unit ends the standing `item`, whatever its occurrence holds besides: a host whose boundary fired loses the item it waits for, yet
its record and its frame stand until its own cancellation runs. -/
structure Ended (names : ElementId → String → Prop) (program : Program) (s : State) (effect : Effect) (item : OpenItem) : Prop where
  stands : s.openItems[item.id]? = some item
  addressed : Addressed UsedAt program item
  spends : Spends names program effect item
  placed : ∃ place, effect.places place ∧ place.scope = item.id.occurrence.scope

theorem Takes.ended {names : ElementId → String → Prop} {program : Program} {s : State} {effect : Effect} {item : OpenItem} {occurrence : Occurrence}
    (takes : Takes names program s effect item occurrence) : Ended names program s effect item := ⟨takes.stands, takes.addressed, takes.spends, takes.placed⟩

/-- The unit ends all that hangs on the standing occurrence `host`: it goes on with it by its queue entry, and then with what waits
for it, or something hangs there. -/
structure Unhosts (names : ElementId → String → Prop) (program : Program) (s : State) (effect : Effect) (host : OccurrenceId) : Prop where
  stands : ∃ occurrence, s.occurrenceMap[host]? = some occurrence
  placed : ∃ place, effect.places place ∧ place.scope = host.scope
  takes : ∀ (key : ItemKey) item, s.openItems[key]? = some item → item.attachedTo = some host → Spends names program effect item
  known : (effect.acts host ∧ ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence = host → Spends names program effect item) ∨
    ∃ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item ∧ item.attachedTo = some host

/-- What the unit reads of a host it ends all of: what hangs there, and which scope occurrences it owns. -/
inductive Unhosting (host : OccurrenceId) : Cell → Prop where
  | attached : Unhosting host (.attached host)
  | owners : Unhosting host (.owners host)

/-- The unit goes on with the standing occurrence `id`, for which nothing waits but what it ends: an Escalation that finds its catcher asks
whether its thrower still stands. It writes nothing of it, so it owes no more. -/
structure Known (names : ElementId → String → Prop) (program : Program) (s : State) (effect : Effect) (id : OccurrenceId) : Prop where
  acts : effect.acts id
  stands : ∃ occurrence, s.occurrenceMap[id]? = some occurrence
  placed : ∃ place, effect.places place ∧ place.scope = id.scope
  quiet : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence = id → Spends names program effect item

/-- What completing the occurrence `id` touches of the scope occurrence `x` it owns, which has gone idle: its entry, its variables, its
interruption mark and the compensation records retained in it, which move outward (`Hooks.completed`). -/
inductive Closed (s : State) (id : OccurrenceId) (x : ScopeOccurrenceId) : Cell → Prop where
  | owners : Closed s id x (.owners id)
  | scope : Closed s id x (.scope x)
  | binding (name) : Closed s id x (.binding x name)
  | bound : Closed s id x (.bound x)
  | interrupted : Closed s id x (.interrupted x)
  | retained {issue : Issue} {record : Compensable} : s.slots.compensation.retained[issue]? = some record → record.scope = x → Closed s id x (.retained issue)
  | touched {issue : Issue} {record : Compensable} : s.slots.compensation.retained[issue]? = some record → record.scope = x → Closed s id x (.touchedRecord issue)
  /-- The record of the loop the occurrence is the body of, whose instances ran in it. -/
  | body : (∀ run : MultiInstanceRecord, s.slots.multiInstanceMap[id]? = some run → run.scope = x) → Closed s id x (.body id)

/-- The unit ends the scope occurrence `x`, which the standing occurrence `id` owns, on that occurrence's behalf. -/
structure Ending (s : State) (effect : Effect) (id : OccurrenceId) (x : ScopeOccurrenceId) : Prop where
  acts : effect.acts id
  stands : ∃ occurrence, s.occurrenceMap[id]? = some occurrence
  placed : ∃ place, effect.places place ∧ place.scope = id.scope
  owned : ∃ entry, s.scopeMap[x]? = some entry ∧ entry.occurrence = some id

/-- The unit completes that occurrence: it ends whatever still waits for it or hangs on it, and reads what the conditions in `x` read, where
the starts of Event Sub-Processes may still stand. That no other unit works there is owed by the pair (`told_apart`). -/
structure Closing (names : ElementId → String → Prop) (program : Program) (s : State) (effect : Effect) (id : OccurrenceId) (x : ScopeOccurrenceId) : Prop
    extends Ending s effect id x where
  hung : ∀ item : OpenItem, s.openItems[item.id]? = some item → item.attachedTo.getD item.id.occurrence = id → Spends names program effect item
  ends : Ends names s effect x

/-- What counting the instance that ran in the scope occurrence `x` of the loop whose body is `body` touches: the instance's scope occurrence,
which goes with what it holds, the loop's record, and which item runs there. -/
inductive Counted (s : State) (body : OccurrenceId) (x : ScopeOccurrenceId) : Cell → Prop where
  | scope : Counted s body x (.scope x)
  | binding (name) : Counted s body x (.binding x name)
  | bound : Counted s body x (.bound x)
  | interrupted : Counted s body x (.interrupted x)
  | calls : Counted s body x (.calls x)
  | scopeOrdinal {slot : ScopeSlot} : slot.parent = x → Counted s body x (.scopeOrdinal slot)
  | occurrenceOrdinal {slot : ScopeSlot} : slot.parent = x → Counted s body x (.occurrenceOrdinal slot)
  | retained {issue : Issue} {record : Compensable} : s.slots.compensation.retained[issue]? = some record → record.scope = x → Counted s body x (.retained issue)
  | touched {issue : Issue} {record : Compensable} : s.slots.compensation.retained[issue]? = some record → record.scope = x → Counted s body x (.touchedRecord issue)
  | body : Counted s body x (.body body)
  | touchedBody : Counted s body x (.touchedBody body)
  | seat : Counted s body x (.seat body x)

/-- The unit ends the instance that runs in the standing scope occurrence `x`, alone there, and goes on with the loop whose body is `body`.
Two instances of one loop both go on with its body, so no two units that count are apart (`claimed`): the plan commutes them as a group. -/
structure Counting (names : ElementId → String → Prop) (program : Program) (s : State) (effect : Effect) (body : OccurrenceId) (x : ScopeOccurrenceId) : Prop where
  acts : effect.acts body
  sole : effect.sole x
  placed : ∃ place, effect.places place ∧ place.scope = x
  bare : ∃ entry, s.scopeMap[x]? = some entry ∧ entry.occurrence = none
  within : ∃ record, s.slots.multiInstanceMap[body]? = some record ∧ x.parent? = some record.scope
  ends : Ends names s effect x

/-- The unit is an idle check. -/
def ByIdle (unit : UnitKey) : Prop := ∃ scope, UnitKey.idleUnit? scope = some unit

/-- Nothing else may work in `x`: the unit completes its owner, or is the idle check that found it idle. -/
def Vacates (names : ElementId → String → Prop) (program : Program) (unit : UnitKey) (s : State) (effect : Effect) (id : OccurrenceId) (x : ScopeOccurrenceId) : Prop :=
  Closing names program s effect id x ∨ ByIdle unit ∧ Ending s effect id x

theorem Vacates.ending {names : ElementId → String → Prop} {program : Program} {unit : UnitKey} {s : State} {effect : Effect} {id : OccurrenceId} {x : ScopeOccurrenceId}
    (vacates : Vacates names program unit s effect id x) : Ending s effect id x := vacates.elim (·.toEnding) (·.2)

/-- What only the instance's end or an interruption of its whole root writes: how it ended and the Error the root's handler handles. -/
inductive Final : Cell → Prop where
  | status : Final .status
  | failure : Final .failure
  | handledError : Final .handledError

/-- The cells a unit writes, as its effect tells: its own, a name, the scans an item it opened or an occurrence it held
enters, what an occurrence whose item it takes holds with the scans that item leaves, and what stands in a scope occurrence it
removes the work of. -/
inductive Wrote (names : ElementId → String → Prop) (program : Program) (unit : UnitKey) (s : State) (effect : Effect) : Cell → Prop where
  | own {c} : Owns unit c → Wrote names program unit s effect c
  | binding {place : Place} {scope name} : effect.places place → place.scope ∈ s.scopeMap → Above place.scope scope → effect.writes (scope, name) → Wrote names program unit s effect (.binding scope name)
  /-- A binding of the scope occurrence it works in alone, which its account need not name. -/
  | solely {x c} : Solely s effect x → Bare unit s x → (∃ name, c = .binding x name) → Wrote names program unit s effect c
  | acted {id c} : Acting program unit s effect id → Acted id c → Wrote names program unit s effect c
  /-- What hangs on an occurrence whose subscriptions the unit ends. -/
  | unhosted {host c} : Unhosts names program s effect host → c = .attached host → Wrote names program unit s effect c
  | opened {item : OpenItem} {p} : Mine program unit s effect item.id.occurrence → Addressed HangsOn program item → (∃ id, HangsOn program item id ∧ effect.opens (.subscriptions id)) →
      (∀ name, names item.element name → ∀ scope, effect.reads (scope, name)) → p item = true → Wrote names program unit s effect (.itemsWhere p)
  /-- The scans the item of a job the unit stood enters, which hangs on no element: no unit looks for a job but by its own key. -/
  | stood {item : OpenItem} {p} : Of unit item.id.occurrence.ordinal → item.kind.view.job.isSome = true → p item = true →
      Wrote names program unit s effect (.itemsWhere p)
  /-- The scans an occurrence the unit holds enters: it reads every name whose write would release it. -/
  | holding {id : OccurrenceId} {entry : HeldEntry} {p} : Mine program unit s effect id → (∀ name, Awaits program id.element name → ∀ scope, effect.reads (scope, name)) →
      p id entry = true → Wrote names program unit s effect (.heldWhere p)
  | taken {item occurrence c} : Takes names program s effect item occurrence → ¬ c.Scan → Held s item occurrence c → Wrote names program unit s effect c
  | gone {item : OpenItem} {c} : Ended names program s effect item → c = .item item.id → Wrote names program unit s effect c
  | closed {item p} : Ended names program s effect item → p item = true → Wrote names program unit s effect (.itemsWhere p)
  | removed {base c} : Reaches program s effect base → Ends names s effect base → c ≠ .idled s.issuing → c ≠ .parkedBy s.issuing → Clears base s c → Wrote names program unit s effect c
  /-- What a woken item's condition read, recorded in the item. -/
  | recorded {item key} : Wakened names program s effect item → key = item.id → Wrote names program unit s effect (.item key)
  | rescanned {item p kind} : Wakened names program s effect item → kind.view.conditional.isSome = true → p { item with kind } = true →
      Wrote names program unit s effect (.itemsWhere p)
  /-- The mark that an interrupting Event Sub-Process ended the work of the scope occurrence it cleared. -/
  | marked {base place c} : Reaches program s effect base → effect.places place → place.scope = base → c = .interrupted base → Wrote names program unit s effect c
  /-- What stands of the idle scope occurrence whose owner the unit completes, under whatever key: a micro-step runs the only completion it
  queues itself (`Step.absorb`), so a token's or an idle check's unit completes too. -/
  | closing {id x c} : Closing names program s effect id x → Closed s id x c → Wrote names program unit s effect c
  /-- What stands of the instance whose completion the unit counts. -/
  | counting {body x c} : Counting names program s effect body x → Counted s body x c → Wrote names program unit s effect c
  /-- The instance's status, failure and handled Error, which only a removal of everything writes (`Step.endInstance`, `Ctx.interruptInside`). -/
  | ended {c removed place} : effect.removes removed → (∀ place : Place, place.scope ∈ s.scopeMap → removed place) → effect.places place →
      place.scope ∈ s.scopeMap → Final c → Wrote names program unit s effect c

/-- The cells a unit reads, as its effect tells: its own, what no unit of a closure writes, the place its work lies at with
what names it, a name, a scan of the items whose openings its uses cover, what an occurrence whose item it takes holds, and
what it removes, and the Error a handler that stands handles, which only a removal of the whole instance writes. -/
inductive Read (names : ElementId → String → Prop) (program : Program) (unit : UnitKey) (s : State) (effect : Effect) : Cell → Prop where
  | own {c} : Owns unit c → Read names program unit s effect c
  | clock : Read names program unit s effect .clock
  | handledError {place : Place} : effect.places place → place.scope ∈ s.scopeMap → Read names program unit s effect .handledError
  | placed {place : Place} {c} : effect.places place → place.scope ∈ s.scopeMap → Placed s place.scope c → Read names program unit s effect c
  | binding {place : Place} {scope name} : effect.places place → place.scope ∈ s.scopeMap → Above place.scope scope → effect.reads (scope, name) → Read names program unit s effect (.binding scope name)
  | solely {x c} : Solely s effect x → (∃ name, c = .binding x name) → Read names program unit s effect c
  /-- A binding the unit writes, which it reads to find where its write lands. -/
  | rewritten {place : Place} {scope name} : effect.places place → place.scope ∈ s.scopeMap → Above place.scope scope → effect.writes (scope, name) → Read names program unit s effect (.binding scope name)
  | scanned {p} : (∀ item, p item = true → item.kind.view.conditional = none ∧ item.kind.view.job = none ∧ item.kind.view.timer = none) →
      (∀ at_, at_ = HangsOn ∨ at_ = UsedAt → ∀ item, p item = true → Addressed at_ program item → ∀ id, at_ program item id → ∃ used, effect.uses used ∧ used.thing = .subscriptions id ∧ used.named = false) → Read names program unit s effect (.itemsWhere p)
  /-- A scan of the items a write wakes: whatever it meets reads a name the unit writes, and is woken unless the unit itself ended it before
  it wrote, as a completion ends its boundaries before its outputs are offered, or cleared where it waited. -/
  | wakened {p} : (∀ item, p item = true → item.kind.view.job = none ∧ ∃ name scope, names item.element name ∧ effect.writes (scope, name)) →
      (∀ (key : ItemKey) item, s.openItems[key]? = some item → p item = true → Wakened names program s effect item ∨ Ended names program s effect item ∨ Cleared names program s effect key.occurrence.scope) → Read names program unit s effect (.itemsWhere p)
  | woken {item c} : Wakened names program s effect item → Around names s item c → Read names program unit s effect c
  | acted {id c} : Acting program unit s effect id → Acted id c → Read names program unit s effect c
  | unhosting {host c} : Unhosts names program s effect host → Unhosting host c → Read names program unit s effect c
  | known {id c} : Known names program s effect id → c = .record id → Read names program unit s effect c
  /-- A scan of the held occurrences a write releases: whatever it meets waits for a name the unit writes. -/
  | releasing {p} : (∀ (id : OccurrenceId) entry, p id entry = true → ∃ name scope, Awaits program id.element name ∧ effect.writes (scope, name)) →
      (∀ (id : OccurrenceId) entry, s.slots.heldMap[id]? = some entry → p id entry = true → Releases program s effect id ∨ Cleared names program s effect id.scope) →
      Read names program unit s effect (.heldWhere p)
  | released {id : OccurrenceId} {entry c} : s.slots.heldMap[id]? = some entry → Releases program s effect id → c = .record id → Read names program unit s effect c
  | instanceId : Read names program unit s effect .instanceId
  | held {item occurrence c} : Takes names program s effect item occurrence → Held s item occurrence c → Read names program unit s effect c
  /-- A scan of what waits for an occurrence of its own: nothing did as the unit started, and no other unit opens anything there. -/
  | tended {p} : (∀ item : OpenItem, p item = true → Of unit item.id.occurrence.ordinal) → Read names program unit s effect (.itemsWhere p)
  | gone {item : OpenItem} {c} : Ended names program s effect item → c = .item item.id → Read names program unit s effect c
  | removing {base c} : Reaches program s effect base → Ends names s effect base → ¬ c.Scan → c ≠ .idled s.issuing → c ≠ .parkedBy s.issuing → Clears base s c →
      Read names program unit s effect c
  /-- The closure's transient variables, which no unit writes. -/
  | transients : Read names program unit s effect .transients
  /-- The stamp of the closure in progress, which only a commit writes. -/
  | completionBase : Read names program unit s effect .completionBase
  /-- What gives a scope occurrence around the unit's work its name in the journal, where no compensation run holds it. -/
  | named {place : Place} {x c} : effect.places place → place.scope ∈ s.scopeMap → Above place.scope x → s.slots.compensation.holders.getD x ∅ = ∅ →
      NamedReads x s c → Read names program unit s effect c
  /-- Whether a compensation run holds a scope occurrence, where none does: what naming one the unit entered itself asks besides (`NamedReads`). -/
  | unheld {x : ScopeOccurrenceId} {key} : s.slots.compensation.holders.getD x ∅ = ∅ → Read names program unit s effect (.holder x key)
  /-- Whether an interrupting Event Sub-Process ended the work of the scope occurrence the unit works in. -/
  | marked {x place c} : effect.places place → x ∈ s.scopeMap → place.scope = x → c = .interrupted x →
      Read names program unit s effect c
  | ended {c removed place} : effect.removes removed → (∀ place : Place, place.scope ∈ s.scopeMap → removed place) → effect.places place →
      place.scope ∈ s.scopeMap → Final c → Read names program unit s effect c
  | closing {id x c} : Closing names program s effect id x → Closed s id x c → Read names program unit s effect c
  | counting {body x c} : Counting names program s effect body x → Counted s body x c → Read names program unit s effect c
  /-- What stands of the scope occurrence an idle check ends: a called instance's variables, a loop's record, the mark that its work was
  interrupted. -/
  | leaving {id x c} : Ending s effect id x → ByIdle unit → Closed s id x c → Read names program unit s effect c

/-- **What one unit owes**: its effect tells of every cell its footprint touches. -/
structure Told (names : ElementId → String → Prop) (program : Program) (unit : UnitKey) (s : State) (effect : Effect) (footprint : Footprint) : Prop where
  writes : ∀ c, footprint.writes c → Wrote names program unit s effect c
  reads : ∀ c, footprint.reads c → Read names program unit s effect c

/-- What a unit that removes reaches lies within a scope occurrence it reaches and places its work in. -/
def RootedRemoval (program : Program) (s : State) (effect : Effect) : Prop :=
  ∀ base, Reaches program s effect base → ∃ place, effect.places place ∧ Reaches program s effect place.scope ∧ Above base place.scope

/-- **What a unit owes to run beside a removal**: its effect places its token, the names and the items it touches, in
scope occurrences that stand, and none of its work is of an element whose scope occurrence the removal clears around it. Only those the
removal clears count: an instance's scope occurrence bears its loop's own element (`Hooks.enterBody`), which completes in it. -/
structure Beside (names : ElementId → String → Prop) (program : Program) (unit : UnitKey) (s : State) (remover effect : Effect) (footprint : Footprint) : Prop where
  stands : ∀ place, effect.places place → place.scope ∈ s.scopeMap
  seat : ∀ token, s.queuedTokens[unit]? = some token → ∃ place, effect.places place ∧ place.scope = token.busyScope
  /-- Of the names in scope occurrences that stand alone: a removal takes no other's, and a unit also reads those of its own. -/
  named : ∀ scope name, scope ∈ s.scopeMap → footprint.reads (.binding scope name) ∨ effect.writes (scope, name) →
    (∃ place, effect.places place ∧ (Above place.scope scope ∨ scope.parent? = some place.scope)) ∨
      ∃ item, Wakened names program s effect item ∧ Around names s item (.binding scope name)
  seen : ∀ p (key : ItemKey) item, footprint.reads (.itemsWhere p) → s.openItems[key]? = some item → p item = true →
    (∃ place, effect.places place ∧ place.scope = key.occurrence.scope) ∨ Wakened names program s effect item
  outside : ∀ place, effect.places place → ∀ x entry, Reaches program s remover x → Above place.scope x → s.scopeMap[x]? = some entry → Interior program entry →
    entry.element ≠ some place.element
  rooted : RootedRemoval program s effect

/-- No work of `other` lies within a scope occurrence `own` removes the work of. -/
theorem beside_clear {names : ElementId → String → Prop} {program : Program} {s : State} {own other : Effect} {v : UnitKey} {G : Footprint} (beside : Beside names program v s own other G)
    (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place)) {base : ScopeOccurrenceId}
    (reaches : Reaches program s own base) {place : Place} (places : other.places place) : ¬ Above place.scope base := fun above => by
  have ⟨entry, removed, stands, interior, removes, all⟩ := reaches
  exact withdraws removed place ⟨removes, places, all place (beside.stands place places) above (beside.outside place places base entry reaches above stands interior)⟩

theorem above_of {base x : ScopeOccurrenceId} (inside : State.atOrBelow base x = true) : Above x base := atOrBelow_suffix.mp inside
theorem above_of_below {base x : ScopeOccurrenceId} (inside : State.below base.segments x.segments = true) : Above x base := above_of (atOrBelow_below inside)

theorem cleared_stands {s : State} {base x : ScopeOccurrenceId} {name : String} (clears : Clears base s (.binding x name)) : x ∈ s.scopeMap := by
  cases clears with | binding _ _ found => exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)

/-- No retained record has a position of a unit that issued nothing. -/
theorem retained_untabled {program : Program} {s : State} (formed : WellFormed program s) {v : UnitKey} (untabled : Untabled v s) {issue : Issue} {record : Compensable}
    (found : s.slots.compensation.retained[issue]? = some record) : ¬ Of v issue := by
  rintro ⟨index, rfl⟩
  have tabled := (formed.covered.records.retained _ _ found).1
  have tabled : s.issued[Issue.fresh v index]? = some .position := tabled
  rw [untabled index] at tabled
  cases tabled

/-- A loop's record is of a body some unit began. -/
theorem body_untabled {program : Program} {s : State} (formed : WellFormed program s) {v : UnitKey} (untabled : Untabled v s) {id : OccurrenceId} {record : MultiInstanceRecord}
    (found : s.slots.multiInstanceMap[id]? = some record) : ¬ Of v id.ordinal := by
  rintro ⟨index, same⟩
  have run : record.asRun id ∈ s.slots.multiInstances := by
    rw [multiInstances_eq]; exact mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using found)
  have issued := (formed.settled.bodies _ run).1.2.2.2 v index (by rw [run_occurrence]; exact same)
  rw [untabled index] at issued
  cases issued

theorem parked_untabled {program : Program} {s : State} (formed : WellFormed program s) {v : UnitKey} (untabled : Untabled v s) {id : OccurrenceId} {flow : FlowId}
    (found : s.slots.parkedMap[id]? = some flow) : ¬ Of v id.ordinal := by
  rintro ⟨index, same⟩
  have issued := (formed.settled.parked ⟨id, flow⟩ (by rw [parked_eq]; exact mem_parkedList.mpr found)).1.2.2.2 v index same
  rw [untabled index] at issued
  cases issued

/-- A scope occurrence an instance runs in was issued. -/
theorem seat_issued {program : Program} {s : State} (formed : WellFormed program s) {id : OccurrenceId} {record : MultiInstanceRecord} {x : ScopeOccurrenceId} {index : Nat}
    (found : s.slots.multiInstanceMap[id]? = some record) (seated : (record.asRun id).activeIndex x = some index) : ScopeIssued s x := by
  have run : record.asRun id ∈ s.slots.multiInstances := by
    rw [multiInstances_eq]; exact mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using found)
  exact (formed.settled.placed _ run _ (List.mem_of_getElem? ((formed.settled.coherent _ run).slot_of seated))).1

/-- **What a unit that has not run owns, no removal of work its token lies outside of clears.** -/
theorem clears_unowned {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {v : UnitKey}
    (fresh : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {base : ScopeOccurrenceId} {c : Cell} (clears : Clears base s c)
    (shared : c ≠ .running) (seated : ∀ token, s.queuedTokens[v]? = some token → ¬ Above token.busyScope base) (owned : Owns v c) : False := by
  have untabled := untabled_of formed idle fresh.1 fresh.2
  have standing : ∀ {x : ScopeOccurrenceId} {entry}, s.scopeMap[x]? = some entry → x ∈ s.scopeMap := fun found =>
    Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  cases clears with
  | running => exact shared rfl
  | idled => cases owned; exact fresh.2 idle
  | reported => cases owned; exact fresh.2 idle
  | scope _ found => cases owned with | scope own => exact above_untabled formed untabled (standing found) (List.suffix_refl _) own
  | binding _ _ found => cases owned with | binding _ own => exact above_untabled formed untabled (standing found) (List.suffix_refl _) own
  | bound _ found => cases owned with | bound own => exact above_untabled formed untabled (standing found) (List.suffix_refl _) own
  | calls _ found => cases owned with | calls own => exact above_untabled formed untabled (standing found) (List.suffix_refl _) own
  | owners _ found named =>
    cases owned with
    | owners own =>
      obtain ⟨occurrence, member, rfl, _⟩ := formed.owned.scopeOwners _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) _ named
      obtain ⟨key, stands⟩ := mem_occurrenceList.mp member
      exact record_untabled formed untabled stands (by rw [← formed.distinct.occurrencesKeyed _ _ stands]; exact own)
  | record _ found => cases owned with | record own => exact record_untabled formed untabled found own
  | itemOrdinal _ found => cases owned with | itemOrdinal own => exact record_untabled formed untabled found own
  | ref _ found =>
    cases owned with
    | ref own =>
      obtain ⟨index, same⟩ := own
      obtain ⟨slot, tabled⟩ := formed.covered.activations _ (mem_occurrenceList.mpr ⟨_, found⟩) v index same
      rw [untabled index] at tabled
      cases tabled
  | item _ found =>
    cases owned with
    | item own =>
      obtain ⟨index, same⟩ := own
      have tabled := (formed.issued.items _ (mem_itemList.mpr ⟨_, found⟩)).2.2 v index (by rw [formed.distinct.items _ _ found]; exact same)
      rw [untabled index] at tabled
      cases tabled
  | attached _ found named =>
    cases owned with
    | attached own =>
      obtain ⟨occurrence, member, rfl, _⟩ := formed.owned.attachments _ (mem_itemList.mpr ⟨_, found⟩) _ named
      obtain ⟨key, stands⟩ := mem_occurrenceList.mp member
      exact record_untabled formed untabled stands (by rw [← formed.distinct.occurrencesKeyed _ _ stands]; exact own)
  | token within found =>
    cases owned with
    | taken => exact seated _ found (above_of within)
    | token index => exact (formed.queues.absent fresh.1 fresh.2).1 index (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
  | held _ found =>
    cases owned with
    | held own =>
      obtain ⟨index, same⟩ := own
      have tabled := (formed.covered.held _ _ found).2.2.2.2.2 v index same
      rw [untabled index] at tabled
      cases tabled
  | parked _ found =>
    cases owned with
    | parked own => exact parked_untabled formed untabled found own
  | endRaised _ found => cases owned with | endRaised own => exact record_untabled formed untabled found own
  | retained _ found => cases owned with | retained own => exact retained_untabled formed untabled found own
  | body _ found => cases owned with | body own => exact body_untabled formed untabled found own
  | seat _ found seated => cases owned with | seat own => exact scope_untabled untabled (seat_issued formed found seated) own
  | interrupted _ found => cases owned with | interrupted own => exact above_untabled formed untabled (standing found) (List.suffix_refl _) own
  | _ => cases owned

/-- What names a place no removal around it clears. -/
theorem clears_unplaced {program : Program} {s : State} (formed : WellFormed program s) {base τ : ScopeOccurrenceId} {c : Cell}
    (clears : Clears base s c) (placed : Placed s τ c) : Above τ base := by
  have up : ∀ {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : OccurrenceId} {owner : Occurrence}, s.scopeMap[x]? = some entry →
      entry.occurrence = some o → s.occurrenceMap[o]? = some owner → Above x owner.scope := fun found owned stands => by
    have keyed := formed.distinct.occurrencesKeyed _ _ stands
    have linked := formed.ownedBelow _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) _ (mem_occurrenceList.mpr ⟨_, stands⟩) (by rw [owned, keyed])
    rw [ScopeOccurrence.parent_eq, formed.distinct.scopesKeyed _ _ found] at linked
    obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp linked
    unfold Above
    rw [same]
    exact List.suffix_cons _ _
  cases placed with
  | scope above => cases clears with | scope inside _ => exact (above_of_below inside).trans above
  | owner above found owned =>
    cases clears with
    | record within stands =>
      have keyed := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, stands⟩)
      rw [formed.distinct.occurrencesKeyed _ _ stands] at keyed
      rw [keyed] at within
      exact ((above_of within).trans (up found owned stands)).trans above
  | home above found owned stands at_ =>
    cases clears with | scope inside _ => exact (((above_of_below inside).trans at_).trans (up found owned stands)).trans above
  | instanceId => cases clears
  | calls above => cases clears with | calls inside _ => exact (above_of_below inside).trans above

/-- A scan of what an occurrence holds meets its own items alone. -/
theorem held_scan {s : State} {item other : OpenItem} {occurrence : Occurrence} {p : OpenItem → Bool}
    (held : Held s item occurrence (.itemsWhere p)) (hit : p other = true) : other.id.occurrence = item.id.occurrence := by
  cases held
  simpa using hit

/-- What a standing occurrence holds is no cell of a unit that issued nothing. -/
theorem held_unowned {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {item : OpenItem} {occurrence : Occurrence}
    (takes : Takes names program s effect item occurrence) {w : UnitKey} (untabled : Untabled w s) {c : Cell} (held : Held s item occurrence c) : ¬ Owns w c := by
  have none_ := record_untabled formed untabled takes.record
  intro owned
  cases held with
  | record => cases owned with | record own => exact none_ own
  | itemOrdinal => cases owned with | itemOrdinal own => exact none_ own
  | endRaised => cases owned with | endRaised own => exact none_ own
  | owners => cases owned with | owners own => exact none_ own
  | attached => cases owned with | attached own => exact none_ own
  | body => cases owned with | body own => exact none_ own
  | items => cases owned
  | ref =>
    cases owned with
    | ref own =>
      obtain ⟨index, same⟩ := own
      obtain ⟨slot, tabled⟩ := formed.covered.activations _ (mem_occurrenceList.mpr ⟨_, takes.record⟩) w index same
      rw [untabled index] at tabled
      cases tabled
  | item =>
    cases owned with
    | item own =>
      obtain ⟨index, same⟩ := own
      have tabled := (formed.issued.items _ (mem_itemList.mpr ⟨_, takes.stands⟩)).2.2 w index same
      rw [untabled index] at tabled
      cases tabled

/-- What names a place is nothing an occurrence that runs nothing holds. -/
theorem held_unplaced {names : ElementId → String → Prop} {program : Program} {s : State} {effect : Effect} {item : OpenItem} {occurrence : Occurrence}
    (takes : Takes names program s effect item occurrence) {τ : ScopeOccurrenceId} {c : Cell} (held : Held s item occurrence c) : ¬ Placed s τ c := by
  intro placed
  cases placed with
  | owner _ found owned => cases held; exact takes.unowning _ _ found owned
  | _ => cases held

/-- Two records with one public key are one. -/
theorem same_key {program : Program} {s : State} (formed : WellFormed program s) {a b : OccurrenceId} {one two : Occurrence}
    (found : s.occurrenceMap[a]? = some one) (found' : s.occurrenceMap[b]? = some two) (same : key s one = key s two) : a = b := by
  have eq := Laws.Compensation.same_of_nodup_map formed.distinct.keys (mem_occurrenceList.mpr ⟨_, found⟩) (mem_occurrenceList.mpr ⟨_, found'⟩) same
  rw [← formed.distinct.occurrencesKeyed _ _ found, ← formed.distinct.occurrencesKeyed _ _ found', eq]

/-- `used` conflicts with what `effect` does to the thing: as the law's accounts conflict, or because the unit's queue entry resumes and ends it. -/
def Clash (used : Use) (effect : Effect) : Prop := Contends used effect.toHandling ∨ effect.resumes used.thing

/-- **No two units end one item**: one would use what the other uses up or ends, or both go on with the occurrence it hangs on. -/
theorem Spends.apart {names : ElementId → String → Prop} {program : Program} {own other : Effect} (handling : ∀ used, other.uses used → ¬ Clash used own)
    (handling' : ∀ used, own.uses used → ¬ Clash used other) (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id)) {item : OpenItem}
    (one : Spends names program own item) (two : Spends names program other item) : False := by
  cases one with
  | takes hangs uses =>
    cases two with
    | takes hangs' uses' => cases hangs.unique hangs'; exact handling _ uses' (.inl (.inl ⟨_, uses, rfl, .inl rfl⟩))
    | ends hangs' ends' _ _ => cases hangs.unique hangs'; exact handling' _ uses (.inl (.inr ⟨rfl, .inr ends'⟩))
    | resumes hangs' fired _ => cases hangs.unique hangs'; exact handling' _ uses (.inr fired)
    | hung _ _ unnamed => exact unnamed _ hangs
  | ends hangs ends acts _ =>
    cases two with
    | takes hangs' uses' => cases hangs.unique hangs'; exact handling _ uses' (.inl (.inr ⟨rfl, .inr ends⟩))
    | ends _ _ acts' _ => exact claimed _ ⟨acts, acts'⟩
    | resumes _ _ acts' => exact claimed _ ⟨acts, acts'⟩
    | hung _ _ unnamed => exact unnamed _ hangs
  | resumes hangs fired acts =>
    cases two with
    | takes hangs' uses' => cases hangs.unique hangs'; exact handling _ uses' (.inr fired)
    | ends _ _ acts' _ => exact claimed _ ⟨acts, acts'⟩
    | resumes _ _ acts' => exact claimed _ ⟨acts, acts'⟩
    | hung _ _ unnamed => exact unnamed _ hangs
  | hung at_ _ unnamed _ acts =>
    cases two with
    | takes hangs | ends hangs | resumes hangs => exact unnamed _ hangs
    | hung at_' _ _ _ acts' => cases at_.symm.trans at_'; exact claimed _ ⟨acts, acts'⟩

/-- An ended item is the one that stands under its key. -/
theorem Ended.same {names : ElementId → String → Prop} {program : Program} {s : State} {own : Effect} {item item' : OpenItem} (ended : Ended names program s own item)
    (stands : s.openItems[item'.id]? = some item') (ids : item.id = item'.id) : item = item' :=
  Option.some.inj (ended.stands.symm.trans (ids ▸ stands))

/-- What an ended occurrence holds of the open items is its own. -/
theorem held_item {s : State} {item : OpenItem} {occurrence : Occurrence} {key : ItemKey} (held : Held s item occurrence (.item key)) : key = item.id := by
  generalize same : Cell.item key = c at held
  cases held <;> cases same
  rfl

/-- **One unit ends what the other's writes wake**: the two use one subscription and one takes it, or the ending reads what the writes write. -/
theorem Spends.unwoken {names : ElementId → String → Prop} {program : Program} {s : State} {taker waker : Effect} (handling : ∀ used, waker.uses used → ¬ Clash used taker)
    (footprint : ∀ cell, ¬ (waker.writes cell ∧ taker.reads cell)) {item : OpenItem} (spends : Spends names program taker item) (wakes : Wakened names program s waker item) : False := by
  cases spends with
  | takes hangs uses =>
    obtain ⟨t, used⟩ := wakes.hangs _ hangs
    exact handling _ used (.inl (.inl ⟨_, uses, rfl, .inl rfl⟩))
  | resumes hangs fired _ =>
    obtain ⟨t, used⟩ := wakes.hangs _ hangs
    exact handling _ used (.inr fired)
  | ends hangs _ _ minds =>
    rcases wakes.written with ⟨name, scope, named, writes⟩ | first
    · exact footprint _ ⟨writes, minds name named scope⟩
    · exact first.unnamed _ hangs
  | hung at_ _ _ quiet _ =>
    rcases wakes.written with ⟨name, _, named, _⟩ | first
    · exact quiet name named
    · rw [first.unhung] at at_; cases at_

/-- **What ends with a scope occurrence, the other's writes do not wake**: the ending reads what the writes write, and none but it works there. -/
theorem Ends.unwoken {names : ElementId → String → Prop} {program : Program} {s : State} {ender waker : Effect} {x : ScopeOccurrenceId} (ends : Ends names s ender x)
    (footprint : ∀ cell, ¬ (waker.writes cell ∧ ender.reads cell)) (vacated : ∀ place, waker.places place → ¬ Above place.scope x) {item : OpenItem}
    (above : Above item.id.occurrence.scope x) (wakes : Wakened names program s waker item) : False := by
  rcases wakes.written with ⟨name, scope, named, writes⟩ | first
  · exact footprint _ ⟨writes, ends _ _ wakes.stands above name named scope⟩
  · obtain ⟨_, places, same⟩ := first.placed
    exact vacated _ places (same ▸ above)

/-- **No two units evaluate one item**: one would write what the other's evaluation reads, or both would work alone in one called instance. -/
theorem Wakened.apart {names : ElementId → String → Prop} {program : Program} {s : State} {own other : Effect} {item item' : OpenItem} (wakes : Wakened names program s own item)
    (wakes' : Wakened names program s other item') (ids : item.id = item'.id) (footprint : ∀ cell, ¬ (own.writes cell ∧ other.reads cell))
    (footprint' : ∀ cell, ¬ (other.writes cell ∧ own.reads cell)) (solo : ∀ x (place : Place), own.sole x → other.places place → ¬ Above place.scope x) : False := by
  obtain rfl := Option.some.inj (wakes.stands.symm.trans (ids ▸ wakes'.stands))
  rcases wakes.written with ⟨name, scope, named, writes⟩ | first
  · exact footprint _ ⟨writes, wakes'.reads name named scope⟩
  · rcases wakes'.written with ⟨name, scope, named, writes⟩ | first'
    · exact footprint' _ ⟨writes, wakes.reads name named scope⟩
    · obtain ⟨place, places, same⟩ := first'.placed
      exact solo _ _ first.sole places (same ▸ List.suffix_refl _)

/-- Two units that take what holds one cell take one thing, which the law refuses. -/
theorem held_apart {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {own other : Effect}
    (handling : ∀ used, other.uses used → ¬ Clash used own) (handling' : ∀ used, own.uses used → ¬ Clash used other) (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id)) {item item' : OpenItem} {occurrence occurrence' : Occurrence}
    (takes : Takes names program s own item occurrence) (takes' : Takes names program s other item' occurrence') {c : Cell}
    (held : Held s item occurrence c) (held' : Held s item' occurrence' c) : False := by
  have one : item.id.occurrence = item'.id.occurrence := by
    generalize same : c = c' at held'
    cases held <;> cases held' <;> first
      | exact Cell.noConfusion same
      | skip
    case record.record => exact Cell.record.inj same
    case itemOrdinal.itemOrdinal => exact Cell.itemOrdinal.inj same
    case owners.owners => exact Cell.owners.inj same
    case attached.attached => exact Cell.attached.inj same
    case body.body => exact Cell.body.inj same
    case endRaised.endRaised => exact Cell.endRaised.inj same
    case ref.ref => exact same_key formed takes.record takes'.record (Cell.ref.inj same)
    case item.item => exact congrArg ItemKey.occurrence (Cell.item.inj same)
    case items.items => simpa using congrFun (Cell.itemsWhere.inj same) item
  have items : item.id = item'.id := takes'.alone _ _ takes.stands one
  have same : item = item' := Option.some.inj (takes.stands.symm.trans (items ▸ takes'.stands))
  subst same
  exact takes.spends.apart handling handling' claimed takes'.spends

/-- What a removal clears of a standing occurrence lies around it. -/
theorem clears_held {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {item : OpenItem} {occurrence : Occurrence}
    (takes : Takes names program s effect item occurrence) {base : ScopeOccurrenceId} {c : Cell} (clears : Clears base s c)
    (held : Held s item occurrence c) : Above item.id.occurrence.scope base := by
  have owned : ∀ {x : ScopeOccurrenceId} {entry : ScopeOccurrence}, s.scopeMap[x]? = some entry → entry.occurrence = some item.id.occurrence → False :=
    fun found at_ => takes.unowning _ _ found at_
  cases held with
  | record => cases clears with | record within _ => exact above_of within
  | itemOrdinal => cases clears with | itemOrdinal within _ => exact above_of within
  | endRaised => cases clears with | endRaised within _ => exact above_of within
  | owners => cases clears with | owners _ found at_ => exact (owned found at_).elim
  | body =>
    cases clears with
    | body _ found =>
      obtain ⟨standing, entries⟩ := formed.covered.bodies _ _ found
      obtain ⟨entry, member, same⟩ := List.mem_map.mp standing
      obtain ⟨_, stands⟩ := mem_scopeList.mp (scopes_eq s ▸ member)
      exact (owned stands (entries entry member same).2).elim
  | item => cases clears with | item within _ => exact above_of within
  | attached =>
    cases clears with
    | attached within found at_ =>
      have member := mem_itemList.mpr ⟨_, found⟩
      obtain ⟨host, inside, named, _, scope⟩ := formed.owned.attachments _ member _ at_
      obtain ⟨waited, inside', named', _, scope'⟩ := formed.owned.itemOccurrences _ member
      have here := formed.owned.occurrenceKeys _ inside
      have there := formed.owned.occurrenceKeys _ inside'
      rw [named] at here
      rw [named', formed.distinct.items _ _ found] at there
      exact above_of (by rw [here, scope, ← scope', ← there]; exact within)
  | items =>
    generalize same : (fun other : OpenItem => other.id.occurrence == item.id.occurrence) = p at clears
    cases clears with
    | @itemsWhere _ other _ within found hit =>
      have one := held_scan (s := s) (occurrence := occurrence) .items (same ▸ hit)
      rw [formed.distinct.items _ _ found] at one
      exact above_of (one ▸ within)
  | ref =>
    generalize same : key s occurrence = k at clears
    cases clears with
    | ref within found => exact above_of (by rw [same_key formed takes.record found same]; exact within)

/-! ## A scope occurrence's name -/

/-- The scope occurrences around a standing one stand. -/
theorem around_stands {program : Program} {s : State} (formed : WellFormed program s) {τ x : ScopeOccurrenceId} (stands : τ ∈ s.scopeMap) (above : Above τ x) :
    x ∈ s.scopeMap := by
  generalize same : τ.segments = segments at above
  unfold Above at above
  induction segments generalizing τ with
  | nil =>
    rw [same] at above
    have : x = τ := by rw [← ScopeOccurrenceId.ofSegments_eta x, List.suffix_nil.mp above, ← same, ScopeOccurrenceId.ofSegments_eta]
    exact this ▸ stands
  | cons segment rest ih =>
    rw [same] at above
    rcases List.suffix_cons_iff.mp above with whole | inner
    · have : x = τ := by rw [← ScopeOccurrenceId.ofSegments_eta x, whole, ← same, ScopeOccurrenceId.ofSegments_eta]
      exact this ▸ stands
    · obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
      have above_ := parent_stands formed (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) (by rw [formed.distinct.scopesKeyed _ _ found]; exact same)
      exact ih (scopeMap_of_ids formed.distinct above_) (by rw [ScopeOccurrenceId.ofSegments_segments]; exact inner) (by rw [ScopeOccurrenceId.ofSegments_segments])

/-- What names a scope occurrence no unit that issued nothing owns. -/
theorem named_unowned {program : Program} {s : State} (formed : WellFormed program s) {w : UnitKey} (untabled : Untabled w s) {x : ScopeOccurrenceId} (stands : x ∈ s.scopeMap)
    {c : Cell} (named : NamedReads x s c) : ¬ Owns w c := by
  have chained : ∀ {y : ScopeOccurrenceId}, y ∈ s.scopeMap → Chain y c → ¬ Owns w c := fun there chain => by
    cases chain with | scope above => exact above_unowned formed untabled there above (.inl rfl)
  have home : ∀ {o : OccurrenceId} {owner : Occurrence}, s.occurrenceMap[o]? = some owner → owner.scope ∈ s.scopeMap := fun found =>
    scopeMap_of_ids formed.distinct (formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, found⟩))
  rcases named with chain | rfl | ⟨_, rfl⟩ | ⟨sc, id, found, owned, rfl | ⟨o, record, chain⟩⟩ | ⟨_, _, rfl⟩ | ⟨p, sc, body, parent, found, owned, rfl | rfl | ⟨o, record, chain⟩⟩
  · exact chained stands chain
  · intro own; cases own
  · intro own; cases own
  · exact placed_unowned formed untabled stands (.owner (List.suffix_refl _) found owned)
  · exact chained (home record) chain
  · intro own; cases own
  · intro own; cases own with | seat own => exact above_untabled formed untabled stands (List.suffix_refl _) own
  · exact placed_unowned formed untabled (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) (.owner (List.suffix_refl _) found owned)
  · exact chained (home record) chain

/-- What names a scope occurrence is nothing an occurrence that runs nothing holds. -/
theorem named_unheld {names : ElementId → String → Prop} {program : Program} {s : State} {effect : Effect} {item : OpenItem} {occurrence : Occurrence} (takes : Takes names program s effect item occurrence)
    {x : ScopeOccurrenceId} {c : Cell} (named : NamedReads x s c) : ¬ Held s item occurrence c := by
  intro held
  rcases named with chain | rfl | ⟨_, rfl⟩ | ⟨sc, id, found, owned, rfl | ⟨o, record, chain⟩⟩ | ⟨_, _, rfl⟩ | ⟨p, sc, body, parent, found, owned, rfl | rfl | ⟨o, record, chain⟩⟩
  · cases chain; cases held
  · cases held
  · cases held
  · cases held; exact takes.unowning _ _ found owned
  · cases chain; cases held
  · cases held
  · cases held
  · cases held; exact takes.unowning _ _ found owned
  · cases chain; cases held

/-- What names a scope occurrence no removal around it clears. -/
theorem clears_unnamed {program : Program} {s : State} (formed : WellFormed program s) {base x : ScopeOccurrenceId} (stands : x ∈ s.scopeMap)
    (free : s.slots.compensation.holders.getD x ∅ = ∅) {c : Cell} (clears : Clears base s c) (named : NamedReads x s c) : Above x base := by
  have up : ∀ {p : ScopeOccurrenceId}, x.parent? = some p → Above x p := fun parent => by
    obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
    unfold Above; rw [same]; exact List.suffix_cons _ _
  rcases named with chain | rfl | ⟨_, rfl⟩ | ⟨sc, id, found, owned, rfl | ⟨o, record, chain⟩⟩ | ⟨_, least, rfl⟩ | ⟨p, sc, body, parent, found, owned, rfl | rfl | ⟨o, record, chain⟩⟩
  · cases chain with | scope above => exact clears_unplaced formed clears (.scope above)
  · cases clears
  · cases clears with | holder held _ => rw [free] at held; simp at held
  · exact clears_unplaced formed clears (.owner (List.suffix_refl _) found owned)
  · cases chain with | scope above => exact clears_unplaced formed clears (.home (List.suffix_refl _) found owned record above)
  · rw [free] at least; simp at least
  · cases clears with
    | @seat _ record _ _ inside held seated =>
      obtain ⟨entry, stood⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
      have run : record.asRun body ∈ s.slots.multiInstances := by
        rw [multiInstances_eq]; exact mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using held)
      have active := List.mem_of_getElem? ((formed.settled.coherent _ run).slot_of seated)
      have linked := ((formed.settled.placed _ run _ active).2 entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, stood⟩) (formed.distinct.scopesKeyed _ _ stood)).1
      rw [ScopeOccurrence.parent_eq, formed.distinct.scopesKeyed _ _ stood] at linked
      have linked : x.parent? = some record.scope := linked.trans (congrArg some (by rw [run_eq]))
      exact (above_of inside).trans (up linked)
  · exact (clears_unplaced formed clears (.owner (List.suffix_refl _) found owned)).trans (up parent)
  · cases chain with | scope above => exact (clears_unplaced formed clears (.home (List.suffix_refl _) found owned record above)).trans (up parent)

/-- The cells that name a scope occurrence: none is a binding, a scan, an item, a mark or the instance's end. -/
theorem named_shape {s : State} {x : ScopeOccurrenceId} {c : Cell} (named : NamedReads x s c) :
    (∃ y, c = .scope y) ∨ c = .instanceId ∨ (∃ context key, c = .holder context key) ∨ (∃ id, c = .record id) ∨ (∃ key, c = .run key) ∨ ∃ body y, c = .seat body y := by
  rcases named with chain | rfl | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl | ⟨_, _, chain⟩⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl | rfl | ⟨_, _, chain⟩⟩ <;> try cases chain
  all_goals simp

theorem named_unbound {s : State} {x y : ScopeOccurrenceId} {name} (named : NamedReads x s (.binding y name)) : False := by simpa using named_shape named
theorem named_unscanned {s : State} {x : ScopeOccurrenceId} {p} (named : NamedReads x s (.itemsWhere p)) : False := by simpa using named_shape named
theorem named_unheld_scan {s : State} {x : ScopeOccurrenceId} {p} (named : NamedReads x s (.heldWhere p)) : False := by simpa using named_shape named
theorem named_unitem {s : State} {x : ScopeOccurrenceId} {key} (named : NamedReads x s (.item key)) : False := by simpa using named_shape named
theorem named_unmarked {s : State} {x y : ScopeOccurrenceId} (named : NamedReads x s (.interrupted y)) : False := by simpa using named_shape named
theorem named_unended {s : State} {x : ScopeOccurrenceId} {c : Cell} (named : NamedReads x s c) (is : Final c) : False := by
  cases is <;> simpa using named_shape named
theorem named_unhosted {s : State} {x : ScopeOccurrenceId} {key} (named : NamedReads x s (.attached key)) : False := by simpa using named_shape named

/-! ## Woken items -/

/-- The scope occurrence an owned one's owner runs in is the one directly around it. -/
theorem owned_parent {program : Program} {s : State} (formed : WellFormed program s) {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : OccurrenceId}
    (found : s.scopeMap[x]? = some entry) (named : entry.occurrence = some o) : x.parent? = some o.scope := by
  have member : entry ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  obtain ⟨owner, stands, same, _⟩ := formed.owned.scopeOwners _ member _ named
  have linked := formed.ownedBelow _ member _ stands (by rw [named, same])
  rw [ScopeOccurrence.parent_eq, formed.distinct.scopesKeyed _ _ found, ← formed.owned.occurrenceKeys _ stands, same] at linked
  exact linked

/-- The host of an item stands in the item's own scope occurrence. -/
theorem attached_scope {program : Program} {s : State} (formed : WellFormed program s) {key : ItemKey} {item : OpenItem} {host : OccurrenceId}
    (found : s.openItems[key]? = some item) (named : item.attachedTo = some host) : host.scope = key.occurrence.scope := by
  have member := mem_itemList.mpr ⟨_, found⟩
  obtain ⟨_, inside, at_, _, scope⟩ := formed.owned.attachments _ member _ named
  obtain ⟨_, inside', at', _, scope'⟩ := formed.owned.itemOccurrences _ member
  have here := formed.owned.occurrenceKeys _ inside
  have there := formed.owned.occurrenceKeys _ inside'
  rw [at_] at here
  rw [at', formed.distinct.items _ _ found] at there
  rw [here, scope, ← scope', ← there]

/-- The occurrence an open item hangs on stands in the scope occurrence the item waits in. -/
theorem home_stands_at {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem} (stands : s.openItems[item.id]? = some item) :
    ∃ occurrence, s.occurrenceMap[item.attachedTo.getD item.id.occurrence]? = some occurrence ∧
      (item.attachedTo.getD item.id.occurrence).scope = item.id.occurrence.scope := by
  have member := mem_itemList.mpr ⟨_, stands⟩
  cases named : item.attachedTo with
  | none =>
    obtain ⟨occurrence, inside, same, _⟩ := formed.owned.itemOccurrences _ member
    obtain ⟨key, found⟩ := mem_occurrenceList.mp inside
    have keyed := formed.distinct.occurrencesKeyed _ _ found
    exact ⟨occurrence, by rw [Option.getD_none, ← same, keyed]; exact found, rfl⟩
  | some host =>
    obtain ⟨occurrence, inside, same, _⟩ := formed.owned.attachments _ member _ named
    obtain ⟨key, found⟩ := mem_occurrenceList.mp inside
    have keyed := formed.distinct.occurrencesKeyed _ _ found
    exact ⟨occurrence, by rw [Option.getD_some, ← same, keyed]; exact found, attached_scope formed stands named⟩

theorem waits_at {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem} (stands : s.openItems[item.id]? = some item) :
    ∃ occurrence, s.occurrenceMap[item.id.occurrence]? = some occurrence := by
  obtain ⟨occurrence, inside, same, _⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, stands⟩)
  obtain ⟨key, found⟩ := mem_occurrenceList.mp inside
  exact ⟨occurrence, by rw [← same, formed.distinct.occurrencesKeyed _ _ found]; exact found⟩

/-- Nothing waits for an occurrence of a unit that issued nothing. -/
theorem waited_untabled {program : Program} {s : State} (formed : WellFormed program s) {v : UnitKey} (untabled : Untabled v s) {key : ItemKey} {item : OpenItem}
    (found : s.openItems[key]? = some item) : ¬ Of v item.id.occurrence.ordinal := fun own => by
  obtain ⟨_, record⟩ := waits_at formed (by rw [formed.distinct.items _ _ found]; exact found)
  exact record_untabled formed untabled record own

/-- Nothing around a standing item is a cell of a unit that issued nothing. -/
theorem around_unowned {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem} (stands : s.openItems[item.id]? = some item)
    {w : UnitKey} (untabled : Untabled w s) {c : Cell} (around : Around names s item c) : ¬ Owns w c := by
  intro owned
  cases around with
  | item =>
    cases owned with
    | item own =>
      obtain ⟨index, same⟩ := own
      have tabled := (formed.issued.items _ (mem_itemList.mpr ⟨_, stands⟩)).2.2 w index same
      rw [untabled index] at tabled
      cases tabled
  | record => cases owned with | record own => obtain ⟨_, found⟩ := waits_at formed stands; exact record_untabled formed untabled found own
  | owners => cases owned with | owners own => obtain ⟨_, found, _⟩ := home_stands_at formed stands; exact record_untabled formed untabled found own
  | scope there above _ => cases owned with | scope own => exact above_untabled formed untabled there above own
  | binding there above _ _ => cases owned with | binding _ own => exact above_untabled formed untabled there above own

theorem around_item {names : ElementId → String → Prop} {s : State} {item : OpenItem} {key : ItemKey} (around : Around names s item (.item key)) : key = item.id := by
  generalize same : Cell.item key = c at around
  cases around <;> cases same
  rfl

/-- What lies strictly within `base` has its parent within it. -/
theorem parent_above {x y base : ScopeOccurrenceId} (inside : State.below base.segments x.segments = true) (parent : x.parent? = some y) : Above y base := by
  have below_ := above_of_below inside
  obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
  unfold Above at below_ ⊢
  rw [same] at below_ inside
  rcases List.suffix_cons_iff.mp below_ with whole | rest
  · exact absurd (below_length inside) (by rw [whole]; exact Nat.lt_irrefl _)
  · exact rest

/-- What a removal clears around a standing item lies around it. -/
theorem clears_around {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem} (stands : s.openItems[item.id]? = some item)
    {base : ScopeOccurrenceId} {c : Cell} (clears : Clears base s c) (around : Around names s item c) : Above item.id.occurrence.scope base := by
  cases around with
  | item => cases clears with | item within _ => exact above_of within
  | record => cases clears with | record within _ => exact above_of within
  | owners =>
    obtain ⟨_, _, same⟩ := home_stands_at formed stands
    cases clears with | owners inside found named => exact same ▸ parent_above inside (owned_parent formed found named)
  | scope _ _ lies => cases clears with | scope inside _ => exact lies.elim (fun above => (above_of_below inside).trans above) fun hosts => parent_above inside hosts.parent
  | binding _ _ lies _ => cases clears with | binding _ inside _ => exact lies.elim (fun above => (above_of_below inside).trans above) fun hosts => parent_above inside hosts.parent

/-- What a woken item's evaluation and what an ended occurrence holds have in common is an item one ends and the other wakes. -/
theorem held_around {program : Program} {s : State} {names : ElementId → String → Prop} {taker waker : Effect} {item woken : OpenItem} {occurrence : Occurrence}
    (takes : Takes names program s taker item occurrence) (wakes : Wakened names program s waker woken) {c : Cell} (held : Held s item occurrence c)
    (around : Around names s woken c) : Spends names program taker woken := by
  have one : woken.id.occurrence = item.id.occurrence → Spends names program taker woken := fun same => by
    have ids := takes.alone _ _ wakes.stands same
    obtain rfl := Option.some.inj (takes.stands.symm.trans (ids ▸ wakes.stands))
    exact takes.spends
  generalize same : c = c' at around
  cases held <;> cases around <;> first
    | exact Cell.noConfusion same
    | skip
  case record.record => exact one (Cell.record.inj same).symm
  case item.item => exact one (congrArg ItemKey.occurrence (Cell.item.inj same)).symm
  case owners.owners =>
    have at_ := Cell.owners.inj same
    cases named : woken.attachedTo with
    | none => rw [named, Option.getD_none] at at_; exact one at_.symm
    | some host =>
      rw [named, Option.getD_some] at at_
      exact takes.attended _ _ wakes.stands (by rw [named, at_])

/-- **No removal lies around a woken item**: it would read what the waking writes, or reach the place of the unit that evaluates it first. -/
theorem ends_woken {names : ElementId → String → Prop} {program : Program} {s : State} {remover waker : Effect} {base : ScopeOccurrenceId} {item : OpenItem}
    (ends : Ends names s remover base) (wakes : Wakened names program s waker item) (above : Above item.id.occurrence.scope base)
    (footprint : ∀ cell, ¬ (waker.writes cell ∧ remover.reads cell)) (clear : ∀ {place : Place}, waker.places place → ¬ Above place.scope base) : False := by
  rcases wakes.written with ⟨name, scope, named, writes⟩ | first
  · exact footprint _ ⟨writes, ends _ _ wakes.stands above name named scope⟩
  · obtain ⟨place, places, same⟩ := first.placed
    exact clear places (same ▸ above)

/-! ## The occurrence a queue entry names -/

/-- A standing occurrence nothing waits for, hangs on or is owned by. -/
structure Alone (s : State) (id : OccurrenceId) : Prop where
  stands : ∃ occurrence, s.occurrenceMap[id]? = some occurrence
  free : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ id ∧ item.attachedTo ≠ some id
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some id

theorem Acting.alone {program : Program} {s : State} (formed : WellFormed program s) {unit : UnitKey} (untabled : Untabled unit s) {effect : Effect} {id : OccurrenceId}
    (acting : Acting program unit s effect id) : Alone s id where
  stands := acting.stands
  free key item found := by
    have none_ : ¬ Of unit key.ordinal := by
      rintro ⟨index, same⟩
      have := (formed.issued.items item (mem_itemList.mpr ⟨_, found⟩)).2.2 unit index (by rw [formed.distinct.items _ _ found]; exact same)
      rw [untabled index] at this; cases this
    exact ⟨fun same => none_ (acting.free _ _ found (.inl same)), fun same => none_ (acting.free _ _ found (.inr same))⟩
  unowning x entry found same := by
    obtain ⟨parent, name, index, rfl⟩ := acting.unowning x entry found same
    exact above_untabled formed untabled (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) (List.suffix_refl _) ⟨index, rfl⟩

theorem Mine.read {names : ElementId → String → Prop} {program : Program} {s : State} {unit : UnitKey} {effect : Effect} {id : OccurrenceId} (mine : Mine program unit s effect id) {c : Cell}
    (acted : Acted id c) : Read names program unit s effect c := by
  rcases mine with own | acting
  · cases acted <;> exact .own (by constructor; exact own)
  · exact .acted acting acted

theorem Mine.wrote {names : ElementId → String → Prop} {program : Program} {s : State} {unit : UnitKey} {effect : Effect} {id : OccurrenceId} (mine : Mine program unit s effect id) {c : Cell}
    (acted : Acted id c) : Wrote names program unit s effect c := by
  rcases mine with own | acting
  · cases acted <;> exact .own (by constructor; exact own)
  · exact .acted acting acted

theorem acted_unowned {program : Program} {s : State} (formed : WellFormed program s) {id : OccurrenceId} (alone : Alone s id)
    {w : UnitKey} (untabled : Untabled w s) {c : Cell} (acted : Acted id c) : ¬ Owns w c := by
  obtain ⟨_, stands⟩ := alone.stands
  have none_ := record_untabled formed untabled stands
  intro owned
  cases acted <;> cases owned <;> exact none_ (by assumption)

theorem acted_unplaced {s : State} {id : OccurrenceId} (alone : Alone s id) {τ : ScopeOccurrenceId} {c : Cell}
    (acted : Acted id c) : ¬ Placed s τ c := by
  intro placed
  cases placed with
  | owner _ found owned => cases acted; exact alone.unowning _ _ found owned
  | _ => cases acted

theorem acted_unnamed {s : State} {id : OccurrenceId} (alone : Alone s id) {x : ScopeOccurrenceId} {c : Cell}
    (named : NamedReads x s c) : ¬ Acted id c := by
  intro acted
  rcases named with chain | rfl | ⟨_, rfl⟩ | ⟨sc, id, found, owned, rfl | ⟨o, record, chain⟩⟩ | ⟨_, _, rfl⟩ | ⟨p, sc, body, parent, found, owned, rfl | rfl | ⟨o, record, chain⟩⟩
  · cases chain; cases acted
  · cases acted
  · cases acted
  · cases acted; exact alone.unowning _ _ found owned
  · cases chain; cases acted
  · cases acted
  · cases acted
  · cases acted; exact alone.unowning _ _ found owned
  · cases chain; cases acted

theorem acted_unheld {names : ElementId → String → Prop} {program : Program} {s : State} {other : Effect} {id : OccurrenceId} (alone : Alone s id) {item : OpenItem} {occurrence : Occurrence}
    (takes : Takes names program s other item occurrence) {c : Cell} (acted : Acted id c) (held : Held s item occurrence c) : False := by
  have free := (alone.free _ _ takes.stands).1
  cases acted <;> cases held <;> exact free rfl

theorem acted_unwoken {s : State} {names : ElementId → String → Prop} {id : OccurrenceId} (alone : Alone s id)
    {item : OpenItem} (stands : s.openItems[item.id]? = some item) {c : Cell} (acted : Acted id c) (around : Around names s item c) : False := by
  have free := alone.free _ _ stands
  generalize same : c = c' at around
  cases around <;> cases acted <;> try (first | (cases same; done) | exact free.1 (Cell.record.inj same).symm)
  have same := Cell.owners.inj same
  cases host : item.attachedTo with
  | none => rw [host] at same; exact free.1 same.symm
  | some other => rw [host] at same; exact free.2 (by rw [host]; exact congrArg some same.symm)

/-- A removal clears what the unit goes on with only around the place it goes on in. -/
theorem clears_acted {program : Program} {s : State} (formed : WellFormed program s) {id : OccurrenceId} (alone : Alone s id) {base : ScopeOccurrenceId} {c : Cell}
    (clears : Clears base s c) (acted : Acted id c) : Above id.scope base := by
  cases acted with
  | record => cases clears with | record within _ => exact above_of within
  | itemOrdinal => cases clears with | itemOrdinal within _ => exact above_of within
  | held => cases clears with | held within _ => exact above_of within
  | endRaised => cases clears with | endRaised within _ => exact above_of within
  | owners => cases clears with | owners _ found named => exact absurd named (alone.unowning _ _ found)
  | attached => cases clears with | attached _ found named => exact absurd named (alone.free _ _ found).2
  | body =>
    cases clears with
    | body _ found =>
      obtain ⟨inside, owned⟩ := formed.covered.bodies _ _ found
      obtain ⟨entry, stood⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct inside))
      exact absurd (owned entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, stood⟩) (formed.distinct.scopesKeyed _ _ stood)).2 (alone.unowning _ _ stood)
  | touchedBody => cases clears

/-- An occurrence the unit made or goes on with is none an open item of another unit's waits for. -/
theorem anchored_untaken {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {u : UnitKey} (untabled : Untabled u s) {effect other : Effect} {id : OccurrenceId}
    (anchored : Mine program u s effect id) {item : OpenItem} {occurrence : Occurrence} (takes : Takes names program s other item occurrence) :
    id ≠ item.id.occurrence := by
  rintro rfl
  exact anchored.elim (record_untabled formed untabled takes.record) fun acting => ((acting.alone formed untabled).free _ _ takes.stands).1 rfl

/-! ## What hangs on a host -/

/-- What hangs on a host lies where the host does, and what the host owns right within that. -/
theorem clears_unhosted {program : Program} {s : State} (formed : WellFormed program s) {host : OccurrenceId} {base : ScopeOccurrenceId} {c : Cell}
    (clears : Clears base s c) (hosts : Unhosting host c) : Above host.scope base := by
  cases hosts with
  | owners => cases clears with | owners inside found named => exact parent_above inside (owned_parent formed found named)
  | attached =>
    cases clears with
    | attached within found at_ =>
      have member := mem_itemList.mpr ⟨_, found⟩
      obtain ⟨owner, inside, named, _, scope⟩ := formed.owned.attachments _ member _ at_
      obtain ⟨waited, inside', named', _, scope'⟩ := formed.owned.itemOccurrences _ member
      have here := formed.owned.occurrenceKeys _ inside
      have there := formed.owned.occurrenceKeys _ inside'
      rw [named] at here
      rw [named', formed.distinct.items _ _ found] at there
      exact above_of (by rw [here, scope, ← scope', ← there]; exact within)

theorem Unhosts.unowned {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {host : OccurrenceId}
    (ends : Unhosts names program s effect host) {w : UnitKey} (untabled : Untabled w s) {c : Cell} (hosts : Unhosting host c) (owned : Owns w c) : False := by
  obtain ⟨_, stands⟩ := ends.stands
  cases hosts <;> cases owned <;> rename_i own <;> exact record_untabled formed untabled stands own

theorem Unhosts.unacted {names : ElementId → String → Prop} {program : Program} {s : State} {effect other : Effect} {host id : OccurrenceId} (ends : Unhosts names program s effect host)
    (claimed : ¬ (effect.acts id ∧ other.acts id)) (alone : Alone s id) (acts : other.acts id) {c : Cell} (hosts : Unhosting host c) (acted : Acted id c) : False := by
  obtain rfl : id = host := by cases hosts <;> cases acted <;> rfl
  rcases ends.known with ⟨own, _⟩ | ⟨_, _, found, at_⟩
  · exact claimed ⟨own, acts⟩
  · exact (alone.free _ _ found).2 at_

/-- A unit that ends what waits for a host and one that ends what hangs there end one item. -/
theorem Unhosts.unheld {names : ElementId → String → Prop} {program : Program} {s : State} {effect taker : Effect} {host : OccurrenceId} (ends : Unhosts names program s effect host)
    {item : OpenItem} {occurrence : Occurrence} (takes : Takes names program s taker item occurrence) {c : Cell} (hosts : Unhosting host c) (held : Held s item occurrence c) :
    ∃ shared, Spends names program taker shared ∧ Spends names program effect shared := by
  obtain rfl : item.id.occurrence = host := by cases hosts <;> cases held <;> rfl
  rcases ends.known with ⟨_, waits⟩ | ⟨_, _, found, at_⟩
  · exact ⟨_, takes.spends, waits _ _ takes.stands rfl⟩
  · exact ⟨_, takes.attended _ _ found at_, ends.takes _ _ found at_⟩

theorem Unhosts.apart {names : ElementId → String → Prop} {program : Program} {s : State} {own other : Effect} (handling : ∀ used, other.uses used → ¬ Clash used own)
    (handling' : ∀ used, own.uses used → ¬ Clash used other) (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id)) {host : OccurrenceId} (ends : Unhosts names program s own host) (ends' : Unhosts names program s other host) : False := by
  have both : ∀ {key : ItemKey} {item}, s.openItems[key]? = some item → item.attachedTo = some host → False := fun found at_ =>
    (ends.takes _ _ found at_).apart handling handling' claimed (ends'.takes _ _ found at_)
  rcases ends.known with ⟨acts, _⟩ | ⟨_, _, found, at_⟩
  · rcases ends'.known with ⟨acts', _⟩ | ⟨_, _, found, at_⟩
    · exact claimed _ ⟨acts, acts'⟩
    · exact both found at_
  · exact both found at_

/-! ## Two removals -/

/-- No called instance is entered twice: a called scope occurrence is named by the key of the occurrence that called it. -/
def CalledOnce (s : State) : Prop :=
  ∀ (x y : ScopeOccurrenceId) (one two : ScopeOccurrence) (name : InstanceName), s.scopeMap[x]? = some one → s.scopeMap[y]? = some two →
    one.calledInstance = some name → two.calledInstance = some name → x = y

/-- Two scope occurrences around one lie one around the other. -/
theorem above_linear {x base base' : ScopeOccurrenceId} (one : Above x base) (two : Above x base') : Above base base' ∨ Above base' base :=
  (List.suffix_or_suffix_of_suffix one two).symm

/-- **Removals of scope occurrences that lie apart clear nothing both**: every entry a removal clears lies within what it
removes, the compensation registry's included, and the scans and the reports aside no entry lies within two. -/
theorem clears_apart {program : Program} {s : State} (formed : WellFormed program s) (called : CalledOnce s) {base base' : ScopeOccurrenceId} {c : Cell}
    (apart : ∀ {x}, Above x base → Above x base' → False) (shared : c ≠ .running) (idled : c ≠ .idled s.issuing) (reported : c ≠ .parkedBy s.issuing)
    (keyed : ¬ c.Scan) (one : Clears base s c) (two : Clears base' s c) : False := by
  have around : ∀ {x b : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : OccurrenceId}, State.below b.segments x.segments = true →
      s.scopeMap[x]? = some entry → entry.occurrence = some o → Above o.scope b := fun {x b entry o} inside found named => by
    have parent := owned_parent formed found named
    have below_ := above_of_below inside
    obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
    unfold Above at below_ ⊢
    rw [same] at below_ inside
    rcases List.suffix_cons_iff.mp below_ with whole | rest
    · exact absurd (below_length inside) (by rw [whole]; exact Nat.lt_irrefl _)
    · exact rest
  cases one with
  | running => exact shared rfl
  | idled => exact idled rfl
  | reported => exact reported rfl
  | run inside _ => cases two with | run inside' _ => exact apart (above_of inside) (above_of inside')
  | retained inside found =>
    cases two with
    | retained inside' found' =>
      cases Option.some.inj (found.symm.trans found')
      exact apart (above_of_below inside) (above_of_below inside')
  | scope inside _ => cases two with | scope inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | scopeOrdinal inside _ => cases two with | scopeOrdinal inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | occurrenceOrdinal inside _ => cases two with | occurrenceOrdinal inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | binding _ inside _ => cases two with | binding _ inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | bound inside _ => cases two with | bound inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | calls inside _ => cases two with | calls inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | owners inside found named => cases two with | owners inside' found' named' => exact apart (around inside found named) (around inside' found' named')
  | left inside found named =>
    cases two with
    | left inside' found' named' =>
      cases called _ _ _ _ _ found found' named named'
      exact apart (above_of_below inside) (above_of_below inside')
  | body inside found =>
    cases two with
    | body inside' found' =>
      cases Option.some.inj (found.symm.trans found')
      exact apart (above_of inside) (above_of inside')
  | seat inside found =>
    cases two with
    | seat inside' found' =>
      cases Option.some.inj (found.symm.trans found')
      exact apart (above_of inside) (above_of inside')
  | record inside _ => cases two with | record inside' _ => exact apart (above_of inside) (above_of inside')
  | itemOrdinal inside _ => cases two with | itemOrdinal inside' _ => exact apart (above_of inside) (above_of inside')
  | @ref _ occurrence inside found =>
    generalize same : key s occurrence = k at two
    cases two with
    | ref inside' found' =>
      cases same_key formed found found' same
      exact apart (above_of inside) (above_of inside')
  | item inside _ => cases two with | item inside' _ => exact apart (above_of inside) (above_of inside')
  | itemsWhere => exact keyed trivial
  | attached inside found named =>
    cases two with
    | attached inside' found' named' =>
      exact apart (above_of inside) ((attached_scope formed found named).symm.trans (attached_scope formed found' named') ▸ above_of inside')
  | token inside found =>
    cases two with
    | token inside' found' =>
      cases Option.some.inj (found.symm.trans found')
      exact apart (above_of inside) (above_of inside')
  | parked inside _ => cases two with | parked inside' _ => exact apart (above_of inside) (above_of inside')
  | held inside _ => cases two with | held inside' _ => exact apart (above_of inside) (above_of inside')
  | heldWhere => exact keyed trivial
  | interrupted inside _ => cases two with | interrupted inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | endRaised inside _ => cases two with | endRaised inside' _ => exact apart (above_of inside) (above_of inside')
  | holder _ inside => cases two with | holder _ inside' => exact apart (above_of inside) (above_of inside')

/-- **What two units remove lies apart**: neither places its work within what the other removes. -/
theorem removals_apart {names : ElementId → String → Prop} {program : Program} {s : State} {own other : Effect} {u v : UnitKey} {F G : Footprint} (beside : Beside names program u s other own F)
    (beside' : Beside names program v s own other G) (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place))
    (withdraws' : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place)) {base base' : ScopeOccurrenceId}
    (reaches : Reaches program s own base) (reaches' : Reaches program s other base') {x : ScopeOccurrenceId} (one : Above x base) (two : Above x base') : False := by
  obtain ⟨place, places, root, within⟩ := beside.rooted base reaches
  obtain ⟨place', places', root', within'⟩ := beside'.rooted base' reaches'
  rcases above_linear (x := x) (base := place.scope) (base' := place'.scope) (List.IsSuffix.trans within one) (List.IsSuffix.trans within' two) with inner | inner
  · exact beside_clear beside withdraws' root' places inner
  · exact beside_clear beside' withdraws root places' inner

theorem Bare.quiet {program : Program} {s : State} (formed : WellFormed program s) {unit : UnitKey} (untabled : Untabled unit s) {x : ScopeOccurrenceId}
    (bare : Bare unit s x) {item : OpenItem} (stands : s.openItems[item.id]? = some item) : ¬ (Above item.id.occurrence.scope x ∨ x.parent? = some item.id.occurrence.scope) := fun lies => by
  obtain ⟨index, same⟩ := bare _ _ stands lies
  have := (formed.issued.items item (mem_itemList.mpr ⟨_, stands⟩)).2.2 unit index same
  rw [untabled index] at this; cases this

/-- What lies in or around a place names no scope occurrence but one around it. -/
theorem placed_above {program : Program} {s : State} (formed : WellFormed program s) {τ x : ScopeOccurrenceId} (placed : Placed s τ (.scope x)) : Above τ x := by
  cases placed with
  | scope above => exact above
  | home above found named record within =>
    have parent := owned_parent formed found named
    have seat := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
    rw [formed.distinct.occurrencesKeyed _ _ record] at seat
    obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
    refine List.IsSuffix.trans ?_ above
    unfold Above at within
    rw [same, seat]
    exact within.trans (List.suffix_cons _ _)

/-- What names a scope occurrence no compensation run holds is no scope occurrence but one around it. -/
theorem named_above {program : Program} {s : State} (formed : WellFormed program s) {x y : ScopeOccurrenceId} (named : NamedReads x s (.scope y)) : Above x y := by
  have up : ∀ {p : ScopeOccurrenceId}, x.parent? = some p → Above x p := fun parent => by
    obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
    unfold Above; rw [same]; exact List.suffix_cons _ _
  rcases named with chain | same | ⟨_, same⟩ | ⟨sc, id, found, owned, same | ⟨o, record, chain⟩⟩ | ⟨_, _, same⟩ | ⟨p, sc, body, parent, found, owned, same | same | ⟨o, record, chain⟩⟩
  · cases chain with | scope above => exact above
  · cases same
  · cases same
  · cases same
  · cases chain with | scope above => exact placed_above formed (.home (List.suffix_refl _) found owned record above)
  · cases same
  · cases same
  · cases same
  · cases chain with | scope above => exact (placed_above formed (.home (List.suffix_refl _) found owned record above)).trans (up parent)

theorem Ending.parent {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {id : OccurrenceId} {x : ScopeOccurrenceId}
    (works : Ending s effect id x) : x.parent? = some id.scope := by
  obtain ⟨_, found, named⟩ := works.owned
  exact owned_parent formed found named

theorem Ending.within {s : State} {effect : Effect} {id : OccurrenceId} {x : ScopeOccurrenceId}
    (works : Ending s effect id x) : x ∈ s.scopeMap := by
  obtain ⟨_, found, _⟩ := works.owned
  exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)

/-- Two completions touch one cell of what they close only where they complete one occurrence. -/
theorem Ending.same {s : State} {one two : Effect} {a b : OccurrenceId} {x y : ScopeOccurrenceId}
    (first : Ending s one a x) (second : Ending s two b y) {c : Cell} (left : Closed s a x c) (right : Closed s b y c) : a = b := by
  have joined : x = y → a = b := fun same => by
    subst same
    obtain ⟨_, found, named⟩ := first.owned
    obtain ⟨_, found', named'⟩ := second.owned
    cases Option.some.inj (found.symm.trans found')
    exact Option.some.inj (named.symm.trans named')
  cases left with
  | owners => cases right; rfl
  | scope => cases right; exact joined rfl
  | binding => cases right; exact joined rfl
  | bound => cases right; exact joined rfl
  | interrupted => cases right; exact joined rfl
  | retained found lies => cases right with | retained found' lies' => exact joined (by rw [← lies, ← lies', Option.some.inj (found.symm.trans found')])
  | touched found lies => cases right with | touched found' lies' => exact joined (by rw [← lies, ← lies', Option.some.inj (found.symm.trans found')])
  | body => cases right; rfl

/-- What a completion touches of what it closes is nothing a unit that issued nothing owns. -/
theorem closed_unowned {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {id : OccurrenceId} {x : ScopeOccurrenceId}
    (works : Ending s effect id x) {w : UnitKey} (untabled : Untabled w s) {c : Cell} (closed : Closed s id x c) : ¬ Owns w c := by
  intro owned
  have there := works.within
  cases closed with
  | owners => cases owned with | owners own => obtain ⟨_, found⟩ := works.stands; exact record_untabled formed untabled found own
  | scope => cases owned with | scope own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | binding => cases owned with | binding _ own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | bound => cases owned with | bound own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | interrupted => cases owned with | interrupted own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | retained found _ => cases owned with | retained own => exact retained_untabled formed untabled found own
  | touched found _ => cases owned with | touchedRecord own => exact retained_untabled formed untabled found own
  | body => cases owned with | body own => obtain ⟨_, found⟩ := works.stands; exact record_untabled formed untabled found own

/-- What lies around a scope occurrence is it or lies around its parent. -/
theorem above_or_eq {x y base : ScopeOccurrenceId} (above : Above x base) (parent : x.parent? = some y) : Above y base ∨ base = x := by
  obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
  unfold Above at above ⊢
  rw [same] at above
  rcases List.suffix_cons_iff.mp above with whole | rest
  · exact .inr (by rw [← ScopeOccurrenceId.ofSegments_eta base, whole, ← same, ScopeOccurrenceId.ofSegments_eta])
  · exact .inl rest

/-- What a removal clears of a closed scope occurrence lies in one around its owner, or the removal is of that scope occurrence's own work. -/
theorem clears_closed {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {id : OccurrenceId} {x base : ScopeOccurrenceId}
    (works : Ending s effect id x) {c : Cell} (clears : Clears base s c) (closed : Closed s id x c) : Above id.scope base ∨ base = x := by
  have parent := works.parent formed
  cases closed with
  | owners => cases clears with | owners inside found named => exact .inl <| parent_above inside (owned_parent formed found named)
  | scope => cases clears with | scope inside _ => exact .inl <| parent_above inside parent
  | binding => cases clears with | binding _ inside _ => exact .inl <| parent_above inside parent
  | bound => cases clears with | bound inside _ => exact .inl <| parent_above inside parent
  | interrupted => cases clears with | interrupted inside _ => exact .inl <| parent_above inside parent
  | retained found lies => cases clears with | retained inside found' => rw [← Option.some.inj (found.symm.trans found'), lies] at inside; exact .inl <| parent_above inside parent
  | touched => cases clears
  | body only =>
    cases clears with
    | body inside found =>
      have lies := only _ found
      subst lies
      rcases above_or_eq (above_of inside) parent with above | same
      · exact .inl above
      · exact .inr same

/-- **A removal clears nothing of what a unit completes**: it would lie around the completing occurrence, or remove work in the closed
scope occurrence, where its own work would then lie. -/
theorem closing_kept {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {u : UnitKey} {own other : Effect} {F : Footprint} {id : OccurrenceId}
    {x base : ScopeOccurrenceId} (works : Ending s own id x) (vacated : ∀ place, other.places place → ¬ Above place.scope x) (rooted : RootedRemoval program s other)
    (beside : (∃ base, Reaches program s other base) → Beside names program u s other own F) (withdraws : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (reaches : Reaches program s other base) {c : Cell} (clears : Clears base s c) (closed : Closed s id x c) : False := by
  obtain ⟨place, places, same⟩ := works.placed
  rcases clears_closed formed works clears closed with above | rfl
  · exact beside_clear (beside ⟨_, reaches⟩) withdraws reaches places (same ▸ above)
  · obtain ⟨root, roots, reaches', above⟩ := rooted _ reaches
    rcases above_or_eq above (works.parent formed) with outer | whole
    · exact beside_clear (beside ⟨_, reaches⟩) withdraws reaches' places (same ▸ outer)
    · exact vacated _ roots (whole ▸ List.suffix_refl _)

/-! ### An instance is counted -/

theorem Counting.stands {names : ElementId → String → Prop} {program : Program} {s : State} {effect : Effect} {body : OccurrenceId} {x : ScopeOccurrenceId}
    (works : Counting names program s effect body x) : x ∈ s.scopeMap := by
  obtain ⟨_, found, _⟩ := works.bare
  exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)

/-- The body owns the scope occurrence its instances run below. -/
theorem Counting.owned {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {body : OccurrenceId} {x : ScopeOccurrenceId}
    (works : Counting names program s effect body x) : ∃ (y : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[y]? = some entry ∧ entry.occurrence = some body := by
  obtain ⟨record, found, _⟩ := works.within
  obtain ⟨inside, owned⟩ := formed.covered.bodies _ _ found
  obtain ⟨entry, stood⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct inside))
  exact ⟨_, entry, stood, (owned entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, stood⟩) (formed.distinct.scopesKeyed _ _ stood)).2⟩

theorem counted_unowned {names : ElementId → String → Prop} {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {body : OccurrenceId} {x : ScopeOccurrenceId}
    (works : Counting names program s effect body x) {w : UnitKey} (untabled : Untabled w s) {c : Cell} (counted : Counted s body x c) : ¬ Owns w c := by
  intro owned
  have there := works.stands
  obtain ⟨record, found, _⟩ := works.within
  cases counted with
  | scope => cases owned with | scope own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | binding => cases owned with | binding _ own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | bound => cases owned with | bound own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | calls => cases owned with | calls own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | seat => cases owned with | seat own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | interrupted => cases owned with | interrupted own => exact above_untabled formed untabled there (List.suffix_refl _) own
  | scopeOrdinal | occurrenceOrdinal => cases owned
  | retained found _ => cases owned with | retained own => exact retained_untabled formed untabled found own
  | touched found _ => cases owned with | touchedRecord own => exact retained_untabled formed untabled found own
  | body => cases owned with | body own => exact body_untabled formed untabled found own
  | touchedBody => cases owned with | touchedBody own => exact body_untabled formed untabled found own

/-- What a removal clears of an instance lies in a scope occurrence around it. -/
theorem clears_counted {names : ElementId → String → Prop} {program : Program} {s : State} {effect : Effect} {body : OccurrenceId} {x base : ScopeOccurrenceId}
    (works : Counting names program s effect body x) {c : Cell} (clears : Clears base s c) (counted : Counted s body x c) : Above x base := by
  obtain ⟨record, found, parent⟩ := works.within
  have around : ∀ {run : MultiInstanceRecord}, s.slots.multiInstanceMap[body]? = some run → State.atOrBelow base run.scope = true → Above x base := fun {run} there inside => by
    cases Option.some.inj (found.symm.trans there)
    obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
    refine List.IsSuffix.trans (above_of inside) ?_
    rw [same]; exact List.suffix_cons _ _
  cases counted with
  | scope => cases clears with | scope inside _ => exact above_of_below inside
  | binding => cases clears with | binding _ inside _ => exact above_of_below inside
  | bound => cases clears with | bound inside _ => exact above_of_below inside
  | interrupted => cases clears with | interrupted inside _ => exact above_of_below inside
  | calls => cases clears with | calls inside _ => exact above_of_below inside
  | scopeOrdinal same => cases clears with | scopeOrdinal inside _ => exact same ▸ above_of_below inside
  | occurrenceOrdinal same => cases clears with | occurrenceOrdinal inside _ => exact same ▸ above_of_below inside
  | retained at_ lies => cases clears with | retained inside there => cases Option.some.inj (at_.symm.trans there); exact lies ▸ above_of_below inside
  | touched => cases clears
  | body => cases clears with | body inside there => exact around there inside
  | touchedBody => cases clears
  | seat => cases clears with | seat inside there _ => exact around there inside

/-- Two units that count do not touch what one of them ends, nor does one that counts what another completes. -/
theorem counted_apart {names : ElementId → String → Prop} {program : Program} {s : State} {one two : Effect} {a b : OccurrenceId} {x y : ScopeOccurrenceId}
    (works : Counting names program s one a x) (works' : Counting names program s two b y) (claimed : ∀ id, ¬ (one.acts id ∧ two.acts id))
    (solo : ∀ place, two.places place → ¬ Above place.scope x) {c : Cell} (counted : Counted s a x c) (counted' : Counted s b y c) : False := by
  obtain ⟨place, places, same⟩ := works'.placed
  have joined : x ≠ y := fun equal => solo _ places (by rw [same, equal]; exact List.suffix_refl _)
  have bodies : a ≠ b := fun equal => claimed _ ⟨works.acts, equal ▸ works'.acts⟩
  cases counted with
  | scope => cases counted'; exact joined rfl
  | binding => cases counted'; exact joined rfl
  | bound => cases counted'; exact joined rfl
  | interrupted => cases counted'; exact joined rfl
  | calls => cases counted'; exact joined rfl
  | scopeOrdinal lies => cases counted' with | scopeOrdinal lies' => exact joined (lies.symm.trans lies')
  | occurrenceOrdinal lies => cases counted' with | occurrenceOrdinal lies' => exact joined (lies.symm.trans lies')
  | retained found lies => cases counted' with | retained found' lies' => exact joined (by rw [← lies, ← lies', Option.some.inj (found.symm.trans found')])
  | touched found lies => cases counted' with | touched found' lies' => exact joined (by rw [← lies, ← lies', Option.some.inj (found.symm.trans found')])
  | body => cases counted'; exact bodies rfl
  | touchedBody => cases counted'; exact bodies rfl
  | seat => cases counted'; exact bodies rfl

theorem counted_open {names : ElementId → String → Prop} {program : Program} {s : State} {one two : Effect} {a id : OccurrenceId} {x y : ScopeOccurrenceId}
    (works : Counting names program s one a x) (ends : Ending s two id y) (claimed : ∀ id, ¬ (one.acts id ∧ two.acts id)) {c : Cell} (counted : Counted s a x c) (closed : Closed s id y c) : False := by
  obtain ⟨_, found, bare⟩ := works.bare
  obtain ⟨_, found', owned⟩ := ends.owned
  have joined : x ≠ y := fun equal => by subst equal; cases found.symm.trans found'; cases bare.symm.trans owned
  cases counted with
  | scope => cases closed; exact joined rfl
  | binding => cases closed; exact joined rfl
  | bound => cases closed; exact joined rfl
  | interrupted => cases closed; exact joined rfl
  | calls | scopeOrdinal | occurrenceOrdinal | touchedBody | seat => cases closed
  | retained found lies => cases closed with | retained found' lies' => exact joined (by rw [← lies, ← lies', Option.some.inj (found.symm.trans found')])
  | touched found lies => cases closed with | touched found' lies' => exact joined (by rw [← lies, ← lies', Option.some.inj (found.symm.trans found')])
  | body => cases closed; exact claimed _ ⟨works.acts, ends.acts⟩

/-- A cell of what a unit completes is none an effect apart from its own reads. -/
theorem closing_unread {program : Program} {s : State} (formed : WellFormed program s) {u v : UnitKey} (untabled : Untabled v s) {own other : Effect} {names : ElementId → String → Prop} {F : Footprint}
    {id : OccurrenceId} {x : ScopeOccurrenceId} (works : Closing names program s own id x) {c : Cell} (closed : Closed s id x c) (vacated : ∀ place, other.places place → ¬ Above place.scope x)
    (rooted : RootedRemoval program s other)
    (beside : (∃ base, Reaches program s other base) → Beside names program u s other own F) (withdraws : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (handling : ∀ used, other.uses used → ¬ Clash used own) (handling' : ∀ used, own.uses used → ¬ Clash used other) (footprint : ∀ cell, ¬ (other.writes cell ∧ own.reads cell))
    (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id)) (read : Read names program v s other c) : False := by
  cases read with
  | own owned => exact closed_unowned formed works.toEnding untabled closed owned
  | clock => cases closed
  | handledError => cases closed
  | placed places _ placed => cases closed <;> first | exact vacated _ places (placed_above formed placed) | cases placed
  | binding places _ above _ => cases closed; exact vacated _ places above
  | rewritten places _ above _ => cases closed; exact vacated _ places above
  | solely sole at_ =>
    obtain ⟨_, rfl⟩ := at_
    obtain ⟨place, places, same⟩ := sole.placed
    cases closed; exact vacated _ places (same ▸ List.suffix_refl _)
  | unheld => cases closed
  | tended => cases closed
  | scanned => cases closed
  | wakened => cases closed
  | releasing => cases closed
  | @woken item _ wakes around =>
    have hosted : Hosts s item x → item.attachedTo.getD item.id.occurrence = id := fun hosts => by
      obtain ⟨_, found, named⟩ := hosts.owned
      obtain ⟨_, found', named'⟩ := works.owned
      cases Option.some.inj (found.symm.trans found')
      exact Option.some.inj (named.symm.trans named')
    have hung := fun at_ => (works.hung _ wakes.stands at_).unwoken handling footprint wakes
    cases closed with
    | owners => generalize same : Cell.owners id = c at around; cases around <;> cases same; exact hung rfl
    | scope => cases around with | scope _ _ lies => exact lies.elim (fun above => works.ends.unwoken footprint vacated above wakes) fun hosts => hung (hosted hosts)
    | binding => cases around with | binding _ _ lies _ => exact lies.elim (fun above => works.ends.unwoken footprint vacated above wakes) fun hosts => hung (hosted hosts)
    | _ => cases around
  | acted acting acted => cases closed <;> cases acted <;> exact claimed _ ⟨works.acts, acting.acts⟩
  | unhosting ends hosts =>
    cases hosts <;> cases closed
    rcases ends.known with ⟨acts, _⟩ | ⟨_, _, found, at_⟩
    · exact claimed _ ⟨works.acts, acts⟩
    · have keyed := formed.distinct.items _ _ found
      exact (works.hung _ (keyed ▸ found) (by rw [at_]; rfl)).apart handling handling' claimed (ends.takes _ _ found at_)
  | known _ at_ => subst at_; cases closed
  | released _ _ at_ => subst at_; cases closed
  | instanceId => cases closed
  | gone _ at_ => subst at_; cases closed
  | held takes held =>
    generalize same : c = c' at held
    obtain ⟨_, found, named⟩ := works.owned
    cases closed <;> cases held <;> cases same <;> exact takes.unowning _ _ found named
  | removing reaches _ _ _ _ clears =>
    exact closing_kept formed works.toEnding vacated rooted beside withdraws reaches clears closed
  | transients => cases closed
  | completionBase => cases closed
  | named places _ above _ named =>
    cases closed with
    | scope => exact vacated _ places ((named_above formed named).trans above)
    | binding => exact named_unbound named
    | interrupted => exact named_unmarked named
    | _ => simpa using named_shape named
  | marked places _ lies at_ =>
    subst at_
    cases closed
    exact vacated _ places (lies ▸ List.suffix_refl _)
  | ended _ _ _ _ is => cases is <;> cases closed
  | leaving works' _ closed' => exact claimed _ ⟨works.acts, works.toEnding.same works' closed closed' ▸ works'.acts⟩
  | closing works' closed' => exact claimed _ ⟨works.acts, works.toEnding.same works'.toEnding closed closed' ▸ works'.acts⟩
  | counting works' counted => exact counted_open works' works.toEnding (fun id both => claimed id ⟨both.2, both.1⟩) counted closed

/-- A cell of what a unit completes is none an effect apart from its own writes. -/
theorem closing_unwritten {program : Program} {s : State} (formed : WellFormed program s) {u v : UnitKey} (untabled : Untabled v s) {own other : Effect} {names : ElementId → String → Prop} {F : Footprint}
    {id : OccurrenceId} {x : ScopeOccurrenceId} (works : Ending s own id x) {c : Cell} (closed : Closed s id x c) (vacated : ∀ place, other.places place → ¬ Above place.scope x)
    (rooted : RootedRemoval program s other)
    (beside : (∃ base, Reaches program s other base) → Beside names program u s other own F) (withdraws : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id)) (wrote : Wrote names program v s other c) : False := by
  cases wrote with
  | own owned => exact closed_unowned formed works untabled closed owned
  | binding places _ above _ => cases closed; exact vacated _ places above
  | solely sole _ at_ =>
    obtain ⟨_, rfl⟩ := at_
    obtain ⟨place, places, same⟩ := sole.placed
    cases closed; exact vacated _ places (same ▸ List.suffix_refl _)
  | acted acting acted => cases closed <;> cases acted <;> exact claimed _ ⟨works.acts, acting.acts⟩
  | unhosted _ at_ => subst at_; cases closed
  | opened | stood | closed | rescanned | holding => cases closed
  | taken takes _ held =>
    generalize same : c = c' at held
    obtain ⟨_, found, named⟩ := works.owned
    cases closed <;> cases held <;> cases same <;> exact takes.unowning _ _ found named
  | removed reaches _ _ _ clears =>
    exact closing_kept formed works vacated rooted beside withdraws reaches clears closed
  | recorded _ at_ => subst at_; cases closed
  | gone _ at_ => subst at_; cases closed
  | marked _ places lies at_ => subst at_; cases closed; exact vacated _ places (lies ▸ List.suffix_refl _)
  | ended _ _ _ _ is => cases is <;> cases closed
  | closing works' closed' => exact claimed _ ⟨works.acts, works.same works'.toEnding closed closed' ▸ works'.acts⟩
  | counting works' counted => exact counted_open works' works (fun id both => claimed id ⟨both.2, both.1⟩) counted closed

/-- A cell of an instance the unit counts is none an effect apart from its own reads. -/
theorem counting_unread {program : Program} {s : State} (formed : WellFormed program s) {u v : UnitKey} (untabled : Untabled v s) {own other : Effect} {names : ElementId → String → Prop} {F : Footprint}
    {body : OccurrenceId} {x : ScopeOccurrenceId} (works : Counting names program s own body x) {c : Cell} (counted : Counted s body x c) (solo : ∀ place, other.places place → ¬ Above place.scope x)
    (beside : (∃ base, Reaches program s other base) → Beside names program u s other own F) (withdraws : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (footprint : ∀ cell, ¬ (other.writes cell ∧ own.reads cell))
    (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id)) (read : Read names program v s other c) : False := by
  obtain ⟨home, homes, lies⟩ := works.placed
  cases read with
  | own owned => exact counted_unowned formed works untabled counted owned
  | clock => cases counted
  | handledError => cases counted
  | placed places _ placed =>
    cases counted <;> first
      | exact solo _ places (placed_above formed placed)
      | (cases placed; done)
      | (cases placed with | calls above => exact solo _ places above)
  | binding places _ above _ => cases counted; exact solo _ places above
  | rewritten places _ above _ => cases counted; exact solo _ places above
  | solely sole at_ =>
    obtain ⟨_, rfl⟩ := at_
    obtain ⟨place, places, same⟩ := sole.placed
    cases counted; exact solo _ places (same ▸ List.suffix_refl _)
  | unheld => cases counted
  | tended => cases counted
  | scanned => cases counted
  | wakened => cases counted
  | releasing => cases counted
  | @woken item _ wakes around =>
    have hosted : ¬ Hosts s item x := fun hosts => by
      obtain ⟨_, found, named⟩ := hosts.owned
      obtain ⟨_, found', bare⟩ := works.bare
      cases found.symm.trans found'; cases bare.symm.trans named
    cases counted with
    | scope => cases around with | scope _ _ lies => exact lies.elim (fun above => works.ends.unwoken footprint solo above wakes) hosted
    | binding => cases around with | binding _ _ lies _ => exact lies.elim (fun above => works.ends.unwoken footprint solo above wakes) hosted
    | _ => cases around
  | acted acting acted => cases counted <;> cases acted <;> exact claimed _ ⟨works.acts, acting.acts⟩
  | unhosting _ hosts => cases hosts <;> cases counted
  | known _ at_ => subst at_; cases counted
  | released _ _ at_ => subst at_; cases counted
  | instanceId => cases counted
  | gone _ at_ => subst at_; cases counted
  | held takes held =>
    obtain ⟨_, _, found, named⟩ := works.owned formed
    generalize same : c = c' at held
    cases counted <;> cases held <;> cases same
    exact takes.unowning _ _ found named
  | removing reaches _ _ _ _ clears => exact beside_clear (beside ⟨_, reaches⟩) withdraws reaches homes (lies ▸ clears_counted works clears counted)
  | transients => cases counted
  | completionBase => cases counted
  | named places _ above _ named =>
    cases counted with
    | scope => exact solo _ places ((named_above formed named).trans above)
    | binding => exact named_unbound named
    | interrupted => exact named_unmarked named
    | seat =>
      rcases named with chain | same | ⟨_, same⟩ | ⟨_, _, _, _, same | ⟨_, _, chain⟩⟩ | ⟨_, _, same⟩ | ⟨_, _, _, _, _, _, same | same | ⟨_, _, chain⟩⟩ <;>
        first | (cases chain; done) | (cases same <;> first | done | exact solo _ places above)
    | _ => simpa using named_shape named
  | marked places _ lies at_ =>
    subst at_
    cases counted
    exact solo _ places (lies ▸ List.suffix_refl _)
  | ended _ _ _ _ is => cases is <;> cases counted
  | leaving works' _ closed => exact counted_open works works' claimed counted closed
  | closing works' closed => exact counted_open works works'.toEnding claimed counted closed
  | counting works' counted' => exact counted_apart works works' claimed solo counted counted'

/-- A cell of an instance the unit counts is none an effect apart from its own writes. -/
theorem counting_unwritten {program : Program} {s : State} (formed : WellFormed program s) {u v : UnitKey} (untabled : Untabled v s) {own other : Effect} {names : ElementId → String → Prop} {F : Footprint}
    {body : OccurrenceId} {x : ScopeOccurrenceId} (works : Counting names program s own body x) {c : Cell} (counted : Counted s body x c) (solo : ∀ place, other.places place → ¬ Above place.scope x)
    (beside : (∃ base, Reaches program s other base) → Beside names program u s other own F) (withdraws : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id)) (wrote : Wrote names program v s other c) : False := by
  obtain ⟨home, homes, lies⟩ := works.placed
  cases wrote with
  | own owned => exact counted_unowned formed works untabled counted owned
  | binding places _ above _ => cases counted; exact solo _ places above
  | solely sole _ at_ =>
    obtain ⟨_, rfl⟩ := at_
    obtain ⟨place, places, same⟩ := sole.placed
    cases counted; exact solo _ places (same ▸ List.suffix_refl _)
  | acted acting acted => cases counted <;> cases acted <;> exact claimed _ ⟨works.acts, acting.acts⟩
  | unhosted _ at_ => subst at_; cases counted
  | opened | stood | closed | rescanned | holding => cases counted
  | taken takes _ held =>
    obtain ⟨_, _, found, named⟩ := works.owned formed
    generalize same : c = c' at held
    cases counted <;> cases held <;> cases same
    exact takes.unowning _ _ found named
  | removed reaches _ _ _ clears => exact beside_clear (beside ⟨_, reaches⟩) withdraws reaches homes (lies ▸ clears_counted works clears counted)
  | recorded _ at_ => subst at_; cases counted
  | gone _ at_ => subst at_; cases counted
  | marked _ places lies at_ => subst at_; cases counted; exact solo _ places (lies ▸ List.suffix_refl _)
  | ended _ _ _ _ is => cases is <;> cases counted
  | closing works' closed => exact counted_open works works'.toEnding claimed counted closed
  | counting works' counted' => exact counted_apart works works' claimed solo counted counted'

/-- A cell one unit writes is none an effect apart from its own reads. -/
theorem wrote_unread {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {u v : UnitKey}
    (unrelated : Unrelated u v) (freshU : s.transitions.contains u = false ∧ u ≠ .ofRoot .seed)
    (freshV : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {own other : Effect} {names : ElementId → String → Prop} {F G : Footprint}
    (footprint : ∀ cell, ¬ (own.writes cell ∧ other.reads cell)) (footprint' : ∀ cell, ¬ (other.writes cell ∧ own.reads cell))
    (handling : ∀ used, other.uses used → ¬ Clash used own) (handling' : ∀ used, own.uses used → ¬ Clash used other)
    (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place))
    (withdraws' : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (besideV : (∃ base, Reaches program s own base) → Beside names program v s own other G) (besideU : (∃ base, Reaches program s other base) → Beside names program u s other own F)
    (called : (∃ base, Reaches program s own base) → (∃ base, Reaches program s other base) → CalledOnce s)
    (doubly : ∀ cell, ¬ (own.writes cell ∧ other.writes cell))
    (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id)) (solo : ∀ x (place : Place), own.sole x → other.places place → ¬ Above place.scope x)
    (solo' : ∀ x (place : Place), other.sole x → own.places place → ¬ Above place.scope x)
    (vacated : ∀ id x, Vacates names program u s own id x → ∀ place, other.places place → ¬ Above place.scope x)
    (vacated' : ∀ id x, Vacates names program v s other id x → ∀ place, own.places place → ¬ Above place.scope x)
    (rootedU : RootedRemoval program s own) (rootedV : RootedRemoval program s other)
    {c : Cell} (shared : c ≠ .running) (reads : G.reads c) (wrote : Wrote names program u s own c) (read : Read names program v s other c) : False := by
  have newU := untabled_of formed idle freshU.1 freshU.2
  have newV := untabled_of formed idle freshV.1 freshV.2
  have shutA := fun id x (works : Closing names program s own id x) (closed : Closed s id x c) =>
    closing_unread formed newV works closed (vacated _ _ (.inl works)) rootedV besideU withdraws' handling handling' footprint' claimed read
  have shutB := fun id x (works : Vacates names program v s other id x) (closed : Closed s id x c) =>
    closing_unwritten formed newU works.ending closed (vacated' _ _ works) rootedU besideV withdraws (fun id both => claimed id ⟨both.2, both.1⟩) wrote
  have countA := fun id x (works : Counting names program s own id x) (counted : Counted s id x c) =>
    counting_unread formed newV works counted (solo x · works.sole) besideU withdraws' footprint' claimed read
  have countB := fun id x (works : Counting names program s other id x) (counted : Counted s id x c) =>
    counting_unwritten formed newU works counted (solo' x · works.sole) besideV withdraws (fun id both => claimed id ⟨both.2, both.1⟩) wrote
  cases wrote with
  | closing works closed => exact shutA _ _ works closed
  | counting works counted => exact countA _ _ works counted
  | own owned =>
    cases read with
    | unheld => cases owned
    | tended => cases owned
    | gone ended at_ => subst at_; exact around_unowned (names := names) formed ended.stands newU .item owned
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting ends hosts => exact ends.unowned formed newU hosts owned
    | solely works at_ => obtain ⟨_, rfl⟩ := at_; exact above_unowned formed newU works.stands (List.suffix_refl _) (.inr (.inl ⟨_, rfl⟩)) owned
    | acted acting acted => exact acted_unowned formed (acting.alone formed newV) newU acted owned
    | own owned' => exact shared (owns_apart unrelated owned owned')
    | clock => cases owned
    | handledError => cases owned
    | placed _ stands placed => exact placed_unowned formed newU stands placed owned
    | binding _ stands above _ => exact above_unowned formed newU stands above (.inr (.inl ⟨_, rfl⟩)) owned
    | rewritten _ stands above _ => exact above_unowned formed newU stands above (.inr (.inl ⟨_, rfl⟩)) owned
    | scanned => cases owned
    | held takes held => exact held_unowned formed takes newU held owned
    | wakened => cases owned
    | woken wakes around => exact around_unowned formed wakes.stands newU around owned
    | instanceId => cases owned
    | removing reaches _ _ _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      refine clears_unowned formed idle freshU clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws' reaches places
    | releasing => cases owned
    | known knows at_ =>
      subst at_
      obtain ⟨_, stands⟩ := knows.stands
      cases owned with | record own => exact record_untabled formed newU stands own
    | released stands _ at_ =>
      subst at_
      cases owned with | record own => rw [unissued_held formed newU own] at stands; cases stands
    | transients => cases owned
    | completionBase => cases owned
    | named _ stands above _ named => exact named_unowned formed newU (around_stands formed stands above) named owned
    | marked _ stands _ at_ => subst at_; cases owned with | interrupted own => exact above_untabled formed newU stands (List.suffix_refl _) own
    | ended _ _ _ _ is => cases is <;> cases owned
  | binding places' stands above writes =>
    cases read with
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases at_
    | solely works at_ => obtain ⟨_, same⟩ := at_; cases same; exact solo' _ _ works.sole places' above
    | acted _ acted => cases acted
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | own owned' => exact above_unowned formed newV stands above (.inr (.inl ⟨_, rfl⟩)) owned'
    | placed _ _ placed => cases placed
    | binding _ _ _ reads => exact footprint _ ⟨writes, reads⟩
    | rewritten _ _ _ reads => exact doubly _ ⟨writes, reads⟩
    | held _ held => cases held
    | woken wakes around => cases around with | binding _ _ _ named => exact footprint _ ⟨writes, wakes.reads _ named _⟩
    | removing reaches ends _ _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      rcases beside.named _ _ (cleared_stands clears) (.inr writes) with ⟨place, places, lies⟩ | ⟨item, wakes, around⟩
      case inr => exact ends_woken ends wakes (clears_around formed wakes.stands clears around) footprint (beside_clear beside withdraws' reaches)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws' reaches places (lies.elim (fun above => (above_of_below inside).trans above) (parent_above inside))
    | named _ _ _ _ named => exact named_unbound named
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | opened anchored addressed opens minds hit =>
    obtain ⟨id, hangs, opens⟩ := opens
    cases read with
    | tended own => exact anchored.elim (fun other => unrelated.1 (Of.apart other (own _ hit))) fun acting => record_untabled formed newV acting.stands.choose_spec (own _ hit)
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases at_
    | solely works at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | own owned' => cases owned'
    | placed _ _ placed => cases placed
    | scanned _ covers =>
      obtain ⟨used, uses, thing, unnamed⟩ := covers _ (.inl rfl) _ hit addressed id hangs
      exact handling used uses (.inl (.inr ⟨unnamed, .inl (thing ▸ opens)⟩))
    | wakened meets _ =>
      obtain ⟨-, name, scope, reads, writes⟩ := meets _ hit
      exact footprint' _ ⟨writes, minds name reads scope⟩
    | woken _ around => cases around
    | held takes held => exact anchored_untaken formed newU anchored takes (held_scan held hit)
    | removing _ _ keyed => exact keyed trivial
    | named _ _ _ _ named => exact named_unscanned named
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | stood anchored job hit =>
    cases read with
    | tended own => exact unrelated.1 (Of.apart anchored (own _ hit))
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases at_
    | solely works at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | own owned' => cases owned'
    | placed _ _ placed => cases placed
    | scanned plain _ => rw [(plain _ hit).2.1] at job; cases job
    | wakened meets _ => rw [(meets _ hit).1] at job; cases job
    | woken _ around => cases around
    | held takes held => exact record_untabled formed newU takes.record (held_scan held hit ▸ anchored)
    | removing _ _ keyed => exact keyed trivial
    | named _ _ _ _ named => exact named_unscanned named
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | taken takes keyed held =>
    cases read with
    | unheld => cases held
    | tended => exact keyed trivial
    | gone ended at_ =>
      subst at_
      obtain rfl := ended.same takes.stands (held_item held)
      exact takes.spends.apart handling handling' claimed ended.spends
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting ends hosts =>
      obtain ⟨_, one, two⟩ := ends.unheld takes hosts held
      exact one.apart handling handling' claimed two
    | solely works at_ => obtain ⟨_, rfl⟩ := at_; cases held
    | acted acting acted => exact acted_unheld (acting.alone formed newV) takes acted held
    | own owned' => exact held_unowned formed takes newV held owned'
    | clock => cases held
    | handledError => cases held
    | placed _ _ placed => exact held_unplaced takes held placed
    | binding => cases held
    | rewritten => cases held
    | scanned => exact keyed trivial
    | held takes' held' => exact held_apart formed handling handling' claimed takes takes' held held'
    | wakened => exact keyed trivial
    | woken wakes around =>
      exact (held_around takes wakes held around).unwoken handling footprint' wakes
    | instanceId => cases held
    | removing reaches _ _ _ _ clears =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_held formed takes clears held)
    | releasing => exact keyed trivial
    | known knows at_ =>
      subst at_
      generalize same : Cell.record _ = c at held
      cases held <;> first | exact Cell.noConfusion same | exact (knows.quiet _ _ takes.stands (Cell.record.inj same).symm).apart handling' handling (fun id both => claimed id ⟨both.2, both.1⟩) takes.spends
    | released _ releases at_ =>
      subst at_
      generalize same : Cell.record _ = c at held
      cases held <;> first | exact Cell.noConfusion same | exact releases.free _ _ takes.stands (Cell.record.inj same).symm
    | transients => cases held
    | completionBase => cases held
    | named _ _ _ _ named => exact named_unheld takes named held
    | marked _ _ _ at_ => subst at_; cases held
    | ended _ _ _ _ is => cases is <;> cases held
  | closed takes hit =>
    cases read with
    | tended own => exact waited_untabled formed newV takes.stands (own _ hit)
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases at_
    | solely works at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | own owned' => cases owned'
    | placed _ _ placed => cases placed
    | wakened _ each =>
      rcases each _ _ takes.stands hit with wakes | ended | ⟨base, reaches, _, above⟩
      · exact takes.spends.unwoken handling footprint' wakes
      · exact takes.spends.apart handling handling' claimed ended.spends
      · obtain ⟨place, places, same⟩ := takes.placed
        exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ above)
    | woken _ around => cases around
    | scanned plain covers =>
      cases takes.spends with
      | takes hangs taken =>
        obtain ⟨used, uses, thing, _⟩ := covers _ (.inr rfl) _ hit takes.addressed _ hangs
        exact handling used uses (.inl (.inl ⟨_, taken, thing.symm, .inl rfl⟩))
      | ends hangs ends _ _ =>
        obtain ⟨used, uses, thing, unnamed⟩ := covers _ (.inr rfl) _ hit takes.addressed _ hangs
        exact handling used uses (.inl (.inr ⟨unnamed, .inr (thing ▸ ends)⟩))
      | resumes hangs fired _ =>
        obtain ⟨used, uses, thing, _⟩ := covers _ (.inr rfl) _ hit takes.addressed _ hangs
        exact handling used uses (.inr (thing ▸ fired))
      | hung _ timed _ _ _ => rw [(plain _ hit).2.1, (plain _ hit).2.2] at timed; simp at timed
    | held takes' held =>
      have one := takes'.alone _ _ takes.stands (held_scan held hit)
      obtain rfl := Option.some.inj (takes.stands.symm.trans (one ▸ takes'.stands))
      exact takes.spends.apart handling handling' claimed takes'.spends
    | removing _ _ keyed => exact keyed trivial
    | named _ _ _ _ named => exact named_unscanned named
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | gone ended at_ =>
    subst at_
    cases read with
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ hosts => cases hosts
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | solely _ at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | own owned' => exact around_unowned (names := names) formed ended.stands newV .item owned'
    | placed _ _ placed => cases placed
    | held takes held =>
      obtain rfl := ended.same takes.stands (held_item held)
      exact ended.spends.apart handling handling' claimed takes.spends
    | gone ended' at_ =>
      obtain rfl := ended.same ended'.stands (Cell.item.inj at_)
      exact ended.spends.apart handling handling' claimed ended'.spends
    | woken wakes around =>
      obtain rfl := ended.same wakes.stands (around_item around)
      exact ended.spends.unwoken handling footprint' wakes
    | removing reaches _ _ _ _ clears =>
      obtain ⟨place, places, same⟩ := ended.placed
      cases clears with | item within _ => exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ above_of within)
    | named _ _ _ _ named => exact named_unitem named
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | removed reaches ends idled reported clears =>
    have beside := besideV ⟨_, reaches⟩
    cases read with
    | unheld none => cases clears with | holder at_ _ => rw [none] at at_; simp at at_
    | tended own => cases clears with | itemsWhere _ found hit => exact waited_untabled formed newV found (own _ hit)
    | gone ended at_ =>
      subst at_
      obtain ⟨place, places, same⟩ := ended.placed
      cases clears with | item within _ => exact beside_clear beside withdraws reaches places (same ▸ above_of within)
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting ends_ hosts =>
      obtain ⟨place, places, same⟩ := ends_.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_unhosted formed clears hosts)
    | solely works at_ =>
      obtain ⟨_, rfl⟩ := at_
      obtain ⟨place, places, same⟩ := works.placed
      cases clears with | binding _ inside _ => exact beside_clear beside withdraws reaches places (same ▸ above_of_below inside)
    | acted acting acted =>
      obtain ⟨place, places, same⟩ := acting.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_acted formed (acting.alone formed newV) clears acted)
    | own owned =>
      refine clears_unowned formed idle freshV clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws reaches places
    | releasing _ each =>
      cases clears with
      | heldWhere within found hit =>
        rcases each _ _ found hit with releases | ⟨base, reaches', _, above⟩
        · obtain ⟨place, places, same⟩ := releases.placed
          exact beside_clear beside withdraws reaches places (same ▸ above_of within)
        · exact removals_apart (besideU ⟨_, reaches'⟩) beside withdraws withdraws' reaches reaches' (above_of within) above
    | known knows at_ =>
      subst at_
      cases clears with
      | record within _ =>
        obtain ⟨place, places, same⟩ := knows.placed
        exact beside_clear beside withdraws reaches places (same ▸ above_of within)
    | released _ releases at_ =>
      subst at_
      cases clears with
      | record within _ =>
        obtain ⟨place, places, same⟩ := releases.placed
        exact beside_clear beside withdraws reaches places (same ▸ above_of within)
    | clock => cases clears
    | handledError => cases clears
    | placed places _ placed => exact beside_clear beside withdraws reaches places (clears_unplaced formed clears placed)
    | binding _ _ _ _ =>
      rcases beside.named _ _ (cleared_stands clears) (.inl reads) with ⟨place, places, lies⟩ | ⟨item, wakes, around⟩
      case inr => exact ends_woken ends wakes (clears_around formed wakes.stands clears around) footprint' (beside_clear beside withdraws reaches)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws reaches places (lies.elim (fun above => (above_of_below inside).trans above) (parent_above inside))
    | rewritten _ _ _ _ =>
      rcases beside.named _ _ (cleared_stands clears) (.inl reads) with ⟨place, places, lies⟩ | ⟨item, wakes, around⟩
      case inr => exact ends_woken ends wakes (clears_around formed wakes.stands clears around) footprint' (beside_clear beside withdraws reaches)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws reaches places (lies.elim (fun above => (above_of_below inside).trans above) (parent_above inside))
    | wakened _ each =>
      cases clears with
      | itemsWhere within found hit =>
        rcases each _ _ found hit with wakes | ended | ⟨base, reaches', _, above⟩
        · exact ends_woken ends wakes (by rw [formed.distinct.items _ _ found]; exact above_of within) footprint' (beside_clear beside withdraws reaches)
        · obtain ⟨place, places, same⟩ := ended.placed
          rw [formed.distinct.items _ _ found] at same
          exact beside_clear beside withdraws reaches places (same ▸ above_of within)
        · exact removals_apart (besideU ⟨_, reaches'⟩) beside withdraws withdraws' reaches reaches' (above_of within) above
    | woken wakes around =>
      exact ends_woken ends wakes (clears_around formed wakes.stands clears around) footprint' (beside_clear beside withdraws reaches)
    | instanceId => cases clears
    | scanned =>
      cases clears with
      | itemsWhere within found hit =>
        rcases beside.seen _ _ _ reads found hit with ⟨place, places, same⟩ | wakes
        case inr =>
          exact ends_woken ends wakes (by rw [formed.distinct.items _ _ found]; exact above_of within) footprint' (beside_clear beside withdraws reaches)
        exact beside_clear beside withdraws reaches places (same ▸ above_of within)
    | held takes held =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_held formed takes clears held)
    | removing reaches' _ keyed _ _ clears' =>
      exact clears_apart formed (called ⟨_, reaches⟩ ⟨_, reaches'⟩) (removals_apart (besideU ⟨_, reaches'⟩) beside withdraws withdraws' reaches reaches') shared idled reported keyed clears clears'
    | transients => cases clears
    | completionBase => cases clears
    | named places stands above free named => exact beside_clear beside withdraws reaches places ((clears_unnamed formed (around_stands formed stands above) free clears named).trans above)
    | marked places _ lies at_ =>
      subst at_
      cases clears with
      | interrupted inside _ => exact beside_clear beside withdraws reaches places (lies ▸ above_of_below inside)
    | ended _ _ _ _ is => cases is <;> cases clears
  | marked reaches _ _ at_ =>
    subst at_
    cases read with
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases at_
    | solely works at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | own owned' => cases owned' with | interrupted own' => exact above_untabled formed newV (reached_stands reaches) (List.suffix_refl _) own'
    | placed _ _ placed => cases placed
    | woken _ around => cases around
    | held _ held => cases held
    | named _ _ _ _ named => exact named_unmarked named
    | marked places _ lies at_ =>
      cases at_
      exact beside_clear (besideV ⟨_, reaches⟩) withdraws reaches places (lies ▸ List.suffix_refl _)
    | removing reaches' _ _ _ _ clears =>
      cases clears with
      | interrupted inside _ => exact removals_apart (besideU ⟨_, reaches'⟩) (besideV ⟨_, reaches⟩) withdraws withdraws' reaches reaches' (List.suffix_refl _) (above_of_below inside)
    | ended _ _ _ _ is => cases is
  | ended removes all places stands is =>
    cases read with
    | unheld => cases is
    | tended => cases is
    | gone _ at_ => cases is <;> cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases is <;> cases at_
    | solely works at_ => obtain ⟨_, rfl⟩ := at_; cases is
    | acted _ acted => cases is <;> cases acted
    | releasing => cases is
    | known _ at_ => cases is <;> cases at_
    | released _ _ at_ => cases is <;> cases at_
    | own owned' => cases is <;> cases owned'
    | clock => cases is
    | handledError places' stands' => exact withdraws _ _ ⟨removes, places', all _ stands'⟩
    | placed _ _ placed => cases is <;> cases placed
    | binding => cases is
    | rewritten => cases is
    | scanned => cases is
    | held _ held => cases is <;> cases held
    | wakened => cases is
    | woken _ around => cases is <;> cases around
    | instanceId => cases is
    | removing _ _ _ _ _ clears => cases is <;> cases clears
    | transients => cases is
    | completionBase => cases is
    | named _ _ _ _ named => exact named_unended named is
    | marked _ _ _ at_ => cases is <;> cases at_
    | ended removes' all' _ _ _ => exact withdraws' _ _ ⟨removes', places, all' _ stands⟩
  | recorded wakes at_ =>
    subst at_
    cases read with
    | gone ended at_ =>
      obtain rfl := ended.same wakes.stands (Cell.item.inj at_).symm
      exact ended.spends.unwoken handling' footprint wakes
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases at_
    | solely works at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | own owned' => exact around_unowned (names := names) formed wakes.stands newV .item owned'
    | placed _ _ placed => cases placed
    | held takes held =>
      exact (held_around takes wakes held .item).unwoken handling' footprint wakes
    | woken wakes' around =>
      exact wakes.apart wakes' (around_item around) footprint footprint' solo
    | removing reaches ends _ _ _ clears =>
      exact ends_woken ends wakes (clears_around (names := names) formed wakes.stands clears .item) footprint (beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches)
    | named _ _ _ _ named => exact named_unitem named
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | rescanned wakes conditional hit =>
    cases read with
    | tended own => have own := own _ hit; exact waited_untabled formed newV wakes.stands own
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases at_
    | solely works at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | own owned' => cases owned'
    | placed _ _ placed => cases placed
    | scanned plain _ => rw [(plain _ hit).1] at conditional; cases conditional
    | wakened meets _ =>
      obtain ⟨-, name, scope, named, writes⟩ := meets _ hit
      exact footprint' _ ⟨writes, wakes.reads name named scope⟩
    | woken _ around => cases around
    | held takes held =>
      have within := held_scan held hit
      have ids := takes.alone _ _ wakes.stands within
      exact (held_around takes wakes .item (ids ▸ .item)).unwoken handling' footprint wakes
    | removing _ _ keyed => exact keyed trivial
    | named _ _ _ _ named => exact named_unscanned named
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | holding anchored minds hit =>
    cases read with
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases at_
    | solely works at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | own owned' => cases owned'
    | placed _ _ placed => cases placed
    | releasing meets _ =>
      obtain ⟨name, scope, awaits, writes⟩ := meets _ _ hit
      exact footprint' _ ⟨writes, minds name awaits scope⟩
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | woken _ around => cases around
    | held _ held => cases held
    | removing _ _ keyed => exact keyed trivial
    | named _ _ _ _ named => exact named_unheld_scan named
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | acted acting acted =>
    cases read with
    | unheld => cases acted
    | tended => cases acted
    | gone _ at_ => subst at_; cases acted
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting ends hosts => exact ends.unacted (fun both => claimed _ ⟨both.2, both.1⟩) (acting.alone formed newU) acting.acts hosts acted
    | solely works at_ => obtain ⟨_, rfl⟩ := at_; cases acted
    | own owned' => exact acted_unowned formed (acting.alone formed newU) newV acted owned'
    | clock | handledError | instanceId | transients | completionBase | binding | rewritten | scanned | wakened | releasing => cases acted
    | placed _ _ placed => exact acted_unplaced (acting.alone formed newU) acted placed
    | held takes held => exact acted_unheld (acting.alone formed newU) takes acted held
    | woken wakes around => exact acted_unwoken (acting.alone formed newU) wakes.stands acted around
    | known knows at_ =>
      subst at_
      cases acted
      exact claimed _ ⟨acting.acts, knows.acts⟩
    | released _ releases at_ =>
      subst at_
      cases acted
      obtain ⟨name, scope, awaits, writes⟩ := releases.written
      exact footprint' _ ⟨writes, acting.minds name awaits scope⟩
    | acted acting' acted' =>
      refine claimed _ ⟨acting.acts, ?_⟩
      cases acted <;> cases acted' <;> exact acting'.acts
    | removing reaches _ _ _ _ clears =>
      obtain ⟨place, places, same⟩ := acting.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_acted formed (acting.alone formed newU) clears acted)
    | named _ _ _ _ named => exact acted_unnamed (acting.alone formed newU) named acted
    | marked _ _ _ at_ => subst at_; cases acted
    | ended _ _ _ _ is => cases is <;> cases acted
  | solely works bare at_ =>
    obtain ⟨_, rfl⟩ := at_
    cases read with
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | unhosting _ at_ => cases at_
    | solely works' at_ =>
      obtain ⟨_, same⟩ := at_; cases same
      obtain ⟨place, places, same⟩ := works'.placed
      exact solo _ _ works.sole places (same ▸ List.suffix_refl _)
    | acted _ acted => cases acted
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | own owned' => exact above_unowned formed newV works.stands (List.suffix_refl _) (.inr (.inl ⟨_, rfl⟩)) owned'
    | placed _ _ placed => cases placed
    | binding places _ above _ => exact solo _ _ works.sole places above
    | rewritten places _ above _ => exact solo _ _ works.sole places above
    | held _ held => cases held
    | woken wakes around => cases around with | binding _ _ lies _ => exact bare.quiet formed newU wakes.stands (lies.imp id (·.parent))
    | removing reaches _ _ _ _ clears =>
      obtain ⟨place, places, same⟩ := works.placed
      cases clears with | binding _ inside _ => exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ above_of_below inside)
    | named _ _ _ _ named => exact named_unbound named
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | unhosted ends at_ =>
    subst at_
    cases read with
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ (.inl works) closed
    | counting works counted => exact countB _ _ works counted
    | leaving works rests closed => exact shutB _ _ (.inr ⟨rests, works⟩) closed
    | own owned' => exact ends.unowned formed newV .attached owned'
    | acted acting acted => exact ends.unacted (claimed _) (acting.alone formed newV) acting.acts .attached acted
    | unhosting ends' at_ => cases at_; exact ends.apart handling handling' claimed ends'
    | placed _ _ placed => cases placed
    | held takes held =>
      obtain ⟨_, one, two⟩ := ends.unheld takes .attached held
      exact two.apart handling handling' claimed one
    | woken _ around => cases around
    | removing reaches _ _ _ _ clears =>
      obtain ⟨place, places, same⟩ := ends.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_unhosted formed clears .attached)
    | named _ _ _ _ named => exact named_unhosted named
    | solely _ at_ => obtain ⟨_, same⟩ := at_; cases same
    | known _ at_ => cases at_
    | released _ _ at_ => cases at_
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is

/-- A keyed cell one unit writes is none an effect apart from its own writes. -/
theorem wrote_unwritten {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {u v : UnitKey}
    (unrelated : Unrelated u v) (freshU : s.transitions.contains u = false ∧ u ≠ .ofRoot .seed)
    (freshV : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {own other : Effect} {names : ElementId → String → Prop} {F G : Footprint}
    (footprint : ∀ cell, ¬ (own.writes cell ∧ other.writes cell)) (footprint' : ∀ cell, ¬ (other.writes cell ∧ own.reads cell))
    (footprintR : ∀ cell, ¬ (own.writes cell ∧ other.reads cell)) (handling : ∀ used, other.uses used → ¬ Clash used own) (handling' : ∀ used, own.uses used → ¬ Clash used other)
    (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place))
    (withdraws' : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (besideV : (∃ base, Reaches program s own base) → Beside names program v s own other G) (besideU : (∃ base, Reaches program s other base) → Beside names program u s other own F)
    (called : (∃ base, Reaches program s own base) → (∃ base, Reaches program s other base) → CalledOnce s)
    (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id)) (solo : ∀ x (place : Place), own.sole x → other.places place → ¬ Above place.scope x)
    (solo' : ∀ x (place : Place), other.sole x → own.places place → ¬ Above place.scope x)
    (vacated : ∀ id x, Vacates names program u s own id x → ∀ place, other.places place → ¬ Above place.scope x)
    (vacated' : ∀ id x, Vacates names program v s other id x → ∀ place, own.places place → ¬ Above place.scope x)
    (rootedU : RootedRemoval program s own) (rootedV : RootedRemoval program s other) {c : Cell} (shared : c ≠ .running) (keyed : ¬ c.Scan) (wrote : Wrote names program u s own c) (wrote' : Wrote names program v s other c) : False := by
  have newU := untabled_of formed idle freshU.1 freshU.2
  have newV := untabled_of formed idle freshV.1 freshV.2
  have shutA := fun id x (works : Closing names program s own id x) (closed : Closed s id x c) =>
    closing_unwritten formed newV works.toEnding closed (vacated _ _ (.inl works)) rootedV besideU withdraws' claimed wrote'
  have shutB := fun id x (works : Closing names program s other id x) (closed : Closed s id x c) =>
    closing_unwritten formed newU works.toEnding closed (vacated' _ _ (.inl works)) rootedU besideV withdraws (fun id both => claimed id ⟨both.2, both.1⟩) wrote
  have countA := fun id x (works : Counting names program s own id x) (counted : Counted s id x c) =>
    counting_unwritten formed newV works counted (solo x · works.sole) besideU withdraws' claimed wrote'
  have countB := fun id x (works : Counting names program s other id x) (counted : Counted s id x c) =>
    counting_unwritten formed newU works counted (solo' x · works.sole) besideV withdraws (fun id both => claimed id ⟨both.2, both.1⟩) wrote
  cases wrote with
  | closing works closed => exact shutA _ _ works closed
  | counting works counted => exact countA _ _ works counted
  | own owned =>
    cases wrote' with
    | gone ended at_ => subst at_; exact around_unowned (names := names) formed ended.stands newU .item owned
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted ends at_ => subst at_; exact ends.unowned formed newU .attached owned
    | solely works _ at_ => obtain ⟨_, rfl⟩ := at_; exact above_unowned formed newU works.stands (List.suffix_refl _) (.inr (.inl ⟨_, rfl⟩)) owned
    | acted acting acted => exact acted_unowned formed (acting.alone formed newV) newU acted owned
    | own owned' => exact shared (owns_apart unrelated owned owned')
    | binding _ stands above _ => exact above_unowned formed newU stands above (.inr (.inl ⟨_, rfl⟩)) owned
    | opened | stood | closed | rescanned | holding => cases owned
    | recorded wakes at_ => subst at_; exact around_unowned (names := names) formed wakes.stands newU .item owned
    | taken takes _ held => exact held_unowned formed takes newU held owned
    | removed reaches ends _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      refine clears_unowned formed idle freshU clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws' reaches places
    | marked reaches _ _ at_ => subst at_; cases owned with | interrupted own => exact above_untabled formed newU (reached_stands reaches) (List.suffix_refl _) own
    | ended _ _ _ _ is => cases is <;> cases owned
  | binding places' stands above writes =>
    cases wrote' with
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted _ at_ => cases at_
    | solely works _ at_ => obtain ⟨_, same⟩ := at_; cases same; exact solo' _ _ works.sole places' above
    | acted _ acted => cases acted
    | own owned' => exact above_unowned formed newV stands above (.inr (.inl ⟨_, rfl⟩)) owned'
    | binding _ _ _ writes' => exact footprint _ ⟨writes, writes'⟩
    | taken _ _ held => cases held
    | removed reaches ends _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      rcases beside.named _ _ (cleared_stands clears) (.inr writes) with ⟨place, places, lies⟩ | ⟨item, wakes, around⟩
      case inr => exact ends_woken ends wakes (clears_around formed wakes.stands clears around) footprintR (beside_clear beside withdraws' reaches)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws' reaches places (lies.elim (fun above => (above_of_below inside).trans above) (parent_above inside))
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | opened | stood | closed | rescanned | holding => exact keyed trivial
  | taken takes _ held =>
    cases wrote' with
    | gone ended at_ =>
      subst at_
      obtain rfl := ended.same takes.stands (held_item held)
      exact takes.spends.apart handling handling' claimed ended.spends
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted ends at_ =>
      subst at_
      obtain ⟨_, one, two⟩ := ends.unheld takes .attached held
      exact one.apart handling handling' claimed two
    | solely works _ at_ => obtain ⟨_, rfl⟩ := at_; cases held
    | acted acting acted => exact acted_unheld (acting.alone formed newV) takes acted held
    | own owned' => exact held_unowned formed takes newV held owned'
    | binding => cases held
    | opened | stood | closed | rescanned | holding => exact keyed trivial
    | taken takes' _ held' => exact held_apart formed handling handling' claimed takes takes' held held'
    | recorded wakes at_ =>
      subst at_
      exact (held_around takes wakes held .item).unwoken handling footprint' wakes
    | removed reaches ends _ _ clears =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_held formed takes clears held)
    | marked _ _ _ at_ => subst at_; cases held
    | ended _ _ _ _ is => cases is <;> cases held
  | gone ended at_ =>
    subst at_
    cases wrote' with
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted _ at_ => cases at_
    | solely _ _ at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | own owned' => exact around_unowned (names := names) formed ended.stands newV .item owned'
    | taken takes _ held =>
      obtain rfl := ended.same takes.stands (held_item held)
      exact ended.spends.apart handling handling' claimed takes.spends
    | gone ended' at_ =>
      obtain rfl := ended.same ended'.stands (Cell.item.inj at_)
      exact ended.spends.apart handling handling' claimed ended'.spends
    | recorded wakes at_ =>
      obtain rfl := ended.same wakes.stands at_
      exact ended.spends.unwoken handling footprint' wakes
    | removed reaches _ _ _ clears =>
      obtain ⟨place, places, same⟩ := ended.placed
      cases clears with | item within _ => exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ above_of within)
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | removed reaches ends idled reported clears =>
    have beside := besideV ⟨_, reaches⟩
    cases wrote' with
    | gone ended at_ =>
      subst at_
      obtain ⟨place, places, same⟩ := ended.placed
      cases clears with | item within _ => exact beside_clear beside withdraws reaches places (same ▸ above_of within)
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted ends_ at_ =>
      subst at_
      obtain ⟨place, places, same⟩ := ends_.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_unhosted formed clears .attached)
    | solely works _ at_ =>
      obtain ⟨_, rfl⟩ := at_
      obtain ⟨place, places, same⟩ := works.placed
      cases clears with | binding _ inside _ => exact beside_clear beside withdraws reaches places (same ▸ above_of_below inside)
    | acted acting acted =>
      obtain ⟨place, places, same⟩ := acting.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_acted formed (acting.alone formed newV) clears acted)
    | own owned =>
      refine clears_unowned formed idle freshV clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws reaches places
    | binding _ _ _ writes =>
      rcases beside.named _ _ (cleared_stands clears) (.inr writes) with ⟨place, places, lies⟩ | ⟨item, wakes, around⟩
      case inr => exact ends_woken ends wakes (clears_around formed wakes.stands clears around) footprint' (beside_clear beside withdraws reaches)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws reaches places (lies.elim (fun above => (above_of_below inside).trans above) (parent_above inside))
    | opened | stood | closed | rescanned | holding => exact keyed trivial
    | taken takes _ held =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_held formed takes clears held)
    | recorded wakes at_ =>
      subst at_
      exact ends_woken ends wakes (clears_around (names := names) formed wakes.stands clears .item) footprint' (beside_clear beside withdraws reaches)
    | removed reaches' _ _ _ clears' =>
      exact clears_apart formed (called ⟨_, reaches⟩ ⟨_, reaches'⟩) (removals_apart (besideU ⟨_, reaches'⟩) beside withdraws withdraws' reaches reaches') shared idled reported keyed clears clears'
    | marked reaches' _ _ at_ =>
      subst at_
      cases clears with
      | interrupted inside _ => exact removals_apart (besideU ⟨_, reaches'⟩) beside withdraws withdraws' reaches reaches' (above_of_below inside) (List.suffix_refl _)
    | ended _ _ _ _ is => cases is <;> cases clears
  | marked reaches _ _ at_ =>
    subst at_
    cases wrote' with
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted _ at_ => cases at_
    | solely works _ at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | own owned' => cases owned' with | interrupted own' => exact above_untabled formed newV (reached_stands reaches) (List.suffix_refl _) own'
    | taken _ _ held => cases held
    | removed reaches' _ _ _ clears =>
      cases clears with
      | interrupted inside _ => exact removals_apart (besideU ⟨_, reaches'⟩) (besideV ⟨_, reaches⟩) withdraws withdraws' reaches reaches' (List.suffix_refl _) (above_of_below inside)
    | marked reaches' _ _ at_ =>
      cases at_
      exact removals_apart (besideU ⟨_, reaches'⟩) (besideV ⟨_, reaches⟩) withdraws withdraws' reaches reaches' (List.suffix_refl _) (List.suffix_refl _)
    | ended _ _ _ _ is => cases is
  | ended removes all places stands is =>
    cases wrote' with
    | gone _ at_ => cases is <;> cases at_
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted _ at_ => cases is <;> cases at_
    | solely works _ at_ => obtain ⟨_, rfl⟩ := at_; cases is
    | acted _ acted => cases is <;> cases acted
    | own owned' => cases is <;> cases owned'
    | binding => cases is
    | opened | stood | closed | rescanned | holding => exact keyed trivial
    | taken _ _ held => cases is <;> cases held
    | removed _ _ _ _ clears => cases is <;> cases clears
    | recorded => cases is
    | marked _ _ _ at_ => cases is <;> cases at_
    | ended removes' all' _ _ _ => exact withdraws' _ _ ⟨removes', places, all' _ stands⟩
  | recorded wakes at_ =>
    subst at_
    cases wrote' with
    | gone ended at_ =>
      obtain rfl := ended.same wakes.stands (Cell.item.inj at_).symm
      exact ended.spends.unwoken handling' footprintR wakes
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted _ at_ => cases at_
    | solely works _ at_ => obtain ⟨_, same⟩ := at_; cases same
    | acted _ acted => cases acted
    | own owned' => exact around_unowned (names := names) formed wakes.stands newV .item owned'
    | taken takes _ held =>
      exact (held_around takes wakes held .item).unwoken handling' footprintR wakes
    | removed reaches ends _ _ clears =>
      exact ends_woken ends wakes (clears_around (names := names) formed wakes.stands clears .item) footprintR (beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches)
    | recorded wakes' ids =>
      exact wakes.apart wakes' ids footprintR footprint' solo
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | acted acting acted =>
    cases wrote' with
    | gone _ at_ => subst at_; cases acted
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted ends at_ => subst at_; exact ends.unacted (fun both => claimed _ ⟨both.2, both.1⟩) (acting.alone formed newU) acting.acts .attached acted
    | solely works _ at_ => obtain ⟨_, rfl⟩ := at_; cases acted
    | own owned' => exact acted_unowned formed (acting.alone formed newU) newV acted owned'
    | binding => cases acted
    | opened | stood | closed | rescanned | holding => exact keyed trivial
    | taken takes _ held => exact acted_unheld (acting.alone formed newU) takes acted held
    | acted acting' acted' =>
      refine claimed _ ⟨acting.acts, ?_⟩
      cases acted <;> cases acted' <;> exact acting'.acts
    | removed reaches _ _ _ clears =>
      obtain ⟨place, places, same⟩ := acting.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_acted formed (acting.alone formed newU) clears acted)
    | recorded _ at_ => subst at_; cases acted
    | marked _ _ _ at_ => subst at_; cases acted
    | ended _ _ _ _ is => cases is <;> cases acted
  | solely works _ at_ =>
    obtain ⟨_, rfl⟩ := at_
    cases wrote' with
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | unhosted _ at_ => cases at_
    | solely works' _ at_ =>
      obtain ⟨_, same⟩ := at_; cases same
      obtain ⟨place, places, same⟩ := works'.placed
      exact solo _ _ works.sole places (same ▸ List.suffix_refl _)
    | acted _ acted => cases acted
    | own owned' => exact above_unowned formed newV works.stands (List.suffix_refl _) (.inr (.inl ⟨_, rfl⟩)) owned'
    | binding places _ above _ => exact solo _ _ works.sole places above
    | taken _ _ held => cases held
    | removed reaches _ _ _ clears =>
      obtain ⟨place, places, same⟩ := works.placed
      cases clears with | binding _ inside _ => exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ above_of_below inside)
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is
  | unhosted ends at_ =>
    subst at_
    cases wrote' with
    | gone _ at_ => cases at_
    | closing works closed => exact shutB _ _ works closed
    | counting works counted => exact countB _ _ works counted
    | own owned' => exact ends.unowned formed newV .attached owned'
    | acted acting acted => exact ends.unacted (claimed _) (acting.alone formed newV) acting.acts .attached acted
    | unhosted ends' at_ => cases at_; exact ends.apart handling handling' claimed ends'
    | taken takes _ held =>
      obtain ⟨_, one, two⟩ := ends.unheld takes .attached held
      exact two.apart handling handling' claimed one
    | removed reaches _ _ _ clears =>
      obtain ⟨place, places, same⟩ := ends.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_unhosted formed clears .attached)
    | solely _ _ at_ => obtain ⟨_, same⟩ := at_; cases same
    | marked _ _ _ at_ => cases at_
    | ended _ _ _ _ is => cases is

/-- **Effects apart, footprints apart**: for any two units, what the diamond's premise says of their effects keeps every cell
one writes out of what the other touches. Neither uses a subscription the other's queue entry resumes (`resumed`), no two queue entries name one occurrence (`claimed`), and none runs in a scope occurrence whose owner another
completes (`vacated`). A unit that removes asks the other how it lies beside a removal (`Beside`); two
that both remove lie apart of it (`removals_apart`), and an entry lies within one of them alone (`clears_apart`). -/
theorem told_apart {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {u v : UnitKey}
    (unrelated : Unrelated u v) (freshU : s.transitions.contains u = false ∧ u ≠ .ofRoot .seed)
    (freshV : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {own other : Effect} (apart : Apart' own other) {names : ElementId → String → Prop} {F G : Footprint}
    (told : Told names program u s own F) (told' : Told names program v s other G)
    (besideU : (∃ base, Reaches program s other base) → Beside names program u s other own F) (besideV : (∃ base, Reaches program s own base) → Beside names program v s own other G)
    (called : (∃ base, Reaches program s own base) → (∃ base, Reaches program s other base) → CalledOnce s)
    (resumed : (∀ used, own.uses used → ¬ other.resumes used.thing) ∧ ∀ used, other.uses used → ¬ own.resumes used.thing)
    (claimed : ∀ id, ¬ (own.acts id ∧ other.acts id))
    (solo : ∀ x (place : Place), (own.sole x → other.places place → ¬ Above place.scope x) ∧ (other.sole x → own.places place → ¬ Above place.scope x))
    (vacated : ∀ id x, Vacates names program u s own id x → ∀ place, other.places place → ¬ Above place.scope x)
    (vacated' : ∀ id x, Vacates names program v s other id x → ∀ place, own.places place → ¬ Above place.scope x)
    (rootedU : RootedRemoval program s own) (rootedV : RootedRemoval program s other) :
    (∀ c, F.writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) ∧
      ∀ c, G.writes c → c ≠ .running → ¬ F.reads c := by
  have back : Unrelated v u := ⟨unrelated.1.symm, fun index => ⟨(unrelated.2 index).2.2.1, (unrelated.2 index).2.2.2, (unrelated.2 index).1, (unrelated.2 index).2.1⟩⟩
  have out := fun removed place => (apart.withdraws removed place).1
  have out' := fun removed place => (apart.withdraws removed place).2
  have clash : (∀ used, own.uses used → ¬ Clash used other) ∧ ∀ used, other.uses used → ¬ Clash used own :=
    ⟨fun used uses both => both.elim (apart.handling.1 used uses) (resumed.1 used uses), fun used uses both => both.elim (apart.handling.2 used uses) (resumed.2 used uses)⟩
  refine ⟨fun c writes shared => ⟨fun reads => ?_, fun keyed writes' => ?_⟩, fun c writes shared reads => ?_⟩
  · exact wrote_unread formed idle unrelated freshU freshV (fun cell both => (apart.footprint cell).1 ⟨both.1, .inl both.2⟩) (fun cell both => (apart.footprint cell).2 both) clash.2 clash.1
      out out' besideV besideU called (fun cell both => (apart.footprint cell).1 ⟨both.1, .inr both.2⟩) claimed (fun x place => (solo x place).1) (fun x place => (solo x place).2) vacated vacated' rootedU rootedV shared reads (told.writes c writes) (told'.reads c reads)
  · exact wrote_unwritten formed idle unrelated freshU freshV (fun cell both => (apart.footprint cell).1 ⟨both.1, .inr both.2⟩) (fun cell both => (apart.footprint cell).2 both)
      (fun cell both => (apart.footprint cell).1 ⟨both.1, .inl both.2⟩) clash.2 clash.1 out out' besideV besideU called
      claimed (fun x place => (solo x place).1) (fun x place => (solo x place).2) vacated vacated' rootedU rootedV shared keyed (told.writes c writes) (told'.writes c writes')
  · exact wrote_unread formed idle back freshV freshU (fun cell both => (apart.footprint cell).2 both) (fun cell both => (apart.footprint cell).1 ⟨both.1, .inl both.2⟩) clash.1 clash.2 out' out besideU besideV
      (fun a b => called b a) (fun cell both => (apart.footprint cell).1 ⟨both.2, .inr both.1⟩) (fun id both => claimed id ⟨both.2, both.1⟩)
      (fun x place => (solo x place).2) (fun x place => (solo x place).1) vacated' vacated rootedV rootedU shared reads (told'.writes c writes) (told.reads c reads)

end Kernel.Proofs.Concurrency.Equal
