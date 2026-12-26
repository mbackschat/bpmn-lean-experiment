module

public import Kernel.Proofs.Former.Placed
public import Kernel.Laws.State.Chain
public import Kernel.Proofs.Frame.Alongside

/-! # Proofs: the former lanes, the placement lane

`Placed` carried beside `Laws.State.WellFormed` (`PlacedLane`): besides every occurrence, the work a state queues or
holds is placed where it will run, so that what a step begins, reserves or enters there is placed too. The instance
entries lie under issued roots; a scope occurrence that calls no instance is placed by its element; an
occurrence's incoming flow ends at an element of its own process, and a join wait's gateway lies where its occurrence
does (`PlacedCore`, what a queued completion's flows are read under); a flow token's target, a queued or deferred begin,
a reservation still to be made, an arming, a compensation record and a run's pending records are placed where they will
run, a queued completion's named flows end where its occurrence lies, a compensation resumes a completion by no named
flow, and the scope occurrences queued and held work names were issued, so a scope occurrence entered later is none of
them. The model premise is `ReferencesPlaced`. Nothing executable imports
this module.
-/

@[expose] public section

/-! ## Proofs: the former lanes, where an element is placed

What the placement lane (`Kernel.Proofs.Former.PlacedLane`) reads of the scope tree: an element is placed where a scope
occurrence lies when it belongs to the process each instance entry of that scope occurrence's instance root records
(`PlacedIn`), and a scope occurrence keeps its instance root while the chain above it stays (`instanceRoot_transport`),
so placement moves with it. A scope occurrence that calls no instance has its parent's root (`instanceRoot_child`).
-/

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.IL (definitionAt)
open Kernel.Laws.State (WellFormed Within scopeIds InstanceIn)

/-- A key of a map below another is a key of that one. -/
theorem sub_mem {after before : TreeMap ScopeOccurrenceId InstanceData compare} (sub : Laws.State.Keyed.Sub after before)
    {k : ScopeOccurrenceId} (member : k ∈ after) : k ∈ before := by
  obtain ⟨data, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp member)
  exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [sub _ _ found]; rfl)

/-- A found key is a key. -/
theorem mem_of_found {m : TreeMap ScopeOccurrenceId InstanceData compare} {k : ScopeOccurrenceId} {data : InstanceData}
    (found : m[k]? = some data) : k ∈ m :=
  Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)

/-- A key is found. -/
theorem found_of_mem {m : TreeMap ScopeOccurrenceId InstanceData compare} {k : ScopeOccurrenceId} (member : k ∈ m) :
    ∃ data, m[k]? = some data :=
  Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp member)

/-- An entry of a map with one more insert is the inserted one or an old one. -/
theorem getElem?_insert_cases {m : TreeMap ScopeOccurrenceId InstanceData compare} {k x : ScopeOccurrenceId}
    {new value : InstanceData} (found : (m.insert k new)[x]? = some value) : (x = k ∧ value = new) ∨ m[x]? = some value := by
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    exact .inl ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, (Option.some.inj found).symm⟩
  · exact .inr found

/-- `element` belongs to the process the instance `scope` lies in runs: the definition the instance entry of its
instance root records. -/
def PlacedIn (program : Program) (s : State) (element : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  ∀ data, s.slots.instances[s.instanceRoot scope]? = some data → definitionAt program element = data.definition

/-- Placement moves to a state whose instance entries are among the state's, where the scope occurrence keeps its root. -/
theorem PlacedIn.transport {program : Program} {s t : State} {element : ElementId} {scope : ScopeOccurrenceId}
    (placed : PlacedIn program s element scope) (instances : Laws.State.Keyed.Sub t.slots.instances s.slots.instances)
    (root : t.instanceRoot scope = s.instanceRoot scope) : PlacedIn program t element scope :=
  fun data found => placed data (root ▸ instances _ data found)

/-- An element of the same process as a placed one is placed where it is. -/
theorem PlacedIn.alike {program : Program} {s : State} {element other : ElementId} {scope : ScopeOccurrenceId}
    (placed : PlacedIn program s element scope) (same : definitionAt program other = definitionAt program element) :
    PlacedIn program s other scope :=
  fun data found => same.trans (placed data found)

/-- Placement where one scope occurrence lies is placement where another of the same instance root lies. -/
theorem PlacedIn.rooted {program : Program} {s : State} {element : ElementId} {scope other : ScopeOccurrenceId}
    (placed : PlacedIn program s element scope) (root : s.instanceRoot other = s.instanceRoot scope) :
    PlacedIn program s element other :=
  fun data found => placed data (root ▸ found)

/-! ## Instance roots through a chain -/

/-- The root an instance chain ends at: its last record when that one calls an instance, else the process root. -/
def chainRoot (chain : List ScopeOccurrence) : ScopeOccurrenceId :=
  match chain.getLast? with
  | some last => if last.calledInstance.isSome then last.id else State.root
  | none => State.root

/-- A chain is never empty. -/
theorem chain_ne_nil {s : State} {x : ScopeOccurrenceId} {name : InstanceName} {chain : List ScopeOccurrence}
    (reading : InstanceIn s x name chain) : chain ≠ [] := by
  cases reading <;> simp

/-- A record below a chain ends where the chain does. -/
theorem chainRoot_cons {s : State} {x : ScopeOccurrenceId} {name : InstanceName} {chain : List ScopeOccurrence}
    (reading : InstanceIn s x name chain) (entry : ScopeOccurrence) : chainRoot (entry :: chain) = chainRoot chain := by
  obtain ⟨last, rest, rfl⟩ : ∃ last rest, chain = last :: rest := by
    cases chain with
    | nil => exact absurd rfl (chain_ne_nil reading)
    | cons last rest => exact ⟨last, rest, rfl⟩
  simp only [chainRoot, List.getLast?_cons_cons]

/-- An instance chain is at most one record longer than the key it starts at has segments: each record but the last
lies directly in the next. -/
theorem chain_length_le {s : State} {x : ScopeOccurrenceId} {name : InstanceName} {chain : List ScopeOccurrence}
    (reading : InstanceIn s x name chain) : chain.length ≤ x.segments.length + 1 := by
  induction reading with
  | called => simp
  | root => simp
  | up entry parent _ chain _ _ link _ ih =>
    obtain ⟨_, keyed⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp
      (by simpa only [Laws.State.ScopeOccurrence.parent_eq] using link)
    simp only [List.length_cons, keyed]
    omega

/-- `State.instanceRoot` of any state holding a chain, with distinct scope identifiers, is where the chain ends: the
search follows the chain's records, since a search by an identifier finds its own record. -/
theorem instanceRoot_chain {s : State} {x : ScopeOccurrenceId} {name : InstanceName} {chain : List ScopeOccurrence}
    (reading : InstanceIn s x name chain) {u : State} (keyed : Laws.State.ScopesKeyed u.scopeMap)
    (held : ∀ entry ∈ chain, entry ∈ u.scopes) : u.instanceRoot x = chainRoot chain := by
  obtain ⟨go, start, _, step⟩ := Laws.State.instanceRoot_go u
  have bound := chain_length_le reading
  have uncalled : ∀ entry ∈ u.scopes, entry.calledInstance = none → u.calledRoot entry.id = false := by
    intro entry member called
    cases found : u.calledRoot entry.id with
    | false => rfl
    | true =>
      obtain ⟨other, inside, named, isCalled⟩ := (Laws.State.calledRoot_iff keyed _).mp found
      obtain rfl := Laws.State.nodup_map_eq (Laws.State.scopeList_nodup keyed) inside member named
      simp [called] at isCalled
  rw [start]
  clear start
  suffices walk : ∀ fuel, chain.length ≤ fuel → (∀ entry ∈ chain, entry ∈ u.scopes) → go fuel x = chainRoot chain from
    walk _ bound held
  clear bound held
  induction reading with
  | called entry name member called =>
    intro fuel enough held
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at enough; omega⟩
    have isCalled : u.calledRoot entry.id = true :=
      (Laws.State.calledRoot_iff keyed _).mpr ⟨entry, held entry (by simp), rfl, by simp [called]⟩
    rw [step]
    simp only [isCalled, ↓reduceIte]
    simp [chainRoot, called]
  | up entry parent name chain member called link reading ih =>
    intro fuel enough held
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at enough; omega⟩
    have present := held entry (by simp)
    rw [step, uncalled entry present called, Laws.State.parent_found keyed present, link, chainRoot_cons reading]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.elim]
    exact ih fuel (by simp at enough; omega) fun other inside => held other (by simp [inside])
  | root entry member called orphan =>
    intro fuel enough held
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at enough; omega⟩
    have present := held entry (by simp)
    rw [step, uncalled entry present called, Laws.State.parent_found keyed present, orphan]
    simp [chainRoot, called]

/-- A present scope occurrence of a well-formed state has its root in every state with distinct scope identifiers that
holds the scope occurrences it lies within. -/
theorem instanceRoot_transport {program : Program} {s u : State} (formed : WellFormed program s)
    {x : ScopeOccurrenceId} (present : x ∈ scopeIds s) (keyed : Laws.State.ScopesKeyed u.scopeMap)
    (above : ∀ entry ∈ s.scopes, Within s x entry.id → entry ∈ u.scopes) : u.instanceRoot x = s.instanceRoot x := by
  obtain ⟨name, chain, reading, rest⟩ := Laws.State.instanceIn_exists formed present
  obtain ⟨-, within⟩ := rest
  rw [instanceRoot_chain reading keyed fun entry inside => above entry (reading.mem entry inside)
      (within entry inside), instanceRoot_chain reading formed.distinct.scopesKeyed reading.mem]

/-- A scope occurrence of a well-formed state keeps its root in a state that holds all of its scope occurrences. -/
theorem instanceRoot_wider {program : Program} {s u : State} (formed : WellFormed program s) {x : ScopeOccurrenceId}
    (present : x ∈ scopeIds s) (keyed : Laws.State.ScopesKeyed u.scopeMap) (scopes : ∀ entry ∈ s.scopes, entry ∈ u.scopes) :
    u.instanceRoot x = s.instanceRoot x :=
  instanceRoot_transport formed present keyed fun entry member _ => scopes entry member

/-- A scope occurrence that calls no instance has its parent's root. -/
theorem instanceRoot_child {program : Program} {s : State} (formed : WellFormed program s) {entry : ScopeOccurrence}
    (member : entry ∈ s.scopes) (called : entry.calledInstance = none) {parent : ScopeOccurrenceId}
    (link : entry.parent = some parent) : s.instanceRoot entry.id = s.instanceRoot parent := by
  have up := formed.rooted.2.2 entry member
  have other : entry.id ≠ State.root := fun same => by
    rw [(formed.rooted.2.1 entry member).mpr same] at link; cases link
  have present : parent ∈ scopeIds s :=
    Laws.State.Within.present (Laws.State.Within.through formed.distinct.scopes member link up other) formed.rooted.1
  obtain ⟨name, chain, reading, rest⟩ := Laws.State.instanceIn_exists formed present
  obtain ⟨distinct, within⟩ := rest
  have fresh : entry.id ∉ chain.map (·.id) := fun inside => by
    obtain ⟨found, inChain, named⟩ := List.mem_map.mp inside
    exact Laws.State.parent_not_within formed member link (named ▸ within found inChain)
  have reading' := InstanceIn.up entry parent name chain member called link reading
  rw [instanceRoot_chain reading' formed.distinct.scopesKeyed reading'.mem,
    instanceRoot_chain reading formed.distinct.scopesKeyed reading.mem, chainRoot_cons reading]

/-- The instance root reads only the scope occurrences. -/
theorem instanceRoot_congr {s t : State} (scopes : t.scopeMap = s.scopeMap) (x : ScopeOccurrenceId) :
    t.instanceRoot x = s.instanceRoot x := by
  have found : t.scopeOf? = s.scopeOf? := funext (Laws.State.scopeOf?_congr scopes)
  obtain ⟨goT, startT, zeroT, stepT⟩ := Laws.State.instanceRoot_go t
  obtain ⟨goS, startS, zeroS, stepS⟩ := Laws.State.instanceRoot_go s
  have called : ∀ y, t.calledRoot y = s.calledRoot y := fun y => by
    rw [Laws.State.calledRoot_eq, Laws.State.calledRoot_eq, found]
  have same : ∀ fuel, goT fuel = goS fuel := by
    intro fuel
    induction fuel with
    | zero => funext y; rw [zeroT, zeroS]
    | succ fuel ih => funext y; rw [stepT, stepS, called, found, ih]
  rw [startT, startS, same]

/-- Placement moves to a state with the same scope occurrences whose instance entries are among the state's. -/
theorem PlacedIn.same {program : Program} {s t : State} {element : ElementId} {scope : ScopeOccurrenceId}
    (placed : PlacedIn program s element scope) (scopes : t.scopeMap = s.scopeMap)
    (instances : Laws.State.Keyed.Sub t.slots.instances s.slots.instances) : PlacedIn program t element scope :=
  placed.transport instances (instanceRoot_congr scopes scope)

end Kernel.Proofs.Former

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.IL (definitionAt ReferencesPlaced)
open Kernel.Laws.State (WellFormed Within scopeIds Queued)
open Kernel.Laws.Compensation (recordElements)

/-- A leave names no flow. -/
def Unnamed (leave : Leave) : Prop := ∀ selected, leave = .flows selected → selected = []

/-- A reservation of `element` still to be made in `scope`, leaving by `leave`: a queued `Signal.occur`, or the resume
of a queued compensation or of a compensation run that reserves it there. -/
def OccurAt (s : State) (element : ElementId) (scope : ScopeOccurrenceId) (leave : Leave) : Prop :=
  (∃ writes rule offers, Signal.occur element scope leave writes rule offers ∈ (Laws.State.allSignals s)) ∨
    some (Resume.occur element scope leave) ∈ Laws.Step.resumesOf (Laws.State.allSignals s) ∨
    ∃ run ∈ s.slots.compensation.runs, run.resume = some (.occur element scope leave)

/-- A begin request is placed where it begins: its element, the reservation it begins, and the element its incoming
flow ends at, which shares its element's process. -/
structure BeginPlaced (program : Program) (s : State) (request : BeginRequest) : Prop where
  element : PlacedIn program s request.element request.scope
  reserved : ∀ occurrence ∈ s.occurrences, request.reserved = some occurrence.id →
    PlacedIn program s occurrence.element request.scope
  incoming : ∀ flow target, request.incoming = some flow → program.target? flow = some target →
    definitionAt program target = definitionAt program request.element

/-- What the lane says of what stands: `Placed`, instance entries under issued roots, the process root's
running the root process, scope occurrences placed by their elements where their parents stand, incoming flows within
their occurrence's process, a join wait's gateway placed where its occurrence lies, and compensation runs that resume a
completion by no named flow. -/
structure PlacedCore (program : Program) (s : State) : Prop where
  placed : Placed program s
  rootsIssued : ∀ root ∈ s.slots.instances, Laws.State.ScopeIssued s root
  rootDefinition : ∀ root data, s.slots.instances[root]? = some data → (root = State.root ↔ data.definition = none)
  scopes : ∀ entry ∈ s.scopes, ∀ element parent, entry.element = some element → entry.parent = some parent →
    parent ∈ scopeIds s → PlacedIn program s element parent
  incoming : ∀ occurrence ∈ s.occurrences, ∀ flow target, occurrence.incoming = some flow →
    program.target? flow = some target → definitionAt program target = definitionAt program occurrence.element
  parked : ∀ waiting ∈ s.slots.parked, ∀ occurrence ∈ s.occurrences, occurrence.id = waiting.occurrence →
    ∀ target, program.target? waiting.flow = some target → PlacedIn program s target occurrence.scope
  resumes : ∀ run ∈ s.slots.compensation.runs, ∀ id leave, run.resume = some (.complete id leave) → Unnamed leave

/-- A scope occurrence that calls an instance, a Call's called root, is of no Scope element and owned by no occurrence
of one, so a path of `Laws.Compensation.InstanceLinked`, whose edges leave a scope occurrence that calls no instance, is
of a Scope element or is owned by an occurrence of one, stays in one instance (`Proofs.Former.called_link_rejected`). -/
def CalledApart (program : Program) (s : State) : Prop :=
  ∀ entry ∈ s.scopes, entry.calledInstance.isSome →
    (∀ element, entry.element = some element → ((program.element? element).bind (·.scope?)).isNone) ∧
      ∀ owner ∈ s.occurrences, entry.occurrence = some owner.id →
        ((program.element? owner.element).bind (·.scope?)).isNone

/-- Every instance entry's root stands: an entry goes with its root (`State.leaveScope`, `FeatureSlots.clear`), and the
commit keeps instance roots apart only against a standing key (`Laws.Step.renameScope_apart`), which the renamed
instance map reads across it. -/
def RootsStanding (s : State) : Prop := ∀ root ∈ s.slots.instances, root ∈ scopeIds s

/-- The placement lane: `PlacedCore` and the queued and held work placed where it will run. -/
structure PlacedLane (program : Program) (s : State) : Prop extends PlacedCore program s where
  tokens : ∀ flow scope source target, Token.flow flow scope source ∈ (Laws.State.allQueuedTokens s) → program.target? flow = some target →
    PlacedIn program s target scope
  begins : ∀ request, Queued s request → request.scope ∈ scopeIds s → BeginPlaced program s request
  occurs : ∀ element scope leave, OccurAt s element scope leave → (scope ∈ scopeIds s → PlacedIn program s element scope) ∧
    ∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program element flow
  /-- A queued completion's named flows end where an occurrence of its number lies. -/
  completes : ∀ id selected writes rule, Signal.complete id (.flows selected) writes rule ∈ (Laws.State.allSignals s) →
    ∀ occurrence ∈ s.occurrences, occurrence.id = id → ∀ flow ∈ selected, ∀ target, program.target? flow = some target →
      PlacedIn program s target occurrence.scope
  compensates : ∀ id leave, some (Resume.complete id leave) ∈ Laws.Step.resumesOf (Laws.State.allSignals s) → Unnamed leave
  records : ∀ record ∈ s.slots.compensation.retained.values, record.scope ∈ scopeIds s →
    ∀ element ∈ recordElements record, PlacedIn program s element record.scope
  pending : ∀ run ∈ s.slots.compensation.runs, run.scope ∈ scopeIds s → ∀ record ∈ run.pending.values,
    ∀ element ∈ recordElements record, PlacedIn program s element run.scope
  calledApart : CalledApart program s
  /-- Only the process root, the scope occurrence without a parent, has no element. -/
  rootBare : ∀ entry ∈ s.scopes, entry.element = none ↔ entry.parent = none
  /-- A Multi-Instance run's element is placed where it holds its instances. -/
  runs : ∀ run ∈ s.slots.multiInstances, run.scope ∈ scopeIds s → PlacedIn program s run.element run.scope
  /-- A queued raise's origin is placed where it was raised. -/
  raises : ∀ raised origin, Signal.raise raised origin ∈ (Laws.State.allSignals s) → origin.scope ∈ scopeIds s →
    PlacedIn program s origin.element origin.scope
  /-- The scope occurrences the clauses above read only while they stand were issued, so a scope occurrence entered
  later is none of them (`Proofs.Former.unissued_enter_rejected`). -/
  issued : ∀ x, ((∃ element leave, OccurAt s element x leave) ∨
      (∃ raised origin, Signal.raise raised origin ∈ (Laws.State.allSignals s) ∧ origin.scope = x) ∨
      (∃ record ∈ s.slots.compensation.retained.values, record.scope = x) ∨
      (∃ run ∈ s.slots.compensation.runs, run.scope = x ∧ run.pending ≠ ∅) ∨
      ∃ run ∈ s.slots.multiInstances, run.scope = x) → Laws.State.ScopeIssued s x
  /-- A join wait lies in the scope occurrence of every occurrence of its number, as `park` parks it, so a completion
  offered where the wait lies is offered where its occurrence does (`Proofs.Former.split_wait_rejected`). -/
  waits : ∀ waiting ∈ s.slots.parked, ∀ occurrence ∈ s.occurrences, occurrence.id = waiting.occurrence →
    occurrence.scope = waiting.occurrence.scope
  rootsStanding : RootsStanding s

/-- An update of nothing the lane reads keeps it (`Proofs.Frame.Unmoved`). -/
theorem PlacedLane.frame {program : Program} {s t : State} (moved : Proofs.Frame.Unmoved s t)
    (held : PlacedLane program s) : PlacedLane program t := by
  have instances : Laws.State.Keyed.Sub t.slots.instances s.slots.instances := fun _ _ found => moved.instances ▸ found
  have grows : Laws.State.ScopeGrows s t :=
    .of_same (congrArg (List.map ScopeOccurrence.id) moved.scopes) moved.scopeOrdinals moved.table
  have place : ∀ {element scope}, PlacedIn program s element scope → PlacedIn program t element scope :=
    fun placed => placed.same moved.scopeMap instances
  have present : ∀ {scope}, scope ∈ scopeIds t → scope ∈ scopeIds s := fun inside => by
    simpa [scopeIds, moved.scopes] using inside
  have signal : ∀ signal ∈ (Laws.State.allSignals t), Laws.Step.placing signal = true → signal ∈ (Laws.State.allSignals s) := moved.placings
  have resumed : ∀ resume, resume ∈ Laws.Step.resumesOf (Laws.State.allSignals t) → resume ∈ Laws.Step.resumesOf (Laws.State.allSignals s) :=
    fun _ inside => moved.resumes ▸ inside
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun waiting member occurrence inside named =>
      held.waits waiting (moved.parked waiting member) occurrence (moved.occurrences ▸ inside) named,
    fun root member => by simpa [scopeIds, moved.scopes] using held.rootsStanding root (moved.instances ▸ member)⟩
  · rw [moved.instances]; exact held.placed.rooted
  · intro root member called
    rw [moved.instances]
    exact held.placed.entered root (moved.scopes ▸ member) called
  · intro occurrence member
    exact place (held.placed.occurrences occurrence (moved.occurrences ▸ member))
  · rw [moved.instances]; exact fun root member => grows.issued (held.rootsIssued root member)
  · rw [moved.instances]; exact held.rootDefinition
  · intro entry member element parent named link stands
    exact place (held.scopes entry (moved.scopes ▸ member) element parent named link (present stands))
  · intro occurrence member
    exact held.incoming occurrence (moved.occurrences ▸ member)
  · intro waiting member occurrence inside named target ends
    exact place (held.parked waiting (moved.parked waiting member) occurrence (moved.occurrences ▸ inside) named target ends)
  · intro run member
    exact held.resumes run (moved.compensation ▸ member)
  · intro flow scope source target member ends
    exact place (held.tokens flow scope source target (moved.unbegun _ member (Laws.State.flow_ne_begin _ _ _)) ends)
  · intro request queued stands
    have old : Queued s request := by
      rcases queued with signalled | deferred
      · exact .inl (Laws.Step.mem_beginsOf.mp (moved.allBegins ▸ Laws.Step.mem_beginsOf.mpr signalled))
      · exact .inr (Laws.Step.mem_deferredOf.mp (moved.allDeferred ▸ Laws.Step.mem_deferredOf.mpr deferred))
    have placed := held.begins request old (present stands)
    exact ⟨place placed.element, fun occurrence member same =>
      place (placed.reserved occurrence (moved.occurrences ▸ member) same), placed.incoming⟩
  · intro element scope leave pending
    have old : OccurAt s element scope leave := by
      rcases pending with ⟨writes, rule, offers, queued⟩ | queued | ⟨run, member, resumes⟩
      · exact .inl ⟨writes, rule, offers, signal _ queued rfl⟩
      · exact .inr (.inl (resumed _ queued))
      · exact .inr (.inr ⟨run, moved.compensation ▸ member, resumes⟩)
    obtain ⟨placed, listed⟩ := held.occurs element scope leave old
    exact ⟨fun stands => place (placed (present stands)), listed⟩
  · intro id selected writes rule queued occurrence member named flow inside target ends
    have nonempty : selected ≠ [] := fun empty => by rw [empty] at inside; cases inside
    exact place (held.completes id selected writes rule (signal _ queued (Laws.Step.placing_named nonempty)) occurrence
      (moved.occurrences ▸ member) named flow inside target ends)
  · intro id leave queued
    exact held.compensates id leave (resumed _ queued)
  · intro record member stands element inside
    exact place (held.records record (moved.compensation ▸ member) (present stands) element inside)
  · intro run member stands record inside element named
    exact place (held.pending run (moved.compensation ▸ member) (present stands) record inside element named)
  · unfold CalledApart
    rw [moved.scopes, moved.occurrences]
    exact held.calledApart
  · rw [moved.scopes]
    exact held.rootBare
  · intro run member stands
    exact place (held.runs run (moved.multiInstances ▸ member) (present stands))
  · intro raised origin queued stands
    exact place (held.raises raised origin (signal _ queued rfl) (present stands))
  · intro x work
    refine grows.issued (held.issued x (work.imp (fun ⟨element, leave, pending⟩ => ⟨element, leave, ?_⟩) (Or.imp
      (fun ⟨raised, origin, queued, same⟩ => ⟨raised, origin, signal _ queued rfl, same⟩)
      (Or.imp (fun ⟨record, member, same⟩ => ⟨record, moved.compensation ▸ member, same⟩)
        (Or.imp (fun ⟨run, member, same⟩ => ⟨run, moved.compensation ▸ member, same⟩)
          fun ⟨run, member, same⟩ => ⟨run, moved.multiInstances ▸ member, same⟩)))))
    rcases pending with ⟨writes, rule, offers, queued⟩ | queued | ⟨run, member, resumes⟩
    · exact .inl ⟨writes, rule, offers, signal _ queued rfl⟩
    · exact .inr (.inl (resumed _ queued))
    · exact .inr (.inr ⟨run, moved.compensation ▸ member, resumes⟩)

/-! ## Boundaries under `ReferencesPlaced` -/

/-- `Program.boundary?` finds every boundary an envelope of the program declares under its host, since no two envelopes
declare one boundary identifier (`ReferencesPlaced.boundaryIds`). -/
theorem _root_.Kernel.Laws.IL.ReferencesPlaced.boundary?_declared {program : Program} (refs : ReferencesPlaced program) {host : Element}
    {envelope : Envelope} {boundary : Boundary} (member : host ∈ program.elements) (has : host.envelope? = some envelope)
    (inside : boundary ∈ envelope.boundaries) : program.boundary? boundary.id = some (host, boundary) := by
  obtain ⟨⟨found, declared⟩, same⟩ := Option.isSome_iff_exists.mp (Laws.IL.boundary?_isSome member has inside)
  obtain ⟨present, envelope', declaration⟩ := Laws.IL.boundary?_declared same
  obtain ⟨has', inside', named⟩ := declaration
  obtain ⟨rfl, rfl⟩ := refs.boundaryIds found present host member envelope' envelope has' has declared inside' boundary
    inside named
  exact same

/-- A boundary an envelope of the program declares lies in its host's process. -/
theorem _root_.Kernel.Laws.IL.ReferencesPlaced.declared_placed {program : Program} (refs : ReferencesPlaced program) {host : Element}
    {envelope : Envelope} {boundary : Boundary} (member : host ∈ program.elements) (has : host.envelope? = some envelope)
    (inside : boundary ∈ envelope.boundaries) : definitionAt program boundary.id = definitionAt program host.header.id :=
  refs.boundaries _ _ _ (refs.boundary?_declared member has inside)

/-- Every outgoing flow of a boundary an envelope of the program declares leaves that boundary. -/
theorem _root_.Kernel.Laws.IL.ReferencesPlaced.declared_leaves {program : Program} (refs : ReferencesPlaced program) {host : Element}
    {envelope : Envelope} {boundary : Boundary} (member : host ∈ program.elements) (has : host.envelope? = some envelope)
    (inside : boundary ∈ envelope.boundaries) : ∀ flow ∈ boundary.outgoing, program.source? flow = some boundary.id :=
  refs.boundaryOutgoing _ _ _ (refs.boundary?_declared member has inside)

/-! ## Rejection witnesses

Each clause rejects a state holding work of a program without elements, so of the root process, inside a called
instance that runs another definition; the instance clauses reject entries that break them, and the leave clauses a
named resume. -/

section Witnesses

variable (program : Program) (definition : DefinitionRef)

/-- The key of the witnesses' called root, the first scope occurrence of `Call` in the process root. -/
def calledKey : ScopeOccurrenceId := .ofSegments [{ element := ⟨"Call"⟩, ordinal := 0 }]

/-- A key below the process root that `placedState` never issued: its root's counter of `A` issued none. -/
def strayKey : ScopeOccurrenceId := .ofSegments [{ element := ⟨"A"⟩, ordinal := 0 }]

/-- `strayKey` as the key the root's counter of `A` would issue first. -/
theorem stray_child : strayKey = (.ofSegments [] : ScopeOccurrenceId).child ⟨"A"⟩ 0 := by
  rw [Laws.State.child_eq]; simp [strayKey]

/-- The occurrence of `Call` that owns the called root, and an occurrence of `A` in a scope occurrence. -/
def callOccurrence : OccurrenceId := { scope := State.root, element := ⟨"Call"⟩, ordinal := 0 }
def aIn (scope : ScopeOccurrenceId) : OccurrenceId := { scope, element := ⟨"A"⟩, ordinal := 0 }

attribute [local simp] Laws.State.root_eq calledKey strayKey callOccurrence aIn

/-- The called root of the witnesses. -/
def placedCalled : ScopeOccurrence :=
  { id := calledKey, element := some ⟨"Call"⟩, position := 0, occurrence := some callOccurrence, calledInstance := some (.named "I-call") }

/-- The witnesses' scope map, the process root and the called root, named so that a simp set unfolding its entries
leaves it whole. -/
def placedScopes : ScopeMap := Laws.State.ofScopes [{ id := State.root, element := none, position := 0 }, placedCalled]

@[simp] theorem mem_placedScopes {x : ScopeOccurrence} :
    x ∈ scopeList placedScopes ↔ x = { id := State.root, element := none, position := 0 } ∨ x = placedCalled := by
  rw [placedScopes, Laws.State.mem_ofScopes (by simp [placedCalled, calledKey, Laws.State.ScopeOccurrenceId.ofSegments_inj])]
  simp

/-- `placedScopes` with a Sub-Process occurrence `S` entered in the called root. -/
def strayScopes : ScopeMap := Laws.State.ofScopes [{ id := State.root, element := none, position := 0 }, placedCalled,
  { id := calledKey.child ⟨"S"⟩ 0, element := some ⟨"S"⟩, position := 0 }]

@[simp] theorem mem_strayScopes {x : ScopeOccurrence} :
    x ∈ scopeList strayScopes ↔ x = { id := State.root, element := none, position := 0 } ∨ x = placedCalled ∨
      x = { id := calledKey.child ⟨"S"⟩ 0, element := some ⟨"S"⟩, position := 0 } := by
  rw [strayScopes, Laws.State.mem_ofScopes (by simp [placedCalled, calledKey, Laws.State.child_eq,
    Laws.State.ScopeOccurrenceId.ofSegments_inj])]
  simp

/- The witnesses read their scopes through the scope map's list view. -/
attribute [local simp] Laws.State.scopes_eq

/-- The instance entries of the process root alone. -/
def rootInstances : TreeMap ScopeOccurrenceId InstanceData compare := (∅ : TreeMap ScopeOccurrenceId InstanceData compare).insert State.root {}

/-- A process instance holding one called instance, which runs `definition`. -/
def placedState : State :=
  { instanceId := "I", scopeMap := placedScopes
    scopeOrdinals := (∅ : TreeMap ScopeSlot Nat compare).insert { parent := State.root, element := ⟨"Call"⟩ } 1
    occurrenceOrdinals := (∅ : TreeMap ScopeSlot Nat compare).insert { parent := State.root, element := ⟨"Call"⟩ } 1
    slots := { instances := rootInstances.insert calledKey { definition := some definition } } }

/-- A program without elements finds no element. -/
theorem empty_element? (element : ElementId) : ({ program with elements := [] } : Program).element? element = none := by
  cases found : ({ program with elements := [] } : Program).element? element with
  | none => rfl
  | some _ => exact absurd (Laws.IL.element?_mem found) (by simp)

/-- A program without elements finds no boundary. -/
theorem empty_boundary? (element : ElementId) : ({ program with elements := [] } : Program).boundary? element = none := by
  cases found : ({ program with elements := [] } : Program).boundary? element with
  | none => rfl
  | some pair =>
    obtain ⟨⟨_, member, _⟩, _⟩ := Laws.IL.boundary?_boundaryOf found
    exact absurd member (by simp)

/-- A program without elements places everything in the root process. -/
theorem definitionAt_empty (element : ElementId) : definitionAt { program with elements := [] } element = none := by
  simp [definitionAt, empty_element?, empty_boundary?]

/-- A program without elements lists no flow. -/
theorem empty_lists (element : ElementId) (flow : FlowId) : ¬ Laws.Flow.Lists { program with elements := [] } element flow
  | .inl ⟨_, found, _⟩ => by rw [empty_element?] at found; cases found
  | .inr ⟨_, member, _⟩ => by simp at member

/-- A program without elements offers no flow. -/
theorem empty_offered (s : State) (scope : ScopeOccurrenceId) (flow : FlowId) :
    ¬ Laws.Flow.Offered { program with elements := [] } s scope flow := fun ⟨occurrence, _, _, offered⟩ => by
  rcases offered with listed | ⟨_, found, _⟩ | ⟨waiting, _, _, rest⟩
  · exact empty_lists program occurrence.element flow listed
  · rw [empty_element?] at found; cases found
  · obtain ⟨_, found, _⟩ := rest
    cases ends : ({ program with elements := [] } : Program).target? _ with
    | none => rw [ends] at found; cases found
    | some target => rw [ends, Option.bind_some, empty_element?] at found; cases found

variable {program definition}

/-- What lies below the witnesses' called root, `s` holding that root as the witnesses do, has it as instance root. -/
theorem placed_root {s : State} {x : ScopeOccurrenceId} {chain : List ScopeOccurrence}
    (reading : Laws.State.InstanceIn s x (.named "I-call") chain) (keyed : Laws.State.ScopesKeyed s.scopeMap) (last : chain.getLast? = some placedCalled) : s.instanceRoot x = calledKey := by
  rw [instanceRoot_chain reading keyed reading.mem]
  simp [chainRoot, last, placedCalled]

/-- Nothing of a program without elements is placed in the witnesses' called root. -/
theorem placed_misplaced {s : State} {element : ElementId} {x : ScopeOccurrenceId}
    (placed : PlacedIn { program with elements := [] } s element x) (root : s.instanceRoot x = calledKey)
    (entry : s.slots.instances[calledKey]? = some { definition := some definition }) : False := by
  have := placed _ (root ▸ entry)
  rw [definitionAt_empty] at this
  cases this

/-- The witnesses' called root is its own instance root. -/
theorem placed_calledRoot {s : State} (scopes : s.scopeMap = (placedState definition).scopeMap) : s.instanceRoot calledKey = calledKey :=
  placed_root (.called placedCalled (.named "I-call") (by simp [Laws.State.scopes_congr scopes, placedState]) rfl)
    (by rw [scopes]; exact Laws.State.scopesKeyed_ofScopes _) rfl

variable (program definition)

/-- The witnesses' called root stands. -/
theorem placed_present : calledKey ∈ scopeIds (placedState definition) := by
  simp [scopeIds, placedState, placedCalled]

/-- An occurrence of the root process inside a called instance breaks `Placed`. -/
theorem misplaced_occurrence_rejected :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        occurrenceMap := Laws.State.ofOccurrences [{ id := aIn calledKey, element := ⟨"A"⟩, scope := calledKey, activation := 1, position := 1 }] } := fun lane =>
  placed_misplaced (definition := definition) (lane.placed.occurrences _ (Laws.State.mem_ofOccurrences_singleton.mpr rfl))
    (placed_calledRoot (definition := definition) rfl) (by simp [placedState])

/-- A process root without an instance entry breaks `Placed`. -/
theorem unrooted_rejected : ¬ PlacedLane program { placedState definition with slots := {} } := fun lane => by
  simpa using lane.placed.rooted

/-- A called root without an instance entry breaks `Placed`. -/
theorem unentered_rejected :
    ¬ PlacedLane program { placedState definition with slots := { instances := rootInstances } } :=
  fun lane => by simpa [placedState, placedCalled, rootInstances, Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq,
    Laws.State.root_eq, Laws.State.ScopeOccurrenceId.ofSegments_inj] using
    lane.placed.entered placedCalled (by simp [placedState]) rfl

/-- An instance entry whose root was never issued breaks `PlacedLane.rootsIssued`. -/
theorem unissued_root_rejected :
    ¬ PlacedLane program { placedState definition with
        slots := { instances := rootInstances.insert strayKey { definition := some definition } } } :=
  fun lane => by
    have issued : Laws.State.ScopeIssued _ strayKey := lane.rootsIssued _ Std.ExtTreeMap.mem_insert_self
    rw [stray_child] at issued
    exact Laws.State.unissued_of_count (parent := .ofSegments []) (element := ⟨"A"⟩) (ordinal := 0)
      (by simp [placedState, Laws.State.root_eq]) (by simp [Laws.State.slotCount, placedState, Std.ExtTreeMap.getD_insert, Laws.State.root_eq])
      issued

/-- A process root entry running a called definition breaks `PlacedLane.rootDefinition`. -/
theorem called_root_rejected :
    ¬ PlacedLane program { placedState definition with
        slots := {
          instances := (∅ : TreeMap ScopeOccurrenceId InstanceData compare).insert State.root { definition := some definition } } } :=
  fun lane => by
  simpa using (lane.rootDefinition _ _ Std.ExtTreeMap.getElem?_insert_self).mp rfl

/-- A Sub-Process occurrence of the root process inside a called instance breaks `PlacedLane.scopes`. -/
theorem misplaced_scope_rejected :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        scopeMap := strayScopes } :=
  fun lane => placed_misplaced (definition := definition)
    (lane.scopes { id := calledKey.child ⟨"S"⟩ 0, element := some ⟨"S"⟩, position := 0 } (by simp) _ calledKey rfl
      (Laws.State.ScopeOccurrenceId.parent?_child _ _ _)
      (by simp [scopeIds, placedState, placedCalled]))
    (placed_root (.called placedCalled (.named "I-call") (by simp [placedState]) rfl)
      (Laws.State.scopesKeyed_ofScopes _) rfl)
    (by simp [placedState])

/-- A flow token of the root process inside a called instance breaks `PlacedLane.tokens`. -/
theorem misplaced_token_rejected (flow : FlowId) (target : ElementId)
    (ends : ({ program with elements := [] } : Program).target? flow = some target) :
    ¬ PlacedLane { program with elements := [] } { placedState definition with batchTokens := [.flow flow calledKey none] } :=
  fun lane => placed_misplaced (definition := definition) (lane.tokens _ _ _ _ (List.mem_singleton_self _) ends)
    (placed_calledRoot (definition := definition) rfl) (by simp [placedState])

/-- A queued begin of the root process inside a called instance breaks `PlacedLane.begins`. -/
theorem misplaced_begin_rejected :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        batchSignals := [.begin { element := ⟨"A"⟩, scope := calledKey }] } := fun lane =>
  placed_misplaced (definition := definition)
    (lane.begins _ (.inl (List.mem_singleton_self _)) (placed_present definition)).element
    (placed_calledRoot (definition := definition) rfl) (by simp [placedState])

/-- A queued begin in the called root naming a reservation of the root process breaks `BeginPlaced.reserved`
(`PlacedLane.begins`). -/
theorem misplaced_reserved_rejected :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        occurrenceMap := Laws.State.ofOccurrences [{ id := aIn State.root, element := ⟨"A"⟩, scope := State.root, activation := 1, position := 1 }]
        batchSignals := [.begin { element := ⟨"A"⟩, scope := calledKey, reserved := some (aIn State.root) }] } := fun lane =>
  placed_misplaced (definition := definition)
    ((lane.begins _ (.inl (List.mem_singleton_self _)) (placed_present definition)).reserved _
      (Laws.State.mem_ofOccurrences_singleton.mpr rfl) rfl)
    (placed_calledRoot (definition := definition) rfl) (by simp [placedState])

/-- A join wait of an occurrence in the called root on a flow ending at an element of the root process breaks
`PlacedLane.parked`: the gateway the wait joins at lies in another process than its occurrence. -/
theorem misplaced_parked_rejected (flow : FlowId) (target : ElementId)
    (ends : ({ program with elements := [] } : Program).target? flow = some target) :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        occurrenceMap := Laws.State.ofOccurrences [{ id := aIn calledKey, element := ⟨"A"⟩, scope := calledKey, activation := 1, position := 1 }]
        slots := { (placedState definition).slots with parkedMap := (∅ : ParkedMap).insert (aIn calledKey) flow } } :=
  fun lane => placed_misplaced (definition := definition)
    (lane.parked _ (Laws.State.mem_parkedList_single.mpr rfl) _ (Laws.State.mem_ofOccurrences_singleton.mpr rfl) rfl target ends)
    (placed_calledRoot (definition := definition) rfl) (by simp [placedState])

/-- A queued reservation of the root process inside a called instance breaks `PlacedLane.occurs`. -/
theorem misplaced_occur_rejected :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        batchSignals := [.occur ⟨"A"⟩ calledKey .outgoing [] .outward []] } := fun lane =>
  placed_misplaced (definition := definition)
    ((lane.occurs _ _ _ (.inl ⟨_, _, _, List.mem_singleton_self _⟩)).1 (placed_present definition))
    (placed_calledRoot (definition := definition) rfl) (by simp [placedState])

/-- A queued reservation leaving by a flow its element does not list breaks `PlacedLane.occurs`. -/
theorem unlisted_occur_rejected (flow : FlowId) :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        batchSignals := [.occur ⟨"A"⟩ State.root (.flows [flow]) [] .outward []] } := fun lane =>
  empty_lists program _ flow
    ((lane.occurs _ _ _ (.inl ⟨_, _, _, List.mem_singleton_self _⟩)).2 _ rfl flow (List.mem_singleton_self _))

/-- A queued completion of an occurrence in the called root by a flow ending at an element of the root process breaks
`PlacedLane.completes`. -/
theorem misplaced_complete_rejected (flow : FlowId) (target : ElementId)
    (ends : ({ program with elements := [] } : Program).target? flow = some target) :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        occurrenceMap := Laws.State.ofOccurrences [{ id := aIn calledKey, element := ⟨"A"⟩, scope := calledKey, activation := 1, position := 1 }]
        batchSignals := [.complete (aIn calledKey) (.flows [flow]) (.values []) .outward] } := fun lane =>
  placed_misplaced (definition := definition)
    (lane.completes (aIn calledKey) [flow] (.values []) .outward (List.mem_singleton_self _) _ (Laws.State.mem_ofOccurrences_singleton.mpr rfl) rfl flow
      (List.mem_singleton_self _) target ends)
    (placed_calledRoot (definition := definition) rfl) (by simp [placedState])

/-- A reservation queued for a scope occurrence not yet issued breaks `PlacedLane.issued`. -/
theorem unissued_occur_rejected :
    ¬ PlacedLane program { placedState definition with batchSignals := [.occur ⟨"A"⟩ strayKey .outgoing [] .outward []] } :=
  fun lane => by
    have issued := lane.issued strayKey (.inl ⟨⟨"A"⟩, .outgoing, .inl ⟨[], .outward, [], List.mem_singleton_self _⟩⟩)
    rw [stray_child] at issued
    exact Laws.State.unissued_of_count (parent := .ofSegments []) (element := ⟨"A"⟩) (ordinal := 0)
      (by simp [placedState, Laws.State.root_eq]) (by simp [Laws.State.slotCount, placedState, Std.ExtTreeMap.getD_insert, Laws.State.root_eq])
      issued

/-- A join wait outside its occurrence's scope occurrence breaks `PlacedLane.waits`: a completion offered where the
wait lies, here in the called root, would name flows of another process than the occurrence's, here the root's. -/
theorem split_wait_rejected :
    ¬ PlacedLane program { placedState definition with
        occurrenceMap := Laws.State.ofOccurrences [{ id := aIn State.root, element := ⟨"A"⟩, scope := calledKey, activation := 1, position := 1 }]
        slots := { (placedState definition).slots with parkedMap := (∅ : ParkedMap).insert (aIn State.root) ⟨"F"⟩ } } :=
  fun lane => by
    have := lane.waits _ (Laws.State.mem_parkedList_single.mpr rfl) _ (Laws.State.mem_ofOccurrences_singleton.mpr rfl) rfl
    simp [Laws.State.root_eq] at this

/-- A queued compensation resuming a completion by a named flow breaks `PlacedLane.compensates`. -/
theorem named_compensate_rejected (flow : FlowId) (thrown : OccurrenceName) :
    ¬ PlacedLane program { placedState definition with
        batchSignals := [.compensate State.root none thrown none (some (.complete (aIn calledKey) (.flows [flow])))] } := fun lane => by
  cases lane.compensates (aIn calledKey) (.flows [flow]) (Laws.Step.mem_resumesOf.mpr ⟨_, _, _, _, List.mem_singleton_self _⟩) _ rfl

/-- The witnesses' compensation slot holding `compensation`. -/
def placedCompensating (compensation : Compensations) : State :=
  { placedState definition with slots := { (placedState definition).slots with compensation := compensation } }

/-- A compensation run of the witnesses. -/
def placedRun (thrown : OccurrenceName) (scope : ScopeOccurrenceId) (pending : Records Compensable)
    (resume : Option Resume) : CompensationRun :=
  { trigger := thrown, scope := scope, pending := pending, leave := none, onEnd := .resume resume }

/-- A compensation run resuming a completion by a named flow breaks `PlacedLane.resumes`. -/
theorem named_resume_rejected (flow : FlowId) (thrown : OccurrenceName) :
    ¬ PlacedLane program (placedCompensating definition
        { runMap := (∅ : RunMap).put (placedRun thrown State.root ∅ (some (.complete (aIn calledKey) (.flows [flow])))) }) := fun lane => by
  cases lane.resumes _ (Laws.State.mem_put_new _ _) (aIn calledKey) (.flows [flow]) rfl _ rfl

/-- A compensation record of the root process inside a called instance. -/
def misplacedRecord : Compensable :=
  { subject := ⟨"A"⟩, handler := none, scope := calledKey
    occurrence := { processInstanceId := .named "I", element := ⟨"A"⟩, activation := 1, role := .element } }

/-- A retained compensation record of the root process inside a called instance breaks `PlacedLane.records`. -/
theorem misplaced_record_rejected :
    ¬ PlacedLane { program with elements := [] }
      (placedCompensating definition { retained := (∅ : Records Compensable).insert (.committed 0) misplacedRecord }) :=
  fun lane => placed_misplaced (definition := definition)
    (lane.records _ (Laws.State.Keyed.mem_values_iff.mpr ⟨_, Std.ExtTreeMap.getElem?_insert_self⟩) (placed_present definition) ⟨"A"⟩
      (by simp [recordElements, misplacedRecord]))
    (placed_calledRoot (definition := definition) rfl) (by simp [placedCompensating, placedState])

/-- A run's pending record of the root process inside a called instance breaks `PlacedLane.pending`. -/
theorem misplaced_pending_rejected (thrown : OccurrenceName) :
    ¬ PlacedLane { program with elements := [] } (placedCompensating definition
        { runMap := (∅ : RunMap).put
            (placedRun thrown calledKey ((∅ : Records Compensable).insert (.committed 0) misplacedRecord) none) }) :=
  fun lane => placed_misplaced (definition := definition)
    (lane.pending _ (Laws.State.mem_put_new _ _) (placed_present definition) _
      (Laws.State.Keyed.mem_values_iff.mpr ⟨_, Std.ExtTreeMap.getElem?_insert_self⟩) ⟨"A"⟩
      (by simp [recordElements, misplacedRecord]))
    (placed_calledRoot (definition := definition) rfl) (by simp [placedCompensating, placedState])

/-- A called root anchors no element of a program that declares no process (`Laws.Flow.CalledAnchor`). -/
theorem unprocessed_calledAnchor_rejected (anchor : ElementId) :
    ¬ Laws.Flow.CalledAnchor { program with processes := [] } (placedState definition) anchor calledKey := fun anchored => by
  obtain ⟨_, _, _, rest⟩ := anchored
  obtain ⟨_, member, _⟩ := rest
  simp at member

/-- A state without Multi-Instance runs anchors nothing by one (`Laws.Flow.RunAnchor`). -/
theorem unrun_runAnchor_rejected (anchor : ElementId) (scope : ScopeOccurrenceId) :
    ¬ Laws.Flow.RunAnchor (placedState definition) anchor scope := fun ⟨_, member, _⟩ => by
  simp [placedState] at member

/-- A state without compensation runs anchors nothing by a pending record (`Laws.Flow.RecordAnchor`). -/
theorem unrun_recordAnchor_rejected (anchor : ElementId) (scope : ScopeOccurrenceId) :
    ¬ Laws.Flow.RecordAnchor (placedState definition) anchor scope := fun ⟨_, member, _⟩ => by
  simp [placedState] at member

/-- A state none of whose compensation runs resumes by a reservation is the source of none (`Laws.Flow.ResumedBy`). -/
theorem unresumed_resumedBy_rejected (state : State) (element : ElementId) (scope : ScopeOccurrenceId) (leave : Leave) :
    ¬ Laws.Flow.ResumedBy (fun held => held.slots.compensation.runs = []) state element scope leave := by
  intro resumed
  obtain ⟨held, empty, rest⟩ := resumed
  obtain ⟨_, _, _, found⟩ := rest
  obtain ⟨run, member, _⟩ := found
  simp [empty] at member

/-- The Cancel boundary both of `sharedBoundary`'s hosts declare. -/
def sharedX : Boundary :=
  { id := ⟨"X"⟩, sourceId := "X", subscription := { trigger := .cancel }, interrupting := true, outgoing := [] }

/-- A parentless Scope declaring `sharedX`. -/
def sharedHost (id : String) : Element :=
  .scope { id := ⟨id⟩, origin := { sourceId := id }, sourceType := "subProcess", parent := none }
    { kind := .embedded, children := [], envelope := { boundaries := [sharedX] } }

/-- Two hosts declaring `sharedX`: `A` in the root process and `B` at the top level of the called process of
`definition`. -/
def sharedBoundary : Program :=
  { program with elements := [sharedHost "A", sharedHost "B"], processes := [{ definition, children := [⟨"B"⟩] }] }

/-- Two envelopes in different processes declaring one boundary identifier break `ReferencesPlaced.boundaryIds`:
`Program.boundary?` resolves the identifier to the first, so the second declaration is not found under its host, and
`definitionAt` reads the boundary in the root process although `B` lies in the called one. -/
theorem shared_boundaryId_rejected :
    (sharedBoundary program definition).boundary? sharedX.id = some (sharedHost "A", sharedX) ∧
      (sharedBoundary program definition).boundary? sharedX.id ≠ some (sharedHost "B", sharedX) ∧
      definitionAt (sharedBoundary program definition) sharedX.id ≠
        definitionAt (sharedBoundary program definition) (sharedHost "B").header.id := by
  have first : (sharedBoundary program definition).boundary? sharedX.id = some (sharedHost "A", sharedX) :=
    Laws.IL.boundary?_first rfl (Laws.IL.envelope?_scope _ _) rfl
  have hosts : ∀ element ∈ (sharedBoundary program definition).elements,
      element = sharedHost "A" ∨ element = sharedHost "B" := fun _ member => by simpa [sharedBoundary] using member
  have unboundary : (sharedBoundary program definition).element? sharedX.id = none :=
    Laws.IL.element?_none fun element member => by
      rcases hosts element member with rfl | rfl <;> simp [sharedHost, sharedX, Laws.IL.header_scope]
  have second : (sharedBoundary program definition).element? (sharedHost "B").header.id = some (sharedHost "B") :=
    Laws.IL.element?_unique (by simp [sharedBoundary]) rfl fun other member named => by
      rcases hosts other member with rfl | rfl
      · simp [sharedHost, Laws.IL.header_scope] at named
      · rfl
  have top := fun header => Laws.IL.processOf_parentless (program := sharedBoundary program definition)
    (header := header) fun element member => by
      rcases hosts element member with rfl | rfl <;> simp [sharedHost, Laws.IL.header_scope]
  refine ⟨first, fun found => ?_, fun same => ?_⟩
  · rw [first] at found
    have named := congrArg (fun found : Element × Boundary => found.1.header.id) (Option.some.inj found)
    simp [sharedHost, Laws.IL.header_scope] at named
  · simp only [definitionAt, unboundary, second, first, top, Option.map_none, Option.map_some, Option.orElse_none,
      Option.orElse_some, Option.bind_some] at same
    simp [sharedBoundary, sharedHost, Laws.IL.header_scope] at same

/-- The flow `F` from `T` to `T`. -/
def sharedF : Flow := { id := ⟨"F"⟩, source := ⟨"T"⟩, target := ⟨"T"⟩ }

/-- A catching Link `L` at the root process's level, leaving by `sharedF`. -/
def sharedLink : Element :=
  .event { id := ⟨"L"⟩, origin := { sourceId := "L" }, sourceType := "intermediateCatchEvent", parent := none }
    { role := .linkCatch "N", placement := .intermediate, outgoing := [sharedF.id] }

/-- A root-process Scope `L`, the catching Link `L`, and `T` at the top level of the called process of `definition`. -/
def sharedLinkId : Program :=
  { program with elements := [sharedHost "L", sharedLink, sharedHost "T"], flows := [sharedF],
                 processes := [{ definition, children := [⟨"T"⟩] }] }

/-- Two elements sharing the identifier `L` break `ReferencesPlaced.ids`, which the lane needs: the catching Link `L`
on the root process's level (`Program.children none`) offers `F` (`Laws.Flow.Offered`), whose target `T` runs the called
process, while `ReferencesPlaced.outgoing` reads only the element `Program.element?` resolves `L` to, the Scope. -/
theorem shared_linkId_rejected :
    ¬ Laws.MultiInstance.IdsUnique (sharedLinkId program definition) ∧
      sharedLink ∈ (sharedLinkId program definition).elements ∧ sharedLink.header.parent = none ∧
      sharedLink.event?.map (·.2.outgoing) = some [sharedF.id] ∧ sharedF ∈ (sharedLinkId program definition).flows ∧
      definitionAt (sharedLinkId program definition) sharedF.target ≠
        definitionAt (sharedLinkId program definition) sharedLink.header.id := by
  have link : sharedLink.header.id = ⟨"L"⟩ ∧ sharedLink.header.parent = none := by
    simp [sharedLink, Laws.IL.header_event]
  have members : ∀ element ∈ (sharedLinkId program definition).elements,
      element = sharedHost "L" ∨ element = sharedLink ∨ element = sharedHost "T" := fun _ member => by
    simpa [sharedLinkId] using member
  have parentless : ∀ element ∈ (sharedLinkId program definition).elements, element.header.parent = none :=
    fun element member => by
      rcases members element member with rfl | rfl | rfl <;> simp [sharedHost, Laws.IL.header_scope, link]
  have top := fun header => Laws.IL.processOf_parentless (program := sharedLinkId program definition) (header := header)
    parentless
  have scopeT : (sharedLinkId program definition).element? ⟨"T"⟩ = some (sharedHost "T") :=
    Laws.IL.element?_unique (by simp [sharedLinkId]) (by simp [sharedHost, Laws.IL.header_scope])
      fun other member named => by
        rcases members other member with rfl | rfl | rfl
        · simp [sharedHost, Laws.IL.header_scope] at named
        · simp [link] at named
        · rfl
  obtain ⟨found, scopeL⟩ := Option.isSome_iff_exists.mp
    (Laws.IL.element?_isSome (program := sharedLinkId program definition) (element := sharedLink) (by simp [sharedLinkId]))
  have foundL := Laws.IL.element?_header scopeL
  refine ⟨fun ids => ?_, by simp [sharedLinkId], link.2, by simp [sharedLink, Laws.IL.event?_event], by
    simp [sharedLinkId], fun same => ?_⟩
  · have := ids.headers
    simp [sharedLinkId, sharedHost, Laws.IL.header_scope, link] at this
  · simp only [sharedF, definitionAt, scopeT, scopeL, Option.map_some, Option.orElse_some, Option.bind_some, top,
      foundL] at same
    simp [sharedLinkId, sharedHost, Laws.IL.header_scope, link] at same

/-- A called root's instance entry without a definition breaks `PlacedLane.rootDefinition`. -/
theorem undefined_called_rejected :
    ¬ PlacedLane program { placedState definition with
        slots := { instances := rootInstances.insert calledKey {} } } := fun lane => by
  have := (lane.rootDefinition _ _ Std.ExtTreeMap.getElem?_insert_self).mpr rfl
  simp [Laws.State.root_eq] at this

/-- A process root with an element breaks `PlacedLane.rootBare`. -/
theorem elemented_root_rejected :
    ¬ PlacedLane program { placedState definition with
        scopeMap := Laws.State.ofScopes [{ id := State.root, element := some ⟨"R"⟩, position := 0 }, placedCalled] } :=
  fun lane => by
  simpa using (lane.rootBare _ ((Laws.State.mem_ofScopes (by simp [placedCalled, calledKey,
    Laws.State.ScopeOccurrenceId.ofSegments_inj])).mpr (List.mem_cons_self ..))).mpr (by simp)

/-- A Multi-Instance run of the root process inside a called instance. -/
def misplacedRun : MultiInstanceRun :=
  { scope := calledKey, element := ⟨"A"⟩, occurrence := aIn calledKey, members := #[], strings := false
    iterations := ∅ }

/-- A Multi-Instance run of the root process inside a called instance breaks `PlacedLane.runs`. -/
theorem misplaced_run_rejected :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        slots := { (placedState definition).slots with
          multiInstanceMap := (∅ : MultiInstanceMap).insert misplacedRun.occurrence misplacedRun.asRecord } } :=
  fun lane => placed_misplaced (definition := definition)
    (lane.runs _ (Laws.State.mem_multiInstanceList_single.mpr rfl) (placed_present definition))
    (placed_calledRoot (definition := definition) rfl) (by simp [placedState])

/-- A raise from the root process inside a called instance breaks `PlacedLane.raises`. -/
theorem misplaced_raise_rejected :
    ¬ PlacedLane { program with elements := [] } { placedState definition with
        batchSignals := [.raise .cancel { element := ⟨"A"⟩, scope := calledKey, activation := 1, thrower := some (aIn calledKey) }] } := fun lane =>
  placed_misplaced (definition := definition) (lane.raises _ _ (List.mem_singleton_self _) (placed_present definition))
    (placed_calledRoot (definition := definition) rfl) (by simp [placedState])

/-- `placedState`'s program with its called root's element, `Call`, a Scope. -/
def calledScope : Program := { program with elements := [sharedHost "Call"] }

theorem calledScope_found : (calledScope program).element? ⟨"Call"⟩ = some (sharedHost "Call") := by
  have named : (sharedHost "Call").header.id = ⟨"Call"⟩ := by simp [sharedHost, Laws.IL.header_scope]
  exact named ▸ Laws.IL.element?_unique (by simp [calledScope]) rfl fun other member _ => by
    simpa [calledScope] using member

/-- A called root of a Scope element breaks `PlacedLane.calledApart`. -/
theorem called_scope_rejected : ¬ PlacedLane (calledScope program) (placedState definition) := fun lane => by
  have apart := (lane.calledApart placedCalled (by simp [placedState]) rfl).1 ⟨"Call"⟩ rfl
  simp [calledScope_found, sharedHost, Laws.IL.scope?_scope] at apart

/-- The witnesses' process root is its own instance root. -/
theorem placed_rootRoot : (placedState definition).instanceRoot State.root = State.root := by
  have reading : Laws.State.InstanceIn (placedState definition) State.root (.named (placedState definition).instanceId)
      [{ id := State.root, element := none, position := 0 }] :=
    .root { id := State.root, element := none, position := 0 } (by simp [placedState]) rfl (by simp)
  rw [instanceRoot_chain reading (Laws.State.scopesKeyed_ofScopes _) reading.mem]
  simp [chainRoot]

/-- An `InstanceLinked` edge through a called root breaks instance-root equality: under `calledScope`, `placedCalled`
is of a Scope element, so it links to its parent, the process root, although it roots an instance of its own; the lane
refuses such a called root (`called_scope_rejected`). -/
theorem called_link_rejected :
    Laws.Compensation.InstanceLinked (calledScope program) (placedState definition) calledKey State.root ∧
      (placedState definition).instanceRoot calledKey ≠ (placedState definition).instanceRoot State.root := by
  refine ⟨.parent placedCalled State.root (by simp [placedState]) (by simp [placedCalled])
    (.inr (.inl ⟨⟨"Call"⟩, rfl, by simp [calledScope_found, sharedHost, Laws.IL.scope?_scope]⟩)), ?_⟩
  rw [placed_calledRoot rfl, placed_rootRoot]
  simp [Laws.State.root_eq]

end Witnesses

end Kernel.Proofs.Former
