module

public import Kernel.State

/-! # Laws of the kernel state: its parts

The one description of `State`'s parts the laws and proofs name (`Part`): one per row of DC29's field table
(`Kernel.Laws.State.Fields`) that a `State` or `FeatureSlots` field holds, `FeatureSlots`' rows standing for `slots`, so
that a feature's slot is a part of its own. A part is named as its field is, and `scripts/kernel-fields.lean` fails a
field without a part and a part without a field; `Part.ext_of_agree` fails the build on an `Agree` arm that leaves
a field uncompared. A change keeps what lies outside the parts it writes (`KeptOutside`). Each state operation declares the
parts it writes (`Writes`, proved in `Kernel.Laws.State.Writes`) and each hook of the completion pipeline declares its
own in its owner's laws. The frame records read the state through `Kernel.Proofs.Frame.Clause`, views over parts, and an
operation's clause frame follows from its part write set (`Kernel.Proofs.Frame.KeptBut.ofOutside`).

A write set ranges over content and index parts alike, as DC29's table classifies them. K5b's footprint declarations
(KD2′) take these sets as their write half: a footprint is a set's restriction to content parts, its regions refining a
part by key; the index rows nested inside `.compensation` and `.multiInstanceMap` (DC29's rows below the slot) need
regions below the part. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- A part of `State`: a field of `State` but `slots`, or a field of `FeatureSlots`, named as the field is. -/
inductive Part where
  | instanceId | status | scopeMap | occurrenceMap | batchTokens | queuedTokens | variables | openItems | itemOrdinals | scopeOrdinals | occurrenceOrdinals | issuing | issueNext | issued | activations | completionBase | nextOrder | logicalTimeMs | batchSignals | queuedSignals | writes | transients | batchIntents | outboxes | failure | handledError | interrupted | endRaised | journal | intents | transitions | offerRounds | draft | busyCount | idled | tokensIn | owners | attached | elements | reachIn | reporting | offerSeed | calledIn | leftInstances | refs | parkedMap | parkedIndex | parkedBy | heldMap | multiInstanceMap | touchedBodies | compensation | instances
  deriving DecidableEq, Repr

/-- `t` agrees with `s` on the part `p`. -/
def Part.Agree : Part → State → State → Prop
  | .instanceId, s, t => t.instanceId = s.instanceId
  | .status, s, t => t.status = s.status
  | .scopeMap, s, t => t.scopeMap = s.scopeMap
  | .occurrenceMap, s, t => t.occurrenceMap = s.occurrenceMap
  | .batchTokens, s, t => t.batchTokens = s.batchTokens
  | .queuedTokens, s, t => t.queuedTokens = s.queuedTokens
  | .variables, s, t => t.variables = s.variables
  | .openItems, s, t => t.openItems = s.openItems
  | .itemOrdinals, s, t => t.itemOrdinals = s.itemOrdinals
  | .scopeOrdinals, s, t => t.scopeOrdinals = s.scopeOrdinals
  | .occurrenceOrdinals, s, t => t.occurrenceOrdinals = s.occurrenceOrdinals
  | .issuing, s, t => t.issuing = s.issuing
  | .issueNext, s, t => t.issueNext = s.issueNext
  | .issued, s, t => t.issued = s.issued
  | .activations, s, t => t.activations = s.activations
  | .completionBase, s, t => t.completionBase = s.completionBase
  | .nextOrder, s, t => t.nextOrder = s.nextOrder
  | .logicalTimeMs, s, t => t.logicalTimeMs = s.logicalTimeMs
  | .batchSignals, s, t => t.batchSignals = s.batchSignals
  | .queuedSignals, s, t => t.queuedSignals = s.queuedSignals
  | .writes, s, t => t.writes = s.writes
  | .transients, s, t => t.transients = s.transients
  | .batchIntents, s, t => t.batchIntents = s.batchIntents
  | .outboxes, s, t => t.outboxes = s.outboxes
  | .failure, s, t => t.failure = s.failure
  | .handledError, s, t => t.handledError = s.handledError
  | .interrupted, s, t => t.interrupted = s.interrupted
  | .endRaised, s, t => t.endRaised = s.endRaised
  | .journal, s, t => t.journal = s.journal
  | .intents, s, t => t.intents = s.intents
  | .transitions, s, t => t.transitions = s.transitions
  | .offerRounds, s, t => t.offerRounds = s.offerRounds
  | .draft, s, t => t.draft = s.draft
  | .busyCount, s, t => t.busyCount = s.busyCount
  | .idled, s, t => t.idled = s.idled
  | .tokensIn, s, t => t.tokensIn = s.tokensIn
  | .owners, s, t => t.owners = s.owners
  | .attached, s, t => t.attached = s.attached
  | .elements, s, t => t.elements = s.elements
  | .reachIn, s, t => t.reachIn = s.reachIn
  | .reporting, s, t => t.reporting = s.reporting
  | .offerSeed, s, t => t.offerSeed = s.offerSeed
  | .calledIn, s, t => t.calledIn = s.calledIn
  | .leftInstances, s, t => t.leftInstances = s.leftInstances
  | .refs, s, t => t.refs = s.refs
  | .parkedMap, s, t => t.slots.parkedMap = s.slots.parkedMap
  | .parkedIndex, s, t => t.slots.parkedIndex = s.slots.parkedIndex
  | .parkedBy, s, t => t.slots.parkedBy = s.slots.parkedBy
  | .heldMap, s, t => t.slots.heldMap = s.slots.heldMap
  | .multiInstanceMap, s, t => t.slots.multiInstanceMap = s.slots.multiInstanceMap
  | .touchedBodies, s, t => t.slots.touchedBodies = s.slots.touchedBodies
  | .compensation, s, t => t.slots.compensation = s.slots.compensation
  | .instances, s, t => t.slots.instances = s.slots.instances

theorem Part.Agree.refl (p : Part) (s : State) : p.Agree s s := by cases p <;> rfl

theorem Part.Agree.trans {p : Part} {s u t : State} (first : p.Agree s u) (second : p.Agree u t) : p.Agree s t := by
  cases p <;> exact Eq.trans second first

/-- States that agree on every part are equal, so an `Agree` arm that leaves a field uncompared fails here; two arms that
compare each other's fields still pass. -/
theorem Part.ext_of_agree {s t : State} (agree : ∀ p : Part, p.Agree s t) : t = s := by
  have instanceId := agree .instanceId
  have status := agree .status
  have scopeMap := agree .scopeMap
  have occurrenceMap := agree .occurrenceMap
  have batchTokens := agree .batchTokens
  have queuedTokens := agree .queuedTokens
  have variables := agree .variables
  have openItems := agree .openItems
  have itemOrdinals := agree .itemOrdinals
  have scopeOrdinals := agree .scopeOrdinals
  have occurrenceOrdinals := agree .occurrenceOrdinals
  have issuing := agree .issuing
  have issueNext := agree .issueNext
  have issued := agree .issued
  have activations := agree .activations
  have completionBase := agree .completionBase
  have nextOrder := agree .nextOrder
  have logicalTimeMs := agree .logicalTimeMs
  have batchSignals := agree .batchSignals
  have queuedSignals := agree .queuedSignals
  have writes := agree .writes
  have transients := agree .transients
  have batchIntents := agree .batchIntents
  have outboxes := agree .outboxes
  have failure := agree .failure
  have handledError := agree .handledError
  have interrupted := agree .interrupted
  have endRaised := agree .endRaised
  have journal := agree .journal
  have intents := agree .intents
  have transitions := agree .transitions
  have offerRounds := agree .offerRounds
  have draft := agree .draft
  have busyCount := agree .busyCount
  have idled := agree .idled
  have tokensIn := agree .tokensIn
  have owners := agree .owners
  have attached := agree .attached
  have elements := agree .elements
  have reachIn := agree .reachIn
  have reporting := agree .reporting
  have offerSeed := agree .offerSeed
  have calledIn := agree .calledIn
  have leftInstances := agree .leftInstances
  have refs := agree .refs
  have parkedMap := agree .parkedMap
  have parkedIndex := agree .parkedIndex
  have parkedBy := agree .parkedBy
  have heldMap := agree .heldMap
  have multiInstanceMap := agree .multiInstanceMap
  have touchedBodies := agree .touchedBodies
  have compensation := agree .compensation
  have instances := agree .instances
  dsimp only [Part.Agree] at *
  have slots : t.slots = s.slots := by
    cases hs : s.slots; cases ht : t.slots
    simp only [hs, ht] at parkedMap parkedIndex parkedBy heldMap multiInstanceMap touchedBodies compensation instances
    simp only [FeatureSlots.mk.injEq]
    exact ⟨parkedMap, parkedIndex, parkedBy, heldMap, multiInstanceMap, touchedBodies, compensation, instances⟩
  obtain ⟨⟩ := s
  obtain ⟨⟩ := t
  dsimp only at *
  subst_vars
  rfl

/-- `t` agrees with `s` on every part outside `writes`: the change from `s` to `t` writes only within `writes`. -/
def KeptOutside (writes : List Part) (s t : State) : Prop := ∀ p, p ∉ writes → p.Agree s t

theorem KeptOutside.refl (writes : List Part) (s : State) : KeptOutside writes s s := fun p _ => .refl p s

theorem KeptOutside.mono {writes wider : List Part} {s t : State} (within : ∀ p ∈ writes, p ∈ wider)
    (kept : KeptOutside writes s t) : KeptOutside wider s t :=
  fun p out => kept p fun inside => out (within p inside)

/-- Two changes write within the union of their write sets. -/
theorem KeptOutside.trans {first second : List Part} {s u t : State} (one : KeptOutside first s u)
    (two : KeptOutside second u t) : KeptOutside (first ++ second) s t :=
  fun p out => Part.Agree.trans (one p fun inside => out (List.mem_append_left _ inside))
    (two p fun inside => out (List.mem_append_right _ inside))

/-- Two changes that write within one set write within it. -/
theorem KeptOutside.then {writes : List Part} {s u t : State} (one : KeptOutside writes s u)
    (two : KeptOutside writes u t) : KeptOutside writes s t :=
  fun p out => Part.Agree.trans (one p out) (two p out)

/-! ## The write set of each state operation (`Kernel.Laws.State.Writes` proves them) -/

namespace Writes

def signal : List Part := [.batchSignals]
def issue : List Part := [.issueNext, .issued]
def recordWrites : List Part := [.draft]
def holdTransient : List Part := [.transients]
def setVariable : List Part := [.writes, .variables]
def setUnoffered : List Part := [.variables]
/-- Read off `Laws.State.SameButVariables`, which states the signal queues only together (`allSignals`) and leaves the
intents, the handled Error, the completion base, the clock, the offer seed, the left instances and the transient variables
unstated, so they count as written. -/
def removeVariable : List Part :=
  [.writes, .variables, .transients, .batchSignals, .queuedSignals, .batchIntents, .intents, .handledError, .interrupted, .endRaised,
    .completionBase, .logicalTimeMs, .offerSeed, .leftInstances]
def startReserved : List Part := [.occurrenceMap, .busyCount, .idled, .reporting, .draft]
def closeOwnItems : List Part := [.openItems, .attached, .elements, .busyCount, .reachIn, .reporting, .idled]
def disarm : List Part :=
  [.openItems, .attached, .elements, .occurrenceMap, .refs, .itemOrdinals, .busyCount, .reachIn, .reporting, .idled]
def retain : List Part := [.compensation]
def emit : List Part := [.batchTokens, .busyCount, .reachIn, .reporting]
def park : List Part := [.parkedMap, .parkedIndex, .parkedBy, .busyCount, .idled, .reachIn, .reporting]
def enterScope : List Part :=
  [.issueNext, .issued, .scopeMap, .owners, .variables, .busyCount, .idled, .reachIn, .reporting, .calledIn, .leftInstances]
/-- Read off `Laws.State.Reserves`, which leaves the write log, the intents, the handled Error, the completion base, the
clock, the offer seed, the left instances, the transient variables and the reference index unstated, so they count as written. -/
def reserve : List Part :=
  [.occurrenceMap, .reporting, .issueNext, .issued, .writes, .transients, .batchIntents, .intents, .handledError, .interrupted, .endRaised,
    .completionBase, .logicalTimeMs, .offerSeed, .leftInstances, .refs]
def clearInside : List Part :=
  [.batchTokens, .queuedTokens, .tokensIn, .openItems, .attached, .elements, .itemOrdinals, .occurrenceMap, .refs,
    .scopeMap, .owners, .scopeOrdinals, .occurrenceOrdinals, .variables, .interrupted, .endRaised, .parkedMap, .parkedIndex, .parkedBy, .heldMap,
    .multiInstanceMap, .compensation, .instances, .draft, .calledIn, .leftInstances, .busyCount, .reachIn, .reporting,
    .idled]
/-- Leaving clears inside the scope occurrence, then drops it: within what clearing writes. -/
def leaveScope : List Part := clearInside

end Writes

end Kernel.Laws.State
