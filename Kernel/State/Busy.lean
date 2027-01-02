module

public import Kernel.State.Items
public import Kernel.State.Occurrence

/-! # The busy, token, owner and item indexes' upkeep

How `State.busyCount` (DC21, DC29) moves: one mark per entry that keeps a scope occurrence busy, one fewer per entry
that stops keeping it, and which scope occurrence an open item or an occurrence keeps busy. How `State.tokensIn` moves:
the key of each queued token under the scope occurrence it keeps busy, so a clearing finds the tokens inside a scope
occurrence, and a reader the tokens of one, without a pass over the queue; it is read only as sets, never for an order
(KD7). How `State.owners` moves: each scope occurrence an occurrence owns under its owner, so an owner's scope
occurrences are one lookup; how `State.attached` moves: each open item's key under the occurrence it is attached to, so
a host's attached items are one lookup, and `State.elements`, each open item's key under its element's, so the items of
one element within a scope occurrence are one key range. Its TypeScript pair is `state/busy.ts`.
-/

public section

namespace Kernel

/-- `count` with one more busy mark on each of `scopes`, repeats counted (`State.busyCount`). -/
abbrev busyMark (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId) :
    TreeMap ScopeOccurrenceId Nat compare :=
  countMark count scopes

/-- `count` with one busy mark fewer on each of `scopes`, a count reaching zero erased (`State.busyCount`). -/
abbrev busyUnmark (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId) :
    TreeMap ScopeOccurrenceId Nat compare :=
  countUnmark count scopes

/-- The called-instance index's shape (`State.calledIn`, DC21, DC24): how many standing scope occurrences call each process
instance name, with no entry for a count of zero, so whether a name is called is one lookup. -/
abbrev CalledIndex := TreeMap InstanceName Nat compare

/-- The names the process instances a closure left had (`State.leftInstances`): a set, emptied at commit. -/
abbrev LeftInstances := TreeMap InstanceName Unit compare

/-- `left` with `names` added. -/
def leftRecord (left : LeftInstances) (names : List InstanceName) : LeftInstances :=
  names.foldl (fun left name => left.insert name ()) left

/-- The idle reports' shape (`State.idled`): under each issuer (`State.issuing`), the scope occurrences a writer
unmarked or entered while it issued. Keyed by the issuer, not by when, so two units' reports land alike in either
order (`Laws.Step.scope_entries_commute`). -/
abbrev IdleReports := TreeMap UnitKey (TreeMap ScopeOccurrenceId Unit compare) compare

/-- `reports` with `scopes` added under `issuer`, unchanged when `scopes` is empty. -/
def idleInsert (reports : IdleReports) (issuer : UnitKey) (scopes : List ScopeOccurrenceId) : IdleReports :=
  if scopes.isEmpty then reports
  else reports.insert issuer (scopes.foldl (fun set scope => set.insert scope ()) (reports.getD issuer ∅))

/-- `reports` with `scopes` other than the root (`State.root`) reported under `issuer`. The root is never indexed
(`Step.idleScope?` skips it), and a closure that moves tokens in the root unmarks it at almost every writer, so
reporting it would insert into the per-issuer map several times a micro-step (K13e, 2026-11-29: the loop witness
1.18× slower than without the reports, 1.07× once the root is skipped, as without them). -/
def idleReport (reports : IdleReports) (issuer : UnitKey) (scopes : List ScopeOccurrenceId) : IdleReports :=
  idleInsert reports issuer (scopes.filter (· != ScopeOccurrenceId.ofSegments []))

/-- Every scope occurrence `reports` holds under any unit, a list whose every reader collects it into a set
(`Step.IdleRanked.seeded`, `Step.idleCandidates`), so the order of the units, which is no order of entry, is read
nowhere (KD7). -/
def idleReportedScopes (reports : IdleReports) : List ScopeOccurrenceId :=
  reports.toList.flatMap fun (_, reported) => reported.keys

/-- A committed state's idle reports (`Laws.State.IdleTracked`): `scopes` other than the root that `count` holds idle,
under the seed unit, which no micro-step runs as, so a closure's reports never land there. Its callers leave out the
frames (`ScopeOccurrence.frame`): every waiting occurrence's is idle, so each input would pass over all of them. -/
def idleSeed (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId) : IdleReports :=
  idleReport ∅ (.ofRoot .seed) (scopes.filter fun scope => count.getD scope 0 == 0)

/-- The token index's shape (`State.tokensIn`): under each scope occurrence, the keys of the queued tokens that keep it
busy. -/
abbrev TokenIndex := TreeMap ScopeOccurrenceId (TreeMap UnitKey Unit compare) compare

/-- `index` with `unit` under `scope`. -/
def tokensAdd (index : TokenIndex) (scope : ScopeOccurrenceId) (unit : UnitKey) : TokenIndex :=
  index.insert scope ((index.getD scope ∅).insert unit ())

/-- `index` without `unit` under `scope`, a scope occurrence left with no key erased. -/
def tokensDrop (index : TokenIndex) (scope : ScopeOccurrenceId) (unit : UnitKey) : TokenIndex :=
  let rest := (index.getD scope ∅).erase unit
  if rest.isEmpty then index.erase scope else index.insert scope rest

/-- `index` without `unit` under the scope occurrence `old` names, the one the token a writer replaces or takes kept
busy, if any. -/
def tokensReplaced (index : TokenIndex) (old : Option ScopeOccurrenceId) (unit : UnitKey) : TokenIndex :=
  match old with
  | some scope => tokensDrop index scope unit
  | none => index

/-- One step of `tokensTake`: the keys under `scope` moved out of the index, beside the scope occurrence each was under. -/
def tokensTakeOne (taken : TokenIndex × List UnitKey × List ScopeOccurrenceId) (scope : ScopeOccurrenceId) :
    TokenIndex × List UnitKey × List ScopeOccurrenceId :=
  let held := (taken.1.getD scope ∅).keys
  (taken.1.erase scope, held ++ taken.2.1, held.map (fun _ => scope) ++ taken.2.2)

/-- The keys under the scope occurrences `scopes`, each read once however often `scopes` names it: the index without
them, their keys, and the scope occurrence each key was under. -/
def tokensTake (index : TokenIndex) (scopes : List ScopeOccurrenceId) :
    TokenIndex × List UnitKey × List ScopeOccurrenceId :=
  scopes.foldl tokensTakeOne (index, [], [])

/-- The owner index's shape (`State.owners`): under each occurrence that owns one, the scope occurrences it owns, as
`TokenIndex` keeps the tokens under each scope occurrence; no occurrence keeps an empty set. -/
abbrev OwnerIndex := TreeMap OccurrenceId (TreeMap ScopeOccurrenceId Unit compare) compare

/-- `index` with `scope` under `owner`, if it names one (`tokensAdd`'s shape). -/
def ownersPut (index : OwnerIndex) (scope : ScopeOccurrenceId) : Option OccurrenceId → OwnerIndex
  | some owner => index.insert owner ((index.getD owner ∅).insert scope ())
  | none => index

/-- `index` without `scope` under `owner`, if it names one, an owner left with no scope occurrence erased
(`tokensDrop`'s shape). -/
def ownersDrop (index : OwnerIndex) (scope : ScopeOccurrenceId) : Option OccurrenceId → OwnerIndex
  | some owner =>
    let rest := (index.getD owner ∅).erase scope
    if rest.isEmpty then index.erase owner else index.insert owner rest
  | none => index

/-- The scope occurrences of `scopes` the occurrence `owner` owns, in key order: the set under `owner` in `index`
(DC21), each looked up by key and kept only if it names `owner`, so what it reads needs no invariant. -/
def ownedIn (index : OwnerIndex) (scopes : ScopeMap) (owner : OccurrenceId) : List ScopeOccurrence :=
  (index.getD owner ∅).keys.filterMap fun scope => (scopes[scope]?).filter (·.occurrence == some owner)

/-- The owner index of `scopes`, built in one pass: what the commit's renaming writes, as it renames every scope
occurrence, and what a host restores a decoded state's index to. -/
def ownersOf (scopes : ScopeMap) : OwnerIndex :=
  scopes.foldl (fun index scope entry => ownersPut index scope entry.occurrence) ∅

/-- An index of the open items by a key each may name (DC21): under each key, the keys of the open items that name it,
as `OwnerIndex` keeps an owner's scope occurrences; no key keeps an empty set. `State.attached` indexes the items by the
occurrence they are attached to, `State.elements` by their element (`OpenItem.byElement`). -/
abbrev ItemIndex (κ : Type) [Ord κ] := TreeMap κ (TreeMap ItemKey Unit compare) compare

section ItemIndex

variable {κ : Type} [Ord κ] [Std.TransOrd κ]

/-- `index` with the item key `item` under `k`, if it names one (`ownersPut`'s shape). -/
def itemsPut (index : ItemIndex κ) (item : ItemKey) : Option κ → ItemIndex κ
  | some k => index.insert k ((index.getD k ∅).insert item ())
  | none => index

/-- `index` without the item key `item` under `k`, if it names one, a key left with no item erased (`ownersDrop`'s
shape). -/
def itemsDrop (index : ItemIndex κ) (item : ItemKey) : Option κ → ItemIndex κ
  | some k =>
    let rest := (index.getD k ∅).erase item
    if rest.isEmpty then index.erase k else index.insert k rest
  | none => index

/-- The items of `items` that `index` holds under `k`, in key order, each looked up by key and kept only if `named` names
`k`, so what it reads needs no invariant (`ownedIn`'s shape). -/
def itemsIn [DecidableEq κ] (index : ItemIndex κ) (items : OpenItems) (named : OpenItem → Option κ) (k : κ) :
    List OpenItem :=
  (index.getD k ∅).keys.filterMap fun key => (items[key]?).filter (named · == some k)

/-- The index of `items` by `named`, built in one pass: what the commit's renaming writes, as it renames every item, and
what a host restores a decoded state's index to (`ownersOf`'s shape). -/
def itemsOf (named : OpenItem → Option κ) (items : OpenItems) : ItemIndex κ :=
  items.foldl (fun index key item => itemsPut index key (named item)) ∅

end ItemIndex

/-- The key `State.elements` indexes an open item under: its element's identifier. -/
def OpenItem.byElement (item : OpenItem) : Option String := some item.element.value

/-- The scope occurrence an open item keeps busy, none for a passive one (`State.busyScopes`). -/
def OpenItem.busy (item : OpenItem) : List ScopeOccurrenceId := if item.passive then [] else [item.scope]

/-- The scope occurrence an occurrence keeps busy once begun (`State.busyScopes`). -/
def Occurrence.busy (occurrence : Occurrence) : List ScopeOccurrenceId := if occurrence.begun then [occurrence.scope] else []

/-- Where an open item stands as a position (`OpenItem.elementReach`): an attached item, a boundary's or an Event-Based
Gateway arm's subscription, at its host's element, as CIB keeps a boundary's subscription on an event-scope execution no
join reads and an arm's on the gateway's execution (R-36); any other at its own element. So the one item at a boundary's
key is the boundary's `finish` job (`Feature.Flow.positionFlows`), an `after` job standing on its flow (`OpenItem.reachKey`). -/
def OpenItem.positionElement (item : OpenItem) : ElementId :=
  (item.attachedTo.map (·.element)).getD item.element

/-- The key an open item stands under as a position: an `after` job's flow (`OpenItem.committedFlow`), which its token is
committed to, as a queued token's and a suspended completion's selected flows are (BPMN 2.0.2 Table 13.3: the token's
own path; CIB within the creating command, `InclusiveGatewayActivityBehavior.java:132-135`; after a reload CIB starts
from the element, D10's CIB-DEV candidate); any other item at its position element (`OpenItem.positionElement`). A
change of kind can move it, so `State.rekindItem` moves the reach index with it. -/
def OpenItem.reachKey (item : OpenItem) : ReachKey :=
  match item.committedFlow with
  | some flow => .flow flow
  | none => .element item.positionElement

/-- A non-passive open item is a position in its scope occurrence (`State.reachIn`) under its key (`OpenItem.reachKey`). -/
def OpenItem.elementReach (item : OpenItem) : List (ScopeOccurrenceId × ReachKey) :=
  if item.passive then [] else [(item.scope, item.reachKey)]

/-- A child scope occurrence with an element is a position of that element in its parent (`State.reachIn`). -/
def ScopeOccurrence.elementReach (scope : ScopeOccurrence) : List (ScopeOccurrenceId × ReachKey) :=
  match scope.parent, scope.element with
  | some parent, some element => [(parent, .element element)]
  | _, _ => []

end Kernel
