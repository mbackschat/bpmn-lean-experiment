module

public import Kernel.State

/-! # State: renaming at commit (DC12)

The renaming `Kernel.Step.compact` applies to every identity a committed state holds, by an issue renaming `r` that
fixes every committed issue: scope occurrence keys, occurrence keys and item keys, wherever the state holds them. Part of
the State layer, since it writes the state's families (guard 17); `Kernel.Step` chooses `r` and renames continuations.
-/

public section

namespace Kernel

section Touched

variable {κ ν : Type} [Ord κ] [Std.TransOrd κ]

/-- The entries of `m` under the keys `touched`, each looked up once, in the order of `touched`. -/
@[expose] def foundEntries (touched : List κ) (m : TreeMap κ ν compare) : List (κ × ν) :=
  touched.filterMap fun k => (m[k]?).map (k, ·)

/-- The entries of `m` the commit may move, from the smaller source: when `m` holds at most `bound` entries, its entries
whose key `moves`, in one walk, else the keys `touched ()` names, each looked up, built only then, so a commit pays for
the fewer of its entries and its keys (`bound`, how many keys `touched ()` lists). Each source holds every entry a moving
key names wherever `touched ()` lists every such key (`Laws.State.Keyed.TouchedCovers`). -/
@[expose] def touchedFound (moves : κ → Bool) (bound : Nat) (touched : Unit → List κ) (m : TreeMap κ ν compare) :
    List (κ × ν) :=
  if m.size ≤ bound then m.toList.filter (moves ·.1) else foundEntries (touched ()) m

/-- `m` with every entry moved by `move`, inserted into an empty map in `m`'s key order. -/
@[expose] def moveAll (move : κ → ν → κ × ν) (m : TreeMap κ ν compare) : TreeMap κ ν compare :=
  m.foldl (fun acc k v => acc.insert (move k v).1 (move k v).2) ∅

/-- `m` with its entries `found` replaced by `moved`: their keys erased, then each moved entry inserted, every other
entry kept, so a commit pays for the entries it touched, not for the map. It is the full move (`moveAll`) wherever
`moved` is `found` moved, which are the entries of the keys that move, and the move fixes every other entry and keeps
the entries' keys apart (`Laws.State.Keyed.MovedAt.moveFound_eq`). -/
@[expose] def moveFound (found moved : List (κ × ν)) (m : TreeMap κ ν compare) : TreeMap κ ν compare :=
  moved.foldl (fun map entry => map.insert entry.1 entry.2) (found.foldl (fun kept entry => kept.erase entry.1) m)

end Touched

section Rename

variable (r : Issue → Issue)

/-- `renameScope`'s walk down `scope`, whose segments are `segments`, reusing each parent's spine. -/
def renameWalk : (segments : List ScopeSegment) → (scope : ScopeOccurrenceId) → scope.segments = segments →
    ScopeOccurrenceId
  | [], scope, _ => scope
  | segment :: rest, scope, same =>
    match segment.ordinal with
    | .committed _ => scope
    | .fresh _ _ => (renameWalk rest (scope.up same) rfl).child segment.element (r segment.ordinal)

/-- `scope` with every fresh segment renamed by `r`. A committed segment has only committed segments above it, since a
scope occurrence entered in a closure is entered in one that stands, so the walk stops at the first committed segment
and a committed key is returned as it is. -/
def renameScope (scope : ScopeOccurrenceId) : ScopeOccurrenceId := renameWalk r scope.segments scope rfl

def renameId (id : OccurrenceId) : OccurrenceId :=
  { id with scope := renameScope r id.scope, ordinal := r id.ordinal }

def renameItemKey (key : ItemKey) : ItemKey := { key with occurrence := renameId r key.occurrence, ordinal := r key.ordinal }

/-- A public key with its process instance's name and its activation committed. -/
def renameKey (key : OccurrenceKey) : OccurrenceKey :=
  { key with processInstanceId := key.processInstanceId.rename r, activation := r key.activation }

def renameName (name : OccurrenceName) : OccurrenceName :=
  { name with processInstanceId := name.processInstanceId.rename r, activation := r name.activation }

def renameFailure (failure : InstanceFailure) : InstanceFailure :=
  { failure with occurrence := renameName r failure.occurrence
                 related := failure.related.map fun (role, name) => (role, renameName r name) }

def renameCompensable (record : Compensable) : Compensable :=
  { record with scope := renameScope r record.scope, occurrence := renameKey r record.occurrence
                children := record.children.map fun child => { child with occurrence := renameKey r child.occurrence } }

def renameResume : Resume → Resume
  | .complete occurrence leave => .complete (renameId r occurrence) leave
  | .occur element scope leave => .occur element (renameScope r scope) leave
  | .group context => .group (renameScope r context)

def renameIteration : Iteration → Iteration
  | .active scope => .active (renameScope r scope)
  | .waiting => .waiting
  | .completed output => .completed output

/-- A compensation run renamed by `r`. -/
def renameRun (run : CompensationRun) : CompensationRun :=
  { run with scope := renameScope r run.scope, trigger := renameName r run.trigger, pending := run.pending.map (renameCompensable r)
             running := run.running.map fun (context, record) => (renameScope r context, renameCompensable r record)
             leave := run.leave.map (renameId r), resume := run.resume.map (renameResume r) }

/-- The compensation runs a commit may move, from the smaller of the runs and the closure's marks: those it wrote
(`Compensations.touchedRuns`), since only they may hold an identity it issued (`Laws.State.TouchedCommitted`). -/
def touchedRunsOf (compensation : Compensations) : List CompensationRun :=
  let marks := compensation.touchedRuns
  (touchedFound marks.contains marks.size (fun _ => marks.keys) compensation.runMap).map fun (key, record) =>
    record.toRun key

def renameSlots (slots : FeatureSlots) : FeatureSlots :=
  let parkedMap := slots.parkedMap.foldl (fun renamed occurrence flow => renamed.insert (renameId r occurrence) flow) ∅
  { parkedMap
    -- the parking order index moves only at the arrivals the closure issued, which `renameState` reads off the issue
    -- table (`renameParkedIndex`)
    parkedIndex := slots.parkedIndex
    -- keyed by unit keys, so empty at the commit (`Step.orderJournal`), as `renameState` says of every such family
    parkedBy := slots.parkedBy
    heldMap := slots.heldMap.foldl (fun renamed occurrence scope => renamed.insert (renameId r occurrence) (renameScope r scope)) ∅
    multiInstanceMap := slots.multiInstanceMap.foldl (fun renamed occurrence record => renamed.insert (renameId r occurrence)
      { record with scope := renameScope r record.scope, iterations := record.iterations.map fun _ => renameIteration r
                    active := record.active.foldl (fun renamed scope items => activeMerge renamed (renameScope r scope) items) ∅ }) ∅
    -- only the runs and records the closure wrote may hold an identity it issued: the runs move through the slot's
    -- primitives, which shift the indexes at them alone
    compensation :=
      let found := touchedRunsOf slots.compensation
      { slots.compensation.moveRuns found (found.map (renameRun r)) with
        retained := let kept := slots.compensation.retained.length - slots.compensation.touchedRetained
          slots.compensation.retained.take kept ++ (slots.compensation.retained.drop kept).map (renameCompensable r)
        touchedRuns := ∅, touchedRetained := 0 }
    instances := slots.instances.map fun data => { data with root := renameScope r data.root }
    -- the closure's marks, which only the renaming commit reads (`renameTouched`)
    touchedBodies := ∅ }

/-- The occurrence keys of the fresh occurrence issues of `issued`, each from its claim's scope occurrence and element,
as `Laws.State.OrdinalIssued` ties a fresh ordinal to them: the only keys the commit's renaming moves. -/
def freshOccurrences (issued : TreeMap Issue ClaimSlot compare) : List OccurrenceId :=
  issued.toList.filterMap fun (issue, slot) => match issue, slot with
    | .fresh _ _, .occurrence slot => some { scope := slot.parent, element := slot.element, ordinal := issue }
    | _, _ => none

/-- The scope occurrence keys of the fresh scope issues of `issued`, each its claim's parent's child of its element, as
`Laws.State.ScopeIssued` ties every fresh scope occurrence key to its claim: the only scope occurrence keys the commit's
renaming moves. -/
def touchedScopes (issued : TreeMap Issue ClaimSlot compare) : List ScopeOccurrenceId :=
  issued.toList.filterMap fun (issue, slot) => match issue, slot with
    | .fresh _ _, .scope slot => some (slot.parent.child slot.element issue)
    | _, _ => none

/-- The item keys of the fresh item issues of `issued`, one per role, as `Laws.State.ItemIssued` ties every fresh item
ordinal to its claim: the only item keys the commit's renaming moves. -/
def touchedItems (issued : TreeMap Issue ClaimSlot compare) : List ItemKey :=
  issued.toList.flatMap fun (issue, slot) => match issue, slot with
    | .fresh _ _, .item occurrence =>
      [{ occurrence, role := .wait, ordinal := issue }, { occurrence, role := .subscription, ordinal := issue }]
    | _, _ => []

/-- How many fresh scope occurrence, occurrence and item issues an issue table holds, each family's bound on the keys
the commit may move (`touchedFoundOf`). -/
structure IssueCounts where
  scopes : Nat := 0
  occurrences : Nat := 0
  items : Nat := 0

/-- The fresh issues of `issued` counted per claim, in one walk that builds no key. -/
def issueCounts (issued : TreeMap Issue ClaimSlot compare) : IssueCounts :=
  issued.foldl (fun counts issue slot => match issue, slot with
    | .fresh _ _, .scope _ => { counts with scopes := counts.scopes + 1 }
    | .fresh _ _, .occurrence _ => { counts with occurrences := counts.occurrences + 1 }
    | .fresh _ _, .item _ => { counts with items := counts.items + 1 }
    | _, _ => counts) {}

/-- The arrivals of `parked` the commit's renaming may move, from the smaller source: the map's keys of fresh issue when
it is no larger than the issue table `issued`, else the table's fresh occurrence keys (`freshOccurrences`), so a commit
pays for the fewer of its parked arrivals and its issues. Either holds every key the renaming moves. -/
def touchedArrivals (parked : ParkedMap) (issued : TreeMap Issue ClaimSlot compare) : List OccurrenceId :=
  if parked.size ≤ issued.size then
    parked.toList.filterMap fun (occurrence, _) => if occurrence.ordinal.isFresh then some occurrence else none
  else freshOccurrences issued

/-- The parking order index `index` of `parked` renamed at the arrivals `touched`: their places erased, then their
renamed places inserted, every other place kept, so a commit pays for the closure's issues, not for the map
(`Laws.State.renameParkedIndex_covers`, where `r` moves no untouched arrival). -/
def renameParkedIndex (parked : ParkedMap) (index : ParkedIndex) (touched : List OccurrenceId) : ParkedIndex :=
  touched.foldl (fun index id => (parked[id]?).elim index fun flow =>
      index.insert (Parked.placeAt 0 { occurrence := renameId r id, flow }) ())
    (touched.foldl (fun index id => (parked[id]?).elim index fun flow =>
      index.erase (Parked.placeAt 0 { occurrence := id, flow })) index)

def renameCause : Cause → Cause
  | .idle scope => .idle (renameScope r scope)
  | .input tag => .input tag
  | .signal name => .signal name
  | .arrive flow => .arrive flow

def renameTransition (transition : Transition) : Transition :=
  { transition with cause := renameCause r transition.cause, owner := renameScope r transition.owner
                    started := transition.started.map fun fact =>
                      { fact with owner := renameScope r fact.owner, occurrence := renameKey r fact.occurrence }
                    ended := transition.ended.map fun (key, terminal) => (renameKey r key, terminal)
                    ready := transition.ready.map (renameKey r) }

/-- The entries of the families the commit may move, as it finds them (`touchedFound`), the parked arrivals looked up
at the arrivals the renaming may move (`touchedArrivals`). -/
structure TouchedFound where
  counts : IssueCounts
  scopes : List (ScopeOccurrenceId × ScopeOccurrence)
  occurrences : List (OccurrenceId × Occurrence)
  items : List (ItemKey × OpenItem)
  arrivals : List OccurrenceId
  parked : List (OccurrenceId × FlowId)
  held : List (OccurrenceId × ScopeOccurrenceId)

/-- The entries of `state` its commit may move, each family's from the smaller of the family and the issue table: the
scope occurrences, occurrences and items the closure issued (`touchedScopes`, `freshOccurrences`, `touchedItems`) and
the parked arrivals and held occurrences among them. -/
def touchedFoundOf (state : State) : TouchedFound :=
  let counts := issueCounts state.issued
  let arrivals := if state.slots.parkedMap.isEmpty then [] else touchedArrivals state.slots.parkedMap state.issued
  { counts
    scopes := touchedFound ScopeOccurrenceId.fresh counts.scopes (fun _ => touchedScopes state.issued) state.scopeMap
    occurrences := touchedFound (·.ordinal.isFresh) counts.occurrences (fun _ => freshOccurrences state.issued)
      state.occurrenceMap
    items := touchedFound (·.ordinal.isFresh) (2 * counts.items) (fun _ => touchedItems state.issued) state.openItems
    arrivals, parked := foundEntries arrivals state.slots.parkedMap
    held := touchedFound (·.ordinal.isFresh) counts.occurrences (fun _ => freshOccurrences state.issued)
      state.slots.heldMap }

/-- The entries of the families the indexes count. -/
structure TouchedEntries where
  scopes : List ScopeOccurrence
  occurrences : List Occurrence
  items : List OpenItem
  parked : List Parked
  held : List Held

/-- The entries found, as the indexes count them. -/
def TouchedFound.countedEntries (found : TouchedFound) : TouchedEntries :=
  { scopes := found.scopes.map (·.2), occurrences := found.occurrences.map (·.2), items := found.items.map (·.2)
    parked := found.parked.map fun (occurrence, flow) => { occurrence, flow }
    held := found.held.map fun (occurrence, scope) => { occurrence, scope } }

/-- What the entries keep busy (`State.busyScopes`' terms). -/
def TouchedEntries.touchedBusy (entries : TouchedEntries) : List ScopeOccurrenceId :=
  entries.items.flatMap OpenItem.busy ++ entries.occurrences.flatMap Occurrence.busy ++
    entries.scopes.filterMap (·.parent) ++ entries.parked.map (·.occurrence.scope) ++ entries.held.map (·.scope)

/-- The positions the entries count (`State.reachEntries`' terms). -/
def TouchedEntries.touchedReach (entries : TouchedEntries) : List (ScopeOccurrenceId × ReachKey) :=
  entries.items.flatMap OpenItem.elementReach ++ entries.scopes.flatMap ScopeOccurrence.elementReach ++
    entries.parked.flatMap Parked.reach ++ entries.held.flatMap Held.reach

/-- A scope occurrence renamed by `r`. -/
def renameScopeOccurrence (scope : ScopeOccurrence) : ScopeOccurrence :=
  { scope with id := renameScope r scope.id, position := r scope.position, occurrence := scope.occurrence.map (renameId r)
               calledInstance := scope.calledInstance.map (·.rename r) }

/-- An occurrence renamed by `r`, its position by `position` and its continuation by `continuation`. -/
def renameOccurrence (position : Issue → Issue) (continuation : Continuation → Continuation) (occurrence : Occurrence) :
    Occurrence :=
  { occurrence with id := renameId r occurrence.id, scope := renameScope r occurrence.scope
                    position := position occurrence.position, continuation := continuation occurrence.continuation
                    activation := r occurrence.activation }

/-- An open item renamed by `r`. -/
def renameOpenItem (item : OpenItem) : OpenItem :=
  { item with id := renameItemKey r item.id, position := r item.position, scope := renameScope r item.scope
              attachedTo := item.attachedTo.map (renameId r) }

/-- The entries found, moved as the commit moves each family (`renameTouched`). -/
def TouchedFound.renameFound (position : Issue → Issue) (continuation : Continuation → Continuation)
    (found : TouchedFound) : TouchedFound :=
  { counts := found.counts
    scopes := found.scopes.map fun (_, scope) => let scope := renameScopeOccurrence r scope; (scope.id, scope)
    occurrences := found.occurrences.map fun (_, occurrence) =>
      let occurrence := renameOccurrence r position continuation occurrence; (occurrence.id, occurrence)
    items := found.items.map fun (_, item) => let item := renameOpenItem r item; (item.id, item)
    arrivals := found.arrivals
    parked := found.parked.map fun (occurrence, flow) => (renameId r occurrence, flow)
    held := found.held.map fun (occurrence, scope) => (renameId r occurrence, renameScope r scope) }

/-- The idle reports' seed set with the touched scope occurrences `scopes` it holds renamed: a committed state reports
its idle scope occurrences under the seed unit alone (`Step.orderJournal`), and the renaming keeps every count. Every
one held is erased before any is put back renamed, so no renamed one is erased (`Laws.State.mem_renameIdled`). -/
def renameIdled (scopes : List ScopeOccurrenceId) (idled : IdleReports) : IdleReports :=
  match idled[UnitKey.ofRoot .seed]? with
  | none => idled
  | some seeded =>
    let held := scopes.filter seeded.contains
    idled.insert (.ofRoot .seed) (held.foldl (fun kept scope => kept.insert (renameScope r scope) ())
      (held.foldl (fun kept scope => kept.erase scope) seeded))

/-- `renamed`, the renamed content of `state`, with the indexes `state` keeps moved at the touched entries `old`, which
the renaming makes `new`: their contributions unmarked and the renamed ones marked, every other entry's kept, so a
commit pays for its touched entries, not for the state (DC21). -/
def renameIndexes (old new : TouchedEntries) (state renamed : State) : State :=
  { renamed with
    busyCount := busyUnmark (busyMark state.busyCount new.touchedBusy) old.touchedBusy
    reachIn := reachUnmark (reachMark state.reachIn new.touchedReach) old.touchedReach
    calledIn := countUnmark (countMark state.calledIn (new.scopes.filterMap (·.calledInstance)))
      (old.scopes.filterMap (·.calledInstance))
    owners := new.scopes.foldl (fun index scope => ownersPut index scope.id scope.occurrence)
      (old.scopes.foldl (fun index scope => ownersDrop index scope.id scope.occurrence) state.owners)
    attached := new.items.foldl (fun index item => itemsPut index item.id item.attachedTo)
      (old.items.foldl (fun index item => itemsDrop index item.id item.attachedTo) state.attached)
    elements := new.items.foldl (fun index item => itemsPut index item.id item.byElement)
      (old.items.foldl (fun index item => itemsDrop index item.id item.byElement) state.elements)
    idled := renameIdled r (old.scopes.map (·.id)) state.idled }

/-- Whether the closure issued at least as many identities as the state holds entries in the families the commit
renames: then the commit renames every entry and recounts every index (`recountIndexes`), which costs no more than the
issues it numbers and compares no fresh key; else it renames only the entries it touched (`renameTouched`). -/
def bulkRename (state : State) : Bool :=
  state.scopeMap.size + state.occurrenceMap.size + state.openItems.size + state.slots.parkedMap.size +
    state.slots.heldMap.size ≤ state.issued.size

/-- `renamed` with the busy, owner, attachment, element, reach, called-instance and idle indexes recounted and rebuilt
from its entries, in one pass over them. -/
def recountIndexes (renamed : State) : State :=
  let counted := busyMark ∅ renamed.busyScopes
  { renamed with busyCount := counted, owners := ownersOf renamed.scopeMap
                 attached := itemsOf (·.attachedTo) renamed.openItems, elements := itemsOf (·.byElement) renamed.openItems
                 reachIn := reachMark ∅ renamed.reachEntries, calledIn := countMark ∅ (renamed.scopes.filterMap (·.calledInstance))
                 idled := idleSeed counted (renamed.scopes.map (·.id)) }

/-- `state` with every identity but its indexes' renamed by `r`, every family walked: `renameState`'s content. -/
def renamedContent (position : Issue → Issue) (continuation : Continuation → Continuation) (state : State) : State :=
  { state with
    scopeMap := state.scopeMap.foldl (fun renamed _ scope =>
      let scope := { scope with id := renameScope r scope.id, position := r scope.position, occurrence := scope.occurrence.map (renameId r)
                                calledInstance := scope.calledInstance.map (·.rename r) }
      renamed.insert scope.id scope) ∅
    occurrenceMap := state.occurrenceMap.foldl (fun renamed _ occurrence =>
      let occurrence := { occurrence with id := renameId r occurrence.id, scope := renameScope r occurrence.scope
                                          position := position occurrence.position, continuation := continuation occurrence.continuation
                                          activation := r occurrence.activation }
      renamed.insert occurrence.id occurrence) ∅
    variables := state.variables.foldl (fun renamed scope entries => renamed.insert (renameScope r scope) entries) ∅
    openItems := state.openItems.foldl (fun renamed _ item =>
      let item := { item with id := renameItemKey r item.id, position := r item.position, scope := renameScope r item.scope
                              attachedTo := item.attachedTo.map (renameId r) }
      renamed.insert item.id item) ∅
    -- with no arrival parked there is nothing to move, and the issue table is not walked
    slots := { renameSlots r state.slots with
      parkedIndex := if state.slots.parkedMap.isEmpty then state.slots.parkedIndex
        else renameParkedIndex r state.slots.parkedMap state.slots.parkedIndex (touchedArrivals state.slots.parkedMap state.issued) }
    offerSeed := state.offerSeed.map (renameScope r)
    journal := state.journal.map (renameTransition r)
    intents := state.intents.map fun intent => { intent with origin := renameName r intent.origin }
    failure := state.failure.map (renameFailure r) }

/-- `r` applied to every identity a committed state holds, every family walked: the specification the commit's
renaming (`renameTouched`) meets wherever the renaming fixes every untouched entry (`Laws.Step.compact_eq_spec`). Its
scope occurrences (their called instances' names), occurrences (their activations, their continuations through
`continuation`, which `Kernel.Step` supplies, since only it matches on `Continuation`, and their order positions through
`position`, since an occurrence's pending position is its identity's issue, which `r` numbers as an ordinal), variable
sets, open items, slots, offer seed, journal, intents and failure. The counters are keyed by committed keys already
(`Step.advanceCounters` inserts renamed ones), and the families keyed by unit keys are empty (`Step.orderJournal`) but
the idle reports' seed unit. The indexes are recounted where the closure issued at least as much as the state holds
(`bulkRename`, `recountIndexes`), else moved at the touched entries (`renameIndexes`). -/
def renameState (position : Issue → Issue) (continuation : Continuation → Continuation) (state : State) : State :=
  let found := touchedFoundOf state
  let renamed := renamedContent r position continuation state
  if bulkRename state then recountIndexes renamed
  else renameIndexes r found.countedEntries (found.renameFound r position continuation).countedEntries state renamed

/-- A Multi-Instance record renamed at the scope occurrences `scopes`: its own scope occurrence, and each running
instance whose scope occurrence moves, in its active index and its instances (`Laws.State.Coherent`), found from the
smaller of the index and `scopes` (`touchedFound`), not by a pass over the record's instances. -/
def renameRecordAt (scopes : List ScopeOccurrenceId) (record : MultiInstanceRecord) : MultiInstanceRecord :=
  let moved := touchedFound ScopeOccurrenceId.fresh scopes.length (fun _ => scopes) record.active
  { record with
    scope := renameScope r record.scope
    iterations := moved.foldl (fun iterations entry =>
      entry.2.foldl (fun iterations item _ => iterations.modify item (renameIteration r)) iterations) record.iterations
    active := moved.foldl (fun active entry => activeMerge active (renameScope r entry.1) entry.2)
      (moved.foldl (fun active entry => active.erase entry.1) record.active) }

/-- The Multi-Instance bodies `slots`' commit may move, from the smaller of the records and the closure's issued
occurrences and marks (`occurrences`, how many it issued): those the closure wrote (`FeatureSlots.touchedBodies`) or
issued. -/
def touchedBodiesOf (issued : TreeMap Issue ClaimSlot compare) (occurrences : Nat) (slots : FeatureSlots) :
    List (OccurrenceId × MultiInstanceRecord) :=
  let marks := slots.touchedBodies
  touchedFound (fun body => body.ordinal.isFresh || marks.contains body) (occurrences + marks.size)
    (fun _ => marks.keys ++ (freshOccurrences issued).filter (!marks.contains ·)) slots.multiInstanceMap

/-- The slots renamed at the entries `found`, which the commit moves to `moved` (`moveFound`): parked arrivals, held
occurrences, and the Multi-Instance records the closure wrote or issued (`touchedBodiesOf`), each running instance
renamed at the scope occurrences the closure issued (`touchedScopes`), standing or not, since a record may list an
instance its completion has left before the record is written back (`Feature.MultiInstance.instanceCompleted`); the
compensation runs and records the closure wrote (`renameSlots`, `touchedRunsOf`) and the called instances walked,
whose count no index bounds; the closure's marks emptied. -/
def renameSlotsAt (issued : TreeMap Issue ClaimSlot compare) (found moved : TouchedFound) (slots : FeatureSlots) :
    FeatureSlots :=
  let walked := renameSlots r slots
  let claims := touchedScopes issued
  let bodies := touchedBodiesOf issued found.counts.occurrences slots
  { walked with
    parkedMap := moveFound found.parked moved.parked slots.parkedMap
    parkedIndex := if slots.parkedMap.isEmpty then slots.parkedIndex
      else renameParkedIndex r slots.parkedMap slots.parkedIndex found.arrivals
    heldMap := moveFound found.held moved.held slots.heldMap
    multiInstanceMap := moveFound bodies
      (bodies.map fun (body, record) => (renameId r body, renameRecordAt r claims record)) slots.multiInstanceMap }

/-- The commit's renaming (DC12, DC21): `renameState` whole when the closure issued at least as much as the state holds
(`bulkRename`), else at the entries the closure touched (`touchedFoundOf`), each family moved there (`moveFound`) and
every index shifted there (`renameIndexes`), so an issuing commit pays for the fewer of the closure's issues and the
state's entries; `Laws.Step.compact_eq_spec` gives `renameState`'s result. -/
def renameTouched (position : Issue → Issue) (continuation : Continuation → Continuation) (state : State) : State :=
  if bulkRename state then renameState r position continuation state else
  let found := touchedFoundOf state
  let moved := found.renameFound r position continuation
  let variables := touchedFound ScopeOccurrenceId.fresh found.counts.scopes (fun _ => touchedScopes state.issued)
    state.variables
  let renamed : State := { state with
    scopeMap := moveFound found.scopes moved.scopes state.scopeMap
    occurrenceMap := moveFound found.occurrences moved.occurrences state.occurrenceMap
    variables := moveFound variables (variables.map fun (scope, entries) => (renameScope r scope, entries)) state.variables
    openItems := moveFound found.items moved.items state.openItems
    slots := renameSlotsAt r state.issued found moved state.slots
    offerSeed := state.offerSeed.map (renameScope r)
    journal := state.journal.map (renameTransition r)
    intents := state.intents.map fun intent => { intent with origin := renameName r intent.origin }
    failure := state.failure.map (renameFailure r) }
  renameIndexes r found.countedEntries moved.countedEntries state renamed

end Rename

end Kernel
