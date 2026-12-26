module

public import Kernel.State

/-! # The owner primitives of the summarized fields features write

The content fields a DC21 or DC29 index summarizes (open items, the parked arrivals, the held occurrences and the
compensation runs, beside the tokens, occurrences and scope occurrences the State layer alone writes) are written only
by the State layer, so each index is kept by its owner primitives and a feature inherits its coherence through them,
adding no coherence proof of its own (K0.12's coherence-laws group). These are the primitives a feature or `Kernel.Hooks`
calls, and the closure's token take `Step.settle` calls and its journal's offer count `Step.journalDraft` calls; each changes its field as the feature's own update did. The compensation records are written here too, since
they share the runs' slot. Part of the State layer, above `Kernel.State`; `Kernel.Hooks` re-exports it.
`scripts/kernel-effects.lean` fails a write of a summarized field outside the State layer and `Kernel.Step`.
-/

public section

namespace Kernel

namespace State

/-- The offer index once the unit `unit` journals a transition (`State.offerRounds`): one more offer of the parked
occurrence it offers (`UnitKey.offerBase?`), unless a transition holds its key already, which the insert replaces. -/
def offerCounted (state : State) (unit : UnitKey) : TreeMap UnitKey Nat compare :=
  match unit.offerBase? with
  | some base =>
    if state.transitions.contains unit then state.offerRounds
    else state.offerRounds.insert base (state.offerRounds.getD base 0 + 1)
  | none => state.offerRounds

/-- Take the token queued under `unit` off the closure's queue, as the closure does before it moves the token. It
reports the token's scope occurrence under `unit`, the issuer of the micro-step that moves it, not under the issuer that
stands, since it runs before the micro-step takes its own (`State.idled`). -/
def takeToken (state : State) (unit : UnitKey) : State :=
  { state with
      queuedTokens := state.queuedTokens.erase unit
      busyCount := busyUnmark state.busyCount ((state.queuedTokens[unit]?).toList.map (·.busyScope))
      idled := idleReport state.idled unit ((state.queuedTokens[unit]?).toList.map (·.busyScope))
      tokensIn := tokensReplaced state.tokensIn ((state.queuedTokens[unit]?).map (·.busyScope)) unit
      reachIn := reachUnmark state.reachIn ((state.queuedTokens[unit]?).toList.flatMap Token.flowReach)
      reporting := state.reachReported (((state.queuedTokens[unit]?).toList.flatMap Token.flowReach).map (·.1)) }

/-- The tokens that keep `scope` busy, read off the token index (`State.tokensIn`) and the running batch: as a set, those
of `State.allTokens` that keep it busy (`Laws.State.tokensOf_mem`), with no pass over the queue. -/
def tokensOf (state : State) (scope : ScopeOccurrenceId) : List Token :=
  (state.tokensIn.getD scope ∅).keys.filterMap (state.queuedTokens[·]?) ++ state.batchTokens.filter (·.busyScope == scope)

/-- Replace the kind of the open item `id`, keeping its identity, its scope occurrence and its attachments: the item
under its key, one lookup and one write (DC21), which is the item naming `id` wherever every item sits under its own
identifier (`Laws.State.rekindItem_map`). The kind can move the item's reach key (`OpenItem.reachKey`), so the reach
index moves with it and reports its scope occurrence (`State.reachReported`). -/
def rekindItem (state : State) (id : ItemKey) (kind : OpenKind) : State :=
  let old := (state.openItems[id]?).toList.flatMap OpenItem.elementReach
  let new := (state.openItems[id]?).toList.flatMap fun item => OpenItem.elementReach { item with kind }
  { state with
      openItems := state.openItems.modify id fun item => { item with kind }
      reachIn := reachUnmark (reachMark state.reachIn new) old
      reporting := state.reachReported ((new ++ old).map (·.1)) }

/-- Park `waiting` at its join, under its occurrence's key (`FeatureSlots.parkedMap`), reported under the issuer with the
entry it replaces (`FeatureSlots.parkedBy`). A join parks an occurrence parked nowhere yet (`Feature.Flow.join`); one
parked already has its entry replaced, the count of its scope occurrence, its key's, unmoved. -/
def park (state : State) (waiting : Parked) : State :=
  { state with
      slots := { state.slots with
        parkedMap := state.slots.parkedMap.insert waiting.occurrence waiting.flow
        parkedIndex := ((state.slots.parkedMap[waiting.occurrence]?).elim state.slots.parkedIndex fun flow =>
          state.slots.parkedIndex.erase (Parked.placeAt 0 { occurrence := waiting.occurrence, flow })).insert (waiting.placeAt 0) ()
        parkedBy := parkedReport state.slots.parkedBy state.issuing
          (waiting :: (state.slots.parkedMap[waiting.occurrence]?).toList.map fun flow => { occurrence := waiting.occurrence, flow }) }
      busyCount := busyUnmark (busyMark state.busyCount [waiting.occurrence.scope])
        ((state.slots.parkedMap[waiting.occurrence]?).toList.map fun _ => waiting.occurrence.scope)
      idled := idleReport state.idled state.issuing
        ((state.slots.parkedMap[waiting.occurrence]?).toList.map fun _ => waiting.occurrence.scope)
      reachIn := reachUnmark (reachMark state.reachIn waiting.reach)
        ((state.slots.parkedMap[waiting.occurrence]?).toList.flatMap fun flow => Parked.reach { occurrence := waiting.occurrence, flow })
      reporting := state.reachReported ((waiting.reach ++
        (state.slots.parkedMap[waiting.occurrence]?).toList.flatMap fun flow => Parked.reach { occurrence := waiting.occurrence, flow }).map
          (·.1)) }

/-- The arrivals of `consumed` that `parked` holds, once each, in the order `consumed` lists them: what `unpark` takes
off, each by its key. -/
def unparkedOf (parked : ParkedMap) (consumed : List Parked) : List Parked :=
  (consumed.filter fun waiting => parked[waiting.occurrence]? == some waiting.flow).eraseDups

/-- Take the arrivals `consumed` off their joins, each by its key in the parked map and its place in the index (DC21),
reported under the issuer. -/
def unpark (state : State) (consumed : List Parked) : State :=
  let gone := unparkedOf state.slots.parkedMap consumed
  { state with
      slots := { state.slots with
        parkedMap := gone.foldl (fun parked waiting => parked.erase waiting.occurrence) state.slots.parkedMap
        parkedIndex := gone.foldl (fun index waiting => index.erase (waiting.placeAt 0)) state.slots.parkedIndex
        parkedBy := parkedReport state.slots.parkedBy state.issuing gone }
      busyCount := busyUnmark state.busyCount (gone.map (·.occurrence.scope))
      idled := idleReport state.idled state.issuing (gone.map (·.occurrence.scope))
      reachIn := reachUnmark state.reachIn (gone.flatMap Parked.reach)
      reporting := state.reachReported ((gone.flatMap Parked.reach).map (·.1)) }

/-- Hold `occurrence` in its scope occurrence, under its key, until its InputSet is available (`FeatureSlots.held`). -/
def putHeld (state : State) (occurrence : Occurrence) : State :=
  { state with
      slots := { state.slots with heldMap := state.slots.heldMap.insert occurrence.id { scope := occurrence.scope } }
      busyCount := busyUnmark (busyMark state.busyCount [occurrence.scope]) ((state.slots.heldMap[occurrence.id]?).map (·.scope)).toList
      idled := idleReport state.idled state.issuing ((state.slots.heldMap[occurrence.id]?).map (·.scope)).toList
      reachIn := reachUnmark (reachMark state.reachIn (Held.reach { occurrence := occurrence.id, scope := occurrence.scope }))
        ((state.slots.heldMap[occurrence.id]?).toList.flatMap fun entry => Held.reach { occurrence := occurrence.id, scope := entry.scope })
      reporting := state.reachReported ((Held.reach { occurrence := occurrence.id, scope := occurrence.scope } ++
        (state.slots.heldMap[occurrence.id]?).toList.flatMap fun entry => Held.reach { occurrence := occurrence.id, scope := entry.scope }).map (·.1)) }

/-- Keep the start values `writes` with the held Event Sub-Process `id` (`HeldEntry.writes`), which its release writes
(R-24, `Step.scopeEntry`); nothing where `id` is not held. -/
def holdWrites (state : State) (id : OccurrenceId) (writes : List (String × Value)) : State :=
  { state with slots := { state.slots with heldMap := state.slots.heldMap.modify id fun entry => { entry with writes } } }

/-- The retained compensation records without the ones keyed `taken`, with `added` under their completions, the runs
kept; the mark names the records the closure wrote, for the commit's renaming. -/
def retain (state : State) (taken : List Issue) (added : List Compensable) : State :=
  let compensation := state.slots.compensation
  let retained := (compensation.retained.without taken).adding (·.completion) id added
  { state with slots := { state.slots with compensation := { compensation with
      retained
      retainedIn := retainedReindex compensation.retainedIn compensation.retained retained (taken ++ added.map (·.completion))
      touchedRetained := (compensation.touchedRetained.without taken).adding (·.completion) (fun _ => ()) added } } }

/-- `run` in place of the compensation run under its key (`Compensations.putRun`). -/
def storeRun (state : State) (run : CompensationRun) : State :=
  { state with slots := { state.slots with compensation := state.slots.compensation.putRun run }
               reporting := state.reachReported (state.slots.compensation.putReach run) }

/-- A new compensation run `run`, which took its records out of the retained ones, each by its key. -/
def startRun (state : State) (run : CompensationRun) : State :=
  { state with slots := { state.slots with
      compensation := { state.slots.compensation.putRun run with
        retained := state.slots.compensation.retained.without run.pending.keys
        retainedIn := retainedReindex state.slots.compensation.retainedIn state.slots.compensation.retained
          (state.slots.compensation.retained.without run.pending.keys) run.pending.keys
        touchedRetained := state.slots.compensation.touchedRetained.without run.pending.keys } }
               reporting := state.reachReported (state.slots.compensation.putReach run) }

/-- The compensation run of key `key` gone. -/
def eraseRun (state : State) (key : RunKey) : State :=
  { state with slots := { state.slots with compensation := state.slots.compensation.removeRun key }
               reporting := state.reachReported (state.slots.compensation.removeReach key) }

/-- The handler context `context` no longer running in the run of key `key`. -/
def unholdRun (state : State) (key : RunKey) (context : ScopeOccurrenceId) : State :=
  { state with slots := { state.slots with compensation := state.slots.compensation.unholdContext key context } }

/-- The compensation runs in the scope occurrences `inside` gone. -/
def dropRuns (state : State) (inside : List ScopeOccurrenceId) : State :=
  { state with slots := { state.slots with compensation := state.slots.compensation.dropScopes inside }
               reporting := state.reachReported (state.slots.compensation.dropReach inside) }

end State

end Kernel
