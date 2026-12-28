module

public import Kernel.State.Issue
public import Kernel.State.Items
public import Kernel.State.Draft
public import Kernel.State.Failure
public import Kernel.State.Busy
public import Kernel.State.Token
public import Kernel.State.Signal

/-! # Kernel runtime state

Flat and identifier-indexed: scope occurrences refer to their parent by identifier, tokens sit on sequence flows,
every begun flow-node occurrence is one `Occurrence`, and every open interaction is one `OpenItem`. The top-level
shape is fixed; a feature keeps its own data in its slot of `FeatureSlots`, which is always present and empty by
default, so the state codec never varies by program.

Occurrences and activations are created and removed only here, in `Kernel.State.Removal` and in `Kernel.Step`; variables are written only
through `Kernel.State.Variables`' `setVariable`, whose one caller is `Kernel.Feature.Data`; flow tokens are added only by `emit`, whose one caller
is `Kernel.Feature.Flow`, and deferred begins only by `deferBegins`, whose one caller is `Kernel.Feature.MultiInstance`
(guard 17).
-/

public section

namespace Kernel

/-- The reference index's shape (`State.refs`): an occurrence's identity under its public key, which no two
occurrences share (`Laws.State.Distinct.keys`). -/
abbrev RefIndex := TreeMap OccurrenceKey OccurrenceId compare

structure State where
  instanceId : String
  status : InstanceStatus := .running
  /-- The standing scope occurrences by key; `State.scopes` is their list view. -/
  scopeMap : ScopeMap := ∅
  /-- The issued occurrences by key; `State.occurrences` is their list view. -/
  occurrenceMap : OccurrenceMap := ∅
  /-- The running micro-step's batch: the tokens it queued, in the order it queued them; `Step.conclude` moves them into
  `queuedTokens` under the micro-step's unit key (`queueBatch`), so this is empty between micro-steps (DC4). Named for
  the batch, so no read can take it for the closure's queue, which `queuedTokens` holds (`allTokens` reads both). -/
  batchTokens : List Token := []
  /-- The closure's queued tokens, each keyed by the unit that queued it and its index in that unit's batch: content, with
  no order of entry. Which runs next is `Step.nextToken`'s, through the run log; empty at commit (DC4). -/
  queuedTokens : TreeMap UnitKey Token compare := ∅
  /-- Each scope occurrence's own variables, keyed by (scope occurrence, name) (DC25, DC21): content, with no order of
  entry; `State.ownVariables` is a scope occurrence's list view, in name order. -/
  variables : TreeMap ScopeOccurrenceId Variables compare := ∅
  openItems : OpenItems := ∅
  /-- The next item ordinal of each occurrence that opened an item, advanced at commit (DC12) and pruned with the
  occurrence (KD1). -/
  itemOrdinals : TreeMap OccurrenceId Nat compare := ∅
  /-- The next ordinal of each element in each scope occurrence that entered one, advanced at commit (DC12) and pruned
  with the scope occurrence (KD1). -/
  scopeOrdinals : TreeMap ScopeSlot Nat compare := ∅
  /-- The next ordinal of each element in each scope occurrence that issued an occurrence of it, advanced at commit (DC12)
  and pruned with the scope occurrence (KD1). -/
  occurrenceOrdinals : TreeMap ScopeSlot Nat compare := ∅
  /-- The running micro-step's unit, whose issues are `Issue.fresh issuing n`, and the index of its next issue (DC12):
  set when a micro-step begins (`Step.microStep`; `Step.offerParked` for an offer it computes first) and reset when it
  concludes, so between micro-steps they read the seed's key, which no micro-step runs under, and 0. -/
  issuing : UnitKey := .ofRoot .seed
  issueNext : Nat := 0
  /-- Every identity issued in the closure in progress, with the slot it takes its committed ordinal in: written at issue,
  emptied by the commit's compaction, which renames each to its ordinal (`Step.compact`, DC12). Empty at commit. -/
  issued : TreeMap Issue ClaimSlot compare := ∅
  /-- The activation counters (R8, DC24 form C): under each (process instance, element, role) slot, the last activation
  the commit numbered on it. Keyed by the slot, process instance first, so one instance's counters are one key range
  the commit prunes when the instance is left (`Step.orderJournal`). Only the commit writes it (`Step.advanceCounters`). -/
  activations : TreeMap ActivationSlot Nat compare := ∅
  /-- `nextOrder` when the closure in progress began (`Step.onRunning`), the closure stamp of every record it completes
  (`Compensable.closure`): records of one closure share it, and a later closure's is greater whenever an earlier one
  completed a record, since a record's completion is an order position the commit numbers from `nextOrder` (DC13). -/
  completionBase : Nat := 1
  /-- The counter of issued order positions (DC13): an open item's `position` and a compensation record's `completion`
  are the running unit's issues in the position slot (`issuePosition`), numbered from here at commit in the closure's
  position order (`ClaimSlot.position`), which advances it. -/
  nextOrder : Nat := 1
  logicalTimeMs : Nat := 0
  /-- The running micro-step's batch of signals, in the order it queued them; moved into `queuedSignals` like
  `batchTokens`, and named for the batch like it. -/
  batchSignals : List Signal := []
  /-- The closure's queued signal batches, one per micro-step, each signal keyed like a queued token, so a batch keeps
  its order in its index segment (DC2, DC10); the closure runs them in breadth-first key order (`UnitKey.breadth`).
  Empty at commit (DC4). -/
  queuedSignals : TreeMap UnitKey Signal compare := ∅
  /-- Every variable write since the last drain, same-value writes included: `Step` hands them to `Hooks.written`. -/
  writes : List WriteEvent := []
  /-- The variables the closure in progress wrote for its transaction alone (`Writer.transients`), a scope occurrence and a
  name of its own variables each. `variables` binds them, so conditions and expressions read them, until the commit drops
  them (`State.dropTransients`), as CIB keeps a transient variable in its scope's store and never inserts it
  (`VariableInstanceEntity.java:141-152`). Empty at commit; an entry whose scope occurrence is gone names nothing, since no
  key is issued twice. -/
  transients : List (ScopeOccurrenceId × String) := []
  /-- The running micro-step's broadcast intents, in the order it made them; moved into `outboxes` like `batchTokens`, and
  named for the batch like it. -/
  batchIntents : List BroadcastIntent := []
  /-- The intents of the closure's micro-steps, keyed by the unit that made each batch; empty at commit (DC4). -/
  outboxes : TreeMap UnitKey (List BroadcastIntent) compare := ∅
  slots : FeatureSlots := {}
  /-- Present exactly when `status` is `failed`. -/
  failure : Option InstanceFailure := none
  /-- The Error that began the interrupting Event Sub-Process the root scope occurrence ends with, where its end ends the
  instance (`Ctx.interruptionEndsInstance`): the instance fails with it once the handler completes, which may be in a later input.
  Written with the clearing of the root (`State.handling`), so it belongs to the handler that stands. -/
  handledError : Option InstanceFailure := none
  /-- The scope occurrences an interrupting Event Sub-Process cleared and runs in (`State.interrupt`): the Activity that
  owns one is Failing or Terminating from then on (BPMN 2.0.2 §13.3.2), so it never completes. Dropped with the scope
  occurrence, like its variables. -/
  interrupted : TreeMap ScopeOccurrenceId Unit compare := ∅
  /-- The occurrences whose end listeners raised (`Feature.Listeners.listen`): a removal that cancels one leaves it out
  of `Draft.cancelled`, so its end listeners do not run again, as CIB runs only its built-in ones then
  (`PvmExecutionImpl.java:362-368`, `AbstractEventAtomicOperation.java:41-43`). Dropped with the occurrence. -/
  endRaised : TreeMap OccurrenceId Unit compare := ∅
  /-- The occurrence facts of a committed input, its transitions in run order (`Step.orderJournal`); empty while the
  closure runs. -/
  journal : List Transition := []
  /-- A committed input's broadcast intents in run order (`Step.orderJournal`), which a host publishes as the input's own;
  empty while the closure runs. -/
  intents : List BroadcastIntent := []
  /-- The transitions of the closure in progress, each keyed by the unit that ran it: content, ordered into `journal` by
  the run log at commit, then emptied (DC4). -/
  transitions : TreeMap UnitKey Transition compare := ∅
  /-- The offer index (DC21, DC29): how many of `transitions` offer each parked occurrence, keyed by its round-0 offer
  unit (`UnitKey.offerBase?`, `Laws.State.RoundsCounted`), so `Step.offerRound` is one lookup, never a pass over the
  transitions. Written only beside them, by `Step.journalDraft` (`State.offerCounted`), and emptied with them. -/
  offerRounds : TreeMap UnitKey Nat compare := ∅
  draft : Draft := {}
  /-- The busy index (DC21, DC29): how many entries keep each scope occurrence busy, the multiplicity of each in
  `State.busyScopes` (`Laws.State.BusyCounted`), with no entry for a count of zero. Written with the entries it counts,
  only by the State layer and `Kernel.Step` (`scripts/kernel-effects.lean`); the commit's renaming
  (`State.renameTouched`) recounts it or moves it at the entries the closure touched. -/
  busyCount : TreeMap ScopeOccurrenceId Nat compare := ∅
  /-- The idle reports (DC21, DC29): every scope occurrence a writer unmarked in `busyCount` or entered, under the
  issuer (`issuing`), so `Step.settleIndexed`'s idle index (`Step.IdleRanked`) reads the scope
  occurrences that may have turned idle without a pass over the scope occurrences. Written beside `busyCount`, only by
  the State layer; a commit leaves only the seed unit's, its idle scope occurrences other than the root
  (`Step.orderJournal`, `Laws.State.IdleTracked`), which the commit's renaming rescans or renames at the scope
  occurrences the closure touched (`State.renameTouched`). -/
  idled : IdleReports := ∅

  /-- The token index (DC21, DC29): under each scope occurrence, the keys of the queued tokens that keep it busy
  (`Laws.State.TokensIndexed`), so a clearing and a reader of one scope occurrence's tokens need no pass over the queue.
  Written with the queue it indexes, only by the State layer and `Kernel.Step`; empty at commit. -/
  tokensIn : TokenIndex := ∅
  /-- The owner index (DC21): under each occurrence, the scope occurrences it owns (`Laws.State.OwnersIndexed`), so an
  owner's scope occurrences are one lookup (`State.ownedBy`), read without a pass over the scope occurrences. Written
  with the scope occurrences, only by the State layer; the commit's renaming (`State.renameTouched`) rebuilds it or
  moves it at the entries the closure touched. -/
  owners : OwnerIndex := ∅
  /-- The attachment index (DC21): under each occurrence, the keys of the open items attached to it
  (`Laws.State.AttachedIndexed`), so disarming a host reads its items (`State.attachedItems`) without a pass over the open
  items. Written with the open items, only by the State layer; the commit's renaming (`State.renameTouched`) rebuilds
  it or moves it at the entries the closure touched. -/
  attached : ItemIndex OccurrenceId := ∅
  /-- The element index (DC21): under each element's identifier, the keys of its open items (`Laws.State.ElementsIndexed`),
  so a write is offered to the Conditional items within a scope occurrence as one key range per Conditional element
  (`Feature.Subscriptions.writeCandidates`), without a pass over the open items. Written with the open items, only by the State
  layer; the commit's renaming (`State.renameTouched`) rebuilds it or moves it at the entries the closure touched. -/
  elements : ItemIndex String := ∅
  /-- The reach index (DC21): under each scope occurrence, how many of its positions an Inclusive join's reach starts
  from hold each key (`State.reachEntries`, `Laws.State.ReachCounted`), so a join reads a scope occurrence's distinct
  keys (`Feature.Flow.positions`) without a pass over the tokens, items, scope occurrences and slots. Written with the
  entries it counts, only by the State layer and `Kernel.Step`; the commit's renaming (`State.renameTouched`) recounts
  it or moves it at the entries the closure touched. -/
  reachIn : ReachIndex := ∅
  /-- The running micro-step's reach reports (`State.reachReported`): the scope occurrences whose reach entries, parked
  occurrences' records or compensation resumes it changed while an arrival was parked, which a parked join's offer reads
  (`Laws.State.ReachReported`), each report one cons. Written only by the State layer; the closure reads it once after
  each micro-step (`Step.OfferQueue.markReported`) and empties it, so it is empty between micro-steps
  (`Laws.Step.Unreported`) and at commit. -/
  reporting : List ScopeOccurrenceId := []
  /-- The scope occurrences of the arrivals the last commit's renaming touched (`State.renameTouched`), whose join slots
  the next closure offers again beside its first unit's reports (`Step.settleFrom`); every other join slot of a committed
  running state was refused at its closure's end and reads alike after the commit (`Laws.Step.Rested`). Written only by
  the commit, which empties it first (`Step.orderJournal`). -/
  offerSeed : List ScopeOccurrenceId := []
  /-- The called-instance index (DC21, DC24): under each process instance name, how many standing scope occurrences call
  it (`Laws.State.CalledIndexed`), so whether a closure still names an instance (`Step.instanceLive`) is a lookup.
  Written with the scope occurrences, only by the State layer; the commit's renaming (`State.renameTouched`) recounts
  it or moves it at the entries the closure touched. -/
  calledIn : CalledIndex := ∅
  /-- The names of the process instances whose root scope occurrence a writer removed in the closure in progress, so the
  commit prunes the activation counters of the instances the closure left (DC24, `Step.orderJournal`) by key range,
  without a pass over the counters. Written beside `calledIn`, only by the State layer; emptied at commit. -/
  leftInstances : LeftInstances := ∅
  /-- The reference index (DC21): under each occurrence's public key (`State.keyOf`), its identity
  (`Laws.State.RefsIndexed`), so a command resolves the occurrence its reference names (`Step.occurrenceOf?`,
  `Hooks.itemDetail?`) by one lookup per element the reference's public identifier names, never by a pass over the
  occurrences or the open items. Written with the occurrences, only by the State layer; the commit's renaming
  (`State.renameTouched`) rebuilds it or moves it at the entries the closure touched. -/
  refs : RefIndex := ∅

abbrev Outcome := Except Failure State

/-- `bindings` with only the last binding of each name, where that binding stands: the bindings `Variables.ofBindings`
keeps, in their order of binding (#147). -/
def keyed (bindings : List (String × Value)) : List (String × Value) :=
  bindings.foldr (fun binding kept => if kept.any (·.1 == binding.1) then kept else binding :: kept) []

namespace State

/-- The standing scope occurrences in key order (`scopeList`): a reader looks one up or filters them, and orders them
only by position (DC25). -/
abbrev scopes (state : State) : List ScopeOccurrence := scopeList state.scopeMap

/-- The issued occurrences in key order (`occurrenceList`): a reader looks one up or filters them; only a clearing's
cancellation order reads their order (`State.clearInside`). -/
abbrev occurrences (state : State) : List Occurrence := occurrenceList state.occurrenceMap

def root : ScopeOccurrenceId := .ofSegments []

/-- Record the Error that began the handler the root now ends with, or that none did: the one writer of `handledError`. -/
def handling (state : State) (failure : Option InstanceFailure) : State := { state with handledError := failure }

/-- Record that an interrupting Event Sub-Process ended the work in `scope`: the one writer of `interrupted`. -/
def interrupt (state : State) (scope : ScopeOccurrenceId) : State :=
  { state with interrupted := state.interrupted.insert scope () }

/-- The reach reports once a writer changes the reach entries of `scopes` and the occurrence records `ids`
(`State.reporting`): the scopes, and the scope occurrence of each record. A record of an occurrence that is not parked is
reported too, which only marks join slots the offer then finds refused, and saves a parked-map lookup per record. None
while no arrival is parked, since only a parked join slot is offered again and parking reports its own scope occurrence
(`FeatureSlots.parkedBy`), so a closure that parks nothing, which moves a token at nearly every writer, pays no report. -/
@[inline] def reachReported (state : State) (scopes : List ScopeOccurrenceId)
    (ids : List OccurrenceId := []) : List ScopeOccurrenceId :=
  if state.slots.parkedMap.isEmpty then state.reporting
  else scopes ++ ids.map (·.scope) ++ state.reporting

/-- The journal facts of `bindings` entering the scope `scope` names, whose own variables were `held`. -/
def entryFacts (scope : ScopeName) (source : WriteSource) (held : Variables) (bindings : List (String × Value)) :
    List WriteFact :=
  bindings.map fun (name, value) =>
    { scope, name, kind := if held.contains name then .update else .create, value := some value, source }

/-- The variable events of a fresh instance's `bindings` at its root, in their order: a name's first binding creates it
and a later one updates it, as CIB's `setVariable` raises them (`VariableListenerInvocationListener.java:41-48`). -/
def startWrites (bindings : List (String × Value)) : List WriteEvent :=
  (bindings.foldl (fun (seen, events) (name, _) =>
    (name :: seen, events ++ [{ scope := root, name, kind := if seen.contains name then .update else .create }]))
    (([] : List String), ([] : List WriteEvent))).2

/-- A fresh process instance: one root scope occurrence with the given variables (`Variables.ofBindings`), and its
own instance record and their writes in the draft, so the start's first micro-step publishes them. Their variable
events (`startWrites`) are pending in `writes`, which the start Event's begin offers (`Step.offerDelayed`): CIB raises
one for each variable `setVariables` sets on the fresh instance (`PvmExecutionImpl.java:278-295`), delays it on the
process instance (`PvmExecutionImpl.java:1999-2012`) and dispatches it at the start Event's activity start
(`PvmAtomicOperationActivityStart.java:30-34`, CIB-INT-0100). -/
def initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String := none) : State :=
  { instanceId
    scopeMap := (∅ : ScopeMap).insert root { id := root, element := none, position := 0 }
    variables := (∅ : TreeMap ScopeOccurrenceId Variables compare).insert root (Variables.ofBindings variables)
    slots := { instances := (∅ : TreeMap ScopeOccurrenceId InstanceData compare).insert root { businessKey } }
    draft := { instances := [{ processInstanceId := .named instanceId, definition := none, businessKey, caller := none }]
               writes := entryFacts (.instance (.named instanceId)) (.instance (.named instanceId)) ∅
                 (Variables.ofBindings variables).toList }
    writes := startWrites variables }

def emit (state : State) (flows : List FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) : State :=
  let tokens := flows.map (Token.flow · scope source)
  { state with batchTokens := state.batchTokens ++ tokens, busyCount := busyMark state.busyCount (tokens.map (·.busyScope))
               reachIn := reachMark state.reachIn (tokens.flatMap Token.flowReach)
               reporting := state.reachReported ((tokens.flatMap Token.flowReach).map (·.1)) }

/-- Defer the begins `requests` onto the work stack, the first on top: above every token queued before them, so under
`declarationDepthFirst` each begins, and runs to its next wait, join or end, before the next. -/
def deferBegins (state : State) (requests : List BeginRequest) : State :=
  let tokens := (requests.map Token.begin).reverse
  { state with batchTokens := state.batchTokens ++ tokens, busyCount := busyMark state.busyCount (tokens.map (·.busyScope)) }

/-- The one issuer of every identity inside a closure (DC12): the running unit's next issue, recorded in the issue table
with the slot it takes its committed ordinal in at commit. -/
def issue (state : State) (slot : ClaimSlot) : State × Issue :=
  let issue := Issue.fresh state.issuing state.issueNext
  ({ state with issueNext := state.issueNext + 1, issued := state.issued.insert issue slot }, issue)

/-- A fresh order position (DC13): the running unit's next issue in the position slot, which the commit numbers from
`nextOrder` in the closure's position order. -/
def issuePosition (state : State) : State × Issue := state.issue .position

/-- A fresh key for an occurrence of `element` issued in `scope`: the running unit's next issue, which the commit renames
to the next ordinal of its (scope occurrence, element) counter. The one issuer of occurrence keys (KD1, DC12). -/
def issueOccurrence (state : State) (scope : ScopeOccurrenceId) (element : ElementId) : State × OccurrenceId :=
  let (state, ordinal) := state.issue (.occurrence { parent := scope, element })
  (state, { scope, element, ordinal })

def signal (state : State) (signal : Signal) : State :=
  { state with batchSignals := state.batchSignals ++ [signal] }

/-- Every queued token: the closure's queued content and the running micro-step's batch. A membership view, read only
as a multiset (`busyScopes`, the commit's busy upkeep; one scope occurrence's tokens are `State.tokensOf`'s): its
order is the map's key order, which is no order of entry (KD7). -/
def allTokens (state : State) : List Token :=
  state.queuedTokens.toList.map (·.2) ++ state.batchTokens

/-- Move the running micro-step's batches under its unit key `unit` (DC4): each token keyed by its index in the batch
(`UnitKey.tokenUnit`), each signal by its place among the ungrouped ones (`UnitKey.signalUnit`), but the signal at an
index `grouped` keys under that key, a group root of its own (`Step.finishKey?`, DC30). A grouped signal takes no place,
since which unit of a closure queues it depends on the schedule and the keys of the signals behind it must not. The
micro-step's intents are one entry, so every writer keeps appending to the running batch
and the feature layer never sees a key. A token it queues over one already under that key unmarks the one it replaces
from `busyCount` and `tokensIn`, as `putItem` and `busyPut` do, so the indexes hold the queue whether or not the key was
fresh. -/
def queueBatch (state : State) (unit : UnitKey) (grouped : Nat → Option UnitKey := fun _ => none) : State :=
  let replaced (state : State) :=
    state.batchTokens.zipIdx.filterMap fun (_, index) => (state.queuedTokens[unit.tokenUnit index]?).map (·.busyScope)
  { state with
      queuedSignals := (state.batchSignals.zipIdx.foldl (fun (queued, place) (signal, index) =>
          match grouped index with
          | some root => (queued.insert root signal, place)
          | none => (queued.insert (unit.signalUnit place) signal, place + 1))
        (state.queuedSignals, 0)).1
      queuedTokens := state.batchTokens.zipIdx.foldl (fun queued (token, index) => queued.insert (unit.tokenUnit index) token)
        state.queuedTokens
      busyCount := busyUnmark state.busyCount (replaced state)
      reachIn := reachUnmark state.reachIn (state.batchTokens.zipIdx.flatMap fun (_, index) =>
        (state.queuedTokens[unit.tokenUnit index]?).toList.flatMap Token.flowReach)
      reporting := state.reachReported ((state.batchTokens.zipIdx.flatMap fun (_, index) =>
        (state.queuedTokens[unit.tokenUnit index]?).toList.flatMap Token.flowReach).map (·.1))
      idled := idleReport state.idled state.issuing (replaced state)
      tokensIn := state.batchTokens.zipIdx.foldl (fun tokens (token, index) =>
          tokensAdd (tokensReplaced tokens ((state.queuedTokens[unit.tokenUnit index]?).map (·.busyScope)) (unit.tokenUnit index))
            token.busyScope (unit.tokenUnit index))
        state.tokensIn
      outboxes := if state.batchIntents.isEmpty then state.outboxes else state.outboxes.insert unit state.batchIntents
      batchSignals := [], batchTokens := [], batchIntents := [] }

/-- The standing scope occurrence keyed `id`: one lookup in the map (DC21), which checks that the record it finds
carries `id`, so what it finds needs no invariant (`Laws.State.scopeOf?_some`); where every record sits under its own
key it is the list view's search (`Laws.State.scopeOf?_find`). -/
def scopeOf? (state : State) (id : ScopeOccurrenceId) : Option ScopeOccurrence :=
  (state.scopeMap[id]?).filter (·.id == id)

/-- The instance the scope occurrence keyed `id` calls, as a list: empty when it calls none or is absent; what a writer
that replaces or removes the entry unmarks from the called-instance index (`calledIn`). -/
def calledAt (state : State) (id : ScopeOccurrenceId) : List InstanceName :=
  (state.scopeMap[id]?).toList.filterMap (·.calledInstance)

/-- Whether `scope` is the root of a called process instance, which hides its caller's variables. -/
def calledRoot (state : State) (scope : ScopeOccurrenceId) : Bool :=
  ((state.scopeOf? scope).bind (·.calledInstance)).isSome

/-- The scope occurrences the occurrence `owner` owns, in key order, read off the owner index (DC21) without a pass over
the scope occurrences: the filter of `State.scopes` by owner wherever the index indexes them (`Laws.State.ownedBy_eq`). -/
def ownedBy (state : State) (owner : OccurrenceId) : List ScopeOccurrence := ownedIn state.owners state.scopeMap owner

/-- The local or child scope occurrence an occurrence `host` owns, when its inputs or its Scope gave it one. A called
instance's root belongs to the callee and is never the host's own. -/
def localScope? (state : State) (host : OccurrenceId) : Option ScopeOccurrenceId :=
  ((state.ownedBy host).find? (·.calledInstance.isNone)).map (·.id)

/-- The scope occurrence an occurrence `host` reads from and writes outward from: its own scope (`localScope?`), so its
input-mapped locals are visible (`PvmExecutionImpl.java:1304-1318`), otherwise `scope`, the enclosing one. -/
def ownScope (state : State) (host : OccurrenceId) (scope : ScopeOccurrenceId) : ScopeOccurrenceId :=
  (state.localScope? host).getD scope

/-- The scope occurrence a raise that reaches the called root `root`, standing in `parent`, writes from for its Call:
the Call's own (`ownScope`), as its normal return writes, since CIB passes a raised Call's outputs and sets its
boundary's catch variables on the Call's execution (`OutputVariablesPropagator.java:42`,
`BpmnExceptionHandler.java:146-149`). -/
def callerFrame (state : State) (root : ScopeOccurrence) (parent : ScopeOccurrenceId) : ScopeOccurrenceId :=
  (root.occurrence.map fun call => state.ownScope call parent).getD parent

/-- Whether the scope occurrence `scope` stands. -/
def stands (state : State) (scope : ScopeOccurrenceId) : Bool :=
  (state.scopeOf? scope).isSome

/-- The root of the process instance `scope` belongs to: the nearest called-instance root, else the process root. The
search climbs `scope`'s key while its scope occurrences stand. -/
def instanceRoot (state : State) (scope : ScopeOccurrenceId) : ScopeOccurrenceId :=
  let rec go : (segments : List ScopeSegment) → (scope : ScopeOccurrenceId) → scope.segments = segments → ScopeOccurrenceId
    | [], _, _ => root
    | _ :: rest, scope, segments =>
      if state.calledRoot scope then scope
      else if state.stands scope then go rest (scope.up segments) rfl
      else root
  go scope.segments scope rfl

/-- The scope occurrences in which something remains: a queued token, an open item that keeps it alive, a begun
occurrence, a child scope occurrence or a feature slot entry, in one pass over the state. Queued signals keep no scope
occurrence busy: an idle check is enabled only once none is queued (`Step.enabledUnits`, DC5). -/
def busyScopes (state : State) : List ScopeOccurrenceId :=
  state.allTokens.map (·.busyScope) ++ ((itemList state.openItems).filter fun item => !item.passive).map (·.scope) ++
    (state.occurrences.filter (·.begun)).map (·.scope) ++ state.scopes.filterMap (·.parent) ++ state.slots.keptAlive

/-- One entry per position `State.reachIn` counts: flow tokens, non-passive open items, child scope occurrences with an
element, parked arrivals and held occurrences, in one pass over the state; what `State.recountIndexes` counts it from. The
compensation runs' resumes are `Compensations.resumes`'. -/
def reachEntries (state : State) : List (ScopeOccurrenceId × ReachKey) :=
  state.allTokens.flatMap Token.flowReach ++ (itemList state.openItems).flatMap OpenItem.elementReach ++
    state.scopes.flatMap ScopeOccurrence.elementReach ++ state.slots.parked.flatMap Parked.reach ++ state.slots.held.flatMap Held.reach

/-- Whether nothing remains in `scope`: no token, no open item that keeps it alive, no begun occurrence, no child
scope occurrence and no feature slot entry. It reads the busy index, which counts them: a read of the content the index
summarizes (DC29), equal to `!state.busyScopes.contains scope` in every state the index counts
(`Laws.State.idle_busyScopes`). -/
def idle (state : State) (scope : ScopeOccurrenceId) : Bool :=
  state.busyCount.getD scope 0 == 0

/-- The entries a micro-step's scans run over: tokens, occurrences, open items, scope occurrences and queued signals.
`Step.closureWorkBound` sums it over a closure's micro-steps. -/
def entryCount (state : State) : Nat :=
  state.batchTokens.length + state.queuedTokens.size + state.occurrenceMap.size + state.openItems.size + state.scopeMap.size +
    state.batchSignals.length + state.queuedSignals.size

/-- Whether the process instance of `scope` is suspended (`InstanceData.suspension`): CIB suspends every execution of an
instance with it (`AbstractSetProcessInstanceStateCmd`), so a fact of one execution's suspension reads its instance's. -/
def instanceSuspended (state : State) (scope : ScopeOccurrenceId) : Bool :=
  (state.slots.instances[state.instanceRoot scope]?).any fun data => data.suspension matches .suspended

/-- Whether the job definition `definition` of the process instance of `scope` is suspended
(`InstanceData.suspendedDefinitions`), which a job created there under it reads (R-31, `OpenKind.created`). -/
def definitionSuspended (state : State) (scope : ScopeOccurrenceId) (definition : JobDefinitionRef) : Bool :=
  (state.slots.instances[state.instanceRoot scope]?).any (·.suspendedDefinitions.contains definition)

/-- The name of the process instance of `scope`. -/
def instanceOf (state : State) (scope : ScopeOccurrenceId) : InstanceName :=
  ((state.scopeOf? (state.instanceRoot scope)).bind (·.calledInstance)).getD (.named state.instanceId)

/-- The last activation `slot`'s counter in `state` issued, 0 if it has none. -/
def activationCount (state : State) (slot : ActivationSlot) : Nat :=
  state.activations.getD slot 0

/-- A fresh activation of `element` under `role` in `processInstance`: the running unit's next issue, which the commit
numbers on the (process instance, element, role) counter in the closure's issue order (`Step.compact`, KD5), so no hook
writes a counter and two units' activations commute. -/
def activate (state : State) (processInstance : InstanceName) (element : ElementId) (role : ActivationRole) : State × Issue :=
  state.issue (.activation { processInstance, element, role })

/-- The public key of an occurrence. -/
def keyOf (state : State) (occurrence : Occurrence) : OccurrenceKey :=
  { processInstanceId := state.instanceOf occurrence.scope, element := occurrence.element
    activation := occurrence.activation, role := occurrence.role }

/-- The reference index of `state`'s occurrences, built in one pass (`State.refs`): what the commit's renaming writes
when it renames every entry (`recountIndexes`). -/
def refsOf (state : State) : RefIndex :=
  state.occurrenceMap.foldl (fun refs _ occurrence => refs.insert (state.keyOf occurrence) occurrence.id) ∅

/-- `refs` without the public key in `state` of the record under `id`, if one stands (`State.refs`). -/
def refsErase (state : State) (refs : RefIndex) (id : OccurrenceId) : RefIndex :=
  match state.occurrenceMap[id]? with
  | some occurrence => refs.erase (state.keyOf occurrence)
  | none => refs

/-- A reservation for `element` in `scope`, numbered on its element's `role` counter: issued and numbered now, begun only
when its trigger arrives; a job's anchor (`ActivationRole.job`) never begins, and an `asyncAfter` job's carries the source
`released` its token names (`Occurrence.released`). Its key is fresh, so it joins the occurrences without displacing one
(`insertIfNew`, so that no state loses a record to it). -/
def reserve (state : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element)
    (continuation : Continuation := .flow) (released : Option FlowSource := none) : State × Occurrence :=
  let inst := state.instanceOf scope
  let (state, id) := state.issueOccurrence scope element
  let (state, activation) := state.activate inst element role
  let occurrence : Occurrence :=
    { id, element, scope, activation, position := id.ordinal, role, begun := false, continuation, released }
  ({ state with occurrenceMap := state.occurrenceMap.insertIfNew occurrence.id occurrence
                refs := if state.occurrenceMap.contains occurrence.id then state.refs
                  else state.refs.insert (state.keyOf occurrence) occurrence.id
                reporting := state.reachReported [] [occurrence.id] }, occurrence)

/-- The occurrence keyed `id`: one lookup in the map (DC21), checked like `scopeOf?` (`Laws.State.occurrence?_some`,
`Laws.State.occurrence?_find`). -/
def occurrence? (state : State) (id : OccurrenceId) : Option Occurrence :=
  (state.occurrenceMap[id]?).filter (·.id == id)

/-- Whether the commit numbers `source`'s activation where an anchor persists it (`Occurrence.released`): a committed one,
or a pending one the issue table holds as an activation (`State.activate`), as it holds every occurrence's. -/
def sourceTabled (state : State) (source : FlowSource) : Bool :=
  !source.activation.isFresh || ((state.issued[source.activation]?).bind ClaimSlot.claimActivation).isSome

/-- The occurrence an Error exit's compensation run in `scope` raises its Error again from (`Resume.raise`): the
occurrence owning the scope occurrence, which stands with a cleared interior while the run compensates it. -/
def exitOwner? (state : State) (scope : ScopeOccurrenceId) : Option Occurrence :=
  ((state.scopeOf? scope).bind (·.occurrence)).bind state.occurrence?

/-- Where an Error exit's re-raise starts (`Resume.raise`): its owner throws it, as the host, toward the catch decided
at the throw. -/
def exitOrigin (owner : Occurrence) (decided : DecidedCatch) : Origin :=
  { element := owner.element, scope := owner.scope, activation := owner.activation, thrower := some owner.id,
    host := some owner.id, decided := some decided }

/-- `occurrence`'s busy entries in place of those of the record under its key (`State.busyCount`), written beside the
insert of every occurrence that begins. -/
def busyPut (state : State) (occurrence : Occurrence) : TreeMap ScopeOccurrenceId Nat compare :=
  busyUnmark (busyMark state.busyCount occurrence.busy) ((state.occurrenceMap[occurrence.id]?).toList.flatMap Occurrence.busy)

/-- The idle reports once `busyPut` unmarks the record under `occurrence`'s key (`State.idled`). -/
def idlePut (state : State) (occurrence : Occurrence) : IdleReports :=
  idleReport state.idled state.issuing ((state.occurrenceMap[occurrence.id]?).toList.flatMap Occurrence.busy)

/-- The public key of the occurrence that owns the nearest scope occurrence from `scope` outward, `none` once the search
reaches its process instance's root (the process root or a called root) or a scope occurrence that no longer stands.
A Multi-Instance instance's and a compensation context's scope occurrence own none, so the search climbs past them. -/
def parentKey (state : State) (scope : ScopeOccurrenceId) : Option OccurrenceKey :=
  let rec go : (segments : List ScopeSegment) → (scope : ScopeOccurrenceId) → scope.segments = segments → Option OccurrenceKey
    | [], _, _ => none
    | _ :: rest, scope, segments =>
      match state.scopeOf? scope with
      | none => none
      | some entry =>
        if entry.calledInstance.isSome then none
        else match entry.occurrence.bind state.occurrence? with
          | some owner => some (state.keyOf owner)
          | none => go rest (scope.up segments) rfl
  go scope.segments scope rfl

/-- The source of a write made for the scope occurrence `scope`: the occurrence that owns the nearest scope occurrence
from it outward (`parentKey`), else its process instance. -/
def scopeSource (state : State) (scope : ScopeOccurrenceId) : WriteSource :=
  match state.parentKey scope with
  | some owner => .occurrence owner
  | none => .instance (state.instanceOf scope)

/-- The source of a write the occurrence `id` makes; `scopeSource` of its scope occurrence where it no longer stands, so
naming a source refuses nothing. -/
def occurrenceSource (state : State) (id : OccurrenceId) : WriteSource :=
  match state.occurrence? id with
  | some occurrence => .occurrence (state.keyOf occurrence)
  | none => state.scopeSource id.scope

/-- The zero-based index of the Multi-Instance instance whose scope occurrence is `scope`, with its body's key: the item
the body's run lists as running there (`MultiInstanceRun.activeIndex`), so from the `setRun` that records its begin until
the `fill` that counts it. `none` for any other scope occurrence, a compensation context in the body's scope included. -/
def instanceIndex? (state : State) (scope : ScopeOccurrenceId) : Option (OccurrenceKey × Nat) := do
  let body ← (← state.scopeOf? (← scope.parent?)).occurrence
  let index ← ((← state.slots.multiInstanceMap[body]?).asRun body).activeIndex scope
  return (state.keyOf (← state.occurrence? body), index)

/-- What publication calls the standing scope occurrence `scope` (`ScopeName`), the one naming `Publish` and the journal's
writes share. `none` where its owner is gone or nothing names it, as for an instance its run does not list yet. -/
def scopeName? (state : State) (scope : ScopeOccurrence) : Option ScopeName :=
  if scope.calledInstance.isSome || scope.element.isNone then some (.instance (state.instanceOf scope.id))
  else match scope.occurrence with
    | some id => (state.occurrence? id).map fun owner => .occurrence (state.keyOf owner)
    | none =>
      match state.slots.compensation.restoredIn? scope.id with
      | some record => some (.context record.occurrence)
      | none => (state.instanceIndex? scope.id).map fun (body, index) => .item body index

/-- `scopeName?` of the scope occurrence `scope`, its process instance where it has no name, so that recording a write
refuses nothing. -/
def scopeName (state : State) (scope : ScopeOccurrenceId) : ScopeName :=
  ((state.scopeOf? scope).bind state.scopeName?).getD (.instance (state.instanceOf scope))

/-- The journal facts `facts` of the running micro-step's writes: a plain edit of the draft, and what each recording below
reduces to, so a law reads this one equation (`Laws.State.recordWrites_eq`). -/
def recordWrites (state : State) (facts : List WriteFact) : State :=
  { state with draft := { state.draft with writes := state.draft.writes ++ facts } }

/-- The running micro-step's dropped firings `facts`, a plain edit of the draft (`Laws.State.recordDropped_eq`). -/
def recordDropped (state : State) (facts : List DroppedFact) : State :=
  { state with draft := { state.draft with dropped := state.draft.dropped ++ facts } }

/-- The running micro-step's decision `fact`, a plain edit of the draft (`Laws.State.recordDecision_eq`). -/
def recordDecision (state : State) (fact : DecisionFact) : State :=
  { state with draft := { state.draft with decisions := state.draft.decisions ++ [fact] } }

/-- Hold `name` of `scope`'s own variables for the transaction alone. -/
def holdTransient (state : State) (scope : ScopeOccurrenceId) (name : String) : State :=
  { state with transients := state.transients.insert (scope, name) }

/-- `variables` without the ones `transients` names. -/
def durableVariables (variables : TreeMap ScopeOccurrenceId Variables compare)
    (transients : List (ScopeOccurrenceId × String)) : TreeMap ScopeOccurrenceId Variables compare :=
  transients.foldl (fun kept (scope, name) => kept.modify scope (·.erase name)) variables

/-- The state without its transient variables, which `Step.orderJournal` commits: no Conditional reads the drop as a
write and no journal fact records it, as CIB ends the transaction without one. -/
abbrev dropTransients (state : State) : State :=
  { state with variables := durableVariables state.variables state.transients, transients := [] }

/-- The journal fact that `source` sets `name` in `scope`'s own variables to `value`, or removes it where `value` is
`none`; recorded before the write itself, whose kind it reads off the variables held. -/
abbrev recordWrite (state : State) (scope : ScopeOccurrenceId) (name : String) (value : Option Value) (source : WriteSource) :
    State :=
  let kind : VariableEvent := if value.isNone then .delete
    else if (state.variables.getD scope ∅).contains name then .update else .create
  state.recordWrites [{ scope := state.scopeName scope, name, kind, value, source }]

/-- The journal facts of the scope occurrence the occurrence `owner` is about to enter with `locals`, its own writer:
named by its owner, so recorded before it is entered. Like every entry's facts they go to the draft alone, never to
`State.writes`, so no Conditional reads them as a write and nothing is released. -/
abbrev recordOwned (state : State) (owner : Occurrence) (locals : List (String × Value)) : State :=
  state.recordWrites (entryFacts (.occurrence (state.keyOf owner)) (.occurrence (state.keyOf owner)) ∅
    (Variables.ofBindings locals).toList)

/-- The journal facts of the compensation context entered with the snapshot `restored` of `subject`, as `recordOwned`:
named before a run holds the context, which is what names it later (`scopeName?`), and written by
`subject`, whose execution CIB copies the variables from (`CompensationUtil.java:110-122`, recorded there when the
subject completes). -/
abbrev recordSnapshot (state : State) (subject : OccurrenceKey) (restored : Variables) : State :=
  state.recordWrites (entryFacts (.context subject) (.occurrence subject) ∅ restored.toList)

/-- The journal facts of `bindings` that `source` adds to the variables `scope` holds already (`bindLocals`), read
before they are bound and, as `recordOwned`'s, no write a Conditional reads. -/
def bindingFacts (state : State) (scope : ScopeOccurrenceId) (bindings : List (String × Value)) (source : WriteSource) :
    List WriteFact :=
  entryFacts (state.scopeName scope) source (state.variables.getD scope ∅) bindings

/-- The journal fact that `occurrence` started under `parent`, at the moment it begins: one entry, keyed by
`state.keyOf occurrence`, appended to the draft's `started` facts, and nothing else of `state` changed. -/
def recordStart (state : State) (occurrence : Occurrence) (parent : Option OccurrenceKey) (sourceType : String) :
    State :=
  { state with draft := { state.draft with
      started := state.draft.started ++ [{ occurrence := state.keyOf occurrence, parent, sourceType }] } }

/-- The journal fact that `occurrence` ended. -/
def recordEnd (state : State) (key : OccurrenceKey) (terminal : Terminal) : State :=
  { state with draft := { state.draft with ended := state.draft.ended ++ [(key, terminal)] } }

/-- Begin what `request` names: its reservation, placed in the request's scope and re-keyed there when its key leads
with another scope occurrence (DC26), or a fresh occurrence numbered under `role`. A reservation keeps its activation,
so an armed subscription's number is its occurrence's number. Its published parent is looked up from the scope occurrence
it is published in, a compensation handler's being its continuation's (`Continuation.home?`). -/
def beginOccurrence (state : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    State × Occurrence :=
  let parent := state.parentKey (request.continuation.home?.getD request.scope)
  let reservedOccurrence := request.reserved.bind state.occurrence?
  let (state, occurrence) :=
    match reservedOccurrence with
    | some reserved =>
      if reserved.id.scope == request.scope then (state, reserved)
      else
        -- DC26: a reservation begun in a scope occurrence other than the one its key leads with (an Event
        -- Sub-Process start, reserved in the parent) takes the running unit's next issue there, keeping its element,
        -- activation and role; its old record and item counter go by key, as `State.withoutRecord` drops them (DC21).
        let (state, id) := { state with
            occurrenceMap := state.occurrenceMap.erase reserved.id
            refs := state.refsErase state.refs reserved.id
            reporting := reserved.id.scope :: state.reporting
            itemOrdinals := state.itemOrdinals.erase reserved.id
            busyCount := busyUnmark state.busyCount ((state.occurrenceMap[reserved.id]?).toList.flatMap Occurrence.busy)
            idled := idleReport state.idled state.issuing
              ((state.occurrenceMap[reserved.id]?).toList.flatMap Occurrence.busy) }.issueOccurrence request.scope
            reserved.element
        (state, { reserved with id })
    | none =>
      let inst := state.instanceOf request.scope
      let (state, id) := state.issueOccurrence request.scope request.element
      let (state, activation) := state.activate inst request.element role
      (state, ({ id, element := request.element, scope := request.scope, activation, position := id.ordinal, role } :
        Occurrence))
  let begun : Occurrence := { occurrence with
    scope := request.scope, continuation := request.continuation, incoming := request.incoming, begun := true }
  let entered := { state with
    occurrenceMap := state.occurrenceMap.insert begun.id begun, busyCount := state.busyPut begun, idled := state.idlePut begun
    refs := state.refsErase state.refs begun.id |>.insert (state.keyOf begun) begun.id
    reporting := state.reachReported [] [begun.id] }
  (recordStart entered begun parent sourceType, begun)

/-- Start a reservation's occurrence where it stands: the journal fact only. -/
def startReserved (state : State) (occurrence : Occurrence) (sourceType : String) : State × Occurrence :=
  if occurrence.begun then (state, occurrence)
  else
    let begun : Occurrence := { occurrence with begun := true }
    let entered := { state with
      occurrenceMap := state.occurrenceMap.insert begun.id begun, busyCount := state.busyPut begun, idled := state.idlePut begun
      reporting := state.reachReported [] [begun.id] }
    (recordStart entered begun (state.parentKey occurrence.scope) sourceType, begun)

/-- Hand `carried` and after it the micro-step's writes no stage offered yet to a later dispatch point, and mark them
offered, so `Step.conclude` does not offer them first: a raising listener's raise (`raiseCarrying`) and an interrupting
catcher that begins at once (`Feature.Propagation`), whose begin offers them (`Signal.begin`'s `BeginRequest.offers`, a
caught boundary's `Signal.occur`). CIB delays such a write's dispatch (`VariableListenerInvocationListener.java:74-80`)
to the catcher's activity start (`PvmAtomicOperationActivityStart.java:30-34`), after the catch removed the event scope
it interrupts or cancels. -/
def carryUnoffered (state : State) (carried : List WriteEvent) : State × List WriteEvent :=
  ({ state with draft := { state.draft with offered := state.writes.length } }, carried ++ state.writes.drop state.draft.offered)

/-- Queue the raise of `event` from `origin` carrying, after the writes `origin` already carries (a begin's carried ones,
`Step.Proceeds.carried`), the micro-step's writes no stage offered yet (`carryUnoffered`): the raise offers them once its
catch is decided (`Step.signalWork`). A raising listener reaches no dispatch point of its own, and CIB offers its writes
first at the catcher's begin, after the catch removed the thrower's event scope (`AbstractEventAtomicOperation.java:58-64`,
`BpmnExceptionHandler.java:154`, `PvmAtomicOperationActivityStart.java:33`; R-18's witness 6). -/
def raiseCarrying (state : State) (event : Raised) (origin : Origin) : State :=
  let (marked, offers) := state.carryUnoffered origin.offers
  marked.signal (.raise event { origin with offers })

/-- Mark the occurrence `id` as one whose end listeners raised (`State.endRaised`). -/
def markEndRaised (state : State) (id : OccurrenceId) : State :=
  { state with endRaised := state.endRaised.insert id () }

/-- A fresh key for an item of `occurrence` in `role`: the running unit's next issue, which the commit renames to the
occurrence's next item ordinal (DC12). -/
def issueItem (state : State) (occurrence : OccurrenceId) (role : ItemRole) : State × ItemKey :=
  let (state, ordinal) := state.issue (.item occurrence)
  (state, { occurrence, role, ordinal })

/-- Add `item`, an item of `occurrence`, under its own key, and journal that it opened. -/
def putItem (state : State) (item : OpenItem) (occurrence : Occurrence) : State :=
  { state with
      draft := { state.draft with opened := state.draft.opened ++ [{ occurrence := state.keyOf occurrence, kind := item.kind }] }
      openItems := state.openItems.insert item.id item
      attached := itemsPut (itemsDrop state.attached item.id ((state.openItems[item.id]?).bind (·.attachedTo))) item.id
        item.attachedTo
      elements := itemsPut (itemsDrop state.elements item.id ((state.openItems[item.id]?).bind (·.byElement))) item.id
        item.byElement
      busyCount := busyUnmark (busyMark state.busyCount item.busy) ((state.openItems[item.id]?).toList.flatMap OpenItem.busy)
      reachIn := reachUnmark (reachMark state.reachIn item.elementReach) ((state.openItems[item.id]?).toList.flatMap OpenItem.elementReach)
      reporting := state.reachReported
        ((item.elementReach ++ (state.openItems[item.id]?).toList.flatMap OpenItem.elementReach).map (·.1))
      idled := idleReport state.idled state.issuing ((state.openItems[item.id]?).toList.flatMap OpenItem.busy) }

/-- An item waiting for the begun `occurrence`, with its key, which a reader of the item just opened looks it up by. Its
kind is the one a job created in the occurrence's instance takes (R-31, `OpenKind.created`), as every opener's is, so an
intermediate Timer catch's Timer under a suspended Timer job definition opens suspended, as CIB creates it through its
declaration (`TimerDeclarationImpl.java:166-182`), which takes the definition's state (`JobDeclaration.java:90-104`). -/
def openItemKey (state : State) (kind : OpenKind) (occurrence : Occurrence) : State × ItemKey :=
  let kind := kind.created (state.definitionSuspended occurrence.scope) occurrence.element
  let (state, position) := state.issuePosition
  let (state, id) := state.issueItem occurrence.id .wait
  (state.putItem { id, position, kind, element := occurrence.element, scope := occurrence.scope } occurrence, id)

/-- An item waiting for the begun `occurrence`. -/
def openItem (state : State) (kind : OpenKind) (occurrence : Occurrence) : State :=
  (state.openItemKey kind occurrence).1

/-- A subscription item for `element` at `site`, with a fresh reservation numbered on the counter the site names
(`ItemSite.role`: a job's on its job counter, `Feature.Flow.openJob`), carrying `released` (`State.reserve`), hanging on
the site's host, if any. -/
def openSubscription (state : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource := none) : State × OpenItem :=
  let kind := kind.created (state.definitionSuspended scope) element
  let (state, occurrence) := state.reserve element scope site.role .flow released
  let (state, position) := state.issuePosition
  let (state, id) := state.issueItem occurrence.id .subscription
  let item : OpenItem := { id, position, kind, element, scope, site }
  (state.putItem item occurrence, item)

/-- A Multi-Instance instance staged at its generation behind its `asyncBefore` job (R-01): a fresh reservation of
`element` on its own counter in the instance's scope occurrence, continuing into the body `body`, and its job at the
`instance` site, the one opener that pairs that phase, site, counter and continuation (hub class H5), so each holds of
the others by construction. Its run begins the reservation (`Feature.Subscriptions.fireInstance`). -/
def openInstanceJob (state : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) : State × OpenItem :=
  let kind := OpenKind.created (state.definitionSuspended scope) element (.job { phase := .staged, dueMs, priority })
  let (state, held) := state.reserve element scope .element (.multiInstance body)
  let (state, position) := state.issuePosition
  let (state, id) := state.issueItem held.id .subscription
  let item : OpenItem := { id, position, kind, element, scope, site := .staged }
  (state.putItem item held, item)

/-- A Multi-Instance instance's `asyncAfter` job (R-04), opened once the instance completed: a fresh reservation of
`element` on its job counter in the instance's scope occurrence `scope`, continuing into the body `body`, and its job at
the `job` site in the `counted` phase, the one opener that pairs that phase, site, counter and continuation (hub class
H5). Its run completes the anchor by no flow (`Feature.Subscriptions.fireJob`), whose continuation counts the instance. -/
def openInstanceAfterJob (state : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) : State × OpenItem :=
  let kind := OpenKind.created (state.definitionSuspended scope) element (.job { phase := .counted, dueMs, priority })
  let (state, anchor) := state.reserve element scope .job (.multiInstance body)
  let (state, position) := state.issuePosition
  let (state, id) := state.issueItem anchor.id .subscription
  let item : OpenItem :=
    { id, position, kind, element, scope, site := .job }
  (state.putItem item anchor, item)

/-- A Compensation Event Sub-Process's `asyncBefore` job (R-07), stood in its handler context `context`, the scope
occurrence `Feature.Compensation.beginHandler` entered for the handler `element` below the run's scope occurrence: a
subscription on the handler's job counter there at the `job` site in the `handler` phase, the one opener of that phase
(hub class H5). Its law takes the context to be entered for the handler (`JobPhase.Stands`), so the job's run reads the
run off the key (`Feature.Subscriptions.fireJob`). `priority` is the one its creator evaluated (`Hooks.jobPriority`). -/
def openHandlerJob (state : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (context : ScopeOccurrenceId) :
    State × OpenItem :=
  state.openSubscription (.job { phase := .handler, dueMs, priority }) element context .job

def closeItem (state : State) (id : ItemKey) : State :=
  { state with
      openItems := state.openItems.erase id
      attached := itemsDrop state.attached id ((state.openItems[id]?).bind (·.attachedTo))
      elements := itemsDrop state.elements id ((state.openItems[id]?).bind (·.byElement))
      busyCount := busyUnmark state.busyCount ((state.openItems[id]?).toList.flatMap OpenItem.busy)
      reachIn := reachUnmark state.reachIn ((state.openItems[id]?).toList.flatMap OpenItem.elementReach)
      reporting := state.reachReported (((state.openItems[id]?).toList.flatMap OpenItem.elementReach).map (·.1))
      idled := idleReport state.idled state.issuing ((state.openItems[id]?).toList.flatMap OpenItem.busy) }

/-- Enter a new scope occurrence of `element` inside `parent`, with the given local variables (`Variables.ofBindings`). The scope
belongs to `occurrence`, when it has one, and is its frame where `frame` says so (`ScopeOccurrence.frame`). -/
def enterScope (state : State) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) (occurrence : Option OccurrenceId) (frame : Bool := false) : State × ScopeOccurrenceId :=
  let (state, ordinal) := state.issue (.scope { parent, element })
  let id := parent.child element ordinal
  let (state, position) := state.issuePosition
  let left := state.calledAt id
  ({ state with
      scopeMap := state.scopeMap.insert id { id, element := some element, position, occurrence, frame }
      owners := ownersPut (ownersDrop state.owners id ((state.scopeMap[id]?).bind (·.occurrence))) id occurrence
      variables := state.variables.insert id (Variables.ofBindings locals)
      busyCount := busyUnmark (busyMark state.busyCount id.parent?.toList)
        ((state.scopeMap[id]?).toList.filterMap (·.parent))
      reachIn := reachUnmark (reachMark state.reachIn ({ id, element := some element, position, occurrence, frame } : ScopeOccurrence).elementReach)
        ((state.scopeMap[id]?).toList.flatMap ScopeOccurrence.elementReach)
      reporting := state.reachReported ((({ id, element := some element, position, occurrence, frame } : ScopeOccurrence).elementReach ++
        (state.scopeMap[id]?).toList.flatMap ScopeOccurrence.elementReach).map (·.1))
      calledIn := countUnmark state.calledIn left
      leftInstances := leftRecord state.leftInstances left
      idled := idleReport state.idled state.issuing (id :: (state.scopeMap[id]?).toList.filterMap (·.parent)) }, id)

/-- Bind `locals` in `scope`'s own variables, the later of two bindings of one name winning, and log no write: a
feature's own locals that its behaviour sets and no Conditional or release reads as a write, as a Multi-Instance body's
counters (`MultiInstanceActivityBehavior:196-198`). -/
def bindLocals (state : State) (scope : ScopeOccurrenceId) (locals : List (String × Value)) : State :=
  { state with
      variables := state.variables.insert scope
        (locals.foldl (fun set (name, value) => set.insert name value) (state.variables.getD scope ∅)) }

/-- The process the Call that entered the called root `scope` bound (its `slots.instances` entry); `none` for any other
scope occurrence. -/
def calledProcessAt? (state : State) (program : Program) (scope : ScopeOccurrenceId) : Option CalledProcess :=
  (state.slots.instances[scope]?.bind (·.definition)).bind fun definition =>
    if state.calledRoot scope then program.processes.find? (·.definition == definition) else none

/-- The elements the scope occurrence `scope` declares: for a called root, the process-level elements of the process its
Call bound (its `slots.instances` entry), not the Call Activity's, since a called Process behaves as a normal Process
(BPMN 2.0.2 §13.3.4); otherwise the children of its element. -/
def childrenOf (state : State) (program : Program) (scope : ScopeOccurrenceId) : List Element :=
  let occurrence := state.scopeOf? scope
  let bound := state.slots.instances[scope]?.bind (·.definition)
  match occurrence.bind (·.calledInstance), bound with
  | some _, some definition =>
    ((program.processes.find? (·.definition == definition)).map program.processChildren).getD []
  | _, _ => program.children (occurrence.bind (·.element))

/-- The nearest occurrence of the Scope `element` from `scope` outward, up to the root of its process instance: the
occurrence whose frame holds the items `element` declares for a site in `scope`. -/
def declaring? (state : State) (scope : ScopeOccurrenceId) (element : ElementId) : Option ScopeOccurrenceId :=
  let rec go : (segments : List ScopeSegment) → (scope : ScopeOccurrenceId) → scope.segments = segments →
      Option ScopeOccurrenceId
    | [], _, _ => if ((state.scopeOf? root).bind (·.element)) == some element then some root else none
    | _ :: rest, scope, segments =>
      if ((state.scopeOf? scope).bind (·.element)) == some element then some scope
      else if state.calledRoot scope then none
      else if state.stands scope then go rest (scope.up segments) rfl else none
  go scope.segments scope rfl

/-- Whether the frame of `scope` shows its binding of `name` to a reader in `reader`. A Scope's item is accessible inside an
occurrence of the Scope alone (BPMN 2.0.2 §10.4.1), so there the name means the item and only an occurrence of that Scope
shows it: another frame's binding neither shadows the item nor stands in for it while it is unset. Anywhere else the name
is an ordinary variable's, which every frame shows (CIB-LIM-0213). -/
def shows (state : State) (program : Program) (reader scope : ScopeOccurrenceId) (name : String) : Bool :=
  match program.itemScope? name with
  | none => true
  | some element =>
    ((state.scopeOf? scope).bind (·.element)) == some element || (state.declaring? reader element).isNone

/-- The variables `scope` itself holds, without the chain behind it, in name order. -/
def ownVariables (state : State) (scope : ScopeOccurrenceId) : List (String × Value) :=
  (state.variables.getD scope ∅).toList

/-- The bindings the frame of `scope` shows to a reader in `reader` (`shows`), in name order. -/
def frame (state : State) (program : Program) (reader scope : ScopeOccurrenceId) : List (String × Value) :=
  (state.ownVariables scope).filter (state.shows program reader scope ·.1)

/-- Variables visible from `scope`, innermost first, up to the root of its process instance, each frame's as it
`shows` them. -/
def visible (state : State) (program : Program) (scope : ScopeOccurrenceId) : List (String × Value) :=
  let rec go : (segments : List ScopeSegment) → (current : ScopeOccurrenceId) → current.segments = segments →
      List (String × Value)
    | [], _, _ => state.frame program scope root
    | _ :: rest, current, segments =>
      state.frame program scope current ++
        if state.calledRoot current then [] else if state.stands current then go rest (current.up segments) rfl else []
  go scope.segments scope rfl

/-- What encloses the scope occurrence `scope`, read on its own behalf: what its parent sees, without a variable that has
the name of an item `scope`'s element declares. Inside the Scope that name is the item's, which only `scope`'s own frame
holds (`shows`), so a value around it never stands in for the item. A site that reads a standing Scope's own variables
apart from what is around them (its outputs, its Event Sub-Processes' start names) reads the rest here, never through
`visible` of the parent. Empty where `scope` has no parent. -/
def visibleAround (state : State) (program : Program) (scope : ScopeOccurrenceId) : List (String × Value) :=
  let entry := state.scopeOf? scope
  ((((entry.bind (·.parent)).map (state.visible program)).getD []).filter fun binding =>
    let item := program.itemScope? binding.1
    item.isNone || item != entry.bind (·.element))

/-- What a site of `element` that stands outside it sees from `scope`, the mirror of `visibleAround`: the frames of
`element` from `scope` outward, its own and its loop's, without the items `element` declares, then what the scope
occurrence around them sees. Such a site is a flow out of the element, a boundary Event on it, its input or its loop: none
is inside an occurrence of the Scope (BPMN 2.0.2 §10.4.1), yet each reads the element's own locals or its loop's. Only
the element's own frame holds items, a loop's frames hold the loop's locals. A called instance's root has the element of
its Call and is no frame of it: there the walk ends, as every walk outward does. Where `scope` is no frame of `element`
this is `visible`. -/
def visibleOutside (state : State) (program : Program) (element : ElementId) (scope : ScopeOccurrenceId) :
    List (String × Value) :=
  let rec go : (segments : List ScopeSegment) → (current : ScopeOccurrenceId) → current.segments = segments →
      List (String × Value) × ScopeOccurrenceId
    | [], _, _ => ([], root)
    | _ :: rest, current, segments =>
      match state.scopeOf? current with
      | none => ([], current)
      | some entry =>
        if entry.element != some element || state.calledRoot current then ([], current) else
        let further := go rest (current.up segments) rfl
        let inner := (entry.occurrence.bind state.occurrence?).any (!·.role.isBody)
        ((state.ownVariables current).filter (fun binding => !(inner && program.itemScope? binding.1 == some element)) ++
          further.1, further.2)
  let passed := go scope.segments scope rfl
  passed.1.filter (fun binding => (program.itemScope? binding.1).all fun declaring =>
    declaring == element || (state.declaring? passed.2 declaring).isNone) ++ state.visible program passed.2

/-- Whether the scope occurrence `entry` is an Event's frame (R-16), which holds the Event's locals and is no level of the
process: nothing but a compensation run a throw started lies in one. -/
def eventFrame (program : Program) (entry : ScopeOccurrence) : Bool :=
  entry.calledInstance.isNone && ((entry.element.bind program.element?).bind (·.event?)).isSome

/-- The scope occurrence a compensation handler begun in a context below `scope` is published in: the nearest from
`scope` outward that is neither an Event's frame nor without an occurrence of its own, as a context is. CIB reads a
handler's parent activity instance past the throwing execution (`DefaultHistoryEventProducer.java:104-105`,
`CompensationBehavior#getParentActivityInstanceId`), though the handler runs below it and reads its locals. -/
def publishedIn (state : State) (program : Program) (scope : ScopeOccurrenceId) : ScopeOccurrenceId :=
  let rec go : (segments : List ScopeSegment) → (scope : ScopeOccurrenceId) → scope.segments = segments →
      ScopeOccurrenceId
    | [], scope, _ => scope
    | _ :: rest, scope, segments =>
      let passed := (state.scopeOf? scope).any fun entry =>
        entry.calledInstance.isNone && (entry.occurrence.isNone || eventFrame program entry)
      if passed && state.stands (scope.up segments) then go rest (scope.up segments) rfl else scope
  go scope.segments scope rfl

end State

end Kernel
