module

public import Kernel.State.CallDepth
public import Kernel.Step.Order
public import Kernel.State.Rename

/-! # Step: commit

How a micro-step's effects become the input's journal: `journalDraft` turns the draft into one `Transition` of the
closure, keyed by the unit that ran it, and `orderJournal` commits a settled closure: its transitions and intents in run
order, read from the run log (`RunLog.runPosition`), every family keyed by a unit key emptied, so no unit key outlives
its closure (DC4), and every identity the closure issued renamed to its committed ordinal (`compact`, DC12).
`Kernel.Step.conclude` applies the first once it has told the features what the micro-step removed and wrote, since what
they add to the draft (a dropped firing) is this micro-step's; only `Kernel.Step` calls those hooks (guard 17). The
renaming itself writes the state, so it is `Kernel.State.Rename`'s, which takes the continuation renaming from here:
`Continuation.rekey` is `Kernel.Step`'s match on `Continuation`; nothing else here matches a guarded type.
-/

public section

namespace Kernel.Step

/-- The draft as the transition of the unit `unit`, the draft and the write log emptied. -/
def journalDraft (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (state : State) :
    State :=
  { state with
      transitions := state.transitions.insert unit (state.draft.transition cause element owner), offerRounds := state.offerCounted unit, draft := {}
      writes := [] }

/-- The entries of a unit-keyed family in run order: by the position at which each unit ran, then by key, so the order
never depends on the map's (KD7). -/
def byRun {α : Type} (log : RunLog) (entries : TreeMap UnitKey α compare) : List α :=
  ((entries.toList.map fun (unit, value) => (log.runPosition unit, unit, value)).mergeSort fun a b =>
    a.1 < b.1 || a.1 == b.1 && compare a.2.1 b.2.1 != .gt).map (·.2.2)

/-! ## Compaction at commit (DC12) -/


/-- A continuation with its identities renamed. -/
def _root_.Kernel.Continuation.rekey (occurrence : OccurrenceId → OccurrenceId)
    (scope : ScopeOccurrenceId → ScopeOccurrenceId) : Continuation → Continuation
  | .flow => .flow
  | .multiInstance body => .multiInstance (occurrence body)
  | .compensation home => .compensation (scope home)

/-- The renaming an assignment defines: an assigned fresh issue's committed ordinal, every other issue itself. -/
def renameBy (assigned : TreeMap Issue Nat compare) (issue : Issue) : Issue :=
  match issue with
  | .committed _ => issue
  | .fresh _ _ => match assigned.get? issue with
    | some ordinal => .committed ordinal
    | none => issue

/-- A slot's first ordinal for the closure's issues: its counter in `state`, the closure's starting state (`compact`), or
0 for a slot whose owner the closure issued, which has no counter yet. -/
def slotBase (state : State) : ClaimSlot → Nat
  | .scope slot => if slot.parent.fresh then 0 else state.scopeOrdinals.getD slot 0
  | .occurrence slot => if slot.parent.fresh then 0 else state.occurrenceOrdinals.getD slot 0
  | .item occurrence => if occurrence.fresh then 0 else state.itemOrdinals.getD occurrence 0
  | .position => state.nextOrder
  | .activation slot => state.activationCount slot + 1

/-- One issue takes its slot's next ordinal; the slot counts past it. An occurrence's issue is its order position too
(DC25), so it also counts the position slot past the number `positionsOf` gives that position. -/
def assignStep (base : ClaimSlot → Nat) (acc : TreeMap Issue Nat compare × TreeMap ClaimSlot Nat compare)
    (claim : Issue × ClaimSlot) : TreeMap Issue Nat compare × TreeMap ClaimSlot Nat compare :=
  let ordinal := acc.2.getD claim.2 (base claim.2)
  let next := acc.2.insert claim.2 (ordinal + 1)
  (acc.1.insert claim.1 ordinal, match claim.2 with
    | .occurrence _ => next.insert .position (next.getD .position (base .position) + 1)
    | .scope _ | .item _ | .position | .activation _ => next)

/-- An issue's rank in `issuerOrder`, read from the run log: under `declarationDepthFirst` a fresh issue's unit's run
position, above every committed issue's 0; under `orderInvariant` 0, since that order reads no log. -/
def issueRank (schedule : BranchSchedule) (log : RunLog) : Issue → Nat
  | .committed _ => 0
  | .fresh unit _ =>
    match schedule with
    | .declarationDepthFirst => (orderKey log unit 0).1 + 1
    | .orderInvariant => 0

/-- `issuerOrder` between two units of one `issueRank`: the unit keys under `declarationDepthFirst`, whose run positions
tie, the breadth order itself under `orderInvariant`. -/
def tieOrder (schedule : BranchSchedule) : UnitKey → UnitKey → Ordering :=
  match schedule with
  | .declarationDepthFirst => compare
  | .orderInvariant => UnitKey.breadth.val

/-- The closure's issues in the closure's position order under `schedule` (`issuerOrder`, DC13): by their units, then by
their index in the unit. So the commit numbers positions in the order the closure's bodies compared them, and under
`orderInvariant` every slot's numbering is a function of the end state (KD1). -/
def issueOrder (schedule : BranchSchedule) (log : RunLog) (state : State) : List (Issue × ClaimSlot) :=
  -- Each issue's run position is read once, not in every comparison: the sort's comparisons dominated the commit of a
  -- closure at its bound (2026-11-25: 12 s of a 13 s case, two run-log lookups each). `issueOrder_eq` is the plain sort.
  ((state.issued.toList.map fun claim => (issueRank schedule log claim.1, claim)).mergeSort fun a b =>
    a.1 < b.1 || a.1 == b.1 && Issue.notAfter (tieOrder schedule) a.2.1 b.2.1).map (·.2)

/-- The claims of every slot but an activation's, in issue order. -/
def identityClaims (claims : List (Issue × ClaimSlot)) : List (Issue × ClaimSlot) :=
  claims.filter fun claim => match claim.2 with
    | .activation _ => false
    | .scope _ | .occurrence _ | .item _ | .position => true

/-- The public key an activation claim names: its slot's process instance and element, the issue, the element role. -/
def claimKey (claim : Issue × ActivationSlot) : OccurrenceKey :=
  { processInstanceId := claim.2.processInstance, element := claim.2.element, activation := claim.1, role := .element }

/-- The Multi-Instance body and item an activation numbers an instance of: the body its occurrence continues into and the
index of the active slot it stands in, `none` for every other activation. The occurrence carrying the activation is
found under its public key in the reference index (`State.refs`), one lookup. -/
def instanceItem? (state : State) (claim : Issue × ActivationSlot) : Option (OccurrenceId × Nat) :=
  if !claim.2.role.isElement then none else
  ((state.refs[claimKey claim]?).bind state.occurrence?).bind fun occurrence =>
    occurrence.continuation.body?.bind fun body => (state.slots.multiInstanceMap[body]?).bind fun record =>
      (record.instances.findIdx? (·.runningIn? == some occurrence.scope)).map (body, ·)

/-- An activation's claim, `none` for every other slot's. -/
def activationClaim? (claim : Issue × ClaimSlot) : Option (Issue × ActivationSlot) :=
  match claim.2 with
  | .activation slot => some (claim.1, slot)
  | .scope _ | .occurrence _ | .item _ | .position => none

/-- The activation claims in issue order, each with the instance item it numbers under `schedule`: under
`orderInvariant` an instance's body and item (`instanceItem?`), under `declarationDepthFirst` none, whose issue order is
its begin order. -/
def taggedActivations (schedule : BranchSchedule) (state : State) (claims : List (Issue × ClaimSlot)) :
    List ((Issue × ActivationSlot) × Option (OccurrenceId × Nat)) :=
  (claims.filterMap activationClaim?).map fun claim =>
      (claim, match schedule with
        | .orderInvariant => instanceItem? state claim
        | .declarationDepthFirst => none)

/-- The place in the closure's order of the tagged activation at issue-order index `place`: its own index, but an
instance of a body takes the places of that body's instances in item order (KD5), its rank among them by item, then by
index. So one body's instances are numbered in item order, and every other activation keeps its place. -/
def activationPlace (tagged : List ((Issue × ActivationSlot) × Option (OccurrenceId × Nat))) (place : Nat) :
    Option (OccurrenceId × Nat) → Nat
  | none => place
  | some (body, item) =>
    let group := tagged.zipIdx.filter fun entry => entry.1.2.map (·.1) == some body
    let rank := group.countP fun entry => match entry.1.2 with
      | some (_, other) => other < item || (other == item && entry.2 < place)
      | none => false
    ((group.map (·.2))[rank]?).getD place

/-- The activation claims by the depth their process instance's name resolves to (`InstanceName.callDepth`), by their
place within one depth (`activationPlace`): a Call's activation is numbered before every activation in the instance it
calls, whose name carries it one level deeper, and one depth keeps issue order but for one body's instances, which take
their places in item order. The depth is the resolved name's, not the pending name's Calls: a standing called name and a
pending one that resolve alike share one slot, and sorting them by their Calls would number them against issue order. -/
def activationOrder (tagged : List ((Issue × ActivationSlot) × Option (OccurrenceId × Nat))) :
    List (Issue × ActivationSlot) :=
  -- Each depth is parsed once, not in every comparison (`activationOrder_eq` is the plain sort).
  (((tagged.zipIdx.map fun entry => (entry.1.1, activationPlace tagged entry.2 entry.1.2)).map fun entry =>
      (entry.1.2.processInstance.callDepth, entry)).mergeSort fun a b =>
    a.1 < b.1 || a.1 == b.1 && a.2.2 ≤ b.2.2).map (·.2.1)

/-- An activation slot under its process instance's name resolved by the ordinals `assigned` holds. -/
def resolveSlot (assigned : TreeMap Issue Nat compare) (slot : ActivationSlot) : ActivationSlot :=
  { slot with processInstance := slot.processInstance.rename (renameBy assigned) }

/-- One activation takes the next ordinal of its slot under its instance's resolved name (KD5): every activation its
name carries is numbered already (`activationOrder`), so two pending instances one name resolves to count on one counter,
the one a committed instance of that name counts on, as the base's `activate` counted on its resolved string. -/
def activationStep (base : ClaimSlot → Nat) (acc : TreeMap Issue Nat compare × TreeMap ClaimSlot Nat compare)
    (claim : Issue × ActivationSlot) : TreeMap Issue Nat compare × TreeMap ClaimSlot Nat compare :=
  assignStep base acc (claim.1, .activation (resolveSlot acc.1 claim.2))

/-- Every issue's committed ordinal, per slot in issue order above the slot's base, and each advanced slot's next
ordinal: the identities keyed by the slot as issued, then the activations by their resolved slot (`activationStep`).
Within one resolved slot the activations keep issue order, so the depth order changes no ordinal. -/
@[inline] def assign (schedule : BranchSchedule) (start : State) (log : RunLog) (state : State) :
    TreeMap Issue Nat compare × TreeMap ClaimSlot Nat compare :=
  (activationOrder (taggedActivations schedule state (issueOrder schedule log state))).foldl (activationStep (slotBase start))
    ((identityClaims (issueOrder schedule log state)).foldl (assignStep (slotBase start)) (∅, ∅))

/-- One issue on the position counter: an occurrence's issue takes the counter's next number as its order position, a
position's issue counts past the one `assignStep` gives it, and every other issue leaves the counter. -/
def positionStep (acc : TreeMap Issue Nat compare × Nat) (claim : Issue × ClaimSlot) : TreeMap Issue Nat compare × Nat :=
  match claim.2 with
  | .occurrence _ => (acc.1.insert claim.1 acc.2, acc.2 + 1)
  | .position => (acc.1, acc.2 + 1)
  | .scope _ | .item _ | .activation _ => acc

/-- The order position each occurrence issue of the closure commits to (DC25): in issue order from `start`'s position
counter, counted with the position slot's own issues, as `assignStep` counts them. Inlined into `compact` with
`assign`, so the compiler shares their one `issueOrder` and the commit sorts the closure's issues once, not twice. -/
@[inline] def positionsOf (schedule : BranchSchedule) (start : State) (log : RunLog) (state : State) :
    TreeMap Issue Nat compare :=
  ((issueOrder schedule log state).foldl positionStep (∅, start.nextOrder)).1

/-- The counters after the commit: each advanced slot's next ordinal under its renamed slot, where its renamed owner
stands; a counter whose owner the closure removed goes, as it went with its owner (`State.clearInside`,
`State.removeOccurrence`). A counter never decreases (`raiseCounter`): an advanced slot's next ordinal is at or above its
committed counter, so this changes no value, and the laws need no premise that two slots rename apart. -/
def raiseCounter {α : Type} [Ord α] [Std.TransOrd α] (counters : TreeMap α Nat compare) (slot : α) (ordinal : Nat) : TreeMap α Nat compare :=
  counters.insert slot (max ordinal (counters.getD slot 0))

/-- Whether `state` still names the process instance `name`, so the commit keeps its activation counters (DC24): the
process instance itself, or one a standing scope occurrence calls, which `State.instanceOf` gives every standing scope
occurrence, or the thrower's of a compensation run in progress, whose key the counter keeps bounding
(`Proofs.Compensation.TriggersApart.counted`). Read off the called-instance and trigger indexes, each a lookup, which
count the scope occurrences' called instances and the runs' throwers (`Laws.State.CalledIndexed`,
`Laws.State.TriggersCounted`), so a name either counts is live (`Laws.Step.instanceLive_of_called`). In an admitted
model a run's thrower runs in the run's own instance, so the last clause keeps no counter the first two drop; the lane
does not prove that relation, which would tie a caught Cancel's trigger to its Transaction's instance
(`Feature.Propagation.leaveOccurrence`). -/
def instanceLive (state : State) (name : InstanceName) : Bool :=
  name == .named state.instanceId || state.calledIn.getD name 0 != 0 ||
    state.slots.compensation.triggers.getD name 0 != 0

/-- The activation counters once the commit prunes the instances the closure left (DC24): for each name a writer
recorded leaving (`State.leftInstances`) that `state` no longer names (`instanceLive`), its counters as the one key
range they form, since a slot leads with its process instance (`Ord ActivationSlot`), never a pass over the counters. -/
def pruneLeft (state : State) : TreeMap ActivationSlot Nat compare :=
  state.leftInstances.foldl (fun counters name _ =>
    if instanceLive state name then counters
    else eraseRange counters { processInstance := name, element := ⟨""⟩, role := .element } (·.processInstance == name))
    state.activations

def advanceCounters (r : Issue → Issue) (next : TreeMap ClaimSlot Nat compare) (renamed : State) : State :=
  next.foldl (fun state slot ordinal =>
    match slot with
    | .scope slot =>
      let slot := { slot with parent := renameScope r slot.parent }
      if renamed.stands slot.parent then { state with scopeOrdinals := raiseCounter state.scopeOrdinals slot ordinal }
      else state
    | .occurrence slot =>
      let slot := { slot with parent := renameScope r slot.parent }
      if renamed.stands slot.parent then
        { state with occurrenceOrdinals := raiseCounter state.occurrenceOrdinals slot ordinal }
      else state
    | .item occurrence =>
      let occurrence := renameId r occurrence
      if (renamed.occurrence? occurrence).isSome then
        { state with itemOrdinals := raiseCounter state.itemOrdinals occurrence ordinal }
      else state
    | .position => { state with nextOrder := max ordinal state.nextOrder }
    | .activation slot =>
      -- The counter keeps the last activation numbered, one below the slot's next, under the instance's committed name;
      -- an instance the closure left keeps none (DC24's prune, `instanceLive`).
      let slot := { slot with processInstance := slot.processInstance.rename r }
      if instanceLive renamed slot.processInstance then
        { state with activations := raiseCounter state.activations slot (ordinal - 1) }
      else state) renamed

/-- Whether two fresh issues share their index and their units agree on depth, fingerprint and root. -/
def sameIssuerName : Issue → Issue → Bool
  | .fresh unit index, .fresh other index' =>
    index == index' && unit.spine.level == other.spine.level && unit.spine.fingerprint == other.spine.fingerprint &&
      unit.root == other.root
  | _, _ => false

/-- Whether two distinct units of the closure issued at a common index and agree on depth, fingerprint and root: the
TypeScript kernel names an issuer by those fixed-size fields, so it would order such a pair otherwise than the full key
does. Distinct steps have distinct fingerprint codes (`UnitStep.stepCode`), so only a 64-bit fingerprint collision makes
such a pair. One pass in the table's order, which runs the fresh issues by index, then unit, and the units by depth,
fingerprint, root and path, so such a pair has a neighbouring pair of the same kind (`Laws.Step.compact_issuersNamed`),
and the table's keys are distinct, so the neighbours' units differ. -/
def issuerCollision (issued : TreeMap Issue ClaimSlot compare) : Bool :=
  (issued.foldl (init := ((none : Option Issue), false)) fun acc issue _ =>
    (some issue, acc.2 || acc.1.any (sameIssuerName · issue))).2

/-- Rename every identity the closure issued to its committed form (DC12): in issue order, every issue takes its slot's
next ordinal above the slot's counter in `start`, the closure's starting state, so the committed keys are the ones a
counter at issue gave, even for a slot whose owner the closure removed, which prunes its counters (`State.leaveScope`);
the counters of owners that stand advance past them. The issue table empties. An issue no unit made (issued between
micro-steps) is an invariant failure; two issuers a fixed-size name cannot tell apart (`issuerCollision`) are refused.
A closure that issued nothing commits its state as it is, and an issuing commit renames only the entries the closure
issued or marked (`renameTouched`), which `renameState`, the walk of every identity the state holds, specifies. -/
def compact (schedule : BranchSchedule) (start : State) (log : RunLog) (state : State) : Outcome :=
  if state.issued.isEmpty then .ok state
  else if state.issued.any (fun issue _ => issue.unit? == some (.ofRoot .seed)) then
    .error (.semanticFailure .invariant "issue-outside-unit")
  -- dynamic-only(capacity): a 64-bit fingerprint collision between two units of one closure, which no model property predicts
  else if issuerCollision state.issued then .error (.unsupported "unit-fingerprint-collision")
  else
    let (assigned, next) := assign schedule start log state
    -- The activations as well as the ordinals (KD5, owner decision 2026-11-25): numbered in issue order on their resolved
    -- name's counter, so under `orderInvariant` same-element activations of one closure take the schedule-free order,
    -- one body's instances item order (`activationPlace`), and the names of the instances its Calls entered resolve with
    -- them (`InstanceName.rename`).
    let r := renameBy assigned
    .ok { advanceCounters r next (renameTouched r (renameBy (positionsOf schedule start log state))
            (Continuation.rekey (renameId r) (renameScope r)) state) with issued := ∅, issuing := .ofRoot .seed, issueNext := 0 }

/-- Refuse a closure that entered a called instance whose name the commit resolves past `Bounds.instanceIdentityBytes`
(OD14), whether the instance still stands or ended in the closure, and no schedule
changes the number the commit gives its Call's activation. The journal's instance facts give the name of every instance
the closure entered (`State.enterCalled`), one that begins nothing in the closure included, as a called start marked
`asyncBefore` stands its job instead (`Feature.Work.Call.invoke`, R-37); reading them, not the standing scope
occurrences, keeps the check to what the closure created (DC21). A name the start state calls is within the bound, as
the commit that made that state, or the host's decode of it, checked. The process instance's own name is the host's.
Under `declarationDepthFirst` the Call refused such a name already (`Ctx.nameFits`). -/
def boundIdentities (bound : Nat) (state : State) : Outcome :=
  if state.journal.any fun transition => transition.instances.any fun fact =>
      fact.processInstanceId != .named state.instanceId && fact.processInstanceId.text.utf8ByteSize > bound then
    .error (.unsupported "instance-identity-bound") -- dynamic-only(capacity): a Call's activation number grows with its closure
  else .ok state

/-- The first request a scan reached, before any refusal, so a publication that asks the host is left to `refusalOf`'s
harness failure whatever else it refuses; otherwise the refusal with the least code in the codes' string order, so the
code a scan of open items reports never depends on the order it scans them in. Of two refusals with one code the first
is kept, which only a scan's refusal kinds could tell apart, and a scan refuses only as `unsupported`. -/
def leastRefusal (refusals : List Failure) : Option Failure :=
  match refusals.find? fun failure => failure.code?.isNone with
  | some request => some request
  | none => refusals.foldl (init := none) fun least failure => match least with
    | some kept => match failure.code?, kept.code? with
      | some code, some keptCode => if code < keptCode then some failure else some kept
      | _, _ => some kept
    | none => some failure

/-- The elements whose subscription models a correlation key, of all that open an item with one (`subscribers`), read by
the definition `Hooks.correlates` reads (`Trigger.modeledKeys`): so a key
admission comes to allow on another kind of element is among them. Read off the program alone, so a model without a key
has none, whatever stands open. -/
def keyedElements (ctx : Ctx) : List ElementId :=
  ((subscribers ctx).filter fun (_, subscription) => !subscription.trigger.modeledKeys.isEmpty).map (·.1)

/-- The open items of the elements that model a key, read off the element index (DC21): each keyed wait once, and nothing
of the other open items. -/
def keyedWaits (ctx : Ctx) (state : State) : List OpenItem :=
  (keyedElements ctx).flatMap fun element => itemsIn state.elements state.openItems (·.byElement) element.value

/-- Why no Message can be matched with the waiting `item` of `state`, or `none`: a key it models that is outside the key
domain. A delivery that names no key evaluates every one the wait models (`Hooks.correlates`) and compares none. -/
def keyRefusal? (hooks : Hooks) (ctx : Ctx) (state : State) (item : OpenItem) : Option Failure :=
  item.kind.view.channel.bind fun channel =>
    match hooks.correlates ctx item channel [] state with
    | .error failure => some failure
    | .ok _ => none

/-- Refuse a step that leaves a wait open whose modelled key is unbound, empty or no String, one that opens it so and one
that takes the key of a standing wait alike: a publication that reaches such a wait is refused whole
(`Population.messageReceivers`), so one instance would keep the Message from every other. A wait that was unusable in
`before` refuses no step, or nothing could run on its instance any more, not even what cures it. The refusal is a function
of the settled state and `before`, never of the order the closure's units ran in: it reads no run log and no journal, and
of several refusals the least code stands (`leastRefusal`).

Every commit reads each open keyed wait once, whatever the step touched: the one pass of a commit that departs from DC21. Asking only the waits the step opened, or whose variable it wrote, would take the answer from what
the closure did, which the refusal must not depend on, and a second reading of which variables a wait's key reads. An
instance whose model has no key pays nothing. -/
def usableKeys (hooks : Hooks) (ctx : Ctx) (before : Option State) (state : State) : Outcome :=
  let refusals := (keyedWaits ctx state).filterMap fun item =>
    (keyRefusal? hooks ctx state item).filter fun _ =>
      (before.bind fun was => (was.openItems[item.id]?).bind (keyRefusal? hooks ctx was)).isNone
  match leastRefusal refusals with
  | some failure => .error failure
  | none => .ok state

/-- What a commit must satisfy as a whole, checked on the compacted state of the input that ran on `before`: the called
instances' names (`boundIdentities`), then the open waits' keys (`usableKeys`). -/
def checkedCommit (hooks : Hooks) (ctx : Ctx) (before : Option State) (state : State) : Outcome :=
  usableKeys hooks ctx before =<< boundIdentities ctx.program.options.bounds.instanceIdentityBytes state

/-- The scope occurrences a settled closure may leave idle: those `state` reports under any unit and those its queued
tokens, which the commit drops, kept busy; the ones standing that are no frame (`idleSeed`). -/
def idleCandidates (state : State) : List ScopeOccurrenceId :=
  (idleReportedScopes state.idled ++ (state.allTokens.take state.queuedTokens.size).map (·.busyScope)).filter
    fun scope => (state.scopeMap[scope]?).any (!·.frame)

/-- The scope occurrences a commit leaves the next closure's offer queue (`State.offerSeed`), before its renaming, none
while nothing is parked: those of the arrivals the renaming may move (`touchedArrivals`), or every parked arrival's when
the closure journalled the instance's completion, after which its hooks may have parked arrivals that no read refused
(`Laws.Step.Rested`), a pass made once in the instance's life. A held occurrence's or a compensation run's resume reach entry needs no seed: the one stands in its
own scope occurrence (`Laws.State.RenameCovered.held`), the other in an issued one (`Laws.State.ResumesIssued`), which
the renaming moves onto no standing one but itself. -/
def commitSeed (state : State) : List ScopeOccurrenceId :=
  if state.slots.parkedMap.isEmpty then []
  else if state.transitions.contains (.ofRoot (.idle [])) then state.slots.parked.map (·.occurrence.scope)
  else (touchedArrivals state.slots.parkedMap state.issued).map (·.scope)

/-- Commit a settled closure: its transitions as the journal and its batches' intents as the input's intents, each in the
order its units ran, every family keyed by a unit key emptied, so no unit key outlives its closure (DC4), and every
identity it issued compacted (`compact`, DC12) against the counters of `start`, the state the closure began from.
Queued work an instance that ended mid-closure left behind is dropped with them: no input runs on an ended instance
(`Step.onRunning`). The activation counters of every called instance the closure left go (DC24): no scope occurrence
stands in it, so nothing activates in it again, and its start facts are the journal's, which counters no longer bound
(`Laws.State.starts`). The draft goes with the transitions, as every micro-step's `conclude` already empties it, so the
committed state holds no start fact a counter must bound. The idle reports leave only the committed state's idle scope
occurrences (`idleSeed`), which the next input's closure starts its idle index from (`Step.settleFrom`); the parking
and reach reports go, so the next closure's settle record starts from its own (`seededRuns`), and the offer seed names
the join slots its offer queue starts from (`commitSeed`). -/
def orderJournal (schedule : BranchSchedule) (start : State) (outcome : Except Failure (State × RunLog)) : Outcome := do
  let (state, log) ← outcome
  compact schedule start log
    { state.dropTransients with
        journal := byRun log state.transitions, intents := (byRun log state.outboxes).flatten
        transitions := ∅, offerRounds := ∅, outboxes := ∅, queuedTokens := ∅, tokensIn := ∅, queuedSignals := ∅, draft := {}
        idled := idleSeed (busyUnmark state.busyCount ((state.allTokens.take state.queuedTokens.size).map (·.busyScope)))
          (idleCandidates state)
        busyCount := busyUnmark state.busyCount ((state.allTokens.take state.queuedTokens.size).map (·.busyScope))
        reachIn := reachUnmark state.reachIn ((state.allTokens.take state.queuedTokens.size).flatMap Token.flowReach)
        activations := pruneLeft state, leftInstances := ∅, reporting := [], offerSeed := commitSeed state
        slots := { state.slots with parkedBy := ∅, touchedBodies := if state.issued.isEmpty then ∅ else state.slots.touchedBodies
                                    compensation := { state.slots.compensation with
                                      touchedRuns := if state.issued.isEmpty then ∅ else state.slots.compensation.touchedRuns
                                      touchedRetained := if state.issued.isEmpty then ∅ else state.slots.compensation.touchedRetained } } }

end Kernel.Step
