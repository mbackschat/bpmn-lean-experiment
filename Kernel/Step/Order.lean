module

public import Kernel.Step.Offer

/-! # Step: the closure's order

The run log and the choice of a closure's next unit (DC4). A closure's queued work is content keyed by unit key
(`State.queuedTokens`, `State.queuedSignals`), which holds no order of entry; when each unit ran is the run log's, the
closure's one record of order. The log lives outside `State`, in the record `Kernel.Step.settle` threads, so no unit's
body can read it, by typing: the token scheduler and, under `declarationDepthFirst`, the position order (`issuerOrder`,
DC13) read it only through `orderKey`, and the commit's journal only through `RunLog.runPosition` (`byRun`). Signals run in breadth-first key order (`UnitKey.breadth`), which reads
no log (T56 F2). Every choice here picks the least entry under a strict total order that ends in the unit key itself,
so no choice reads the iteration order of a unit-keyed map (KD7). `scripts/kernel-effects.lean` holds the log to these
readers. None matches a guarded type.
-/

public section

namespace Kernel.Step

/-- The run log (DC4): the position at which each unit of the closure ran, from 0. Written only by `record`, read only
by `runPosition`. -/
structure RunLog where
  positions : TreeMap UnitKey Nat compare := ∅

/-- Record that `unit` ran next. -/
def RunLog.record (log : RunLog) (unit : UnitKey) : RunLog :=
  ⟨log.positions.insert unit log.positions.size⟩

/-- The position at which `unit` ran: the run log's one reader. A unit that has not run reads the log's size, the
position it takes once it has, so the running unit, which `settle` records after its micro-step, ranks after every unit
that ran (DC13). -/
def RunLog.runPosition (log : RunLog) (unit : UnitKey) : Nat :=
  (log.positions.get? unit).getD log.positions.size

/-- The place of the `index`th thing the unit `unit` made, a queued entry or an issue (DC4, DC13): the position at which
`unit` ran, then `index`. The one production reading of the log by the closure's choices and its bodies' order. -/
def orderKey (log : RunLog) (unit : UnitKey) (index : Nat) : Nat × Nat :=
  (log.runPosition unit, index)

/-- A queued entry's place in the order the closure runs tokens: its `orderKey` under the unit that queued it, at its
index in that unit's batch; a root key, which no unit queued, its own run position. -/
def queuedKey (log : RunLog) (key : UnitKey) : Nat × Nat :=
  match key.parent? with
  | none => orderKey log key 0
  | some (parent, step) => orderKey log parent step.batchIndex

/-- Whether queued entry `a` runs before `b` in token order: by `queuedKey`, then by the unit key itself, a strict total
order, so a choice never reads the iteration order of the map it scans (KD7). -/
def tokenBefore (log : RunLog) (a b : UnitKey) : Bool :=
  let (positionA, indexA) := queuedKey log a
  let (positionB, indexB) := queuedKey log b
  positionA < positionB || positionA == positionB && (indexA < indexB || indexA == indexB && compare a b == .lt)

/-- A queued token's place in token order (`tokenBefore`): its `queuedKey`, then its unit key. The key of the token
schedule index (`TokenQueue`, DC21). -/
structure TokenPlace where
  position : Nat
  index : Nat
  unit : UnitKey

instance : Ord TokenPlace where
  compare := compareLex (compareOn (·.position)) (compareLex (compareOn (·.index)) (compareOn (·.unit)))

instance : Std.TransOrd TokenPlace := inferInstanceAs <| Std.TransCmp (compareLex _ _)

/-- The place of the queued entry `key` in token order under `log`. -/
def tokenPlace (log : RunLog) (key : UnitKey) : TokenPlace :=
  ⟨(queuedKey log key).1, (queuedKey log key).2, key⟩

/-- The token schedule index (DC21, DC29): the place in token order of every token the closure queued, which
`Step.settle` threads beside the run log and never `State` holds, since the order it keeps is the log's (DC4). An index
of `State.queuedTokens`, the content it summarizes, whose coherence is a settle invariant
(`Laws.Step.Indexed`): a removal inside a body cannot reach it, so it may keep the place of a token gone, which a read
skips (`TokenQueue.first`). -/
structure TokenQueue where
  places : TreeMap TokenPlace Unit compare := ∅

/-- The index of the tokens `queued` holds, under `log`: their keys read as a set. -/
def TokenQueue.ofQueued (log : RunLog) (queued : TreeMap UnitKey Token compare) : TokenQueue :=
  ⟨queued.foldl (fun places key _ => places.insert (tokenPlace log key) ()) ∅⟩

/-- The first place in `places`, the last when `newest`, whose token `queued` still holds, and the places left once
the places before it, of tokens gone, are dropped; `fuel`, the places' size, bounds the drops. -/
def TokenQueue.first (queued : TreeMap UnitKey Token compare) (newest : Bool) :
    Nat → TreeMap TokenPlace Unit compare → Option (UnitKey × Token) × TreeMap TokenPlace Unit compare
  | 0, places => (none, places)
  | fuel + 1, places =>
    match bif newest then places.maxKey? else places.minKey? with
    | none => (none, places)
    | some place =>
      match queued[place.unit]? with
      | some token => (some (place.unit, token), places)
      | none => TokenQueue.first queued newest fuel (places.erase place)

/-- The token the index places first, the last when `newest`, among those `queued` holds, and the index without the
places it skipped. -/
def TokenQueue.next (queue : TokenQueue) (queued : TreeMap UnitKey Token compare) (newest : Bool) :
    Option (UnitKey × Token) × TokenQueue :=
  let (found, places) := TokenQueue.first queued newest queue.places.size queue.places
  (found, ⟨places⟩)

/-- The places of the tokens the unit `unit` queued, read off `queued` from index `index` on, as `State.queueBatch`
keys them (`UnitKey.tokenUnit`, from 0), until an index holds none; `fuel` bounds the indexes read. -/
def TokenQueue.batch (log : RunLog) (unit : UnitKey) (queued : TreeMap UnitKey Token compare) :
    Nat → Nat → TreeMap TokenPlace Unit compare → TreeMap TokenPlace Unit compare
  | 0, _, places => places
  | fuel + 1, index, places =>
    if queued.contains (unit.tokenUnit index) then
      TokenQueue.batch log unit queued fuel (index + 1) (places.insert (tokenPlace log (unit.tokenUnit index)) ())
    else places

/-- The index once the unit `unit` ran and the log `log` recorded it: the place of `unit` dropped once `queued` no
longer holds it, so the place of a token the closure took never outlives it, and the places of the tokens it queued
added. Under `declarationDepthFirst` the newest place is read first, so a taken token's place would otherwise stay below
every newer one, and the index of a closure that runs one token after another would grow with the closure. -/
def TokenQueue.ran (queue : TokenQueue) (log : RunLog) (unit : UnitKey) (queued : TreeMap UnitKey Token compare) :
    TokenQueue :=
  ⟨TokenQueue.batch log unit queued queued.size 0
    (if queued.contains unit then queue.places else queue.places.erase (tokenPlace log unit))⟩

/-- One step of `least`: `entry` replaces the least found so far when it comes before it. -/
def leastStep {α : Type} (before : UnitKey → UnitKey → Bool) (found : Option (UnitKey × α)) (entry : UnitKey × α) :
    Option (UnitKey × α) :=
  match found with
  | none => some entry
  | some best => if before entry.1 best.1 then some entry else found

/-- The least of `entries` under `before`, `none` for none. -/
def least {α : Type} (before : UnitKey → UnitKey → Bool) (entries : List (UnitKey × α)) : Option (UnitKey × α) :=
  entries.foldl (leastStep before) none

/-- The closure's order of units under `schedule`, which orders the pending positions its units issued (DC13,
`Issue.notAfter`): under `orderInvariant` breadth first (`UnitKey.breadth`), which reads no log, so no body's order depends on
the schedule; under `declarationDepthFirst` the order the units ran (`orderKey`), so positions order as they were taken.
The key itself breaks ties, so it is a total order. -/
def issuerOrder (schedule : BranchSchedule) (log : RunLog) : UnitKey → UnitKey → Ordering :=
  match schedule with
  | .orderInvariant => UnitKey.breadth.val
  | .declarationDepthFirst => compareLex (compareOn fun unit => (orderKey log unit 0).1) compare

/-- A fresh issue's place in the closure's run order under `schedule` (DC13): under `declarationDepthFirst` its
`orderKey`, the order positions take there; under `orderInvariant` none, `(0, 0)`, so no body's content reads the log
(DC16). A committed issue, which no unit of the closure issued, `(0, 0)`. -/
def issueRanks (schedule : BranchSchedule) (log : RunLog) : Issue → Nat × Nat :=
  match schedule with
  | .orderInvariant => fun _ => (0, 0)
  | .declarationDepthFirst => fun
    | .committed _ => (0, 0)
    | .fresh unit index => orderKey log unit index

/-- The rank of an arrival's issue in a settle record under `log`: a fresh issue's unit's run position (`orderKey`), so
the record orders fresh arrivals as `issuerOrder` does under `declarationDepthFirst`; a committed issue, which no record
holds, 0. -/
def parkedRank (log : RunLog) : Issue → Nat
  | .committed _ => 0
  | .fresh unit _ => (orderKey log unit 0).1

/-- The settle record of the fresh arrivals `state` parks under `log` (DC14, DC21): each at its place ranked by its
issuing unit's run position (`parkedRank`). It lives beside the log, never in the state (DC4); `Step.settle` builds it
for each unit's body, and `Step.settleIndexed` carries it, re-reading each micro-step's reports (`rereadRuns`). -/
def runsOf (log : RunLog) (state : State) : ParkedIndex :=
  state.slots.parkedMap.foldl (fun runs occurrence flow =>
    if occurrence.ordinal.isFresh then runs.insert (.ofArrival (parkedRank log occurrence.ordinal) occurrence flow) ()
    else runs) ∅

/-- The record `runs` with the arrival `waiting` re-read from `state`: at its place when `state` parks it with a fresh
issue, else without it. -/
def rereadOne (log : RunLog) (state : State) (runs : ParkedIndex) (waiting : Parked) : ParkedIndex :=
  if state.slots.parkedMap[waiting.occurrence]? == some waiting.flow && waiting.occurrence.ordinal.isFresh then
    runs.insert (waiting.placeAt (parkedRank log waiting.occurrence.ordinal)) ()
  else runs.erase (waiting.placeAt (parkedRank log waiting.occurrence.ordinal))

/-- The settle record once the unit `unit` ran and `log` recorded it: the arrivals it reported (`FeatureSlots.parkedBy`)
re-read from the state it left, the only arrivals whose parking it changed. Under `orderInvariant`, whose bodies read no
record (`unitCtx`), it is kept as it is. -/
def rereadRuns (schedule : BranchSchedule) (runs : ParkedIndex) (log : RunLog) (unit : UnitKey) (state : State) :
    ParkedIndex :=
  match schedule with
  | .orderInvariant => runs
  | .declarationDepthFirst => (state.slots.parkedBy.getD unit []).foldl (rereadOne log state) runs

/-- The settle record a closure starts from after its first unit: every reported arrival re-read from `state`, whose
closure parked no fresh arrival before that unit, since the commit numbers every issue. -/
def seededRuns (schedule : BranchSchedule) (log : RunLog) (state : State) : ParkedIndex :=
  match schedule with
  | .orderInvariant => ∅
  | .declarationDepthFirst => (parkedReported state.slots.parkedBy).foldl (rereadOne log state) ∅

/-- The settle record a body reads under `schedule`: none under `orderInvariant`, whose order reads no log (DC16). -/
def scheduledRuns (schedule : BranchSchedule) (runs : ParkedIndex) : ParkedIndex :=
  match schedule with
  | .orderInvariant => ∅
  | .declarationDepthFirst => runs

/-- `ctx` for a unit of the closure that ran the units `log` records, the settle record `runs` beside it: its unit order
(`issuerOrder`), its issues' places in it (`issueRanks`), under `declarationDepthFirst` the record (`scheduledRuns`), and
whether a pending activation's number is already the commit's (`oneAtATime`). -/
abbrev unitCtx (ctx : Ctx) (log : RunLog) (runs : ParkedIndex) : Ctx :=
  { ctx with
    issuerOrder := issuerOrder ctx.program.options.branchSchedule log
    issueRank := issueRanks ctx.program.options.branchSchedule log
    parkedRuns := scheduledRuns ctx.program.options.branchSchedule runs
    numbersExact := oneAtATime ctx.program.options.branchSchedule }

/-- `unitCtx` with the record built from `state` (`runsOf`): what `Step.settle` gives each unit's body. -/
abbrev settleCtx (ctx : Ctx) (log : RunLog) (state : State) : Ctx :=
  unitCtx ctx log (runsOf log state)

/-- The queued token that was queued first: the oldest under `BranchSchedule.orderInvariant`. -/
def earliest (log : RunLog) (queued : TreeMap UnitKey Token compare) : Option (UnitKey × Token) :=
  least (tokenBefore log) queued.toList

/-- The queued token that was queued last: the newest under `BranchSchedule.declarationDepthFirst`. -/
def latest (log : RunLog) (queued : TreeMap UnitKey Token compare) : Option (UnitKey × Token) :=
  least (fun a b => tokenBefore log b a) queued.toList

/-- The queued signal first in breadth-first key order (`UnitKey.breadth`): it reads no log. Signals drain before any
other unit runs, so the queue holds one cascade, in which breadth-first order is the order the batches were queued in,
and a batch's signals have one depth, so the batch runs whole before any signal it queued (KD3, T56 F2). A body's finish
and a compensation readiness are keyed under a group root instead (`Step.groupKey?`), which may be shallower than the
batch that queued them; that this order still keeps every batch whole is what `Proofs.Concurrency.SettleRuns`, open,
needs, which a probe found so on every retained single-instance scenario (2026-12-06, CIB-LIM-0061). -/
def firstBreadth (queued : TreeMap UnitKey Signal compare) : Option (UnitKey × Signal) :=
  -- Linear in the queued signals, once per micro-step: priced debt in docs/PLAN.md#k0-landing-ledger.
  least (fun a b => UnitKey.breadth.val a b == .lt) queued.toList

/-- An Activity's local-variable scope occurrence: owned by an Activity that is no Multi-Instance body and calls no
instance. -/
def activityLocal (ctx : Ctx) (state : State) (scope : ScopeOccurrence) : Bool :=
  scope.calledInstance.isNone && (scope.occurrence.bind state.occurrence?).any fun occurrence =>
    (ctx.program.element? occurrence.element).any (·.activity?.isSome) && occurrence.role == .element

/-- The scope occurrences an idle check may complete through their owners: idle by the busy index (`State.idle`), other
than the root and no Activity's local scope occurrence. Each check is enabled only once no signal is queued
(`enabledUnits`; `settle` reads idle checks only then), so no queued signal names the scope occurrence or one inside
it (DC5); an idle check beside a queued signal completes a scope the signal still needs (K3's sweep). It passes over every
scope occurrence, which only a `choose` schedule and the law's `idleScope?` read; the kernel's closure reads the idle
index (`settleIndexed`). -/
def idleChecks (ctx : Ctx) (state : State) : List ScopeOccurrence :=
  state.scopes.filter fun scope => scope.id != State.root && state.idle scope.id && !activityLocal ctx state scope

/-- Which enabled unit a closure runs next (KD3, K3). `default` is the kernel's order, the only schedule a host runs;
`choose pick` picks, under `BranchSchedule.orderInvariant` only, among the units `enabledUnits` lists, and among the joins
a round still has to fire (`drawnRound`), the one at `pick options round` modulo `options`, where `round` is the closure's
remaining fuel, which no two of its units share. Tests sweep `choose`; the committed state is claimed the same under
every choice (K5b's settle-agreement), and `declarationDepthFirst` ignores it. `Step.settleUnder` runs it; `Step.settle`
is its default (`Laws.Step.settleUnder_default`). -/
inductive Schedule where
  | default
  | choose (pick : Nat → Nat → Nat)

/-- One unit `enabledUnits` offers: a signal batch's next signal with the batch's key, a queued token, or the idle check
of a scope occurrence. -/
inductive Enabled where
  | signal (unit : UnitKey) (signal : Signal) (batch : UnitKey)
  | token (unit : UnitKey) (token : Token)
  | idle (scope : ScopeOccurrence)

/-- The batch a queued signal belongs to: the unit that queued it (`UnitKey.signalUnit`). -/
def batchOf (unit : UnitKey) : UnitKey :=
  match unit.parent? with
  | some (parent, _) => parent
  | none => unit

/-- The batch whose signal `enabled` runs, `none` for a token or an idle check. -/
def Enabled.batch? : Enabled → Option UnitKey
  | .signal _ _ batch => some batch
  | _ => none

/-- The units a closure may run next under `orderInvariant` (K3). Signal batches, the signals one micro-step queued,
come before every token and idle check, and a batch runs whole in breadth order: while `batch` names one with a signal
left only its next signal is enabled, otherwise the next signal of every batch. Once no signal is queued, every queued
token and every idle scope occurrence of `idleScopes` is enabled. A token moved past a queued signal can start work the
signal then cancels, which the journal publishes (K3's sweep: a Conditional boundary enabled at its host's start), and
an idle check beside a queued signal completes a scope the signal still needs. Re-offers and the finish come only once
none is enabled. Each family is listed in its key's own order, never a map's iteration order (KD7). The passes over
every queued signal and token are linear by necessity: a `choose` schedule is offered every enabled unit, and no host
runs one. -/
def enabledUnits (state : State) (batch : Option UnitKey) (idleScopes : List ScopeOccurrence) : List Enabled :=
  let heads := state.queuedSignals.toList.foldl (init := ([] : List (UnitKey × Signal))) fun heads (unit, signal) =>
    if heads.any (fun (head, _) => batchOf head == batchOf unit) then
      heads.map fun (head, kept) =>
        if batchOf head == batchOf unit && UnitKey.breadth.val unit head == .lt then (unit, signal) else (head, kept)
    else heads ++ [(unit, signal)]
  let ordered := heads.mergeSort fun (a, _) (b, _) =>
    (match UnitKey.breadth.val a b with | .eq => compare a b | order => order) != .gt
  let signals := ordered.map fun (unit, signal) => Enabled.signal unit signal (batchOf unit)
  match batch.bind fun running => signals.find? (·.batch? == some running) with
  | some next => [next]
  | none =>
    if !signals.isEmpty then signals
    else state.queuedTokens.toList.map (fun (unit, token) => Enabled.token unit token) ++ idleScopes.map .idle

/-- The unit a `Schedule.choose` picks among `enabledUnits` under `orderInvariant`, `none` for the kernel's own order:
under the default schedule, under `declarationDepthFirst`, and once nothing before the re-offers is enabled. `round` is
the closure's remaining fuel, which no two of its units share; `idleScopes` the idle checks (`Step.idleChecks`). -/
def chosenUnit (branches : BranchSchedule) (schedule : Schedule) (round : Nat) (batch : Option UnitKey) (state : State)
    (idleScopes : List ScopeOccurrence) : Option Enabled :=
  match schedule with
  | .default => none
  | .choose pick =>
    let options := if oneAtATime branches then [] else enabledUnits state batch idleScopes
    if options.isEmpty then none else options[pick options.length round % options.length]?

/-- The joins a round still has to fire, the one a `Schedule.choose` draws first; `round` itself in the kernel's own order
and where it is one join, as it is under `declarationDepthFirst` (`oneAtATime`). The closure relation fixes this order,
since no unit runs between two firings (`Proofs.Concurrency.fire`), so drawing it adds no schedule P6 speaks of: a draw
that changes a result shows two joins whose firings do not commute, a result that follows the joins' names. `fuel` is
the closure's remaining fuel. -/
def drawnRound (schedule : Schedule) (fuel : Nat) (round : List SlotKey) : List SlotKey :=
  match schedule with
  | .default => round
  | .choose pick =>
    if round.length ≤ 1 then round
    else
      let drawn := pick round.length fuel % round.length
      round[drawn]?.toList ++ round.eraseIdx drawn

end Kernel.Step
