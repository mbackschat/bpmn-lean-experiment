module

public import Kernel.Admission.Flow.Check

/-! # Order invariance of concurrent branches and instances

Under `BranchSchedule.orderInvariant` a closure takes its queued tokens first in, first out, and BPMN 2.0.2 lets the
branches of a split and the instances of a parallel Multi-Instance Activity interleave in any order (Table 13.1,
§13.3.1, §13.3.7). These checks compare the closures `Kernel.Admission.Flow.closureWalk` finds for them and refuse a
model whose committed result would depend on that order: `flow.concurrentWrite` and `flow.concurrentInterference` for
a split's branches and for the units one element's run fans out to (`fanOutConflict`), and the `races`
`Kernel.Admission.MultiInstance.concurrentInstances` reads for instances. A unit's write against another's opening or
ending of a Conditional subscription is a race too, since nothing orders the two (CIB-OP-0016).
-/

public section

namespace Kernel.Admission.Flow.Concurrency

open Kernel.Admission.Flow

/-! ## Blocks a Parallel join closes (#163)

A unit's walk passes every join (#162), except where a Parallel join closes the block its origin begins: there the
origin's branches, and two resumptions anchored in two of its regions, stop at the join (KD4, cold interpretation review
of 2026-12-08). `sourceBlock` and `entryBlock` recognize such a block: each region is an untrusted search (`spread`), and
the answer stands only once checks of the review's clauses accept it, which `Kernel.Laws.Admission.Flow.Concurrency`
proves sound for `Kernel.Laws.Flow.Closes`. A search cut short by its fuel, a failed check, an Inclusive join and a
branch flowing straight into the join all answer no block, so the walk passes the join as before: a forward-compatible
restriction, never the meaning of the join. -/

/-- The flows a token at `id`, an element or a boundary Event, may leave on next: an element's onward flows and its
boundary Events' flows, a boundary Event's own (`Kernel.Laws.Flow.StepsAround`). -/
def around (program : Program) (id : ElementId) : List FlowId :=
  match program.element? id with
  | some element => onward program element ++ ((element.envelope?.map (·.boundaries)).getD []).flatMap (·.outgoing)
  | none => ((program.boundary? id).map (·.2.outgoing)).getD []

/-- The elements a token at one of `starts` may reach one step around at a time without entering `stops`, `starts`
outside `stops` included: a search whose fuel bounds its rounds, answered only as far as `closedIn` accepts it. -/
def spread (program : Program) (stops starts : List ElementId) : List ElementId :=
  let rec go : Nat → List ElementId → List ElementId → List ElementId
    | 0, found, _ => found
    | fuel + 1, found, next =>
      let fresh := (next.filter fun id => !stops.contains id && !found.contains id).eraseDups
      if fresh.isEmpty then found
      else go fuel (found ++ fresh) ((fresh.flatMap (around program)).filterMap program.target?)
  go (program.elements.length + 1) [] starts

/-- Whether every step around from a member of `set` targets a member or one of `stops`. -/
def closedIn (program : Program) (stops set : List ElementId) : Bool :=
  set.all fun id => (around program id).all fun flow =>
    (program.target? flow).all fun target => stops.contains target || set.contains target

/-- Whether a token at one of `starts` may reach `target`: `false` only where a closed set holding every start lacks
it. -/
def mayReach (program : Program) (starts : List ElementId) (target : ElementId) : Bool :=
  let found := spread program [] starts
  !(closedIn program [] found && starts.all found.contains) || found.contains target

/-- The flows a token leaving `id`, an element or a boundary Event, goes on along (`Kernel.Laws.Flow.StepsOn`). -/
def leavingOn (program : Program) (id : ElementId) : List FlowId :=
  match program.element? id with
  | some element => onward program element
  | none => ((program.boundary? id).map (·.2.outgoing)).getD []

/-- Whether a token leaving `source`, or one of its boundary Events, may reach the element `target`, or `source` is it
(`Kernel.Laws.Flow.Arrives`). -/
def mayArrive (program : Program) (source : Element) (target : ElementId) : Bool :=
  let leaving := source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id)
  source.header.id == target || mayReach program ((leaving.flatMap (leavingOn program)).filterMap program.target?) target

/-- Whether two tokens may arrive at `element` within one occurrence of its level (`Kernel.Laws.Flow.ArrivesTwice`),
read from closed sets (`mayArrive`), so a search cut short answers yes. -/
def arrivesTwiceChecked (program : Program) (element : Element) : Bool :=
  let id := element.header.id
  let level := program.siblings element.header
  let begun (child : Element) : Bool := child.start?.isSome || (!level.any (·.start?.isSome) && child.beginsImplicitly)
  let leads (flow : FlowId) : Bool := (program.target? flow).any fun next =>
    (program.element? next).all fun found => mayArrive program found id
  (level.filter fun child => begun child && mayArrive program child id).length ≥ 2 ||
    level.any fun other =>
      ((other.gateway?.all fun (_, payload) => (routing payload).concurrent) && (other.outgoing.filter leads).length ≥ 2) ||
      ((other.envelope?.map (·.boundaries)).getD []).any fun boundary =>
        (!boundary.interrupting && boundary.outgoing.any leads) || (boundary.outgoing.filter leads).length ≥ 2

/-- Whether `element` may send two tokens on at once: a Parallel or Inclusive Gateway, another element with two or more
onward flows, a boundary with two or more flows, or one that does not interrupt and has an outflow. -/
def emitsTwo (program : Program) (element : Element) : Bool :=
  (element.gateway?.any fun (_, payload) => (routing payload).concurrent && payload.outgoing.length ≥ 2) ||
    (element.gateway?.isNone && (onward program element).length ≥ 2) ||
    ((element.envelope?.map (·.boundaries)).getD []).any fun boundary =>
      (!boundary.interrupting && !boundary.outgoing.isEmpty) || boundary.outgoing.length ≥ 2

/-- Whether `element` begins with its level rather than by a token: a start Event, or without one an element that
begins implicitly (`Kernel.Laws.Flow.EnteredChildren`). -/
def begunOnEntry (program : Program) (element : Element) : Bool :=
  element.start?.isSome || (!(program.siblings element.header).any (·.start?.isSome) && element.beginsImplicitly)

/-- Whether `element` is a Parallel join of `count` incoming flows. -/
def parallelJoin (count : Nat) (element : Element) : Bool :=
  element.gateway?.any fun (_, payload) =>
    (routing payload).concurrent && (routing payload).conditional.isNone && payload.incoming.length == count

/-- Whether the lists are pairwise disjoint. -/
def disjoint : List (List ElementId) → Bool
  | [] => true
  | first :: rest => rest.all (fun other => first.all (!other.contains ·)) && disjoint rest

/-- The join closing the block `anchor` begins and its regions, one per element of `firsts`, by the review's clauses:
each region is closed one step around except into the join and never steps onto `anchor` (single exit), the regions are
disjoint and each holds the source of exactly one incoming flow of the join, and the source of each lies in exactly one
(bijective exclusive feeding), no element outside them and `anchor` steps into them or the join except `anchor` along
`outs` (single entry), none begins with its level except, for a Scope's entry, the entered children `firsts` the entry
itself begins, every element of a region that may send two tokens either is the origin of a block closed inside the
region with no other flow reaching the join, or has at most one flow reaching the join (one token per region), and
unless `entry`, a Scope's entry, `anchor` does not arrive twice (one activation). `anchor` is the origin, or for a
boundary its host; `outs` are the flows it sends into the block. -/
def closingJoin (program : Program) (fuel : Nat) (anchor : Element) (outs : List FlowId) (entry : Bool)
    (firsts : List ElementId) : Option (ElementId × List (List ElementId)) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let origin := anchor.header.id
    let closes (join : Element) : Option (ElementId × List (List ElementId)) :=
      let id := join.header.id
      let regions := firsts.map fun first => spread program [origin, id] [first]
      let inside (target : ElementId) : Bool := regions.any (·.contains target)
      let sources := ((join.gateway?.map (·.2.incoming)).getD []).map fun flow =>
        (program.flows.find? (·.id == flow)).map (·.source)
      let reachesJoin (flow : FlowId) : Bool := (program.target? flow).any fun next => next == id || mayReach program [next] id
      let oneToken (region : List ElementId) (element : Element) : Bool :=
        let flows := around program element.header.id
        !emitsTwo program element || (flows.filter reachesJoin).length ≤ 1 ||
          (if (element.gateway?.all fun (_, payload) => (routing payload).concurrent) then
            (closingJoin program fuel element element.outgoing false (element.outgoing.filterMap program.target?)).any
              fun (inner, nested) => region.contains inner && nested.all (·.all region.contains) &&
                (flows.filter (!element.outgoing.contains ·)).all (!reachesJoin ·)
          else false)
      let feeding := sources.all (fun source => source.any fun source => (regions.filter (·.contains source)).length == 1) &&
        regions.all fun region => (sources.filter fun source => source.any region.contains).length == 1
      let entering := program.elements.all fun element => inside element.header.id ||
        (around program element.header.id).all fun flow => (program.target? flow).all fun target =>
          !(inside target || target == id) || (element.header.id == origin && outs.contains flow)
      if (firsts.zip regions).all (fun (first, region) => first != origin && first != id && region.contains first) &&
          regions.all (closedIn program [id] ·) && disjoint regions && feeding && entering &&
          regions.all (fun region => region.all fun member =>
            (program.element? member).all fun element =>
              ((entry && firsts.contains member) || !begunOnEntry program element) && oneToken region element) &&
          (entry || !arrivesTwiceChecked program anchor) then
        some (id, regions)
      else none
    if firsts.length < 2 then none
    else (program.elements.filter (parallelJoin firsts.length)).findSome? closes

/-- The block a split from `source` begins: a Parallel or Inclusive Gateway, another element with two or more outgoing
flows, or an interrupting boundary with two or more flows (`Kernel.Laws.Flow.Forks`). -/
def sourceBlock (program : Program) (source : ElementId) : Option (ElementId × List (List ElementId)) :=
  let fuel := program.elements.length + 1
  match program.element? source with
  | some element =>
    if element.gateway?.all fun (_, payload) => (routing payload).concurrent then
      closingJoin program fuel element element.outgoing false (element.outgoing.filterMap program.target?)
    else none
  | none => (program.boundary? source).bind fun (host, boundary) =>
    if boundary.interrupting then
      closingJoin program fuel host boundary.outgoing false (boundary.outgoing.filterMap program.target?)
    else none

/-- The block the entry of the Scope `scope` begins with its entered children. -/
def entryBlock (program : Program) (scope : Element) : Option (ElementId × List (List ElementId)) :=
  closingJoin program (program.elements.length + 1) scope [] true
    ((program.enteredChildren scope.header.id).map (·.header.id))

/-- Every block of the program: what each element's and boundary's split and each Scope's entry begins. -/
def blocks (program : Program) : List (ElementId × List (List ElementId)) :=
  program.elements.flatMap fun element =>
    (sourceBlock program element.header.id).toList ++
      (if element.scope?.isSome then (entryBlock program element).toList else []) ++
      ((element.envelope?.map (·.boundaries)).getD []).filterMap fun boundary => sourceBlock program boundary.id

/-- The join of a block holding `left` and `right` in two distinct regions, each found from the list of the elements
enclosing it, itself first. -/
def crossJoin (program : Program) (left right : List ElementId) : Option ElementId :=
  (blocks program).findSome? fun (join, regions) =>
    let index (place : List ElementId) : Option Nat := regions.findIdx? fun region => place.any region.contains
    match index left, index right with
    | some first, some second => if first != second then some join else none
    | _, _ => none

/-- A unit's walk to its next wait, passing every join (#162) except `join`, the Parallel join closing the block the
unit is a branch of or holds its resumption in two regions of (#163, `closingJoin`). -/
def stoppingAt (join : Option ElementId) (ascends : Bool := false) (ascendsInto : ElementId → Bool := fun _ => true) :
    Walk :=
  { stop := fun element => awaitsStimulus element || join.any (· == element.header.id), ascends, ascendsInto }

/-- The closure a token on `start` runs in: the work it reaches, stopping where it waits and at `join`. -/
def branchClosure (reading : Reading) (program : Program) (join : Option ElementId) (start : FlowId) : Closure :=
  checkedWalk reading program (stoppingAt join) ((flowTargets program [start]).map Visit.enters)

/-- The closure the resumptions in `wakes` run in, which one Signal broadcast may start together, stopping at `join`. -/
def wakeClosure (reading : Reading) (program : Program) (join : Option ElementId) (wakes : List Visit) : Closure :=
  checkedWalk reading program (stoppingAt join) wakes

/-- Whether `own` acts on work `other` begins or completes, so their order decides what is left: it removes a region
holding an element `other` begins outside the called instances its own Calls start (`exposed`), resumes a Signal
subscription `other` opens, or compensates an Activity `other` completes. A removal that ends a Conditional subscription
against `other`'s write is a race, not this (`closureWalk`). -/
def interferes (program : Program) (own other : Closure) : Bool :=
  own.withdraws.any (fun withdrawal =>
      other.exposed.any (mayRemove program withdrawal)) ||
    own.resumes.any other.begun.contains || own.compensates.any other.completed.contains

/-- What two closures that may run in either order would answer differently: a name one writes and the other reads or
writes, opening or ending a Conditional subscription counting as reading its condition's names (`closureWalk`;
`flow.concurrentWrite`), or work one acts on that the other begins or completes (`flow.concurrentInterference`). A
closure the checker did not accept (`checkedWalk`) may hold work its walk missed, so it counts as interfering. -/
def conflict (program : Program) (own other : Closure) : Option String :=
  if !own.checked || !other.checked then some "flow.concurrentInterference"
  else if own.footprint.races other.footprint then some "flow.concurrentWrite"
  else if interferes program own other || interferes program other own then some "flow.concurrentInterference"
  else none

/-- The first conflict (`conflict`) of `own` with one of `others`, branches one closure begins together, in that closure
or in the one a later Signal broadcast starts by resuming a subscription each left open, which it resumes in the order
this closure opened them; both stop at `join`, the join closing the block they are the branches of. -/
def branchesAgainst (reading : Reading) (program : Program) (join : Option ElementId) (own : Closure)
    (others : List Closure) : Option String :=
  let woken (closure : Closure) : Option Closure :=
    if closure.wakes.isEmpty then none else some (wakeClosure reading program join closure.wakes)
  others.findSome? (conflict program own) <|>
    (woken own).bind fun ownWake => (others.filterMap woken).findSome? (conflict program ownWake)

/-- Under `BranchSchedule.orderInvariant`, the branches of a split may not conflict (`conflict`) in the closure that
begins them, nor in the one a later Signal broadcast starts by resuming a subscription each branch left open, which it
resumes in the order this closure opened them: BPMN 2.0.2 lets concurrent branches interleave in any order (Table 13.1,
§13.3.1), so a value, a removal, a resumption or a record would depend on the closure's order, which no input states
(issue #81). CIB runs the first-declared branch first (CIB-OP-0016), the profile option `declarationDepthFirst`
(PC-BASIC-03). A split is a Parallel or Inclusive Gateway, or any element or Boundary Event with several outgoing
flows. A forward-compatible restriction, and a conservative one: a branch counts what its elements write
(`Reading.writes`), what the catchers, handlers and Signal and Conditional catches it may resume in the closure do, and
a loop that may run no instance as completing (issue #99); a Call's output mappings count as written even when the
called instance waits, and a JUEL text as reading every name; any raise may meet any catcher around it, any Signal
throw any Signal subscription and any Compensation throw any record in its Scope; a later profile may take the
interleaving as a choice input instead. A branch runs to its next wait through every join (#162), except the Parallel
join closing the block its split begins (`sourceBlock`, #163), which orders the work after it after every branch; past
any other join the work two branches reach counts in both and is held against itself. A branch that opens or ends a
Conditional subscription, by beginning, completing or removing what holds it, reads its condition's names
(`closureWalk`), so a write of another branch on either side of that lifetime is refused, value-blind. Not counted: what
an element it stops at evaluates besides its input mappings, its Multi-Instance definition and the conditions of the
subscriptions it opens. -/
def concurrentBranches (reading : Reading) (program : Program) (flow : Flow) : Option String :=
  match program.options.branchSchedule with
  | .declarationDepthFirst => none
  | .orderInvariant =>
    let concurrent := ((program.element? flow.source).bind (·.gateway?)).all fun (_, payload) =>
      (routing payload).concurrent
    let join := (sourceBlock program flow.source).map (·.1)
    let own := branchClosure reading program join flow.id
    let others := ((leaving program flow.source).filter (· != flow.id)).map (branchClosure reading program join)
    if !concurrent then none else branchesAgainst reading program join own others

/-! ## Fan-outs of one element's run

Besides a split's branches and a loop's instances, one element's run may queue several units of work that the closure
then runs in an order no input states: the resumptions a Signal throw fires beside its thrower's continuation, the
catcher of an intermediate or end Escalation beside its thrower, the Conditional items a write makes true beside its
writer, and the compensation handlers one trigger begins together. One check per mechanism compares the units with
`conflict`; a unit is the closure walk from where it starts, and a continuation ascends, since a token that ends its
Scope lets the Scope complete beside the other units (`Step.settle` completes idle scopes only after every signal and
token). -/

/-- The element a resumption's subscription hangs on: a catch, a boundary's host, an Event Sub-Process. -/
def anchorOf (program : Program) : Visit → Option Element
  | .completes caught => some caught
  | .fires boundary => (program.boundary? boundary.id).map (·.1)
  | .enters started => some started
  | .passes _ => none
  | .released held => some held

/-- The anchor of the subscription `visit` resumes and the Scopes enclosing it, innermost first: where a block's region
may hold it (`crossJoin`). -/
def placeOf (program : Program) (visit : Visit) : List ElementId :=
  ((anchorOf program visit).map fun anchor =>
    anchor.header.id :: (ancestors program program.elements.length anchor.header.parent).map (·.header.id)).getD []

/-- The join closing a block whose distinct regions hold the anchors of `left` and `right` (`crossJoin`, #163), where
their two paths stop. -/
def joinBetween (program : Program) (left right : Visit) : Option ElementId :=
  crossJoin program (placeOf program left) (placeOf program right)

/-- The elements enclosing `element` across Call boundaries: its Scopes and, from its process level, every Call of that
process with what encloses it, read from closed sets: `element` and the Calls around it outward (`originsOf`), and
each one's Scopes (`chainOf`); `none` where a set is not closed. -/
def enclosingAcross (program : Program) (element : Element) : Option (List ElementId) :=
  (originsOf program element).bind fun origins =>
    if origins.all fun origin => (chainOf program origin).isSome then
      some (origins.flatMap fun origin =>
        (((chainOf program origin).getD []).map (·.header.id)) ++ (callersOf program origin).map (·.header.id))
    else none

/-- Whether a level, the children of a Scope or the elements of a process level, may hold two tokens at once: two
starts or implicitly begun children, a split (a concurrent Gateway or any other element or boundary with several
outgoing flows), a boundary that does not interrupt, an Event Sub-Process that does not interrupt, or a compensation
handler, which a throw may begin beside others. With `alongFlows` only tokens that move along the level's Sequence Flows
count, so a handler, which has none (`compensation.handlerFlow`), and a boundary without an outgoing flow, such as a
Compensation boundary, add none. -/
def concurrentLevel (reading : Reading) (alongFlows : Bool) (level : List Element) : Bool :=
  (level.filter (·.start?.isSome)).length ≥ 2 ||
    (!level.any (·.start?.isSome) && (level.filter (·.beginsImplicitly)).length ≥ 2) ||
    level.any fun element =>
      (!alongFlows && element.isCompensationActivity) ||
      (element.gateway?.any fun (_, payload) => (routing payload).concurrent && payload.outgoing.length ≥ 2) ||
      (element.gateway?.isNone && element.outgoing.length ≥ 2) ||
      ((element.envelope?.map (·.boundaries)).getD []).any (fun boundary =>
        (!boundary.interrupting && !(alongFlows && boundary.outgoing.isEmpty)) || boundary.outgoing.length ≥ 2) ||
      (((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome && !reading.interrupts element &&
        !(alongFlows && handler reading element))

/-- Whether at most one token moves through `element`'s level at a time and the level is entered at most once at a
time: that level and every level around it hold no concurrency (`concurrentLevel`), no Scope around it loops, and its
process is the root process, which no Call calls. -/
def solitary (reading : Reading) (program : Program) (element : Element) : Bool :=
  let enclosing := ancestors program program.elements.length element.header.parent
  let top := (enclosing.getLast?).getD element
  !program.inCalledProcess top.header.id && !concurrentLevel reading (alongFlows := false) (program.siblings top.header) &&
    enclosing.all fun scope =>
      ((scope.envelope?).bind (·.multiInstance)).isNone &&
        !concurrentLevel reading (alongFlows := false) (program.children (some scope.header.id))

/-- Whether `element`'s level is entered once per process instance and moves one token at a time along its flows, so its
occurrences complete one after another along that token's path: that level and every level around it move no two tokens
at once along their flows (`concurrentLevel`), no Scope around it loops, is a compensation handler, begun once per
record, or may be entered again (`reaches` from it or its boundary Events back to it), and its process is the root
process, which no Call calls. -/
def runsOnce (reading : Reading) (program : Program) (element : Element) : Bool :=
  let enclosing := ancestors program program.elements.length element.header.parent
  let top := (enclosing.getLast?).getD element
  let boundariesOf (scope : Element) : List ElementId := ((scope.envelope?.map (·.boundaries)).getD []).map (·.id)
  !program.inCalledProcess top.header.id && !concurrentLevel reading (alongFlows := true) (program.siblings top.header) &&
    enclosing.all fun scope =>
      ((scope.envelope?).bind (·.multiInstance)).isNone && !handler reading scope &&
        !reaches program (scope.header.id :: boundariesOf scope) scope.header.id &&
        !concurrentLevel reading (alongFlows := true) (program.children (some scope.header.id))

/-- The elements whose occurrences tell apart two open occurrences of the subscription a resumption fires, which one
throw or write may resume together: the Scope its anchor lies in, or at a called process's level its Calls; none for a
solitary anchor (`solitary`), whose level is entered once at a time, and none at the root process's level, whose
subscriptions are open once. -/
def holders (reading : Reading) (program : Program) (visit : Visit) : List ElementId :=
  ((anchorOf program visit).filter (!solitary reading program ·)).map (fun element =>
    match element.header.parent with
    | some parent => [parent]
    | none => ((program.processOf element.header).map fun process => (callers program process).map (·.header.id)).getD [])
    |>.getD []

/-- Whether the subscription `visit` resumes cannot be open while `thrower` runs: its catch, or its boundary's host,
lies in a solitary level (`solitary`) whose one token is at the thrower or at another element holding it. An Event
Sub-Process start stays open while its scope occurrence lives, so it is never excluded. -/
def closedAt (reading : Reading) (program : Program) (thrower : Element) (visit : Visit) : Bool :=
  let level (element : Element) := (element.header.parent, (program.processOf element.header).map (·.definition))
  (if visit matches .enters _ then none else anchorOf program visit).any fun held => solitary reading program held &&
    (thrower :: ancestors program program.elements.length thrower.header.parent).any fun holder =>
      level holder == level held && holder.header.id != held.header.id

/-- What a resumption's first visit removes, as a queued signal that runs before any token moves: an interrupting
boundary's host or an interrupting Event Sub-Process's Scope. What its path removes later is not this. -/
def firstWithdrawals (reading : Reading) (program : Program) : Visit → List Withdrawal
  | .fires boundary => interruption program boundary
  | .enters started => removal reading started
  | .completes _ => []
  | .passes _ => []
  | .released _ => []

/-- Whether `first`, an interrupting Event Sub-Process's entry, withdraws the boundary `second` fires, so the boundary
never fires after it (`State.withdrawHost`, CIB-INT-0044): the boundary's host is the Sub-Process the Event Sub-Process
lies directly in, and no Multi-Instance body, whose boundaries hang on the body rather than on the instance interrupted.
A called process's Event Sub-Process lies at a process level, so its Call's boundaries never match. -/
def withdrawsHostBoundary (reading : Reading) (program : Program) : Visit → Visit → Bool
  | .enters started, .fires boundary =>
    reading.interrupts started &&
      ((program.boundary? boundary.id).any fun (host, _) =>
        started.header.parent == some host.header.id && ((host.envelope?).bind (·.multiInstance)).isNone)
  | _, _ => false

/-- Whether a resumption's first visit removes `element` together with the level its token goes on in, so the
continuation never moves beside the resumption: the removal reaches `element` and is not an interruption of `element`
itself, whose outflow lies outside it. What the completion queues by signal runs beside that removal, a signal too, so it
is never excluded (`queuedBeside`). -/
def preempts (reading : Reading) (program : Program) (visit : Visit) (element : Element) : Bool :=
  (firstWithdrawals reading program visit).any fun withdrawal =>
    withdrawal.root != some element.header.id &&
      surelyRemoves program withdrawal element.header.id

/-- A path against a second occurrence of itself that the elements `held` tell apart: one occurrence's path may not
write a name, nor remove an element holding the other occurrence. -/
def againstHolders (program : Program) (held : List ElementId) (wake : Closure) : Option String :=
  if held.isEmpty then none
  else if !wake.checked then some "flow.concurrentInterference"
  else if wake.footprint.races wake.footprint then some "flow.concurrentWrite"
  else if wake.withdraws.any (fun withdrawal =>
      held.any (mayRemove program withdrawal)) then
    some "flow.concurrentInterference"
  else none

/-- Whether two tokens may arrive at `element` within one occurrence of its level, each beginning an occurrence while
the other may still be open: two flows of one split lead to it, a boundary that does not interrupt, and so may fire
beside its host and again, leads to it, a boundary leads to it along two flows, or two of the level's starts or
implicitly begun children do (`reaches`, through Activities and boundary flows). One token reaches an element again only
after the occurrence it left completed, so a loop without a split adds none. -/
def arrivesTwice (program : Program) (element : Element) : Bool :=
  let id := element.header.id
  let arrives (source : Element) : Bool := source.header.id == id ||
    reaches program (source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id)) id
  let leads (flow : FlowId) : Bool := ((program.target? flow).bind program.element?).any arrives
  let level := program.siblings element.header
  let begun := if level.any (·.start?.isSome) then level.filter (·.start?.isSome) else level.filter (·.beginsImplicitly)
  (begun.filter arrives).length ≥ 2 || level.any fun other =>
    ((other.gateway?.all fun (_, payload) => (routing payload).concurrent) && (other.outgoing.filter leads).length ≥ 2) ||
      ((other.envelope?.map (·.boundaries)).getD []).any fun boundary =>
        (!boundary.interrupting && boundary.outgoing.any leads) || (boundary.outgoing.filter leads).length ≥ 2

/-- Whether two occurrences of `element` may be open at once: a parallel loop's instances, a compensation handler, begun
once per record, an Event Sub-Process that does not interrupt, which may start again, two tokens arriving in one
occurrence of its level (`arrivesTwice`), or that level open twice: its Scope's, or a called process's that two Calls,
or one Call that runs twice, call. Running out of fuel, which only a Call cycle does, answers yes. -/
def runsTwice (reading : Reading) (program : Program) (fuel : Nat) (element : Element) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    (((element.envelope?).bind (·.multiInstance)).isSome && !reading.nextInstance element) || handler reading element ||
      (((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome && !reading.interrupts element) ||
      arrivesTwice program element ||
      match element.header.parent with
      | some parent => (program.element? parent).any (runsTwice reading program fuel)
      | none => ((program.processOf element.header).map fun process =>
          (callers program process).length ≥ 2 || (callers program process).any (runsTwice reading program fuel)).getD false

/-- Whether two open occurrences of a subscription inside `holder`, a Scope or a Call, may lie in distinct occurrences of
it, each completing beside the other: the holder may run twice (`runsTwice`), or a process it calls has two Calls. -/
def heldTwice (reading : Reading) (program : Program) (holder : Element) : Bool :=
  runsTwice reading program (program.elements.length + 1) holder ||
    ((holder.activity?.bind fun (_, payload) => payload.work.call?).map fun work =>
      (program.calledProcessFor program.options.calledElementResolution (program.callerDeployment holder.header) work).any
        fun process => (callers program process).length ≥ 2).getD false

/-- A resumption against itself, when its subscription may be open twice at once (`holders`, `againstHolders`), along a
path that ascends into the completions of the Scopes and Calls that may hold the two occurrences apart (`heldTwice`,
#194): each such holder may complete in this closure beside the other occurrence's, while one holding both completes
only after both, as a pair's ascent stops below what the pair shares (`signalFanOut`). -/
def againstItself (reading : Reading) (program : Program) (visit : Visit) : Option String :=
  let apart (id : ElementId) : Bool := (program.element? id).any (heldTwice reading program)
  againstHolders program (holders reading program visit)
    (checkedWalk reading program { stop := awaitsStimulus, ascends := true, ascendsInto := apart } [visit])

/-- The walk of a resumption's or catcher's path: a branch's, stopping where it waits and passing every join. -/
def pathOf (reading : Reading) (program : Program) (begun : List Visit) : Closure :=
  checkedWalk reading program { stop := awaitsStimulus, ascends := false } begun

/-- What a token leaving `element` runs next in its closure, through every join: its flows and, ascending, the
completion of the Scope or called process its token may end (review change 4: `Step.settle` completes an idle scope
only after every signal and token, so that completion goes on beside the other units). -/
def continuation (reading : Reading) (program : Program) (element : Element) : Closure :=
  let walk : Walk := { stop := awaitsStimulus, ascends := true }
  checkedWalk reading program walk (onwardVisits reading program walk element)

/-- Under `BranchSchedule.orderInvariant`, the work one Signal throw starts in its closure may not conflict
(`conflict`): its thrower's continuation and the resumption of every Signal subscription it may resume, any of the
program as `Kernel.Admission.Flow.beyond` counts, which the closure runs in arming order, an order no input states
(BPMN 2.0.2 §10.5.1 lets one Signal reach every catcher; issue #81). A resumption whose first visit removes the thrower
(`preempts`) is not held against the continuation: that removal is a queued signal, which runs before any token the
thrower's completion emits, whatever the schedule. A resumption that cannot be open while the thrower runs (`closedAt`)
is dropped, and one whose subscription may be open twice at once is held against itself (`againstItself`), ascending
into the holders that may keep its two occurrences apart. A
resumption is compared with the continuation, and two resumptions pairwise, along paths that ascend into the
completions of the Scopes and Calls not enclosing both (`enclosingAcross`, `Walk.ascendsInto`): one that holds only
one of them may complete in this closure, its completion running beside the other, while one enclosing both completes
only after both, so an ascent stops below the least Scope or Call the pair shares, and their shared completion is not
held against itself. Two resumptions anchored in distinct regions of a block stop at the join closing it
(`joinBetween`, #163). Two resumptions of which one withdraws the other's boundary (`withdrawsHostBoundary`) run in
arming order, which decides whether that boundary fires, so the throw refuses with `flow.concurrentInterference`; so it
does where the elements around the thrower or a resumption are not settled (`enclosingAcross`). -/
def signalFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  if !((element.event?.bind (·.2.throw?)).any fun thrown => (throwView thrown).signal.isSome) then none
  else
    let wakes := (program.elements.flatMap (catching signalled)).filter (!closedAt reading program element ·)
    let enclosing (visit : Visit) : Option (List ElementId) :=
      match anchorOf program visit with
      | some anchor => enclosingAcross program anchor
      | none => some []
    match enclosingAcross program element with
    | none => some "flow.concurrentInterference"
    | some thrower =>
      if wakes.any fun visit => (enclosing visit).isNone then some "flow.concurrentInterference"
      else
        let own := continuation reading program element
        let around (visit : Visit) : List ElementId := (enclosing visit).getD []
        let ascending (visit : Visit) (other : List ElementId) (join : Option ElementId) : Closure :=
          let into (id : ElementId) : Bool := !((around visit).contains id && other.contains id)
          checkedWalk reading program (stoppingAt join true into) [visit]
        let rec pairs : List Visit → Option String
          | [] => none
          | visit :: rest => rest.findSome? (fun other =>
              if withdrawsHostBoundary reading program visit other || withdrawsHostBoundary reading program other visit then
                some "flow.concurrentInterference"
              else
                let join := joinBetween program visit other
                conflict program (ascending visit (around other) join) (ascending other (around visit) join)) <|> pairs rest
        (wakes.filter (!preempts reading program · element)).findSome?
            (fun visit => conflict program own (ascending visit thrower none)) <|>
          pairs wakes <|> wakes.findSome? (againstItself reading program)

/-- Under `BranchSchedule.orderInvariant`, an Escalation thrower's continuation may not conflict with what a catcher
that does not interrupt it runs: BPMN 2.0.2 §10.5.1 continues the thrower, an End Event's Scope included, while the
catcher's path runs, in an order no input states (issue #81). The catchers are read from closed sets
(`catchersChecked`); where one is not closed the throw refuses with `flow.concurrentInterference`. -/
def escalationFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  if !reading.escalates element then none
  else
    match catchersChecked reading program element with
    | none => some "flow.concurrentInterference"
    | some caught =>
      let beside := caught.filter fun visit =>
        match visit with
        | .fires boundary => !boundary.interrupting
        | .enters started => !reading.interrupts started
        | .completes _ => false
        | .passes _ => false
        | .released _ => false
      if beside.isEmpty then none
      else conflict program (continuation reading program element) (pathOf reading program beside)

/-- Whether two Conditional resumptions are one contest, whose order the input's ranking decides
(`Kernel.Feature.Subscriptions.resolveContests`, CIB-LIM-0053): one's first visit removes the other's anchor or
withdraws its boundary (`withdrawsHostBoundary`), or both are arms of one Event-Based Gateway. -/
def contested (reading : Reading) (program : Program) (left right : Visit) : Bool :=
  let removes (first second : Visit) : Bool := (firstWithdrawals reading program first).any fun withdrawal =>
    (anchorOf program second).any (surelyRemoves program withdrawal ·.header.id)
  removes left right || removes right left ||
    withdrawsHostBoundary reading program left right || withdrawsHostBoundary reading program right left ||
    (anchors program left).any fun id => (anchors program right).contains id &&
      (program.element? id).any (·.gateway?.any fun (_, payload) => (routing payload).waits)

/-- What the arming on entering `element` evaluates, and what that entry begins beside it. The arming's Conditional
resumptions: the element's Conditional boundaries and the Conditional Event Sub-Process starts of the level its entry
opens, a Scope's children or a Call's called processes' (`Kernel.Feature.Subscriptions.armBegun`, which evaluates both as
one), or for a start Event of the root process the root's own starts (`Kernel.Step.beginStart`). What the entry
begins: a Scope's entered children, a Call's called none starts, the start Event itself. -/
def armedOn (program : Program) (element : Element) : List Visit × List Element :=
  let boundaries := (((element.envelope?.map (·.boundaries)).getD []).filter (conditional ·.subscription)).map Visit.fires
  let starts (level : List Element) : List Visit := (startingSubProcesses level conditional).map Visit.enters
  match element.scope? with
  | some (header, _) => (boundaries ++ starts (program.children (some header.id)), program.enteredChildren header.id)
  | none =>
    if element.start?.isSome && element.header.parent.isNone && !program.inCalledProcess element.header.id then
      (starts (program.siblings element.header), [element])
    else
      (boundaries ++ starts (calledLevel program element), calledStarts program element)

/-- Under `BranchSchedule.orderInvariant`, the Conditional items one arming finds true may not conflict with the work the
entry that armed them begins (`armedOn`), nor with each other: `Kernel.Feature.Subscriptions.subscribeFired` queues their
firings after the entry's `begin` signals, each contest at its first member's place in evaluation order, so the firings'
tokens and the entry's join one queue in an order no input states (BPMN 2.0.2 §13.4.4 gives simultaneous triggers no
order; issue #81; P1 census, G2). A boundary lies outside the element, so its firing is held against the element's whole
run, its completion and what follows it in its Scope included, which ends only after both; a start in the level the entry
opens against what begins there. A firing whose first visit removes every element the entry begins
(`firstWithdrawals`), an interrupting boundary of the Scope or an interrupting Event Sub-Process start in it, is not held
against the entry: that removal is a queued signal, which runs before any token the entry emits, as is an interrupting
boundary of an element whose entry begins nothing. Two firings that are one contest (`contested`) are ordered by the input's ranking. Two firings anchored in distinct regions of a block stop
at the join closing it (`joinBetween`, #163). -/
def armingFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  let (fired, begun) := armedOn program element
  let paths := fired.map fun visit => (visit, pathOf reading program [visit])
  let id := element.header.id
  let clears (visit : Visit) : Bool := (firstWithdrawals reading program visit).any fun withdrawal =>
    (if begun.isEmpty then [id] else begun.map (·.header.id)).all (surelyRemoves program withdrawal)
  let entered := pathOf reading program (begun.map Visit.enters)
  let finishes := runsThrough reading element || (begun.isEmpty && !awaitsStimulus element)
  let run := checkedWalk reading program { stop := awaitsStimulus, ascends := true, ascendsInto := (· == id) }
    (begun.map Visit.enters ++ if finishes then [.completes element] else [])
  let rec rivals : List (Visit × Closure) → Option String
    | [] => none
    | (visit, path) :: rest =>
      (rest.filter fun (other, _) => !contested reading program visit other).findSome? (fun (other, otherPath) =>
        match joinBetween program visit other with
        | some join => conflict program (checkedWalk reading program (stoppingAt join) [visit])
            (checkedWalk reading program (stoppingAt join) [other])
        | none => conflict program path otherPath) <|> rivals rest
  ((paths.filter fun (visit, _) => !clears visit).findSome? fun (visit, path) =>
    conflict program path (match visit with | .fires _ => run | _ => entered)) <|> rivals paths

/-- Whether at most one occurrence of `element` stands at a time and, while it is held, nothing in it or on it is open:
no two of its occurrences may be open at once (`runsTwice`), and it holds no looping instance apart from its body, whose
own boundaries are armed while an instance is held. A held occurrence has entered no interior and armed no boundary,
which its release does. -/
def holdsAlone (reading : Reading) (program : Program) (element : Element) : Bool :=
  !runsTwice reading program (program.elements.length + 1) element &&
    !(((element.envelope?).bind (·.multiInstance)).isSome && holdsInput program element)

/-- Whether `element` is `anchor` or encloses it. -/
def atOrAround (program : Program) (element anchor : Element) : Bool :=
  anchor.header.id == element.header.id ||
    (ancestors program program.elements.length anchor.header.parent).any (·.header.id == element.header.id)

/-- Whether no release of `element` can happen while `writer` runs inside it: its level is entered once at a time
(`solitary`) and it holds no looping instance apart from its body, so its one occurrence that could hold runs the
writer instead. -/
def holdsWriter (reading : Reading) (program : Program) (writer element : Element) : Bool :=
  solitary reading program element && !(((element.envelope?).bind (·.multiInstance)).isSome && holdsInput program element) &&
    (ancestors program program.elements.length writer.header.parent).any (·.header.id == element.header.id)

/-- Whether the wakes `left` and `right` can never be pending together, so that no write wakes both, whatever names it
writes: either's anchor, the element holding its level's token while it is pending, closes the other (`closedAt`), an
Event Sub-Process start holding no token; or one is the release of a held element that `holdsAlone` and the other hangs
at or inside that element (`atOrAround`), whose boundaries and interior open only at the release (BPMN 2.0.2 §10.4.2,
§13.2.2). Symmetric by construction. -/
def pendingApart (reading : Reading) (program : Program) (left right : Visit) : Bool :=
  let closes (visit other : Visit) : Bool := !(visit matches .enters _) &&
    (anchorOf program visit).any fun anchor => closedAt reading program anchor other
  let around (visit other : Visit) : Bool := match visit with
    | .released held => holdsAlone reading program held && (anchorOf program other).any (atOrAround program held)
    | _ => false
  closes left right || closes right left || around left right || around right left

/-- What the instances of a looping `element` do in the closure that begins them, which
`Kernel.Admission.MultiInstance.concurrentInstances` reads. -/
structure InstanceClosure where
  /-- One instance writes a name before it waits, removes the body, or resumes what a sibling instance opens, there or
  after one broadcast resumes them all; every instance has the same closure, so it meets its own. -/
  races : Bool
  /-- An instance may complete in that closure, or in the one where a broadcast resumes the instances together. -/
  completes : Bool

/-- A Sub-Process instance runs from its `enteredChildren` through every join, as every unit's walk does; a task
instance is its work, a Call's with what its entry begins in its called instance (`calledEntry`), which completes at
once unless it awaits a stimulus. `completes` over-approximates: a token reaching an element that neither waits nor continues, ignoring that a sibling branch of a
Parallel split may wait, which flows a condition selects and whether a nested Call waits. -/
def instanceClosure (reading : Reading) (program : Program) (element : Element) : InstanceClosure :=
  let walk := checkedWalk reading program { stop := awaitsStimulus, ascends := false }
  -- An instance meets a sibling when it may remove the body, which holds them all, or act on what the sibling opens or
  -- completes.
  let meetsSibling (closure : Closure) : Bool :=
    closure.withdraws.any (mayRemove program · element.header.id) ||
      closure.resumes.any closure.begun.contains || closure.compensates.any closure.completed.contains
  let conflicts (closure : Closure) : Bool :=
    !closure.checked || closure.footprint.races closure.footprint || meetsSibling closure
  match element.scope? with
  | some (header, _) =>
    let closure := walk ((program.enteredChildren header.id).map Visit.enters)
    -- A broadcast resumes every instance's subscription in one closure, which completes the idle instances in scope
    -- order (`Step.settle`), so an instance completing there meets the completion condition in an order no input states.
    let woken := if closure.wakes.isEmpty then none else some (walk closure.wakes)
    -- A walk the checker did not accept may miss where an instance ends, so it counts as completing.
    let ends (closure : Closure) : Bool := !closure.checked || closure.ends
    { races := conflicts closure || woken.any conflicts, completes := ends closure || woken.any ends }
  | none =>
    if awaitsStimulus element then { races := false, completes := false }
    else
      -- The instance's run counts as every path counts a run (`contribution`), its unhandled Error's withdrawal included; a
      -- Call instance's entry begins its called instance beside it (`calledEntry`).
      let run := contribution reading program element
      let beside := walk (calledEntry program element ++ beyond reading program element true)
      { races := !beside.checked || run.footprint.races run.footprint ||
          meetsSibling { beside with withdraws := run.withdraws ++ beside.withdraws }
        completes := true }

/-- Whether `subject` may complete twice in one closure, so that its records there have no order and their handlers run
together (COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c)): it completes without waiting for an input and does not run
once along one token's path (`runsOnce`), or it is a Multi-Instance Sub-Process whose instances may complete in one
closure (`instanceClosure`). -/
def completesTwice (reading : Reading) (program : Program) (subject : Element) : Bool :=
  (!awaitsStimulus subject && !runsOnce reading program subject) ||
    (subject.scope?.isSome && ((subject.envelope?).bind (·.multiInstance)).isSome &&
      (instanceClosure reading program subject).completes)

/-- Whether the compensation handler `element` may run for two records in one closure: two distinct subjects name it
(#155), or one may complete twice in one closure (`completesTwice`). -/
def handlesTwice (reading : Reading) (program : Program) (element : Element) : Bool :=
  (subjectsOf program element).eraseDups.length ≥ 2 ||
    (subjectsOf program element).any fun id => (program.element? id).any (completesTwice reading program)

/-- Whether `subject` leaves at most one compensation record: no two of its occurrences are open at once (`runsTwice`),
neither it nor a Scope around it loops or is reached again, and its process is the root process. -/
def recordsOnce (reading : Reading) (program : Program) (subject : Element) : Bool :=
  let enclosing := ancestors program program.elements.length subject.header.parent
  !runsTwice reading program (program.elements.length + 1) subject &&
    !program.inCalledProcess ((enclosing.getLast?).getD subject).header.id && (subject :: enclosing).all fun scope =>
      ((scope.envelope?).bind (·.multiInstance)).isNone &&
        !reaches program (scope.header.id :: ((scope.envelope?.map (·.boundaries)).getD []).map (·.id)) scope.header.id

/-- What runs after `element` completes in its closure: what the completion queues by signal (`queuedBeside`) and the
tokens of its own way on, or with `signals` the former alone; a loop's tokens leave it only once its finish, a signal,
has run, so they follow either way. A compensation handler has no flow, so what follows it is its trigger's continuation
and fellow handlers. Its trigger begins it once per record, so the walk neither runs it again nor completes it when its
one subject leaves at most one record (`recordsOnce`). -/
def resumption (reading : Reading) (program : Program) (element : Element) (signals : Bool) : Closure :=
  let id := element.header.id
  let subjects := if handler reading element then (subjectsOf program element).eraseDups else []
  let once := subjects.length == 1 && subjects.all fun subject => (program.element? subject).any (recordsOnce reading program)
  let walk : Walk := if once then { stop := fun other => other.header.id == id || awaitsStimulus other, ascends := true
                                    ascendsInto := (· != id) }
    else { stop := awaitsStimulus, ascends := true }
  let tokens := if signals && ((element.envelope?).bind (·.multiInstance)).isNone then []
    else onwardVisits reading program walk element
  checkedWalk reading program walk (tokens ++ queuedBeside reading program element)

/-- Under `BranchSchedule.orderInvariant`, a write's Conditional firings may not conflict with the writer's
continuation nor with each other: `Kernel.Feature.Subscriptions.offerWrites` queues the firings of the items one write
makes true after the writer's completion, each contest at its first member's place in evaluation order, an order no
input states (issue #81, review change 2). A writer is an element whose run writes, or a boundary whose firing writes;
what runs after it (`resumption`) is held against each resumption its write may make true (`mayMakeTrue`), one whose
first visit removes it (`preempts`) against what it queues by signal alone; an Event Sub-Process writes its start's
outputs as it begins, so its entered children are held against them too. The Conditional resumptions `element` holds
are held against every other one, whatever their reads: one write signal may write several names, a variable command's
or a completion's outputs, and fire every Conditional reading any of them in one batch (#211); unless they are one
contest (`contested`), whose order the input's ranking states, two anchored in distinct regions of a block stopping at
the join closing it (`joinBetween`, #163), and against themselves when open twice at once (`againstItself`); never two
that cannot be pending together (`pendingApart`), which no write wakes both. Every walk arms every Conditional once its
unit writes (`closureWalk`), so two writing units beside a writing Conditional path conflict: a conservative bound. The
releases one write queues after its firings run the same way (A5): each wake a write may cause (`writeWakes`) is held
against the writer's continuation, unless it is the release of an element that cannot hold while the writer runs
(`closedAt`, `holdsWriter`), and the release of a held occurrence of `element` against a second occurrence of itself
and every other wake `pendingApart` does not exclude. A released occurrence begins as its arrival would, so its path
follows what follows that arrival: a Multi-Instance body's completion, a handler's run's advance and its thrower's
resumption (`beyond`). -/
def writeFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  let resumed (written : NameSet) : List (Visit × Closure) :=
    ((writeWakes program written).filter fun visit => match visit with
      | .released held => !(closedAt reading program element visit || holdsWriter reading program element held)
      | _ => true).map
      fun visit => (visit, pathOf reading program [visit])
  let written := (contribution reading program element).footprint.writes
  let inside : List Visit := if ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome then
      (((element.scope?).map fun (header, _) => program.enteredChildren header.id).getD []).map Visit.enters
    else []
  let own := if written.names.isEmpty && !written.all then none
    else
      let next := resumption reading program element false
      let signals := resumption reading program element true
      let begun := pathOf reading program inside
      (resumed written).findSome? fun (visit, wake) =>
        if preempts reading program visit element then conflict program signals wake
        else conflict program next wake <|> conflict program begun wake
  let fired := ((element.envelope?.map (·.boundaries)).getD []).findSome? fun boundary =>
    if (reading.fires boundary).isEmpty then none
    else
      let next := checkedWalk reading program { stop := awaitsStimulus, ascends := true }
        ((flowTargets program boundary.outgoing).map Visit.enters)
      (resumed { names := reading.fires boundary }).findSome? fun (_, wake) => conflict program next wake
  let together (left right : Visit) : Bool := visitKey left != visitKey right && !contested reading program left right
  let owned := catching conditional element ++ if mayHold program element then [Visit.released element] else []
  let wakes := conditionalCatches program ++ releasable program
  let rivals := owned.findSome? fun visit =>
    let wake := pathOf reading program [visit]
    againstItself reading program visit <|>
      (wakes.filter fun other => together visit other && !pendingApart reading program visit other).findSome? fun other =>
        match joinBetween program visit other with
        | some join => conflict program (checkedWalk reading program (stoppingAt join) [visit])
            (checkedWalk reading program (stoppingAt join) [other])
        | none => conflict program wake (pathOf reading program [other])
  own <|> fired <|> rivals

/-- Under `BranchSchedule.orderInvariant`, the compensation handlers one Compensation throw or Cancel End may begin
together may not conflict: a handler's own run, without the resumption of the trigger once it completes, which comes
after every handler it races. `Kernel.Feature.Compensation.precedes` orders two records by Sequence Flow from one
subject or its boundary Events to the other's, by data or by one subject; handlers it leaves unordered begin together,
in declaration order, an order no input states (BPMN 2.0.2 §13.5.5; issue #81). A pair of handlers counts as ordered
only when `precedes` orders every pair of their records in every run (P1 track review, change 1), which holds for two
subjects that are one, ordered by completion; or a path leads from one's boundary Events to the other, ordered whatever
the completion; or a path leads from `a` to `b`, which orders every record of `a` before a later one of `b`, and a record
of `a` after one of `b` is ordered too or cannot exist: a path leads back from `b` to `a`, so their completion orders
that pair the same way, or `a` runs once along one token's path (`runsOnce`) and no way a token can go from `b`
(`reaches`, which passes Activities and follows boundary flows, unlike `flowReaches`) returns to `a`. Without
`runsOnce` a second token completes `a` after `b` (a conditioned path from `a` to `b` beside a fork, the review's
witness; a fork sending a second token to `a`, though every path to `b` passes `a`); without `reaches` one token
returns to `a` through an Activity or a boundary flow; and a Scope around `a` entered again hands its parent the records
of two occurrences, which meet in one run. A data dependency is not counted, a conservative reading. Two records of one
closure are ordered by the program's structure (`Kernel.structurallyBefore`), which admission holds to the closure's
own order wherever `precedes` needs it (`Kernel.Admission.Flow.Order`), so the same pairs are ordered. A handler
runs once per record, so one that two distinct subjects name is held against itself too, unless their records are
ordered (#155), and so is one whose subject may complete twice in one closure (`completesTwice`), whose records there
have no order (I1 (d)); an Event Sub-Process handler, whose one subject `subjectsOf` lists twice, is not. -/
def compensationFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  if !reading.compensates element then none
  else
    let unit (handler : Element) : Closure :=
      let begun := checkedWalk reading program
        { stop := fun other => other.header.id == handler.header.id || awaitsStimulus other, ascends := false }
        [Visit.enters handler]
      if awaitsStimulus handler then begun
      else
        let run := contribution reading program handler
        { begun with footprint := begun.footprint.union run.footprint, withdraws := run.withdraws ++ begun.withdraws
                     completed := handler.header.id :: begun.completed }
    let boundariesOf (id : ElementId) : List ElementId :=
      (((program.element? id).bind (·.envelope?)).map (·.boundaries.map (·.id))).getD []
    let follows (first second : ElementId) : Bool :=
      flowReaches program [first] second && (flowReaches program [second] first ||
        (!reaches program [second] first && (program.element? first).any (runsOnce reading program)))
    let joined (first second : ElementId) : Bool := flowReaches program (boundariesOf first) second || follows first second
    let twice (subject : ElementId) : Bool := (program.element? subject).any (completesTwice reading program)
    let ordered (left right : Element) : Bool :=
      (subjectsOf program left).all fun first => (subjectsOf program right).all fun second =>
        (first == second && !twice first) || joined first second || joined second first
    let rec pairs : List Element → Option String
      | [] => none
      | handler :: rest =>
        let against := (if handlesTwice reading program handler then [handler] else []) ++ rest
        (against.filter (!ordered handler ·)).findSome? (fun other => conflict program (unit handler) (unit other)) <|>
          pairs rest
    pairs (handlersOf reading program element)

/-- Under `BranchSchedule.orderInvariant`, the children the entry of a Scope begins together may not conflict, compared
as a split's branches (`branchesAgainst`): without a start Event every child that begins implicitly begins, one `begin`
signal each (`Kernel.Feature.Scopes.implicitStart`), and BPMN 2.0.2 §13.3.4 gives them no order, while each child's
tokens join the closure's queue in an order no input states (issue #81; P1 census, G1). Children that are the regions of a
block stop at the Parallel join closing it (`entryBlock`, #163). -/
def implicitFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  let join := if element.scope?.isSome then (entryBlock program element).map (·.1) else none
  let path (child : Element) : Closure := checkedWalk reading program (stoppingAt join) [.enters child]
  let rec pairs : List Element → Option String
    | [] => none
    | child :: rest => branchesAgainst reading program join (path child) (rest.map path) <|> pairs rest
  ((element.scope?).map fun (header, _) => pairs (program.enteredChildren header.id)).getD none

/-- Whether `element` is an Inclusive join, which parks a token while a position may still reach an empty incoming flow
(`Kernel.Feature.Flow.join`). -/
def inclusiveJoin (element : Element) : Bool :=
  element.gateway?.any fun (_, payload) =>
    (routing payload).concurrent && (routing payload).conditional.isSome && payload.incoming.length ≥ 2

/-- The elements telling apart two parked occurrences of the join `element` that one closure may offer again: the Scope
it lies in, or at a called process's level a Call of it, when that holder may run twice at once, since it loops or is
not `solitary`. Two occurrences parked in one scope occurrence run one continuation twice, which no order changes. -/
def joinHolders (reading : Reading) (program : Program) (element : Element) : List ElementId :=
  let around : List Element := match element.header.parent with
    | some parent => (program.element? parent).toList
    | none => ((program.processOf element.header).map (callers program)).getD []
  (around.filter fun holder =>
    ((holder.envelope?).bind (·.multiInstance)).isSome || !solitary reading program holder).map (·.header.id)

/-- Whether a quiescent closure may offer `element` beside an Inclusive join: another Inclusive join, or a Parallel join,
which under `orderInvariant` fires only when offered (`Kernel.Feature.Flow.parksOnly`). -/
def offeredBeside (element : Element) : Bool :=
  inclusiveJoin element || element.gateway?.any fun (_, payload) =>
    (routing payload).concurrent && (routing payload).conditional.isNone && payload.incoming.length ≥ 2

/-- Under `BranchSchedule.orderInvariant`, the continuation of an Inclusive join one quiescent closure may offer again
may not conflict with that of another join it may offer beside it (`offeredBeside`), nor two occurrences of one join
that two occurrences of its Scope or called process may park at once (`joinHolders`, `againstHolders`):
`Kernel.Step.reoffer?` fires the first ready one in join-slot order (DC16), which no input states, and runs its
continuation to quiescence before it offers the next, so two joins Table 13.3 activates by one state run in an order no
input states (issue #81; P1 census, G4). A Parallel join counts because the Inclusive join may become ready with no
arrival of its own in the closure, when the unit that fills the Parallel join takes away the last position reaching its
empty flows, and then no split holds the two apart. Two Parallel joins are not held here: each fires in the
closure of its last arrival, whose fan-out pairs them. Any such pair counts, a conservative bound: whether both can be
parked and ready at once is the run's. -/
def rejoinFanOut (reading : Reading) (program : Program) (element : Element) : Option String :=
  if !inclusiveJoin element then none
  else
    let own := continuation reading program element
    ((program.elements.filter fun other => offeredBeside other && other.header.id != element.header.id).findSome?
        fun other => conflict program own (continuation reading program other)) <|>
      againstHolders program (joinHolders reading program element) (pathOf reading program [.completes element])

/-- The check of `mechanism` at `element`, one per mechanism that queues at an element. A split's branches are checked
at their flow (`concurrentBranches`) and a loop's instances at the loop (`Kernel.AdmissionRegistry.loopInstances`), so
at an element they find nothing. -/
def mechanismConflict (mechanism : QueuingMechanism) (reading : Reading) (program : Program) (element : Element) :
    Option String :=
  match mechanism with
  | .split => none
  | .instances => none
  | .signalled => signalFanOut reading program element
  | .escalated => escalationFanOut reading program element
  | .writes => writeFanOut reading program element
  | .compensating => compensationFanOut reading program element
  | .entered => implicitFanOut reading program element
  | .armed => armingFanOut reading program element
  | .rejoined => rejoinFanOut reading program element

/-- The fan-outs of one element's run or entry, the mechanisms queued at an element in `QueuingMechanism.all`'s order,
under `BranchSchedule.orderInvariant`. -/
def fanOutConflict (reading : Reading) (program : Program) (element : Element) : Option String :=
  match program.options.branchSchedule with
  | .declarationDepthFirst => none
  | .orderInvariant => (QueuingMechanism.all.filter (·.queuedAt == .element)).findSome? fun mechanism =>
    mechanismConflict mechanism reading program element

end Kernel.Admission.Flow.Concurrency
