module

public import Kernel.Admission.Flow.Check
public import Kernel.Admission.Flow.Level

/-! # How many occurrences of an element may be open, and which two resumptions meet in one

The concurrency checks (`Kernel.Admission.Flow.Concurrency`) compare units of work by the elements they start at, while a
closure runs occurrences. This module answers, over the elements alone, what those checks may assume of the occurrences:
whether an element, its level or a holder may be open twice at once (`runsTwice`, `levelOnce`, `openTwice`), which Scopes and
Calls enclose two units (`sharedBy`), whether a subscription can be open while another element runs (`closedAt`,
`pendingApart`), and which of two resumptions ends the other (`prevents`, `preempts`, `contested`).
-/

public section

namespace Kernel.Admission.Flow.Occurrences

open Kernel.Admission.Flow Kernel.Admission.Flow.Level

/-- The element a resumption's subscription hangs on: a catch, a boundary's host, an Event Sub-Process. -/
def anchorOf (program : Program) : Visit → Option Element
  | .completes caught => some caught
  | .fires boundary => (program.boundary? boundary.id).map (·.1)
  | .enters started => some started
  | .passes _ => none
  | .released held => some held

/-- The elements enclosing `element` across Call boundaries: its Scopes and, from its process level, every Call of that
process with what encloses it, read from closed sets: `element` and the Calls around it outward (`originsOf`), and
each one's Scopes (`chainOf`); `none` where a set is not closed. -/
def enclosingAcross (program : Program) (element : Element) : Option (List ElementId) :=
  (originsOf program element).bind fun origins =>
    if origins.all fun origin => (chainOf program origin).isSome then
      some (origins.flatMap fun origin =>
        (((chainOf program origin).getD []).map (·.header.id)) ++ (callersOf program origin).map (·.header.id))
    else none

/-- Whether every run of `element` stands inside the Scope or Call `id`, whichever Call or throw it came by: no way outward
(`standsIn`) misses `id`. A process that one Call inside a Scope and one beside it call may run without that Scope, and a
handler that a throw outside its Sub-Process begins runs without that Sub-Process. -/
def alwaysAround (reading : Reading) (program : Program) (id : ElementId) (element : Element) : Bool :=
  let next (member : Element) : Option (List Element) := if member.header.id == id then some [] else standsIn reading program member
  let found := outwardFrom program (fun member => (next member).getD []) program.elements.length [element]
  element.header.id != id && found.all fun member => (next member).any (·.all (holdsId found))

/-- The Scopes and Calls that complete only after a unit that starts at `element`, in the occurrence the unit runs in: those
reached outward by some Call of each process, up to the first compensation handler, itself among them, and beyond it those
always around `element` (`alwaysAround`). -/
def holdsUnit (reading : Reading) (program : Program) (element : Element) : List ElementId :=
  let next (member : Element) : List Element := if handler reading member then [] else (standsIn reading program member).getD []
  let below := ((outwardFrom program next program.elements.length [element]).flatMap next).map (·.header.id)
  ((enclosingAcross program element).getD []).filter fun id => below.contains id || alwaysAround reading program id element

/-- The Scopes and Calls that hold both `left` and `right` (`holdsUnit`), which complete only after both. None where an
element is unknown or a set is not closed, so that a walk ascends further rather than miss a completion. -/
def sharedBy (reading : Reading) (program : Program) (left right : Option Element) : List ElementId :=
  let holding (element : Option Element) : List ElementId := (element.map (holdsUnit reading program)).getD []
  (holding left).filter (holding right).contains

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

/-- Whether no occurrence of `earlier` completes after one of `later`: their level moves one token, once (`runsOnce`),
and no way out of `later` returns to `earlier` (`reaches`). The walk after `later` visits every subscription a throw or
a write may resume, so it would find `earlier` resumed there, though the token has left it. -/
def passedBy (reading : Reading) (program : Program) (earlier later : Element) : Bool :=
  earlier.header.parent == later.header.parent && runsOnce reading program earlier &&
    !reaches program [later.header.id] earlier.header.id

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

/-- Whether a token leaving `source`, or one of its boundary Events, may reach `target`. -/
def leadsTo (program : Program) (source : Element) (target : ElementId) : Bool :=
  reaches program (source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id)) target

/-- Whether two tokens may arrive at `element` within one occurrence of its level, each beginning an occurrence while
the other may still be open: two flows of one split lead to it, a boundary that does not interrupt, and so may fire
beside its host and again, leads to it, a boundary leads to it along two flows, or two of the level's starts or
implicitly begun children do (`reaches`, through Activities and boundary flows). One token reaches an element again only
after the occurrence it left completed, so a loop without a split adds none. With `joined`, neither does a split or an
entry whose block a Parallel join closes (`sourceBlock`, `entryBlock`): each region holds one token and the join emits
one. -/
def arrivesTwice (program : Program) (element : Element) (joined : Bool := false) : Bool :=
  let id := element.header.id
  let arrives (source : Element) : Bool := source.header.id == id ||
    reaches program (source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id)) id
  let leads (flow : FlowId) : Bool := ((program.target? flow).bind program.element?).any arrives
  let level := program.siblings element.header
  let begun := if level.any (·.start?.isSome) then level.filter (·.start?.isSome) else level.filter (·.beginsImplicitly)
  let parts (source : ElementId) (flows : List FlowId) : Bool :=
    (flows.filter leads).length ≥ 2 && !(joined && (sourceBlock program source).isSome)
  let entered := ((element.header.parent.bind program.element?).bind (entryBlock program)).isSome
  ((begun.filter arrives).length ≥ 2 && !(joined && entered)) || level.any fun other =>
    ((other.gateway?.all fun (_, payload) => (routing payload).concurrent) && parts other.header.id other.outgoing) ||
      ((other.envelope?.map (·.boundaries)).getD []).any fun boundary =>
        (!boundary.interrupting && boundary.outgoing.any leads) || parts boundary.id boundary.outgoing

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
      (program.calledProcessFor program.options.calledElementResolution (program.caller holder.header) work).any
        fun process => (callers program process).length ≥ 2).getD false

/-- Whether the Scope or Call `id` may be open twice at once (`heldTwice`). -/
def openTwice (reading : Reading) (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any (heldTwice reading program)

/-- The Scopes and Calls that surely hold the units at `left` and `right` in one occurrence, and so complete only after
both: those holding both (`sharedBy`) whichever Call or throw they came by (`alwaysAround`) that are not open twice at
once (`openTwice`). -/
def jointly (reading : Reading) (program : Program) (left right : Option Element) : List ElementId :=
  let always (id : ElementId) (unit : Option Element) : Bool := unit.any (alwaysAround reading program id)
  (sharedBy reading program left right).filter fun id => always id left && always id right && !openTwice reading program id

/-- Of the holders `shared` of what `element` begins, `element` itself among them, those that hold it in one occurrence
whatever else is open: around it whichever Call or throw it came by (`alwaysAround`) and not open twice at once
(`openTwice`). -/
def lasting (reading : Reading) (program : Program) (element : Option Element) (shared : List ElementId) : List ElementId :=
  shared.filter fun id => !openTwice reading program id && element.any fun element =>
    element.header.id == id || alwaysAround reading program id element

/-- Whether `element`'s level is open at most once at a time: its Scope, or the Call of its called process, never runs
twice (`runsTwice`). -/
def levelOnce (reading : Reading) (program : Program) (element : Element) : Bool :=
  let twice := runsTwice reading program (program.elements.length + 1)
  match element.header.parent with
  | some parent => (program.element? parent).any (!twice ·)
  | none => ((program.processOf element.header).map fun process =>
      (callers program process).length < 2 && (callers program process).all (!twice ·)).getD true

/-- Whether an occurrence of `element` may be held when a split from `source` fires. In the innermost level enclosing
both, what is or holds the element and what is or holds the split's origin are then open together: not when one
occurrence of that level is open at a time (`levelOnce`) and no two of its tokens rest on the two at once (`besideIn`).
What the origin itself encloses may be, an instance of a loop beside the one the split runs in, and an element of another
process. So may anything where a compensation handler is or holds either side: it runs beside its throw, not in the level
that declares it (`standsIn`), and a level inside it may be open twice. -/
def heldBeside (reading : Reading) (program : Program) (source : ElementId) (element : Element) : Bool :=
  let around (element : Element) : List Element :=
    (element :: ancestors program program.elements.length element.header.parent).reverse
  let rec innermost : List Element → List Element → Bool
    | held :: inner, fired :: outer =>
      if held.header.id == fired.header.id && !inner.isEmpty && !outer.isEmpty then innermost inner outer
      else
        let level := program.siblings fired.header
        !level.any (·.header.id == held.header.id) ||
          (held.header.id == fired.header.id &&
            (!inner.isEmpty || (((held.envelope?).bind (·.multiInstance)).isSome && holdsInput held))) ||
          !levelOnce reading program fired || besideIn program level fired held
    | _, _ => true
  match program.element? source <|> (program.boundary? source).map (·.1) with
  | some origin => (around origin).any (handler reading) || (around element).any (handler reading) ||
      innermost (around element) (around origin)
  | none => true

/-- Whether `subject` leaves at most one compensation record: no two of its occurrences are open at once (`runsTwice`),
neither it nor a Scope around it loops or is reached again, and its process is the root process. -/
def recordsOnce (reading : Reading) (program : Program) (subject : Element) : Bool :=
  let enclosing := ancestors program program.elements.length subject.header.parent
  !runsTwice reading program (program.elements.length + 1) subject &&
    !program.inCalledProcess ((enclosing.getLast?).getD subject).header.id && (subject :: enclosing).all fun scope =>
      ((scope.envelope?).bind (·.multiInstance)).isNone &&
        !reaches program (scope.header.id :: ((scope.envelope?.map (·.boundaries)).getD []).map (·.id)) scope.header.id

/-- Whether `element` is a compensation handler whose one subject leaves at most one record (`recordsOnce`), so it begins
once. -/
def handlesOnce (reading : Reading) (program : Program) (element : Element) : Bool :=
  let subjects := if handler reading element then (subjectsOf program element).eraseDups else []
  subjects.length == 1 && subjects.all fun subject => (program.element? subject).any (recordsOnce reading program)

/-- Whether two held occurrences of `element` may stand in one occurrence of its level though no two tokens reach it: a
compensation handler, begun once per record, unless it `handlesOnce`, or an Event Sub-Process that does not interrupt,
begun at each firing of its start. A Timer that fires once leaves one, which this does not tell apart: a conservative
restriction, since no invariant says how often a start fired. -/
def heldAgain (reading : Reading) (program : Program) (element : Element) : Bool :=
  if handler reading element then !handlesOnce reading program element
  else ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome && !reading.interrupts element

/-- Whether two occurrences of `element` may be open at once apart from one loop's instances: it `runsTwice` by more than
its own parallel loop. -/
def beginsTwice (reading : Reading) (program : Program) (element : Element) : Bool :=
  handler reading element ||
    (((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome && !reading.interrupts element) ||
    arrivesTwice program element || !levelOnce reading program element

/-- Whether what `withdrawal` removes stands once: the host of an interrupting boundary but for its loop's instances, which
go with it (`beginsTwice`), the Scope it empties (`runsTwice`), or the process level of its source (`levelOnce`). -/
def regionOnce (reading : Reading) (program : Program) (withdrawal : Withdrawal) (holder : Element) : Bool :=
  match withdrawal.root with
  | none => levelOnce reading program holder
  | some _ =>
    if withdrawal.inclusive then !beginsTwice reading program holder
    else !runsTwice reading program (program.elements.length + 1) holder

/-- Whether `withdrawal` removes every open occurrence of `element`, so that its removal excuses a conflict with whichever
occurrence the other unit runs in: it surely removes the element (`surelyRemoves`), which always runs in the region's root
(`alwaysAround`) and itself stands once (`runsTwice`), or lies in the process of a region that does (`regionOnce`). A removal
in one of two open copies of a Scope leaves the other copy's work, the other instance of a process that two Calls call, and a
compensation handler of the Scope that a throw outside it began. -/
def removesEvery (reading : Reading) (program : Program) (withdrawal : Withdrawal) (element : Element) : Bool :=
  surelyRemoves program withdrawal element.header.id &&
    withdrawal.root.all (fun root => root == element.header.id || alwaysAround reading program root element) &&
    (!runsTwice reading program (program.elements.length + 1) element ||
      (program.element? (withdrawal.root.getD withdrawal.source)).any fun holder =>
        (program.processOf holder.header).map (·.definition) == (program.processOf element.header).map (·.definition) &&
          regionOnce reading program withdrawal holder)

/-- Whether a resumption's first visit removes `element` together with the level its token goes on in, so the
continuation never moves beside the resumption: the removal reaches `element` and is not an interruption of `element`
itself, whose outflow lies outside it. What the completion queues by signal runs beside that removal, a signal too, so it
is never excluded (`queuedBeside`). -/
def preempts (reading : Reading) (program : Program) (visit : Visit) (element : Element) : Bool :=
  (firstWithdrawals reading program visit).any fun withdrawal =>
    withdrawal.root != some element.header.id && removesEvery reading program withdrawal element

/-- Whether `second` fires nothing after `first`, in whichever occurrence each runs: the first visit of `first` removes its
every anchor (`removesEvery`), or withdraws its boundary (`withdrawsHostBoundary`) from a host that stands once. -/
def prevents (reading : Reading) (program : Program) (first second : Visit) : Bool :=
  (anchorOf program second).any fun anchor =>
    (firstWithdrawals reading program first).any (removesEvery reading program · anchor) ||
      (withdrawsHostBoundary reading program first second && !runsTwice reading program (program.elements.length + 1) anchor)

/-- Whether the paths of two Conditional resumptions never both go on, whichever the input ranks first
(`Kernel.Feature.Subscriptions.resolveContests`, CIB-LIM-0053): `first` prevents `second`, and where `second` came before
it, either `second` prevented `first` or `first` removes the level `second`'s path goes on in (`preempts`). A firing that
leaves its host standing starts a path outside it, which goes on beside the one that then removes the host, so those two
are a pair like any other. -/
def excludes (reading : Reading) (program : Program) (first second : Visit) : Bool :=
  prevents reading program first second &&
    (prevents reading program second first || (anchorOf program second).any (preempts reading program first))

/-- Whether two Conditional resumptions are one contest, of which one path alone goes on: one excludes the other
(`excludes`), or both are arms of one Event-Based Gateway that stands once (`runsTwice`), since each of two waiting
occurrences takes an arm of its own. -/
def contested (reading : Reading) (program : Program) (left right : Visit) : Bool :=
  excludes reading program left right || excludes reading program right left ||
    (anchors program left).any fun id => (anchors program right).contains id &&
      (program.element? id).any fun gateway => (gateway.gateway?.any fun (_, payload) => (routing payload).waits) &&
        !runsTwice reading program (program.elements.length + 1) gateway

/-- Whether at most one occurrence of `element` may be held at a time and, while it is, nothing in it or on it is open: it
does not begin twice (`beginsTwice`), and it holds no looping instance apart from its body, whose own boundaries are
armed while an instance is held. Without such an instance a loop holds as its body alone, before any instance begins. A
held occurrence has entered no interior and armed no boundary, which its release does. -/
def holdsAlone (reading : Reading) (program : Program) (element : Element) : Bool :=
  !beginsTwice reading program element &&
    !(((element.envelope?).bind (·.multiInstance)).isSome && holdsInput element)

/-- Whether `element` is `anchor` or a Scope around it that it always runs in (`alwaysAround`). -/
def atOrAround (reading : Reading) (program : Program) (element anchor : Element) : Bool :=
  anchor.header.id == element.header.id ||
    (alwaysAround reading program element.header.id anchor &&
      (ancestors program program.elements.length anchor.header.parent).any (·.header.id == element.header.id))

/-- Whether no release of `element` can happen while `writer` runs inside it: its level is entered once at a time
(`solitary`) and it holds no looping instance apart from its body, so its one occurrence that could hold runs the
writer instead. -/
def holdsWriter (reading : Reading) (program : Program) (writer element : Element) : Bool :=
  solitary reading program element && !(((element.envelope?).bind (·.multiInstance)).isSome && holdsInput element) &&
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
    | .released held => holdsAlone reading program held && (anchorOf program other).any (atOrAround reading program held)
    | _ => false
  closes left right || closes right left || around left right || around right left

/-- The anchor of the subscription `visit` resumes and the Scopes around it that it always runs in (`alwaysAround`), innermost
first: where a block's region may hold it (`crossJoin`). -/
def placeOf (reading : Reading) (program : Program) (visit : Visit) : List ElementId :=
  ((anchorOf program visit).map fun anchor => anchor.header.id ::
    ((ancestors program program.elements.length anchor.header.parent).map (·.header.id)).filter
      (alwaysAround reading program · anchor)).getD []

end Kernel.Admission.Flow.Occurrences
