module

public import Kernel.Admission.Flow.Closure

/-! # The walk checker: a closure walk's answer is accepted only once it is closed under the walk's rules

`closureWalk` is an untrusted search: its fuel, and the fuel of the searches it calls (`ancestors`, `declaredIn`,
`catchers`), answer what was found when it runs out. `walkChecked` accepts the visits the search took only when they
hold every visit the walk began with and every visit one of them leads to by the rules of `Kernel.Laws.Flow.Reaches`,
each looked up by its identifier, so a search cut short fails the check and admission refuses
(`Kernel.Laws.Admission.Flow` proves the check sound by induction on `Reaches`, with no fuel or termination argument).
Where a rule recurses, through the Scopes enclosing an element, the elements declared under a level, or the Calls a
raise passes outward from a called process, the checker takes a candidate list from a search and checks it closed under
the rule's one step, refusing when it is not.
-/

public section

namespace Kernel.Admission.Flow

/-- The visit of the program's own element or boundary with `visit`'s identifier, `none` where the program has none. -/
def canonicalVisit (program : Program) : Visit → Option Visit
  | .enters element => (program.element? element.header.id).map Visit.enters
  | .completes element => (program.element? element.header.id).map Visit.completes
  | .fires boundary => (program.boundary? boundary.id).map fun (_, found) => Visit.fires found
  | .passes element => (program.element? element.header.id).map Visit.passes

/-- The Scopes enclosing `element`, innermost first, when that list is closed: the parent of `element` and of every
member is a member or no element of the program. -/
def chainOf (program : Program) (element : Element) : Option (List Element) :=
  let chain := ancestors program program.elements.length element.header.parent
  if (element :: chain).all fun member => member.header.parent.all fun parent =>
      chain.any (·.header.id == parent) || (program.element? parent).isNone then some chain
  else none

/-- Whether `found` holds an element with `element`'s identifier. -/
def holdsId (found : List Element) (element : Element) : Bool := found.any (·.header.id == element.header.id)

/-- The elements declared in `level` and the Scopes it holds, when that list is closed: every element of `level` and
every child of a declared Scope is declared. -/
def declaredChecked (program : Program) (level : List Element) : Option (List Element) :=
  let declared := declaredIn program program.elements.length level
  if level.all (holdsId declared) && declared.all (fun member => (member.scope?).all fun (header, _) =>
      (program.children (some header.id)).all (holdsId declared)) then some declared
  else none

/-- The level whose handlers a Compensation throw or Cancel End of `thrower` may begin, from the Scopes enclosing it
innermost first: the children of the nearest that is no Event Sub-Process, or its process level. -/
def handlerLevel (program : Program) (thrower : Element) (chain : List Element) : List Element :=
  match chain.find? (fun scope => !((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome) with
  | some scope => program.children (some scope.header.id)
  | none => program.siblings ((chain.getLast?).getD thrower).header

/-- The handlers a Compensation throw or Cancel End of `thrower` may begin (`handlersOf`), read from a closed chain and
a closed declared set. -/
def handlersChecked (reading : Reading) (program : Program) (thrower : Element) : Option (List Element) :=
  (chainOf program thrower).bind fun chain =>
    (declaredChecked program (handlerLevel program thrower chain)).map (·.filter (handler reading))

/-- The Calls of the called process `element` belongs to, none at the root process's level. -/
def callersOf (program : Program) (element : Element) : List Element :=
  ((program.processOf element.header).map (callers program)).getD []

/-- `found` and, round by round, the Calls of the called processes its members belong to, until a round adds none. -/
def callerClosure (program : Program) : Nat → List Element → List Element
  | 0, found => found
  | fuel + 1, found =>
    let fresh := (found.flatMap (callersOf program)).filter (!holdsId found ·)
    if fresh.isEmpty then found else callerClosure program fuel (found ++ fresh)

/-- `element` and every Call a raise from it passes outward, when that list is closed: every Call of the called process a
member belongs to is a member. A call cycle is closed and refuses nothing. -/
def originsOf (program : Program) (element : Element) : Option (List Element) :=
  let origins := callerClosure program program.elements.length [element]
  if origins.all fun member => (callersOf program member).all (holdsId origins) then some origins else none

/-- The catchers of `element`'s own process level (`catchers` without its callers), from a closed chain: a catching
boundary of it or of an enclosing Activity, which also passes its host, and a catching Event Sub-Process of an
enclosing Scope or of the process level. -/
def localCatchers (reading : Reading) (program : Program) (element : Element) : Option (List Visit) :=
  (chainOf program element).map fun chain =>
    let atHost (host : Element) : List Visit :=
      (((host.envelope?.map (·.boundaries)).getD []).filter (reading.catchesRaise ·.subscription)).flatMap
          (fun boundary => [Visit.fires boundary, Visit.passes host]) ++
        ((host.scope?).map fun (header, _) =>
          (startingSubProcesses (program.children (some header.id)) reading.catchesRaise).map Visit.enters).getD []
    ((if element.envelope?.isSome then [element] else []) ++ chain).flatMap atHost ++
      (startingSubProcesses (program.siblings ((chain.getLast?).getD element).header) reading.catchesRaise).map Visit.enters

/-- Where a raise from `element` may be caught (`catchers`): the catchers of every origin's own level (`originsOf`) and
every Call a raise passes from a called process. -/
def catchersChecked (reading : Reading) (program : Program) (element : Element) : Option (List Visit) :=
  (originsOf program element).bind fun origins =>
    if origins.all fun origin => (localCatchers reading program origin).isSome then
      some (origins.flatMap fun origin =>
        ((localCatchers reading program origin).getD []) ++ (callersOf program origin).map Visit.passes)
    else none

/-- The visits `element`'s completion makes beside its own way (`beyond`), from checked catchers and handlers. -/
def beyondChecked (reading : Reading) (program : Program) (element : Element) : Option (List Visit) :=
  let raised := if reading.raises element then catchersChecked reading program element else some []
  let compensated := if reading.compensates element then
      (handlersChecked reading program element).map (·.map Visit.enters)
    else some []
  let throwers := if handler reading element then program.elements.filter reading.compensates else []
  let continued := if throwers.all fun thrower => (handlersChecked reading program thrower).isSome then
      some (throwers.flatMap fun thrower =>
        let handlers := (handlersChecked reading program thrower).getD []
        if holdsId handlers element then
          handlers.map Visit.enters ++ [Visit.completes thrower]
        else [])
    else none
  let signals := if ((element.event?.bind (·.2.throw?)).any fun thrown => (throwView thrown).signal.isSome) then
      program.elements.flatMap (catching signalled)
    else []
  raised.bind fun raised => compensated.bind fun compensated => continued.map fun continued =>
    raised ++ compensated ++ continued ++ signals

/-- The visits one visit leads to by the walk's rules, `none` where a recursive part fails its closure check: a fired
boundary enters its targets, a completion goes on (`onwardVisits`), makes what it makes beside (`beyondChecked`) and,
ascending, may begin its loop's next instance; an entered element makes its entry visits (`entering`) and, unless the
walk stops there, completes. -/
def walkNext (reading : Reading) (program : Program) (walk : Walk) : Visit → Option (List Visit)
  | .fires boundary => some ((flowTargets program boundary.outgoing).map Visit.enters)
  | .passes _ => some []
  | .completes element => (beyondChecked reading program element).map fun beside =>
      onwardVisits reading program walk element ++ beside ++
        if walk.ascends && reading.nextInstance element then [Visit.enters element] else []
  | .enters element =>
    if walk.stop element && !runsThrough reading element then some (entering reading program element)
    else (beyondChecked reading program element).map fun beside =>
      entering reading program element ++ onwardVisits reading program walk element ++ beside

/-- Whether a visit writes a name, which arms every Conditional of the program in its closure: a boundary's catch writes,
an element's run (`contribution`), and an entered element only when the walk does not stop there. -/
def writesIn (reading : Reading) (program : Program) (walk : Walk) : Visit → Bool
  | .fires boundary => !(reading.fires boundary).isEmpty
  | .passes element => runWrites reading program element
  | .completes element => runWrites reading program element
  | .enters element => !(walk.stop element && !runsThrough reading element) && runWrites reading program element
where
  runWrites (reading : Reading) (program : Program) (element : Element) : Bool :=
    let written := (contribution reading program element).footprint.writes
    !written.names.isEmpty || written.all

/-- Whether `visits`, a search's answer for the walk from `begun`, is closed under the walk's rules: it holds `begun` and
everything a member leads to (`walkNext`), each by its identifier (`visitKey`), every member is the program's own
(`canonicalVisit`), and once a member writes, every Conditional catch, boundary and Event Sub-Process start of the program. -/
def walkChecked (reading : Reading) (program : Program) (walk : Walk) (begun visits : List Visit) : Bool :=
  let member (visit : Visit) : Bool := visits.any (visitKey · == visitKey visit)
  begun.all member &&
    visits.all (fun visit => ((canonicalVisit program visit).bind (walkNext reading program walk)).any (·.all member)) &&
    (!(visits.any fun visit => (canonicalVisit program visit).any (writesIn reading program walk)) ||
      (conditionalCatches program).all member)

/-- The closure walk from `begun`, its answer checked (`walkChecked`): a closure whose `checked` is false is one the
search may have cut short, which admission's order checks refuse. -/
def checkedWalk (reading : Reading) (program : Program) (walk : Walk) (begun : List Visit) : Closure :=
  let found := closureWalk reading program walk begun
  { found with checked := walkChecked reading program walk begun found.visits }

end Kernel.Admission.Flow
