module

public import Kernel.Admission.Flow.Closure

/-! # The walk checker: a closure walk's answer is accepted only once it is closed under the walk's rules

`closureWalk` is an untrusted search: its fuel, and the fuel of the searches it calls (`ancestors`, `declaredIn`,
`catchers`), answer what was found when it runs out. `walkChecked` accepts the visits the search took only when they
hold every visit the walk began with and every visit one of them leads to by the rules of `Kernel.Laws.Flow.Walked`,
each looked up by its identifier and the called instances it lies in (`Taken`), so a search cut short fails the check and admission refuses
(`Kernel.Laws.Admission.Flow.Check` proves the check sound by induction on `Walked`, with no fuel or termination argument).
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
  | .released element => (program.element? element.header.id).map Visit.released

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
    let scope := chain.find? fun scope => !((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome
    (declaredChecked program (handlerLevel program thrower chain)).map (·.filter fun element =>
      handler reading element && handedTo program (scope.map (·.header.id)) element)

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

/-- What `element`'s completion makes beside its own way besides the catchers of a raise (`beyond.besides`), from checked
handlers. -/
def besidesChecked (reading : Reading) (program : Program) (element : Element) : Option (List Visit) :=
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
  compensated.bind fun compensated => continued.map fun continued =>
    compensated ++ continued ++ signalsCaught program element

/-- Where a raise from `element`, lying in the called instances `chain` names, may be caught (`catchersAlong`), from
checked catchers: its own level's, then the innermost instance's Call, passed, and that Call's along the rest. -/
def catchersAlongChecked (reading : Reading) (program : Program) (element : Element) :
    List ElementId → Option (List Taken)
  | [] => (catchersChecked reading program element).map (·.map (·, []))
  | id :: rest => (localCatchers reading program element).bind fun own =>
    let inner := own.map (·, id :: rest)
    match program.element? id with
    | some call => (catchersAlongChecked reading program call rest).map fun outer =>
        inner ++ (Visit.passes call, rest) :: outer
    | none => some inner

/-- The visits `element`'s completion makes beside its own way from a visit lying in the called instances `chain` names
(`beyondAlong`), from checked catchers and handlers. -/
def beyondAlongChecked (reading : Reading) (program : Program) (element : Element) (chain : List ElementId) :
    Option (List Taken) :=
  let raised := if reading.raises element then catchersAlongChecked reading program element chain else some []
  raised.bind fun raised => (besidesChecked reading program element).map fun others => raised ++ others.map (·, [])

/-- The visits one visit, lying in the called instances `chain` names, leads to by the walk's rules, `none` where a
recursive part fails its closure check: a fired boundary enters its targets, a completion goes on (`onwardAlong`), makes
what it makes beside (`beyondAlongChecked`) and, ascending, may begin its loop's next instance; an entered element makes
its entry visits (`entering`), a Call's into the called instance it starts (`calledEntry`), and, unless the walk stops
there, completes. -/
def walkNext (reading : Reading) (program : Program) (walk : Walk) (chain : List ElementId) :
    Visit → Option (List Taken)
  | .fires boundary => some (firedAlong program boundary chain)
  | .passes _ => some []
  | .released element => some [(Visit.enters element, chain)]
  | .completes element => (beyondAlongChecked reading program element chain).map fun beside =>
      onwardAlong reading program walk element chain ++ beside ++
        if walk.ascends && reading.nextInstance element then [(Visit.enters element, chain)] else []
  | .enters element =>
    let entry := (entering reading program element).map (·, chain) ++
      (calledEntry program element).map (·, calledChain element.header.id chain)
    if walk.stop element && !runsThrough reading element then some entry
    else (beyondAlongChecked reading program element chain).map fun beside =>
      entry ++ onwardAlong reading program walk element chain ++ beside

/-- The element an entry visit begins, `none` for any other visit. -/
def entered : Visit → Option ElementId
  | .enters element => some element.header.id
  | .completes _ => none
  | .fires _ => none
  | .passes _ => none
  | .released _ => none

/-- The names a visit writes, which arm every Conditional of the program in its closure and release what waits on them
(`releasedBy`): a boundary's catch writes, an element's run (`contribution`), and an entered element only when the walk
does not stop there. -/
def writesIn (reading : Reading) (program : Program) (walk : Walk) : Visit → NameSet
  | .fires boundary => { names := reading.fires boundary }
  | .passes element => (contribution reading program element).footprint.writes
  | .completes element => (contribution reading program element).footprint.writes
  | .enters element =>
    if walk.stop element && !runsThrough reading element then {} else (contribution reading program element).footprint.writes
  | .released _ => {}

/-- Whether `taken`, a search's answer for the walk from `begun`, is closed under the walk's rules: it holds `begun`
outside every called instance and everything a member leads to (`walkNext`), each by its identifier (`visitKey`) and
its chain, every member is the program's own (`canonicalVisit`), every release a member's writes may make (`releasedBy`)
of what may be held beside the unit or another member enters, and once a member writes, every Conditional catch,
boundary and Event Sub-Process start of the program, the last two outside every called instance. -/
def walkChecked (reading : Reading) (program : Program) (walk : Walk) (begun : List Visit) (taken : List Taken) : Bool :=
  let member (visit : Taken) : Bool := taken.any fun found => visitKey found.1 == visitKey visit.1 && found.2 == visit.2
  let mayWait (element : Element) : Bool :=
    walk.mayWait element || taken.any fun found => entered found.1 == some element.header.id
  let written (visit : Taken) : NameSet := ((canonicalVisit program visit.1).map (writesIn reading program walk)).getD {}
  begun.all (fun visit => member (visit, [])) &&
    taken.all (fun visit => ((canonicalVisit program visit.1).bind (walkNext reading program walk visit.2)).any
      (·.all member)) &&
    taken.all (fun visit => (releasedBy program (written visit) mayWait).all fun release => member (release, [])) &&
    (!(taken.any fun visit => !(written visit).names.isEmpty || (written visit).all) ||
      (conditionalCatches program).all fun visit => member (visit, []))

/-- The closure walk from `begun`, its answer checked (`walkChecked`): a closure whose `checked` is false is one the
search may have cut short, which admission's order checks refuse. Its `exposed` are the elements its checked answer
begins outside every called instance a Call of the walk started (`Kernel.Laws.Flow.Shared`), its `uses` what the elements
it ran and the names it wrote act on (`usesOf`). -/
def checkedWalk (reading : Reading) (program : Program) (walk : Walk) (begun : List Visit) : Closure :=
  let found := closureWalk reading program walk begun
  { found with checked := walkChecked reading program walk begun found.taken
               uses := usesOf reading program found.completed found.footprint.writes
               exposed := found.taken.filterMap fun visit => if visit.2.isEmpty then entered visit.1 else none }

end Kernel.Admission.Flow
