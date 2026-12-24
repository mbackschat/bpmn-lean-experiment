module

public import Kernel.Admission.Flow.Closure

/-! # The walk checker: a closure walk's answer is accepted only once it is closed under the walk's rules

`closureWalk` is an untrusted search: its fuel, and the fuel of the searches it calls (`ancestors`, `declaredIn`,
`catchers`), answer what was found when it runs out. `walkChecked` accepts the visits the search took only when they
hold every visit the walk began with and every visit one of them leads to by the rules of `Kernel.Laws.Flow.Walked`,
each looked up by its identifier and the called instance it lies in (`Taken`), so a search cut short fails the check and
admission refuses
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

/-- The handlers a raise leaving the Scopes of `chain` may begin by compensating them (R-22): every handler declared
under one of them whose records may reach it (`handedTo`), read from closed declared sets. -/
def exitHandlers (reading : Reading) (program : Program) (chain : List Element) : Option (List Element) :=
  chain.foldr (fun scope found => found.bind fun found =>
    (declaredChecked program (program.children (some scope.header.id))).map fun declared =>
      declared.filter (fun element => handler reading element && handedTo program (some scope.header.id) element) ++ found)
    (some [])

/-- The handlers a Compensation throw or Cancel End of `thrower` may begin: every handler declared under the nearest Scope
enclosing it that is no Event Sub-Process, or under its process level, whose records may reach it or an Event Sub-Process
passed on the way out to it (`handedTo`; `Laws.Flow.TakenFrom`), and, where its raise may compensate the Scopes it leaves
(`Reading.exitCompensates`), those of every enclosing Scope (`exitHandlers`), read from a closed chain and closed declared
sets. -/
def handlersChecked (reading : Reading) (program : Program) (thrower : Element) : Option (List Element) :=
  (chainOf program thrower).bind fun chain =>
    let scope := chain.find? fun scope => !((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome
    let passed := chain.takeWhile fun scope => ((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome
    (declaredChecked program (handlerLevel program thrower chain)).bind fun declared =>
      let own := declared.filter fun element => handler reading element &&
        (handedTo program (scope.map (·.header.id)) element || passed.any fun around => handedTo program (some around.header.id) element)
      if reading.exitCompensates thrower then (exitHandlers reading program chain).map (own ++ ·) else some own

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

/-- Each Compensation throw and Cancel End of the program with the handlers it may begin, `Reading.begins`. One whose handlers
`handlersChecked` does not settle has no entry, and the checker refuses a walk that asks for it. -/
def handlersBegun (reading : Reading) (program : Program) : List (ElementId × List ElementId) :=
  (program.elements.filter reading.compensates).filterMap fun thrower =>
    (handlersChecked reading program thrower).map fun handlers => (thrower.header.id, handlers.map (·.header.id))

/-- What `element`'s completion makes besides the catchers of a raise (`beyond.besides`), from the settled handlers
`Reading.begins` lists. -/
def besidesChecked (reading : Reading) (program : Program) (element : Element) : Option (List Visit) :=
  let compensated := if reading.compensates element then
      (tabled reading element.header.id).map fun handlers => (handlers.filterMap program.element?).map Visit.enters
    else some []
  let continued := if handler reading element then
      if (program.elements.filter reading.compensates).all fun thrower => (tabled reading thrower.header.id).isSome then
        some (fellows reading program element)
      else none
    else some []
  compensated.bind fun compensated => continued.map fun continued =>
    compensated ++ continued ++ signalsCaught program element

/-- What `element`'s completion leads to, lying in the called instance `top` started: its own way on (`onwardAlong`), its raise
and what it makes beside (`besidesChecked`). -/
def completionSteps (reading : Reading) (program : Program) (walk : Walk) (entries : List Entry) (top : Option ElementId)
    (element : Element) : Option (List Task) :=
  (besidesChecked reading program element).map fun others =>
    onwardAlong reading program walk entries element top ++
      ((if reading.raises element then [.raise (element, top)] else []) ++ visiting others none)

/-- What one visit, lying in the called instance `top` started, leads to by the walk's rules, `none` where a recursive part
fails its closure check: a fired boundary enters its targets; a completion goes on and makes what it makes beside
(`completionSteps`) and, ascending, may begin its loop's next instance; an entered element makes its entry visits
(`entering`), a Call enters the called instance it starts and, unless the walk stops there, completes. -/
def visitSteps (reading : Reading) (program : Program) (walk : Walk) (entries : List Entry) (top : Option ElementId) :
    Visit → Option (List Task)
  | .fires boundary => some (visiting (firedVisits program boundary) top)
  | .passes _ => some []
  | .released element => some (visiting [.enters element] top)
  | .completes element => (completionSteps reading program walk entries top element).map fun after =>
      after ++ if walk.ascends && reading.nextInstance element then visiting [.enters element] top else []
  | .enters element =>
    let entry := visiting (entering reading program element) top ++
      if (calledEntry program element).isEmpty then [] else [.entry (element.header.id, top)]
    if stopsAt reading walk element then some entry
    else (completionSteps reading program walk entries top element).map (entry ++ ·)

/-- What a Call's entry leads to: what its called instance begins, inside it, and outside every instance too where a chain
of Calls around it may already hold the Call (`recurs`). -/
def entrySteps (program : Program) (entries : List Entry) (entry : Entry) : Option (List Task) :=
  (program.element? entry.1).map fun call =>
    visiting (calledEntry program call) (some entry.1) ++
      if recurs entries entry then visiting (calledEntry program call) none else []

/-- What a raise leads to: the catchers of its element's own process level, and each Call it passes, from which it goes
on. -/
def raiseSteps (reading : Reading) (program : Program) (entries : List Entry) (raise : Raise) : Option (List Task) :=
  (program.element? raise.1.header.id).bind fun element => (localCatchers reading program element).map fun own =>
    visiting own raise.2 ++ passed (passing program entries (element, raise.2))

/-- The element an entry visit begins, `none` for any other visit. -/
def entered : Visit → Option ElementId
  | .enters element => some element.header.id
  | .completes _ => none
  | .fires _ => none
  | .passes _ => none
  | .released _ => none

/-- The element a removal takes from a visit: one it begins, or the Activity or Scope it completes, which stood until then
and which a Scope's idle check may complete with nothing begun in it since; `none` for any other visit. -/
def exposes : Visit → Option ElementId
  | .enters element => some element.header.id
  | .completes element => if element.envelope?.isSome then some element.header.id else none
  | .fires _ => none
  | .passes _ => none
  | .released _ => none

/-- The names a visit writes, which arm every Conditional of the program in its closure and release what waits on them
(`releasedBy`): a boundary's catch writes, an element's run (`running`), and an entered element only when the walk
does not stop there. -/
def writesIn (reading : Reading) (program : Program) (walk : Walk) : Visit → NameSet
  | .fires boundary => { names := reading.fires boundary }
  | .passes element => (running reading program element).footprint.writes
  | .completes element => (running reading program element).footprint.writes
  | .enters element =>
    if stopsAt reading walk element then {} else (running reading program element).footprint.writes
  | .released _ => {}

/-- Whether `found` took `task`, by its visit's, Call's or element's identifier and its called instance. -/
def took (found : Closure) : Task → Bool
  | .visit taken => found.taken.any fun other => visitKey other.1 == visitKey taken.1 && other.2 == taken.2
  | .entry entry => found.entries.contains entry
  | .raise raise => found.raises.any fun other => other.1.header.id == raise.1.header.id && other.2 == raise.2

/-- Whether `found`, a search's answer for the walk from `begun`, is closed under the walk's rules: it holds `begun` outside
every called instance and everything a visit, an entry or a raise of it leads to (`visitSteps`, `entrySteps`, `raiseSteps`),
each by its identifier and its called instance (`took`), every visit is the program's own (`canonicalVisit`), every release a
visit's writes may make (`releasedBy`) of what may be held beside the unit or another visit enters, and once a visit writes,
every Conditional catch, boundary and Event Sub-Process start of the program, the last two outside every called instance. -/
def walkChecked (reading : Reading) (program : Program) (walk : Walk) (begun : List Visit) (found : Closure) : Bool :=
  let held := holders program
  let mayWait (element : Element) : Bool :=
    walk.mayWait element || found.taken.any fun other => entered other.1 == some element.header.id
  let written (visit : Taken) : NameSet := ((canonicalVisit program visit.1).map (writesIn reading program walk)).getD {}
  (visiting begun none).all (took found) &&
    found.taken.all (fun visit => ((canonicalVisit program visit.1).bind
      (visitSteps reading program walk found.entries visit.2)).any (·.all (took found))) &&
    found.entries.all (fun entry => (entrySteps program found.entries entry).any (·.all (took found))) &&
    found.raises.all (fun raise => (raiseSteps reading program found.entries raise).any (·.all (took found))) &&
    found.taken.all (fun visit => (visiting (releasedBy program held (written visit) mayWait) none).all (took found)) &&
    (!(found.taken.any fun visit => !(written visit).names.isEmpty || (written visit).all) ||
      (visiting (conditionalCatches program) none).all (took found))

/-- How many tasks the visits of `found` lead to (`visitSteps`): the search queues each of them, and `walkChecked` looks it up. -/
def tasksLed (reading : Reading) (program : Program) (walk : Walk) (found : Closure) : Nat :=
  (found.taken.map fun taken => ((visitSteps reading program walk found.entries taken.2 taken.1).getD []).length).sum

/-- The closure walk from `begun`, its answer checked (`walkChecked`): a closure whose `checked` is false is one the
search may have cut short, which admission's order checks refuse. Its `withdraws` add the instances an Error ends that no
chain of the finished entries surely catches (`escaped`); its `exposed` are the elements its checked answer begins or
completes outside every called instance a Call of the walk started (`Kernel.Laws.Flow.Exposes`), its `uses` what the elements
it ran and the names it wrote act on (`usesOf`). -/
def checkedWalk (reading : Reading) (program : Program) (walk : Walk) (begun : List Visit) : Closure :=
  let found := closureWalk reading program walk begun
  let ended := escaped reading program found.entries
    (found.taken.filterMap fun taken => (ranElement reading walk taken.1).map (·, taken.2))
  { found with footprint := found.footprint.union { reads := endedBy reading program ended }
               withdraws := ended ++ found.withdraws
               checked := walkChecked reading program walk begun found
               uses := usesOf reading program found.completed found.footprint.writes
               exposed := found.taken.filterMap fun visit => if visit.2.isNone then exposes visit.1 else none }

end Kernel.Admission.Flow
