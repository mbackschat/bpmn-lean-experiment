module

public import Kernel.Hooks

/-! # Propagation: the catchers a level of the search offers

What `Kernel.Feature.Propagation`'s search for a catcher offers at each of its levels, and the refusals that rest on
where a raise runs: the catcher with the lowest precedence among a level's candidates (`best?`); the boundaries on an
element; the Event Sub-Processes of a scope occurrence, which a raise passes when it originates inside them
(`handlerCandidates`) and which a search reaching the scope occurrence holding a compensated subject's record offers
whole unless an interrupting one runs there (`jumpCandidates`); and what a compensation handler's context offers of its
completed subject (`contextCatcher`). Everything here reads the program and the state and changes nothing; where the
search decides and what a catch does is the search's.
-/

public section

namespace Kernel.Feature.Propagation

/-- The catcher with the lowest precedence among `candidates`, the first in document order on a tie, with what it
writes. -/
def best? {α : Type} (ctx : Ctx) (raised : Raised) (trigger : α → Trigger) (candidates : List α) :
    Option (α × List (String × Value)) :=
  (candidates.foldl (fun chosen candidate =>
    match ctx.catches raised (trigger candidate), chosen with
    | none, _ => chosen
    | some caught, none => some (caught, candidate)
    | some caught, some (best, _) => if caught.rank < best.rank then some (caught, candidate) else chosen) none).map
    fun (caught, candidate) => (candidate, caught.writes)

/-- The candidates a raise may take where `decidedAt` holds of the scope occurrence its catch was decided in: every
one, or for an Error exit's re-raise only the element its throw decided, and only where `decidedAt` accepts the scope
occurrence it decided it in (`Origin.decided`), so the re-raise reaches that catch whatever its compensation changed on
the way: an Event Sub-Process's start or a boundary that the compensation's state would now offer or withhold is no
longer a choice, and the same element declared at another scope occurrence is none either. A level passes its own scope
occurrence; the host's boundaries, the scope occurrence the host owns (`State.exitOwner?`). -/
def decidedOnly {α : Type} (origin : Origin) (decidedAt : ScopeOccurrenceId → Bool) (element : α → ElementId)
    (candidates : List α) : List α :=
  match origin.decided with
  | none => candidates
  | some decided =>
    if decidedAt decided.scope then candidates.filter fun candidate => element candidate == decided.element
    else []

def boundariesOf (ctx : Ctx) (element : ElementId) : List Boundary :=
  (((ctx.program.element? element).bind (·.envelope?)).map (·.boundaries)).getD []

/-- The Event Sub-Processes among `children`, each with its start and whether it interrupts. -/
def startsOf (ctx : Ctx) (children : List Element) : List (ElementId × Subscription × Bool) :=
  children.filterMap fun child =>
    child.scope?.bind fun (header, payload) => (ctx.eventStart payload).map fun (start, interrupting) =>
      (header.id, start, interrupting)

/-- The Event Sub-Processes declared directly in `occurrence`, the process included, each with its start and whether it
interrupts; a called root's are its called process's (`State.childrenOf`). -/
def eventSubProcesses (ctx : Ctx) (state : State) (occurrence : ScopeOccurrence) : List (ElementId × Subscription × Bool) :=
  startsOf ctx (state.childrenOf ctx.program occurrence.id)

/-- Whether `inner` is `outer` or declared inside it at any depth of the model; `fuel` bounds the walk by the number of
elements. -/
def within (ctx : Ctx) (outer : ElementId) : Nat → ElementId → Bool
  | 0, _ => false
  | fuel + 1, inner => inner == outer || ((ctx.program.element? inner).bind (·.header.parent)).any (within ctx outer fuel)

/-- The scope occurrence held directly in `visited` that the chain from `current` outward passes through, if any;
`fuel` bounds the walk by the number of scope occurrences. -/
def heldOnChain (state : State) (visited : ScopeOccurrenceId) : Nat → ScopeOccurrenceId → Option ScopeOccurrence
  | 0, _ => none
  | fuel + 1, current =>
    (state.scopeOf? current).bind fun occurrence =>
      if occurrence.parent == some visited then some occurrence
      else occurrence.parent.bind (heldOnChain state visited fuel)

/-- Whether `occurrence` only wraps `held`, the scope occurrence directly inside it on the raise's chain, of its own
element: a Multi-Instance body's scope occurrence around an instance's, an instance's around the Sub-Process instance's,
or a compensation handler's context around the handler Sub-Process's. Its element's Event Sub-Processes belong to the
innermost one, the Sub-Process instance, whose `Scopes.enter` armed them and where the search offered them, or passed
the one the raise runs in, already: BPMN 2.0.2 §10.3.5 gives each Sub-Process instance its Event Sub-Processes, and CIB's
finders visit each flow scope once, the Multi-Instance body `#multiInstanceBody` declaring none (#158). A called root
wraps nothing: its Event Sub-Processes are its called process's, and a recursive Call's root holds a root of the same
Call. -/
def wrapsOwnScope (state : State) (occurrence : ScopeOccurrence) (held : Option ScopeOccurrence) : Bool :=
  held.any (·.element == occurrence.element) && !state.calledRoot occurrence.id

/-- The Event Sub-Processes of `occurrence` that may catch a raise from `origin` (PC-ERROR-02), under every profile. One
the raise originates inside, however deep, is no candidate, so a rethrow passes the handler that runs it, or that an
interrupting handler's completion is disposing of, to the host's boundaries and outward (BPMN 2.0.2 §13.5.4: "control
passes to the boundary Event"; §10.5.6; CIB-INT-0022): an Event Sub-Process is one scope, with no depth inside it. While
an interrupting one runs, `occurrence` offers none at all: its parent is Failing or Terminating, and "new Event Handlers
MUST NOT be started" (§13.5.4), so a sibling that would catch is passed too (CIB-DEV-0003). The raise then goes on to
the host's boundaries, which the project reads as no new Event Handler of the interrupted parent but the propagation of
§10.5.1, the raising handler having ended. CIB catches with the running handler again from deeper inside it
(CIB-DEV-0015) and starts the sibling; no profile selects either. A scope occurrence that only wraps one of its own
element offers none (`wrapsOwnScope`). Where nothing inside `occurrence` is held on the raise's chain, the raise's
origin element counts as held there: a raise from an occurrence standing directly in `occurrence` comes from inside that
element, so an Event Sub-Process re-raising the Error its emptied interior threw (R-22, `State.exitOrigin`) passes
itself as the throw from inside it did. No other origin names an Event Sub-Process, so no other raise's candidates
change (`Laws.Propagation.handlerCandidates_ordinary`). -/
def handlerCandidates (ctx : Ctx) (origin : Origin) (state : State) (occurrence : ScopeOccurrence) :
    List (ElementId × Subscription × Bool) :=
  let held := heldOnChain state occurrence.id (state.scopeMap.size + 1) origin.scope
  if wrapsOwnScope state occurrence held then [] else
  let handlers := eventSubProcesses ctx state occurrence
  let running := match held with
    | some held => held.element
    | none => some origin.element
  match running.bind fun running => handlers.find? (·.1 == running) with
  | none => handlers
  | some (element, _, interrupting) => if interrupting then [] else handlers.filter (·.1 != element)

/-- What a compensation handler's context offers a raise under `propagatesFromHandler` (#159), as the Event
Sub-Processes and the boundaries of `record`'s completed subject, whose place the context stands for: the subject's
catchers only when the subject encloses `raising`, the handler the raise runs in, in the model, as CIB's search walks
the handler's model flow scopes (`tree/ActivityExecutionHierarchyWalker.java:44-73`); its Event Sub-Processes but one
holding that handler, unless the record is a Multi-Instance body's, and its boundaries, unless it is a Multi-Instance
instance's, whose boundaries belong to the body (`BpmnParse.java:3290-3295`). An instance's record is retained in a
scope occurrence of its own subject, the body's or its group's context. -/
def contextCandidates (ctx : Ctx) (state : State) (record : Compensable) (raising : Option ElementId) :
    List (ElementId × Subscription × Bool) × List Boundary :=
  let fuel := ctx.program.elements.length + 1
  let encloses := raising.any (within ctx record.subject fuel)
  let looping := ((ctx.program.element? record.subject).bind (·.envelope?)).any (·.multiInstance.isSome)
  let perInstance := (state.scopeOf? record.scope).any (·.element == some record.subject)
  (if encloses && (!looping || perInstance) then
      (startsOf ctx (ctx.program.children (some record.subject))).filter fun (element, _, _) =>
        !raising.any (within ctx element fuel)
    else [],
    if encloses && (!looping || !perInstance) then boundariesOf ctx record.subject else [])

/-- The catcher a compensation handler's context offers (`contextCandidates`) that fires. BPMN 2.0.2 defines no catch
by a Compensating Activity's own handlers (§13.3.2 allows new non-interrupting handlers only while it is Active), so
these are refused, dynamic-only, as they rest on what a running handler raises: an Event Sub-Process that catches, which
would start into a completed subject, and a boundary that interrupts, or catches a Cancel, which interrupts whatever the
boundary declares (`leaveOccurrence`), both of which CIB fails or strands (CIB-LIM-0095); and a boundary whose flows
would leave into a scope occurrence that does not declare the subject, or into a compensation context, a group's, which
its run leaves with whatever stands in it once its children are done (`Compensation.advance`), where CIB rolls the
raise back (CIB-LIM-0095). What is left is a non-interrupting boundary, which the search fires (`contextFires`), with
its catch variables, which CIB sets on the boundary's flow scope, the scope occurrence holding the record (CIB-EXT-0028,
`EscalationHandler.java:80-97`): the placement check comes first, so no write lands in a context. -/
def contextCatcher (ctx : Ctx) (raised : Raised) (state : State) (record : Compensable) (raising : Option ElementId) :
    Except Failure (Option (Boundary × List (String × Value))) :=
  let candidates := contextCandidates ctx state record raising
  if (best? ctx raised (·.2.1.trigger) candidates.1).isSome then
    .error (.unsupported "compensation-context-event-subprocess") -- dynamic-only(interpretation CIB-LIM-0095): what a running handler raises
  else match best? ctx raised (·.subscription.trigger) candidates.2 with
    | none => .ok none
    | some (boundary, writes) =>
      if boundary.interrupting || raised.isCancel then
        .error (.unsupported "compensation-context-interrupting-boundary") -- dynamic-only(interpretation CIB-LIM-0095): what a running handler raises
      else if !(state.stands record.scope && ctx.scopeRole state record.scope != .compensationHandler &&
          (state.childrenOf ctx.program record.scope).any (·.header.id == record.subject)) then
        .error (.unsupported "compensation-context-boundary-unplaced") -- dynamic-only(interpretation CIB-LIM-0095): where the record was retained
      else .ok (some (boundary, writes))

/-- The Event Sub-Processes of `occurrence`, the scope occurrence holding a compensated subject's record, that a search
reaching it from the handler's context offers: all of them, since the chain it came along is not the handler's, and
CIB passes only the thrower's own model flow scope (`EscalationEventDefinitionFinder.java:58-61`); none while an
interrupting one of them runs there, as `handlerCandidates` offers none beside a running interrupting handler: the
parent is Terminating and starts no new Event Handler (BPMN 2.0.2 §13.5.4), where CIB starts one (CIB-DEV-0003,
retained `escalation-interrupted-scope-handler-raises`). -/
def jumpCandidates (ctx : Ctx) (state : State) (occurrence : ScopeOccurrence) :
    List (ElementId × Subscription × Bool) :=
  let handlers := eventSubProcesses ctx state occurrence
  -- Linear in the scope occurrences, once per interrupting handler: priced debt in docs/PLAN.md#k0-landing-ledger.
  let interrupted := handlers.any fun (element, _, interrupting) =>
    interrupting && state.scopes.any fun entry => entry.parent == some occurrence.id && entry.element == some element
  if interrupted then [] else handlers

/-- The Event Sub-Processes an ordinary scope occurrence offers: `jumpCandidates` when the search reached it from a
compensation handler's context (`jumped`), else `handlerCandidates`. -/
def levelCandidates (ctx : Ctx) (origin : Origin) (state : State) (occurrence : ScopeOccurrence) :
    Option (Option ElementId) → List (ElementId × Subscription × Bool)
  | none => handlerCandidates ctx origin state occurrence
  | some _ => jumpCandidates ctx state occurrence

end Kernel.Feature.Propagation
