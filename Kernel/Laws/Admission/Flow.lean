module

public import Kernel.Admission.Flow.Check
public import Kernel.Laws.Flow.Walk
public import Kernel.Laws.IL
import all Kernel.Admission.Flow
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Check
-- guard-exception(10): guard 5 lets only this module open the bodies of `Admission.Flow`, `Flow.Closure` and `Flow.Check`; the checker's proofs and the fuel lemmas both read `Flow.Closure`'s, so a split along `Flow.Check` failed on every `Closure` body it reads (`visitKey`, `holdsId`, `callersOf`, `contribution`; 2026-12-08)

/-! # Laws of flow admission: the walk checker is sound for the declarative walk

KD4: admission's closure walk is an untrusted search, and `Kernel.Admission.Flow.walkChecked` accepts its answer only
when it is closed under the walk's rules. `walkChecked_sound` proves that an accepted answer holds every visit
`Kernel.Laws.Flow.Reaches` reaches, by induction on `Reaches`, with no fuel or termination argument: a search cut short
by its fuel fails the check. The recursive rules are read from lists checked closed under one step: a parent chain
(`ancestor_chain`), a declared set (`declaredChecked_sound`) and the Calls a raise passes outward (`catchersChecked_sound`,
the Call-recursion account of `Catcher.outward`). The same closed sets settle a region's removal (`removesChecked_sound`,
the account of `Removes.called`). The order checks read the fuel searches `ancestors`, `declaredIn` and `reaches` bare;
on an admitted program their fuel never cuts them short (`ancestors_admitted`, `declaredIn_admitted`, `reaches_settled`).

The statements assume admission's well-formed IL, as `Laws.Flow.Walk` does: every program element and boundary is the
one its identifier looks up (`Canonical`, unique identifiers, `il.reference`). What the walk reads of other owners'
guarded types enters as `Faithful`, one field per reading the law states as a constructor hypothesis; that the
registry's reading satisfies it is each owner's bridge.
-/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (canonicalVisit chainOf holdsId declaredChecked handlerLevel handlersChecked callersOf callerClosure
  originsOf localCatchers catchersChecked beyondChecked walkNext writesIn walkChecked checkedWalk ancestors declaredIn
  handler callers catching signalled conditional conditionalCatches startingSubProcesses onwardVisits entering
  runsThrough contribution visitKey flowTargets routing continuing regionHolds removesChecked mayRemove Reading)

/-! ## Statement -/

/-- A law visit as the admission walk's visit of the same element or boundary. -/
def ofLaw : Laws.Flow.Visit → Kernel.Admission.Flow.Visit
  | .enters element => .enters element
  | .completes element => .completes element
  | .fires boundary => .fires boundary
  | .passes element => .passes element

/-- The law's reading of an admission walk: it stops, ascends and ascends into exactly where the walk does. -/
def lawWalk (walk : Kernel.Admission.Flow.Walk) : Laws.Flow.Walk where
  stop element := walk.stop element = true
  ascends := walk.ascends
  ascendsInto id := walk.ascendsInto id = true

/-- A visit of one of the program's elements, or of a boundary one of them declares. -/
def Seated (program : Program) : Laws.Flow.Visit → Prop
  | .enters element => element ∈ program.elements
  | .completes element => element ∈ program.elements
  | .passes element => element ∈ program.elements
  | .fires boundary => ∃ host ∈ program.elements, ∃ envelope, host.envelope? = some envelope ∧ boundary ∈ envelope.boundaries

/-- Admission's well-formed IL: every element and boundary of the program is the one its identifier looks up. -/
structure Canonical (program : Program) : Prop where
  element : ∀ element ∈ program.elements, program.element? element.header.id = some element
  boundary : ∀ host ∈ program.elements, ∀ envelope, host.envelope? = some envelope → ∀ boundary ∈ envelope.boundaries,
    ∃ found, program.boundary? boundary.id = some (found, boundary)

/-- What the walk reads beyond the IL (`Reading`) states what the law states of each guarded type: the bridges from
`Kernel.AdmissionRegistry.reading` to `Laws.Flow.Walk`'s constructor hypotheses. -/
structure Faithful (reading : Reading) (program : Program) : Prop where
  raises : ∀ element, Laws.Flow.Raises element → reading.raises element = true
  catchesRaise : ∀ subscription, Laws.Flow.CatchesRaise subscription → reading.catchesRaise subscription = true
  compensates : ∀ element, Laws.Flow.Compensates element → reading.compensates element = true
  compensationStart : ∀ subscription, reading.compensationStart subscription = true ↔ subscription.trigger = .compensation
  mayRunNone : ∀ element, Laws.Flow.MayRunNone element → reading.mayRunNone element = true
  nextInstance : ∀ element, Laws.Flow.NextInstance program element → reading.nextInstance element = true
  writes : ∀ element, reading.writes element = Kernel.writes element
  boundaryWrites : ∀ boundary, reading.fires boundary = catchWrites boundary.subscription

/-! ## Identifiers -/

theorem unique {program : Program} (canonical : Canonical program) {first second : Element}
    (inFirst : first ∈ program.elements) (inSecond : second ∈ program.elements)
    (same : first.header.id = second.header.id) : first = second := by
  have found := canonical.element first inFirst
  rw [same, canonical.element second inSecond] at found
  exact Option.some.inj found.symm

theorem holdsId_mem {program : Program} (canonical : Canonical program) {found : List Element} {element : Element}
    (inside : ∀ member ∈ found, member ∈ program.elements) (member : element ∈ program.elements)
    (holds : holdsId found element = true) : element ∈ found := by
  obtain ⟨other, inFound, same⟩ := List.any_eq_true.mp holds
  rw [← unique canonical (inside other inFound) member (by simpa only [beq_iff_eq] using same)]
  exact inFound

theorem holdsId_of_mem {found : List Element} {element : Element} (member : element ∈ found) :
    holdsId found element = true :=
  List.any_eq_true.mpr ⟨element, member, by simp only [BEq.rfl]⟩

/-- A member of the search's answer with a seated visit's identifier looks up that visit. -/
theorem canonicalVisit_of_key {program : Program} (canonical : Canonical program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {member : Kernel.Admission.Flow.Visit}
    (same : visitKey member = visitKey (ofLaw visit)) : canonicalVisit program member = some (ofLaw visit) := by
  cases visit with
  | enters element =>
    cases member <;> simp only [visitKey, ofLaw, Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | completes element =>
    cases member <;> simp only [visitKey, ofLaw, Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | passes element =>
    cases member <;> simp only [visitKey, ofLaw, Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | fires boundary =>
    obtain ⟨host, inHost, envelope, ⟨has, inside⟩⟩ := seated
    obtain ⟨found, located⟩ := canonical.boundary host inHost envelope has boundary inside
    cases member <;> simp only [visitKey, ofLaw, Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, located, Option.map_some, ofLaw]

/-! ## Enclosing Scopes -/

theorem ancestors_none {program : Program} : ∀ {fuel : Nat}, ancestors program fuel none = []
  | 0 => rfl
  | _ + 1 => rfl

theorem ancestors_eq_cons {program : Program} {fuel : Nat} {parent : Option ElementId} {first : Element}
    {rest : List Element} (made : ancestors program fuel parent = first :: rest) :
    ∃ smaller id, fuel = smaller + 1 ∧ parent = some id ∧ program.element? id = some first ∧
      rest = ancestors program smaller first.header.parent := by
  cases fuel with
  | zero => simp [ancestors] at made
  | succ smaller =>
    cases parent with
    | none => simp [ancestors] at made
    | some id =>
      cases found : program.element? id with
      | none => simp [ancestors, found] at made
      | some element =>
        simp only [ancestors, found, List.cons.injEq] at made
        obtain ⟨same, rest⟩ := made
        subst same
        exact ⟨smaller, id, rfl, rfl, found, rest.symm⟩

/-- Every member of an `ancestors` list is what `Program.element?` finds under its own identifier. -/
theorem ancestors_found {program : Program} :
    ∀ {fuel : Nat} {parent : Option ElementId} {member : Element}, member ∈ ancestors program fuel parent →
      program.element? member.header.id = some member := by
  intro fuel parent member inside
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp inside
  induction before generalizing fuel parent with
  | nil =>
    obtain ⟨_, _, ⟨_, _, found, _⟩⟩ := ancestors_eq_cons split
    exact element?_self found
  | cons first rest ih =>
    obtain ⟨_, _, ⟨_, _, _, tail⟩⟩ := ancestors_eq_cons split
    exact ih (tail ▸ List.mem_append_right _ (List.mem_cons_self ..)) tail.symm

/-- What follows a member of an `ancestors` list is the `ancestors` list of its parent. -/
theorem ancestors_suffix {program : Program} :
    ∀ {before : List Element} {fuel : Nat} {parent : Option ElementId} {member : Element} {after : List Element},
      ancestors program fuel parent = before ++ member :: after →
        ∃ smaller, after = ancestors program smaller member.header.parent := by
  intro before
  induction before with
  | nil =>
    intro _ _ _ _ made
    obtain ⟨smaller, _, ⟨_, _, _, tail⟩⟩ := ancestors_eq_cons made
    exact ⟨smaller, tail⟩
  | cons _ _ rest =>
    intro _ _ _ _ made
    obtain ⟨_, _, ⟨_, _, _, tail⟩⟩ := ancestors_eq_cons made
    exact rest tail.symm

/-- A member of the `ancestors` list of `element`'s parent encloses it. -/
theorem ancestors_within {program : Program} :
    ∀ {fuel : Nat} {element member : Element} {parent : ElementId},
      program.element? element.header.id = some element → element.header.parent = some parent →
        member ∈ ancestors program fuel (some parent) → Laws.Flow.Within program element.header.id member.header.id := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ inside; simp [ancestors] at inside
  | succ smaller ih =>
    intro element member parent found named inside
    cases located : program.element? parent with
    | none => simp [ancestors, located] at inside
    | some next =>
      simp only [ancestors, located, List.mem_cons] at inside
      have step : Laws.Flow.Within program element.header.id next.header.id := by
        rw [element?_header located]
        exact .parent found named
      rcases inside with same | later
      · exact same ▸ step
      · cases above : next.header.parent with
        | none => simp [above, ancestors_none] at later
        | some grand => exact .trans step (ih (element?_self located) above (above ▸ later))

/-- A `Within` step starts at an element the program holds. -/
theorem within_found {program : Program} {inner outer : ElementId} (within : Laws.Flow.Within program inner outer) :
    (program.element? inner).isSome := by
  induction within with
  | parent found _ => simp [found]
  | trans _ _ first _ => exact first

theorem chainOf_eq {program : Program} {element : Element} {chain : List Element}
    (checked : chainOf program element = some chain) :
    chain = ancestors program program.elements.length element.header.parent ∧
      ∀ member ∈ element :: chain, ∀ parent, member.header.parent = some parent →
        (∃ other ∈ chain, other.header.id = parent) ∨ program.element? parent = none := by
  simp only [chainOf] at checked
  split at checked
  · rename_i closed
    simp only [Option.some.injEq] at checked
    subst checked
    refine ⟨rfl, fun member inside parent named => ?_⟩
    have holds := List.all_eq_true.mp closed member inside
    rw [named] at holds
    simpa only [Option.all_some, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] using holds
  · simp at checked

/-- Every member of a closed chain is an element the program holds under its own identifier. -/
theorem chain_found {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {chain : List Element} (checked : chainOf program element = some chain) :
    ∀ member ∈ element :: chain, program.element? member.header.id = some member := by
  intro member inside
  rcases List.mem_cons.mp inside with same | later
  · exact same ▸ canonical.element element seated
  · exact ancestors_found ((chainOf_eq checked).1 ▸ later)

/-- A closed chain holds every element enclosing `element`: a `Within` step from a member leads to a member. -/
theorem ancestor_chain {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {chain : List Element} (checked : chainOf program element = some chain)
    {ancestor : Element} (encloses : Laws.Flow.Ancestor program element ancestor) : ancestor ∈ chain := by
  have closed := (chainOf_eq checked).2
  have found := chain_found canonical seated checked
  have step : ∀ {inner outer : ElementId}, Laws.Flow.Within program inner outer →
      (∃ member ∈ element :: chain, member.header.id = inner) → (program.element? outer).isSome →
        ∃ other ∈ chain, other.header.id = outer := by
    intro inner outer within
    induction within with
    | @parent inner outer stepped located named =>
      intro ⟨member, inside, same⟩ held
      have looked : program.element? inner = some member := same ▸ found member inside
      have equal : stepped = member := Option.some.inj (located.symm.trans looked)
      rcases closed member inside outer (equal ▸ named) with ok | missing
      · exact ok
      · simp only [missing, Option.isSome_none, Bool.false_eq_true] at held
    | trans _ second first rest =>
      intro start held
      obtain ⟨other, inside, same⟩ := first start (within_found second)
      exact rest ⟨other, List.mem_cons_of_mem _ inside, same⟩ held
  obtain ⟨within, located⟩ := encloses
  obtain ⟨other, inside, same⟩ := step within ⟨element, List.mem_cons_self, rfl⟩
    (by simp only [located, Option.isSome_some])
  have looked := found other (List.mem_cons_of_mem _ inside)
  rw [same, located] at looked
  cases Option.some.inj looked
  exact inside

/-- Every member of a closed chain encloses `element`. -/
theorem chain_ancestor {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {chain : List Element} (checked : chainOf program element = some chain)
    {member : Element} (inside : member ∈ chain) : Laws.Flow.Ancestor program element member := by
  have made := (chainOf_eq checked).1
  refine ⟨?_, ancestors_found (made ▸ inside)⟩
  cases named : element.header.parent with
  | none => rw [made, named, ancestors_none] at inside; cases inside
  | some parent =>
    rw [made, named] at inside
    exact ancestors_within (canonical.element element seated) named inside

/-- The process-level element `element` lies in is the last of its closed chain, or `element` itself. -/
theorem top_last {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {chain : List Element} (checked : chainOf program element = some chain)
    {top : Element} (isTop : Laws.Flow.Top program element top) : (chain.getLast?).getD element = top := by
  have made := (chainOf_eq checked).1
  rcases isTop with ⟨parentless, same⟩ | ⟨encloses, parentless⟩
  · rw [made, parentless, ancestors_none, same]
    rfl
  · obtain ⟨before, after, split⟩ := List.mem_iff_append.mp (ancestor_chain canonical seated checked encloses)
    obtain ⟨_, rest⟩ := ancestors_suffix (made.symm.trans split)
    rw [split, rest, parentless, ancestors_none, List.getLast?_append]
    rfl

/-! ## Readings of the IL -/

theorem eventSubProcess_iff {element : Element} :
    Laws.Flow.EventSubProcess element ↔ ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome = true := by
  constructor
  · rintro ⟨_, header, payload, ⟨has, start⟩⟩
    simp only [has, Option.bind_some, start, Option.isSome_some]
  · intro holds
    obtain ⟨subscription, found⟩ := Option.isSome_iff_exists.mp holds
    obtain ⟨⟨header, payload⟩, has, start⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨subscription, header, payload, ⟨has, start⟩⟩

theorem handler_of {reading : Reading} {program : Program} (faithful : Faithful reading program) {element : Element}
    (holds : Laws.Flow.Handler element) : handler reading element = true := by
  unfold Kernel.Admission.Flow.handler
  rcases holds with activity | ⟨subscription, ⟨header, payload, has, start⟩, compensation⟩
  · simp only [activity, Bool.true_or]
  · simp only [has, Option.bind_some, start, Option.any_some, (faithful.compensationStart subscription).mpr compensation,
      Bool.or_true]

theorem handler_sound {reading : Reading} {program : Program} (faithful : Faithful reading program) {element : Element}
    (holds : handler reading element = true) : Laws.Flow.Handler element := by
  unfold Kernel.Admission.Flow.handler at holds
  simp only [Bool.or_eq_true] at holds
  rcases holds with activity | started
  · exact .inl activity
  · obtain ⟨subscription, found, takes⟩ := (Option.any_eq_true _ _).mp started
    obtain ⟨⟨header, payload⟩, has, start⟩ := Option.bind_eq_some_iff.mp found
    exact .inr ⟨subscription, ⟨header, payload, has, start⟩, (faithful.compensationStart subscription).mp takes⟩

theorem runsThrough_of {reading : Reading} {program : Program} (faithful : Faithful reading program) {element : Element}
    (holds : Laws.Flow.RunsThrough element) : runsThrough reading element = true := by
  unfold Kernel.Admission.Flow.runsThrough
  rcases holds with empty | ⟨header, payload, subscription, ⟨has, caught, picked⟩⟩
  · simp only [faithful.mayRunNone element empty, Bool.true_or]
  · have picked : subscription.trigger.condition?.isSome = true := picked
    simp only [has, Option.bind_some, caught, Option.any_some, Kernel.Admission.Flow.conditional, picked, Bool.or_true]

/-- Where the law's walk does not stop at `element`, admission's does not either. -/
theorem stop_false {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {element : Element} (going : ¬ Laws.Flow.Stops (lawWalk walk) element) :
    (walk.stop element && !runsThrough reading element) = false := by
  cases stopping : walk.stop element
  · rfl
  · cases through : runsThrough reading element
    · exact absurd ⟨stopping, fun runs => by rw [runsThrough_of faithful runs] at through; cases through⟩ going
    · rfl

theorem startingSubProcesses_mem {level : List Element} {starts : Subscription → Bool} {start : Element}
    {subscription : Subscription} (member : start ∈ level) (starting : Laws.Flow.EventSubProcessStart start subscription)
    (takes : starts subscription = true) : start ∈ startingSubProcesses level starts := by
  obtain ⟨header, payload, has, begins⟩ := starting
  unfold Kernel.Admission.Flow.startingSubProcesses
  exact List.mem_filter.mpr ⟨member, by simp only [has, Option.bind_some, begins, Option.any_some, takes]⟩

theorem targets_mem {program : Program} {flows : List FlowId} {flow : FlowId} {target : Element} (member : flow ∈ flows)
    (targets : Laws.Flow.Targets program flow target) : target ∈ flowTargets program flows := by
  obtain ⟨id, leads, found⟩ := targets
  unfold Kernel.Admission.Flow.flowTargets
  exact List.mem_filterMap.mpr ⟨flow, member, by simp only [leads, Option.bind_some, found]⟩

theorem continuing_mem {program : Program} {element target : Element}
    (continues : Laws.Flow.Continuing program element target) : target ∈ continuing program element := by
  obtain ⟨flow, onward, targets⟩ := continues
  exact targets_mem (mem_onward_iff.mpr onward) targets

theorem continuing_nil {program : Program} {element : Element}
    (nowhere : ∀ target, ¬ Laws.Flow.Continuing program element target) : continuing program element = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun target member => nowhere target ?_
  unfold Kernel.Admission.Flow.continuing Kernel.Admission.Flow.flowTargets at member
  obtain ⟨flow, onward, found⟩ := List.mem_filterMap.mp member
  obtain ⟨id, leads, located⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨flow, mem_onward_iff.mp onward, id, leads, located⟩

theorem calls_callers {program : Program} {call : Element} {process : CalledProcess} (member : call ∈ program.elements)
    (calls : Laws.Flow.Calls program call process) : call ∈ callers program process := by
  obtain ⟨header, payload, work, ⟨has, isCall, bound, ⟨boundIn, same⟩⟩⟩ := calls
  unfold Kernel.Admission.Flow.callers
  refine List.mem_filter.mpr ⟨member, ?_⟩
  simp only [has, Option.bind_some, isCall, Option.any_some]
  exact List.any_eq_true.mpr ⟨bound, boundIn, by simp only [same, BEq.rfl]⟩

theorem catching_mem {picks : Subscription → Bool} {element : Element} {visit : Laws.Flow.Visit}
    (holds : Laws.Flow.Catching (fun subscription => picks subscription = true) element visit) :
    ofLaw visit ∈ catching picks element := by
  unfold Kernel.Admission.Flow.catching
  cases holds with
  | caught has caught takes =>
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    simp only [has, Option.bind_some, caught, Option.filter_some, takes, ite_true, Option.map_some, Option.toList_some,
      List.mem_singleton, ofLaw]
  | attached has inside takes =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, takes⟩, rfl⟩
  | started starting takes =>
    obtain ⟨header, payload, has, begins⟩ := starting
    refine List.mem_append_right _ ?_
    simp only [has, Option.bind_some, begins, Option.filter_some, takes, ite_true, Option.map_some, Option.toList_some,
      List.mem_singleton, ofLaw]

theorem programCatching_mem {picks : Subscription → Bool} {program : Program} {visit : Laws.Flow.Visit}
    (holds : Laws.Flow.ProgramCatching program (fun subscription => picks subscription = true) visit) :
    ofLaw visit ∈ program.elements.flatMap (catching picks) := by
  obtain ⟨element, member, caught⟩ := holds
  exact List.mem_flatMap.mpr ⟨element, member, catching_mem caught⟩

/-! ## Declared sets and handlers -/

theorem declaredIn_mem {program : Program} :
    ∀ {fuel : Nat} {level : List Element}, (∀ element ∈ level, element ∈ program.elements) →
      ∀ member ∈ declaredIn program fuel level, member ∈ program.elements := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ inside; simp only [Kernel.Admission.Flow.declaredIn, List.not_mem_nil] at inside
  | succ _ deeperMem =>
    intro _ atLevel member inside
    simp only [Kernel.Admission.Flow.declaredIn, List.mem_flatMap, List.mem_cons] at inside
    obtain ⟨element, held, here | deeper⟩ := inside
    · exact here ▸ atLevel element held
    · cases has : element.scope? with
      | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at deeper
      | some pair =>
        simp only [has, Option.map_some, Option.getD_some] at deeper
        exact deeperMem (fun _ child => mem_children child) member deeper

theorem declaredChecked_sound {program : Program} (canonical : Canonical program) {level : List Element}
    (atLevel : ∀ element ∈ level, element ∈ program.elements) {declared : List Element}
    (checked : declaredChecked program level = some declared) {element : Element}
    (holds : Laws.Flow.DeclaredIn program level element) : element ∈ declared := by
  simp only [Kernel.Admission.Flow.declaredChecked] at checked
  split at checked
  · rename_i closed
    simp only [Option.some.injEq] at checked
    subst checked
    simp only [Bool.and_eq_true, List.all_eq_true] at closed
    obtain ⟨levelHeld, scopesClosed⟩ := closed
    have inside := declaredIn_mem (fuel := program.elements.length) atLevel
    induction holds with
    | here member => exact holdsId_mem canonical inside (atLevel _ member) (levelHeld _ member)
    | @inside scope element header payload _ has child held =>
      have closedScope := scopesClosed scope held
      rw [has] at closedScope
      simp only [Option.all_some, List.all_eq_true] at closedScope
      exact holdsId_mem canonical inside (mem_children child) (closedScope element child)
  · cases checked

theorem handlerLevel_mem {program : Program} {thrower : Element} {chain : List Element} :
    ∀ element ∈ handlerLevel program thrower chain, element ∈ program.elements := by
  intro element member
  unfold Kernel.Admission.Flow.handlerLevel at member
  split at member
  · exact mem_children member
  · exact mem_siblings member

/-- The level a closed chain gives is the law's `HandlerLevel`: the nearest enclosing Scope that is no Event
Sub-Process is the first such of the chain. -/
theorem handlerLevel_eq {program : Program} (canonical : Canonical program) {thrower : Element}
    (seated : thrower ∈ program.elements) {chain : List Element} (checked : chainOf program thrower = some chain)
    {level : List Element} (holds : Laws.Flow.HandlerLevel program thrower level) :
    level = handlerLevel program thrower chain := by
  unfold Kernel.Admission.Flow.handlerLevel
  rcases holds with ⟨scope, encloses, ordinary, ⟨nearest, made⟩⟩ | ⟨every, top, isTop, made⟩
  · have inside := ancestor_chain canonical seated checked encloses
    split
    · rename_i first found
      obtain ⟨firstOrdinary, before, after, ⟨split, earlier⟩⟩ := List.find?_eq_some_iff_append.mp found
      have firstNot : ¬ Laws.Flow.EventSubProcess first := fun sub => by
        rw [eventSubProcess_iff.mp sub] at firstOrdinary
        cases firstOrdinary
      suffices same : scope = first by rw [made, same]
      rw [split] at inside
      rcases List.mem_append.mp inside with early | late
      · have := earlier scope early
        rw [Bool.not_not] at this
        exact absurd (eventSubProcess_iff.mpr this) ordinary
      · rcases List.mem_cons.mp late with same | deeper
        · exact same
        · exfalso
          have chainFirst : first ∈ chain := split ▸ List.mem_append_right _ List.mem_cons_self
          obtain ⟨smaller, rest⟩ := ancestors_suffix ((chainOf_eq checked).1.symm.trans split)
          have located := ancestors_found ((chainOf_eq checked).1 ▸ chainFirst)
          cases named : first.header.parent with
          | none => rw [rest, named, ancestors_none] at deeper; cases deeper
          | some parent =>
            rw [rest, named] at deeper
            exact firstNot (nearest first (chain_ancestor canonical seated checked chainFirst)
              (ancestors_within located named deeper))
    · rename_i missing
      have := List.find?_eq_none.mp missing scope inside
      exact absurd (eventSubProcess_iff.mpr (by simpa only [Bool.not_eq_true', Bool.not_eq_false] using this)) ordinary
  · split
    · rename_i first found
      obtain ⟨firstOrdinary, before, _, ⟨split, _⟩⟩ := List.find?_eq_some_iff_append.mp found
      have chainFirst : first ∈ chain := split ▸ List.mem_append_right _ List.mem_cons_self
      have sub := eventSubProcess_iff.mp (every first (chain_ancestor canonical seated checked chainFirst))
      rw [sub] at firstOrdinary
      cases firstOrdinary
    · rw [made, top_last canonical seated checked isTop]

theorem handlersChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {thrower : Element} (seated : thrower ∈ program.elements)
    {handlers : List Element} (checked : handlersChecked reading program thrower = some handlers) {found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ handlers := by
  obtain ⟨isHandler, level, atLevel, declared⟩ := holds
  obtain ⟨chain, chained, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨all, closed, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  have same := handlerLevel_eq canonical seated chained atLevel
  subst same
  exact List.mem_filter.mpr ⟨declaredChecked_sound canonical handlerLevel_mem closed declared, handler_of faithful isHandler⟩

/-! ## Catchers: the Call-recursion account of `Catcher.outward` -/

theorem callersOf_mem {program : Program} {element member : Element} (inside : member ∈ callersOf program element) :
    member ∈ program.elements := by
  unfold Kernel.Admission.Flow.callersOf at inside
  cases located : program.processOf element.header with
  | none => simp only [located, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
  | some process =>
    simp only [located, Option.map_some, Option.getD_some] at inside
    unfold Kernel.Admission.Flow.callers at inside
    exact (List.mem_filter.mp inside).1

theorem callerClosure_keeps {program : Program} :
    ∀ {fuel : Nat} {found : List Element} {element : Element}, element ∈ found →
      element ∈ callerClosure program fuel found := by
  intro fuel
  induction fuel with
  | zero => exact fun member => member
  | succ _ kept =>
    intro _ _ member
    simp only [Kernel.Admission.Flow.callerClosure]
    split
    · exact member
    · exact kept (List.mem_append_left _ member)

theorem callerClosure_mem {program : Program} :
    ∀ {fuel : Nat} {found : List Element}, (∀ element ∈ found, element ∈ program.elements) →
      ∀ member ∈ callerClosure program fuel found, member ∈ program.elements := by
  intro fuel
  induction fuel with
  | zero => exact fun inside member held => inside member held
  | succ _ grownMem =>
    intro _ inside member held
    simp only [Kernel.Admission.Flow.callerClosure] at held
    split at held
    · exact inside member held
    · refine grownMem (fun element grown => ?_) member held
      rcases List.mem_append.mp grown with old | fresh
      · exact inside element old
      · obtain ⟨_, _, called⟩ := List.mem_flatMap.mp (List.mem_filter.mp fresh).1
        exact callersOf_mem called

theorem originsOf_sound {program : Program} {element : Element} (seated : element ∈ program.elements)
    {origins : List Element} (checked : originsOf program element = some origins) :
    element ∈ origins ∧ (∀ member ∈ origins, member ∈ program.elements) ∧
      ∀ member ∈ origins, ∀ call ∈ callersOf program member, holdsId origins call = true := by
  simp only [Kernel.Admission.Flow.originsOf] at checked
  split at checked
  · rename_i closed
    simp only [Option.some.injEq] at checked
    subst checked
    refine ⟨callerClosure_keeps List.mem_cons_self, callerClosure_mem (fun held member => ?_), fun member inside => ?_⟩
    · rw [List.mem_singleton.mp member]
      exact seated
    · exact List.all_eq_true.mp (List.all_eq_true.mp closed member inside)
  · cases checked

theorem localCatchers_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {found : List Kernel.Admission.Flow.Visit} (checked : localCatchers reading program element = some found)
    {visit : Laws.Flow.Visit} (catcher : Laws.Flow.LocalCatcher program element visit) : ofLaw visit ∈ found := by
  unfold Kernel.Admission.Flow.localCatchers at checked
  obtain ⟨chain, chained, made⟩ := Option.map_eq_some_iff.mp checked
  subst made
  have onChain : ∀ {host}, Laws.Flow.OnChain program element host →
      host ∈ (if element.envelope?.isSome then [element] else []) ++ chain := by
    rintro host (⟨same, has⟩ | encloses)
    · subst same
      simp only [has, ite_true, List.cons_append, List.nil_append, List.mem_cons_self]
    · exact List.mem_append_right _ (ancestor_chain canonical seated chained encloses)
  dsimp only
  cases catcher with
  | boundary chainHost has inside catches =>
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, onChain chainHost, ?_⟩)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_, List.mem_filter.mpr ⟨inside, faithful.catchesRaise _ catches⟩, List.mem_cons_self⟩)
  | host chainHost has inside catches =>
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, onChain chainHost, ?_⟩)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_, List.mem_filter.mpr ⟨inside, faithful.catchesRaise _ catches⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  | inner chainHost has child starting catches =>
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, onChain chainHost, ?_⟩)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨_, startingSubProcesses_mem child starting (faithful.catchesRaise _ catches), rfl⟩)
  | level isTop sibling starting catches =>
    refine List.mem_append_right _ ?_
    rw [top_last canonical seated chained isTop]
    exact List.mem_map.mpr ⟨_, startingSubProcesses_mem sibling starting (faithful.catchesRaise _ catches), rfl⟩

/-- A raise's catchers are in the checked list: its own level's, and through every Call of the called process an origin
belongs to, which a closed origin set holds, that Call's (`Catcher.outward`). -/
theorem catchersChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {found : List Kernel.Admission.Flow.Visit} (checked : catchersChecked reading program element = some found)
    {visit : Laws.Flow.Visit} (catcher : Laws.Flow.Catcher program element visit) : ofLaw visit ∈ found := by
  unfold Kernel.Admission.Flow.catchersChecked at checked
  obtain ⟨origins, made, rest⟩ := Option.bind_eq_some_iff.mp checked
  split at rest
  · rename_i every
    simp only [Option.some.injEq] at rest
    subst rest
    obtain ⟨start, inside, closed⟩ := originsOf_sound seated made
    have key : ∀ {origin : Element} {visit : Laws.Flow.Visit}, Laws.Flow.Catcher program origin visit → origin ∈ origins →
        ∃ source ∈ origins, ofLaw visit ∈ (localCatchers reading program source).getD [] ++
          (callersOf program source).map Kernel.Admission.Flow.Visit.passes := by
      intro origin visit catcher
      induction catcher with
      | @here origin visit holds =>
        intro held
        refine ⟨_, held, List.mem_append_left _ ?_⟩
        obtain ⟨catchers, located⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp every _ held)
        rw [located, Option.getD_some]
        exact localCatchers_sound canonical faithful (inside _ held) located holds
      | @caller origin call process located member calls =>
        intro held
        refine ⟨_, held, List.mem_append_right _ (List.mem_map.mpr ⟨call, ?_, rfl⟩)⟩
        unfold Kernel.Admission.Flow.callersOf
        rw [located, Option.map_some, Option.getD_some]
        exact calls_callers member calls
      | @outward origin call process visit located member calls _ outer =>
        intro held
        refine outer (holdsId_mem canonical inside member (closed origin held call ?_))
        unfold Kernel.Admission.Flow.callersOf
        rw [located, Option.map_some, Option.getD_some]
        exact calls_callers member calls
    obtain ⟨source, held, listed⟩ := key catcher start
    exact List.mem_flatMap.mpr ⟨source, held, listed⟩
  · cases rest

/-! ## Removal: the Call-recursion account of `Removes.called` -/

/-- A withdrawal as the law's region. -/
def regionOf (withdrawal : Kernel.Admission.Flow.Withdrawal) : Laws.Flow.Region where
  source := withdrawal.source
  root := withdrawal.root
  inclusive := withdrawal.inclusive
  everything := withdrawal.everything

theorem removes_found {program : Program} {region : Laws.Flow.Region} {id : ElementId}
    (removes : Laws.Flow.Removes program region id) :
    region.everything = true ∨ ∃ element, program.element? id = some element := by
  cases removes with
  | everything every => exact .inl every
  | host _ _ located => exact .inr ⟨_, located⟩
  | inside _ located => exact .inr ⟨_, located⟩
  | level _ _ located => exact .inr ⟨_, located⟩
  | called located => exact .inr ⟨_, located⟩

/-- An element a partial region removes by the law, one of a closed origin set whose chains are closed, is held by the
region at one of the origins: the step through a Call (`Removes.called`) moves to that Call, which closure puts in the
set. -/
theorem removes_held {program : Program} (canonical : Canonical program) {withdrawal : Kernel.Admission.Flow.Withdrawal}
    (bounded : withdrawal.everything = false) {origins : List Element}
    (inside : ∀ member ∈ origins, member ∈ program.elements)
    (closed : ∀ member ∈ origins, ∀ call ∈ callersOf program member, holdsId origins call = true)
    (chained : ∀ member ∈ origins, (chainOf program member).isSome = true)
    {id : ElementId} (removes : Laws.Flow.Removes program (regionOf withdrawal) id) :
    (∃ member ∈ origins, member.header.id = id) →
      ∃ member ∈ origins, ∃ chain, chainOf program member = some chain ∧
        regionHolds program withdrawal member chain = true := by
  have own : ∀ {member element : Element} {id : ElementId}, member ∈ origins → member.header.id = id →
      program.element? id = some element → element = member := fun held same located =>
    Option.some.inj (located.symm.trans (same ▸ canonical.element _ (inside _ held)))
  induction removes with
  | everything every =>
    have every : withdrawal.everything = true := every
    rw [bounded] at every
    cases every
  | @host id element rooted including located =>
    rintro ⟨member, held, same⟩
    obtain ⟨chain, chainEq⟩ := Option.isSome_iff_exists.mp (chained member held)
    refine ⟨member, held, chain, ⟨chainEq, ?_⟩⟩
    have rooted : withdrawal.root = some id := rooted
    have including : withdrawal.inclusive = true := including
    simp only [Kernel.Admission.Flow.regionHolds, rooted, including, same, beq_self_eq_true, Bool.true_and,
      Bool.true_or]
  | @inside id root element scope rooted located rootLocated enclosed =>
    rintro ⟨member, held, same⟩
    obtain ⟨chain, chainEq⟩ := Option.isSome_iff_exists.mp (chained member held)
    have encloses : Laws.Flow.Ancestor program member scope := by
      refine ⟨?_, element?_self rootLocated⟩
      rw [same, element?_header rootLocated]
      exact enclosed
    have inChain := ancestor_chain canonical (inside member held) chainEq encloses
    refine ⟨member, held, chain, ⟨chainEq, ?_⟩⟩
    have rooted : withdrawal.root = some root := rooted
    simp only [Kernel.Admission.Flow.regionHolds, rooted, Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨scope, inChain, by simp only [element?_header rootLocated, beq_self_eq_true]⟩)
  | @level id element source rootless sourceLocated located sameProcess =>
    rintro ⟨member, held, same⟩
    obtain ⟨chain, chainEq⟩ := Option.isSome_iff_exists.mp (chained member held)
    cases own held same located
    refine ⟨element, held, chain, ⟨chainEq, ?_⟩⟩
    have rootless : withdrawal.root = none := rootless
    have sourceLocated : program.element? withdrawal.source = some source := sourceLocated
    simp only [Kernel.Admission.Flow.regionHolds, rootless, sourceLocated, Option.any_some, sameProcess,
      beq_self_eq_true]
  | @called id element call process located processed member calls _ outer =>
    rintro ⟨origin, held, same⟩
    cases own held same located
    have isCaller : call ∈ callersOf program element := by
      unfold Kernel.Admission.Flow.callersOf
      rw [processed, Option.map_some, Option.getD_some]
      exact calls_callers member calls
    obtain ⟨other, otherHeld, otherSame⟩ := List.any_eq_true.mp (closed element held call isCaller)
    exact outer ⟨other, otherHeld, beq_iff_eq.mp otherSame⟩

/-- `removesChecked` is sound: where it settles whether a region removes an element the law's region removes, it answers
that it does. -/
theorem removesChecked_sound {program : Program} (canonical : Canonical program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (removes : Laws.Flow.Removes program (regionOf withdrawal) id) {answer : Bool}
    (checked : removesChecked program withdrawal id = some answer) : answer = true := by
  unfold Kernel.Admission.Flow.removesChecked at checked
  cases every : withdrawal.everything
  · simp only [every, Bool.false_eq_true, ite_false] at checked
    rcases removes_found removes with all | ⟨element, located⟩
    · have all : withdrawal.everything = true := all
      rw [every] at all
      cases all
    simp only [located] at checked
    obtain ⟨origins, made, rest⟩ := Option.bind_eq_some_iff.mp checked
    split at rest
    · rename_i allSettled
      simp only [Option.some.injEq] at rest
      subst rest
      obtain ⟨start, inside, closed⟩ := originsOf_sound (element?_mem located) made
      have chained : ∀ member ∈ origins, (chainOf program member).isSome = true := fun member held => by
        have settled := List.all_eq_true.mp allSettled _ (List.mem_map.mpr ⟨member, held, rfl⟩)
        simpa only [Option.isSome_map] using settled
      obtain ⟨member, held, ⟨chain, chainEq, holds⟩⟩ :=
        removes_held canonical every inside closed chained removes ⟨element, start, element?_header located⟩
      exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨member, held, rfl⟩,
        by simp only [chainEq, Option.map_some, Option.getD_some, holds]⟩
    · cases rest
  · simp only [every, ite_true, Option.some.injEq] at checked
    exact checked.symm

/-- A region that removes an element by the law is one admission may remove (`mayRemove`), so an interference check
reading it refuses at least what the law's `Interferes` names. -/
theorem mayRemove_of_removes {program : Program} (canonical : Canonical program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (removes : Laws.Flow.Removes program (regionOf withdrawal) id) : mayRemove program withdrawal id = true := by
  unfold Kernel.Admission.Flow.mayRemove
  cases checked : removesChecked program withdrawal id with
  | none => rfl
  | some answer => exact removesChecked_sound canonical removes checked

/-! ## One step of the walk -/

theorem beyond_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {found : List Kernel.Admission.Flow.Visit} (checked : beyondChecked reading program element = some found)
    {visit : Laws.Flow.Visit} (beyond : Laws.Flow.Beyond program element visit) : ofLaw visit ∈ found := by
  simp only [Kernel.Admission.Flow.beyondChecked] at checked
  obtain ⟨raised, raisedMade, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨compensated, compensatedMade, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨continued, continuedMade, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  cases beyond with
  | raised raises catcher =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    split at raisedMade
    · exact catchersChecked_sound canonical faithful seated raisedMade catcher
    · rename_i quiet
      exact absurd (faithful.raises _ raises) quiet
  | compensated compensates holds =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    split at compensatedMade
    · obtain ⟨handlers, located, made⟩ := Option.map_eq_some_iff.mp compensatedMade
      subst made
      exact List.mem_map.mpr ⟨_, handlersChecked_sound canonical faithful seated located holds, rfl⟩
    · rename_i quiet
      exact absurd (faithful.compensates _ compensates) quiet
  | @fellow thrower own begun isHandler member compensates ownHolds same holds =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of faithful isHandler, ite_true] at continuedMade
    split at continuedMade
    · rename_i allChecked
      simp only [Option.some.injEq] at continuedMade
      subst continuedMade
      have chosen : thrower ∈ program.elements.filter reading.compensates :=
        List.mem_filter.mpr ⟨member, faithful.compensates _ compensates⟩
      obtain ⟨handlers, located⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp allChecked _ chosen)
      have holdsOwn : holdsId handlers element = true := by
        have ownIn := holdsId_of_mem (handlersChecked_sound canonical faithful member located ownHolds)
        unfold Kernel.Admission.Flow.holdsId at ownIn ⊢
        rwa [same] at ownIn
      refine List.mem_flatMap.mpr ⟨_, chosen, ?_⟩
      simp only [located, Option.getD_some, holdsOwn, ite_true]
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨_, handlersChecked_sound canonical faithful member located holds, rfl⟩)
    · cases continuedMade
  | @trigger thrower own isHandler member compensates ownHolds same =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of faithful isHandler, ite_true] at continuedMade
    split at continuedMade
    · rename_i allChecked
      simp only [Option.some.injEq] at continuedMade
      subst continuedMade
      have chosen : thrower ∈ program.elements.filter reading.compensates :=
        List.mem_filter.mpr ⟨member, faithful.compensates _ compensates⟩
      obtain ⟨handlers, located⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp allChecked _ chosen)
      have holdsOwn : holdsId handlers element = true := by
        have ownIn := holdsId_of_mem (handlersChecked_sound canonical faithful member located ownHolds)
        unfold Kernel.Admission.Flow.holdsId at ownIn ⊢
        rwa [same] at ownIn
      refine List.mem_flatMap.mpr ⟨_, chosen, ?_⟩
      simp only [located, Option.getD_some, holdsOwn, ite_true]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · cases continuedMade
  | signalled signal caught =>
    refine List.mem_append_right _ ?_
    obtain ⟨thrown, ⟨header, payload, has, throwing⟩, signalling⟩ := signal
    simp only [has, Option.bind_some, throwing, Option.any_some, signalling, ite_true]
    exact programCatching_mem (picks := signalled) caught

theorem onward_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {element : Element} {visit : Laws.Flow.Visit}
    (onward : Laws.Flow.OnwardVisit program (lawWalk walk) element visit) :
    ofLaw visit ∈ onwardVisits reading program walk element := by
  simp only [Kernel.Admission.Flow.onwardVisits]
  have quietOf : ¬ Laws.Flow.Handler element → handler reading element = false := fun notHandler =>
    Bool.eq_false_iff.mpr fun holds => notHandler (handler_sound faithful holds)
  cases onward with
  | next continues => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, continuing_mem continues, rfl⟩)
  | @parent parent scope ascends nowhere notHandler named into located =>
    have ascends : walk.ascends = true := ascends
    have into : walk.ascendsInto parent = true := into
    refine List.mem_append_right _ ?_
    simp only [ascends, continuing_nil nowhere, List.map_nil, List.isEmpty_nil, quietOf notHandler, Bool.not_false,
      Bool.and_self, ite_true, named, into, located, Option.map_some, Option.toList_some, List.mem_singleton, ofLaw]
  | @caller process call ascends nowhere notHandler parentless processed member calls into =>
    have ascends : walk.ascends = true := ascends
    have into : walk.ascendsInto call.header.id = true := into
    refine List.mem_append_right _ ?_
    simp only [ascends, continuing_nil nowhere, List.map_nil, List.isEmpty_nil, quietOf notHandler, Bool.not_false,
      Bool.and_self, ite_true, parentless, processed, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨calls_callers member calls, into⟩, rfl⟩

theorem entering_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {element : Element} {visit : Laws.Flow.Visit} (entered : Laws.Flow.Entering program element visit) :
    ofLaw visit ∈ entering reading program element := by
  simp only [Kernel.Admission.Flow.entering]
  cases entered with
  | condition has inside picked =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, picked⟩, rfl⟩
  | @arm flow arm header payload subscription waits outgoing targets has caught picked =>
    obtain ⟨gatewayHeader, gatewayPayload, instantiation, ⟨gateway, kind⟩⟩ := waits
    have picked : subscription.trigger.condition?.isSome = true := picked
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp only [gateway, Option.any_some, Kernel.Admission.Flow.routing, kind, ite_true]
    refine List.mem_flatMap.mpr ⟨_, targets_mem outgoing targets, ?_⟩
    simp only [has, Option.bind_some, caught, Option.any_some, Kernel.Admission.Flow.conditional, picked, ite_true,
      List.mem_singleton, ofLaw]
  | child has entered =>
    obtain ⟨member, begins⟩ := entered
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_enteredChildren member begins, rfl⟩)
  | start has child starting picked =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, startingSubProcesses_mem child starting picked, rfl⟩)
  | empty runsNone =>
    refine List.mem_append_right _ ?_
    simp only [faithful.mayRunNone _ runsNone, ite_true, List.mem_singleton, ofLaw]

theorem written_of {set : NameSet} (holds : set.names ≠ [] ∨ set.all = true) : (!set.names.isEmpty || set.all) = true := by
  rcases holds with named | every
  · cases names : set.names with
    | nil => exact absurd names named
    | cons _ _ => simp only [List.isEmpty_cons, Bool.not_false, Bool.true_or]
  · simp only [every, Bool.or_true]

/-- A visit that writes by the law's account writes by admission's (`writesIn`), which arms every Conditional. -/
theorem writes_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {written : Laws.Flow.Visit} {found : Footprint}
    (account : Laws.Flow.VisitFootprint program (lawWalk walk) written found)
    (writing : found.writes.names ≠ [] ∨ found.writes.all = true) :
    writesIn reading program walk (ofLaw written) = true := by
  have runs : ∀ element, found = Laws.Flow.runFootprint program element →
      Kernel.Admission.Flow.writesIn.runWrites reading program element = true := by
    intro element made
    subst made
    simp only [Kernel.Admission.Flow.writesIn.runWrites, Kernel.Admission.Flow.contribution, faithful.writes]
    exact written_of writing
  rcases account with run | ⟨names, _, made⟩
  · cases written with
    | fires boundary =>
      have run : found = { writes := { names := catchWrites boundary.subscription } } := run
      subst run
      simp only [ofLaw, Kernel.Admission.Flow.writesIn, faithful.boundaryWrites]
      simpa only [Bool.or_false] using written_of writing
    | passes element =>
      simp only [ofLaw, Kernel.Admission.Flow.writesIn]
      exact runs element run
    | completes element =>
      simp only [ofLaw, Kernel.Admission.Flow.writesIn]
      exact runs element run
    | enters element =>
      rcases run with ⟨_, made⟩ | ⟨going, made⟩
      · subst made
        rcases writing with named | every
        · exact (named rfl).elim
        · cases every
      · simp only [ofLaw, Kernel.Admission.Flow.writesIn, stop_false faithful going, Bool.not_false, Bool.true_and]
        exact runs element made
  · subst made
    rcases writing with named | every
    · exact (named rfl).elim
    · cases every

/-! ## Seated visits -/

theorem targets_seated {program : Program} {flow : FlowId} {target : Element}
    (targets : Laws.Flow.Targets program flow target) : Seated program (.enters target) :=
  let ⟨_, _, found⟩ := targets
  element?_mem found

theorem catching_seated {program : Program} {picks : Subscription → Prop} {element : Element} {visit : Laws.Flow.Visit}
    (member : element ∈ program.elements) (holds : Laws.Flow.Catching picks element visit) : Seated program visit := by
  cases holds with
  | caught => exact member
  | attached has inside => exact ⟨element, member, _, has, inside⟩
  | started => exact member

theorem programCatching_seated {program : Program} {picks : Subscription → Prop} {visit : Laws.Flow.Visit}
    (holds : Laws.Flow.ProgramCatching program picks visit) : Seated program visit :=
  let ⟨_, member, caught⟩ := holds
  catching_seated member caught

theorem onChain_seated {program : Program} {element host : Element} (member : element ∈ program.elements)
    (onChain : Laws.Flow.OnChain program element host) : host ∈ program.elements := by
  rcases onChain with ⟨same, _⟩ | ⟨_, located⟩
  · exact same ▸ member
  · exact element?_mem located

theorem catcher_seated {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (catcher : Laws.Flow.Catcher program element visit) : element ∈ program.elements → Seated program visit := by
  induction catcher with
  | here holds =>
    intro member
    cases holds with
    | boundary onChain has inside => exact ⟨_, onChain_seated member onChain, _, has, inside⟩
    | host onChain => exact onChain_seated member onChain
    | inner _ _ child => exact mem_children child
    | level _ sibling => exact mem_siblings sibling
  | caller _ member => exact fun _ => member
  | outward _ member _ _ outer => exact fun _ => outer member

theorem handlersOf_seated {program : Program} {thrower found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ program.elements := by
  obtain ⟨_, level, atLevel, declared⟩ := holds
  have levelHeld : ∀ element ∈ level, element ∈ program.elements := by
    rcases atLevel with ⟨_, _, _, ⟨_, made⟩⟩ | ⟨_, _, _, made⟩
    · exact made ▸ fun _ child => mem_children child
    · exact made ▸ fun _ sibling => mem_siblings sibling
  induction declared with
  | here inside => exact levelHeld _ inside
  | inside _ _ child => exact mem_children child

theorem after_seated {program : Program} {walk : Laws.Flow.Walk} {element : Element} {visit : Laws.Flow.Visit}
    (member : element ∈ program.elements) (after : Laws.Flow.After program walk element visit) : Seated program visit := by
  rcases after with onward | beyond
  · cases onward with
    | next continues => exact let ⟨_, _, targets⟩ := continues; targets_seated targets
    | parent _ _ _ _ _ located => exact element?_mem located
    | caller _ _ _ _ _ inCalls => exact inCalls
  · cases beyond with
    | raised _ catcher => exact catcher_seated catcher member
    | compensated _ holds => exact handlersOf_seated holds
    | fellow _ _ _ _ _ holds => exact handlersOf_seated holds
    | trigger _ inThrowers => exact inThrowers
    | signalled _ caught => exact programCatching_seated caught

theorem entering_seated {program : Program} {element : Element} {visit : Laws.Flow.Visit}
    (member : element ∈ program.elements) (entered : Laws.Flow.Entering program element visit) : Seated program visit := by
  cases entered with
  | condition has inside => exact ⟨element, member, _, has, inside⟩
  | arm _ _ targets => exact targets_seated targets
  | child _ entered => exact mem_children entered.1
  | start _ child => exact mem_children child
  | empty => exact member

/-- Every visit the law's walk reaches from seated starts is seated. -/
theorem reaches_seated {program : Program} {unit : Laws.Flow.WorkUnit}
    (started : ∀ visit, unit.start visit → Seated program visit) {visit : Laws.Flow.Visit}
    (reached : Laws.Flow.Reaches program unit visit) : Seated program visit := by
  induction reached with
  | start begins => exact started _ begins
  | completes _ step earlier =>
    rcases step with after | ⟨_, _, same⟩
    · exact after_seated earlier after
    · exact same ▸ earlier
  | enters _ step earlier =>
    rcases step with entered | ⟨_, after⟩
    · exact entering_seated earlier entered
    · exact after_seated earlier after
  | fires _ _ targets => exact targets_seated targets
  | arms _ _ _ caught => exact programCatching_seated caught

/-! ## Soundness -/

/-- An answer `walkChecked` accepts holds, by identifier, every visit the law's walk reaches from starts among `begun`:
by induction on `Reaches`, each rule's visit is among the checked successors (`walkNext`) of a member, or a Conditional
an accepted writing member arms. -/
theorem walkChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk}
    {begun visits : List Kernel.Admission.Flow.Visit} (checked : walkChecked reading program walk begun visits = true)
    {unit : Laws.Flow.WorkUnit} (walked : unit.walk = lawWalk walk)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {visit : Laws.Flow.Visit} (reached : Laws.Flow.Reaches program unit visit) :
    ∃ member ∈ visits, visitKey member = visitKey (ofLaw visit) := by
  simp only [Kernel.Admission.Flow.walkChecked, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨beginsHeld, closed⟩, arming⟩ := checked
  have held : ∀ {visit : Kernel.Admission.Flow.Visit}, visits.any (fun member => visitKey member == visitKey visit) = true →
      ∃ member ∈ visits, visitKey member = visitKey visit := fun holds => by
    obtain ⟨member, inside, same⟩ := List.any_eq_true.mp holds
    exact ⟨member, inside, beq_iff_eq.mp same⟩
  have seatedOf : ∀ {visit : Laws.Flow.Visit}, Laws.Flow.Reaches program unit visit → Seated program visit :=
    reaches_seated fun visit begins => (started visit begins).1
  have next : ∀ {visit : Laws.Flow.Visit}, Seated program visit →
      (∃ member ∈ visits, visitKey member = visitKey (ofLaw visit)) →
        ∃ following, walkNext reading program walk (ofLaw visit) = some following ∧
          ∀ successor ∈ following, ∃ member ∈ visits, visitKey member = visitKey successor := by
    intro visit seated ⟨member, inside, same⟩
    have closing := closed member inside
    rw [canonicalVisit_of_key canonical seated same, Option.bind_some] at closing
    obtain ⟨following, located, every⟩ := (Option.any_eq_true _ _).mp closing
    exact ⟨following, located, fun successor listed => held (List.all_eq_true.mp every successor listed)⟩
  induction reached with
  | start begins =>
    obtain ⟨_, first, inside, same⟩ := started _ begins
    obtain ⟨member, listed, key⟩ := held (beginsHeld first inside)
    exact ⟨member, listed, key.trans same⟩
  | @completes element visit earlier step reachedEarlier =>
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .completes element) seated reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext] at located
    obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
    subst made
    refine every _ ?_
    rw [walked] at step
    rcases step with (onward | beyond) | ⟨ascends, nextInstance, same⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (onward_sound faithful onward))
    · exact List.mem_append_left _ (List.mem_append_right _ (beyond_sound canonical faithful seated besideMade beyond))
    · subst same
      have ascends : walk.ascends = true := ascends
      refine List.mem_append_right _ ?_
      simp only [ascends, faithful.nextInstance _ nextInstance, Bool.and_self, ite_true, List.mem_singleton, ofLaw]
  | @enters element visit earlier step reachedEarlier =>
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .enters element) seated reachedEarlier
    refine every _ ?_
    simp only [ofLaw, Kernel.Admission.Flow.walkNext] at located
    rw [walked] at step
    rcases step with entered | ⟨going, after⟩
    · split at located
      · simp only [Option.some.injEq] at located
        subst located
        exact entering_sound faithful entered
      · obtain ⟨beside, _, made⟩ := Option.map_eq_some_iff.mp located
        subst made
        exact List.mem_append_left _ (List.mem_append_left _ (entering_sound faithful entered))
    · simp only [stop_false faithful going, Bool.false_eq_true, ite_false] at located
      obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
      subst made
      rcases after with onward | beyond
      · exact List.mem_append_left _ (List.mem_append_right _ (onward_sound faithful onward))
      · exact List.mem_append_right _ (beyond_sound canonical faithful seated besideMade beyond)
  | @fires boundary flow target earlier outgoing targets reachedEarlier =>
    obtain ⟨following, located, every⟩ := next (seatedOf earlier) reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext, Option.some.injEq] at located
    subst located
    exact every _ (List.mem_map.mpr ⟨target, targets_mem outgoing targets, rfl⟩)
  | @arms written visit found earlier account writing caught reachedEarlier =>
    rcases arming with quiet | armed
    · exfalso
      obtain ⟨member, inside, same⟩ := reachedEarlier
      rw [walked] at account
      have writes : visits.any (fun visit => (Kernel.Admission.Flow.canonicalVisit program visit).any
          (writesIn reading program walk)) = true := by
        refine List.any_eq_true.mpr ⟨member, inside, ?_⟩
        rw [canonicalVisit_of_key canonical (seatedOf earlier) same, Option.any_some]
        exact writes_sound faithful account writing
      rw [writes] at quiet
      cases quiet
    · exact held (armed _ (programCatching_mem (picks := conditional) caught))

/-- `checkedWalk`'s answer, when checked, holds every visit the law's walk reaches from its starts. -/
theorem checkedWalk_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (checked : (checkedWalk reading program walk begun).checked = true) {unit : Laws.Flow.WorkUnit}
    (walked : unit.walk = lawWalk walk)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {visit : Laws.Flow.Visit} (reached : Laws.Flow.Reaches program unit visit) :
    ∃ member ∈ (checkedWalk reading program walk begun).visits, visitKey member = visitKey (ofLaw visit) :=
  walkChecked_sound canonical faithful checked walked started reached

/-! ## Fuel the order checks read

The order checks read the fuel searches `ancestors`, `declaredIn` and `reaches` bare, with no checker. On an admitted
program none runs out: every parent chain ends within fewer elements than the program holds (`Laws.Flow.ChainEnds`,
`Kernel.Laws.Admission.Scopes.membership_chainEnds`), which bounds both parent-chain searches, and every flow's target is
an element (`references_resolve`), which bounds the rounds of a flow search by the element count. Each answer is
therefore the same at every larger fuel. -/

/-- `ancestors` from a chain that ends within `fuel` Scopes is the same at any larger fuel. -/
theorem ancestors_settled {program : Program} {fuel : Nat} {parent : Option ElementId}
    (ends : Laws.Flow.ChainEnds program fuel parent) : ∀ {more : Nat}, fuel ≤ more →
      ancestors program more parent = ancestors program fuel parent := by
  induction ends with
  | top => intro _ _; rw [ancestors_none, ancestors_none]
  | @up smaller id element found _ ih =>
    intro more bound
    obtain ⟨fewer, rfl⟩ : ∃ fewer, more = fewer + 1 := ⟨more - 1, by omega⟩
    simp only [ancestors, found]
    rw [ih (more := fewer) (by omega)]

/-- On a program whose parent chains all end within fewer elements than it holds, as admission's
(`Kernel.Laws.Admission.Scopes.membership_chainEnds`), the `ancestors` of an element's parent at the element count, the
fuel every order check gives it, are those at any larger fuel. -/
theorem ancestors_admitted {program : Program}
    (ended : ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent)
    {element : Element} (seated : element ∈ program.elements) {more : Nat} (bound : program.elements.length ≤ more) :
    ancestors program more element.header.parent = ancestors program program.elements.length element.header.parent := by
  rw [ancestors_settled (ended element seated) (more := more) (by omega),
    ancestors_settled (ended element seated) (more := program.elements.length) (by omega)]

theorem flatMap_congr {α β : Type} {first second : α → List β} :
    ∀ {list : List α}, (∀ item ∈ list, first item = second item) → list.flatMap first = list.flatMap second
  | [], _ => rfl
  | head :: tail, same => by
    simp only [List.flatMap_cons, same head List.mem_cons_self,
      flatMap_congr fun item inside => same item (List.mem_cons_of_mem _ inside)]

/-- A Scope's typed view carries its element's own header, which `Kernel.Laws.Step.scope?_header` proves as `Element`'s
dispatch owner; guard 15's importer limit keeps that module out of this one's imports, so a statement that needs the
fact takes it as this premise, which every program meets. -/
def ScopesHeaded (program : Program) : Prop :=
  ∀ element ∈ program.elements, ∀ header payload, element.scope? = some (header, payload) → element.header = header

/-- `declaredIn` one round further down is the same, where every element of the level lies at least `depth` Scopes deep
and every parent chain ends within `bound < fuel + depth`: an element the further round would add would lie `bound + 1`
Scopes deep. -/
theorem declaredIn_step {program : Program} (canonical : Canonical program) (headed : ScopesHeaded program)
    {bound : Nat} (ended : ∀ element ∈ program.elements, Laws.Flow.ChainEnds program bound element.header.parent) :
    ∀ {fuel depth : Nat} {level : List Element}, bound < fuel + depth →
      (∀ element ∈ level, element ∈ program.elements ∧
        ∀ below < depth, ¬ Laws.Flow.ChainEnds program below element.header.parent) →
      declaredIn program (fuel + 1) level = declaredIn program fuel level := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth level bounded deep
    cases level with
    | nil => rfl
    | cons first _ =>
      obtain ⟨seated, below⟩ := deep first List.mem_cons_self
      exact absurd (ended first seated) (below bound (by omega))
  | succ smaller ih =>
    intro depth level bounded deep
    unfold declaredIn
    refine flatMap_congr fun element held => ?_
    obtain ⟨seated, below⟩ := deep element held
    cases has : element.scope? with
    | none => rfl
    | some pair =>
      obtain ⟨header, payload⟩ := pair
      simp only [Option.map_some, Option.getD_some]
      have same := (headed element seated header payload has).symm
      refine congrArg (element :: ·) (ih (depth := depth + 1) (by omega) fun child inside => ⟨mem_children inside, ?_⟩)
      intro deeper less ends
      rw [children_parent inside, same] at ends
      cases ends with
      | @up shallower _ found_element found rest =>
        rw [canonical.element element seated] at found
        cases found
        exact below shallower (by omega) rest

/-- On a program whose parent chains all end within fewer elements than it holds, `declaredIn` of a level of its
elements at the element count, the fuel every order check gives it, is the same at any larger fuel. -/
theorem declaredIn_admitted {program : Program} (canonical : Canonical program) (headed : ScopesHeaded program)
    (ended : ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent)
    {level : List Element} (seated : ∀ element ∈ level, element ∈ program.elements) :
    ∀ {more : Nat}, program.elements.length ≤ more →
      declaredIn program more level = declaredIn program program.elements.length level := by
  intro more bound
  induction more with
  | zero =>
    have empty : program.elements.length = 0 := by omega
    rw [empty]
  | succ fewer ih =>
    rcases Nat.lt_or_ge fewer program.elements.length with short | long
    · have equal : program.elements.length = fewer + 1 := by omega
      rw [equal]
    · rw [← ih long]
      cases level with
      | nil => cases fewer <;> rfl
      | cons first _ =>
        have positive : 0 < program.elements.length := List.length_pos_of_mem (seated first List.mem_cons_self)
        exact declaredIn_step canonical headed ended (depth := 0) (by omega)
          fun element held => ⟨seated element held, fun _ none => absurd none (Nat.not_lt_zero _)⟩

/-- Every flow's target is one of the program's elements, as `il.reference` admits. -/
def TargetsResolve (program : Program) : Prop := ∀ flow ∈ program.flows, (program.element? flow.target).isSome

/-- A program `references` admits resolves every flow's target. -/
theorem references_resolve {program : Program} (admitted : Kernel.Admission.Flow.references program = []) :
    TargetsResolve program := by
  intro flow member
  unfold Kernel.Admission.Flow.references at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true, List.all_eq_true] at holds
    have joined := holds.1.1.1.2 flow member
    unfold Kernel.Admission.Flow.flowReference at joined
    split at joined
    · rename_i found
      simp only [found, Option.isSome_some]
    · cases joined
  · cases admitted

/-- An identifier `Program.target?` reads is one of the program's elements. -/
theorem target?_resolves {program : Program} (resolve : TargetsResolve program) {flow : FlowId} {id : ElementId}
    (read : program.target? flow = some id) : ∃ element ∈ program.elements, element.header.id = id := by
  obtain ⟨declared, member, named⟩ := target?_mem read
  obtain ⟨element, looked⟩ := Option.isSome_iff_exists.mp (resolve declared member)
  exact ⟨element, element?_mem looked, named ▸ element?_header looked⟩

/-- A count of the members a weaker test passes is below the count a stronger one passes, when one member passes
only the stronger. -/
theorem countP_lt {α : Type} {weaker stronger : α → Bool} :
    ∀ {list : List α}, (∀ item ∈ list, weaker item = true → stronger item = true) → ∀ {item : α}, item ∈ list →
      stronger item = true → weaker item = false → list.countP weaker < list.countP stronger
  | [], _, _, member, _, _ => absurd member List.not_mem_nil
  | head :: tail, mono, item, member, kept, dropped => by
    simp only [List.countP_cons]
    have le := List.countP_mono_left (l := tail) fun other inside held => mono other (List.mem_cons_of_mem _ inside) held
    rcases List.mem_cons.mp member with same | later
    · subst same
      simp only [kept, dropped, Bool.false_eq_true, ite_false, ite_true]
      omega
    · have lt := countP_lt (fun other inside => mono other (List.mem_cons_of_mem _ inside)) later kept dropped
      cases weak : weaker head
      · cases strong : stronger head <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      · simp only [mono head List.mem_cons_self weak, ite_true]
        omega

/-- `reaches` at a given fuel: its search from the same start along the same flows, the law's handle on the fuel the
executable search keeps inside (`reaches_eq`). -/
def reachesAt (program : Program) (fuel : Nat) (sources : List ElementId) (target : ElementId) : Bool :=
  let leaving (id : ElementId) : List FlowId :=
    match program.element? id with
    | some element => onward program element
    | none => ((program.boundary? id).map (·.2.outgoing)).getD []
  let around (id : ElementId) : List FlowId :=
    leaving id ++ ((((program.element? id).bind (·.envelope?)).map (·.boundaries)).getD []).flatMap (·.outgoing)
  Kernel.Admission.Flow.reaches.go program target around fuel [] ((sources.flatMap leaving).filterMap program.target?)

theorem reaches_eq {program : Program} {sources : List ElementId} {target : ElementId} :
    Kernel.Admission.Flow.reaches program sources target =
      reachesAt program (program.elements.length + 1) sources target := by
  unfold Kernel.Admission.Flow.reaches reachesAt
  rfl

private theorem reachesGo_step {program : Program} (resolve : TargetsResolve program) {target : ElementId}
    {around : ElementId → List FlowId} :
    ∀ {fuel : Nat} {seen next : List ElementId}, (∀ id ∈ next, ∃ element ∈ program.elements, element.header.id = id) →
      program.elements.countP (fun element => !seen.contains element.header.id) < fuel →
      Kernel.Admission.Flow.reaches.go program target around (fuel + 1) seen next =
        Kernel.Admission.Flow.reaches.go program target around fuel seen next := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ short; omega
  | succ smaller ih =>
    intro seen next resolved short
    rw [Kernel.Admission.Flow.reaches.go, Kernel.Admission.Flow.reaches.go]
    congr 1
    cases empty : ((next.filter (!seen.contains ·)).eraseDups).isEmpty with
    | true => rfl
    | false =>
      simp only [Bool.not_false, Bool.true_and]
      obtain ⟨id, inside⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp empty)
      have kept := List.mem_filter.mp (List.mem_eraseDups.mp inside)
      obtain ⟨element, seated, named⟩ := resolved id kept.1
      refine ih (fun read held => ?_) ?_
      · obtain ⟨_, _, located⟩ := List.mem_filterMap.mp held
        exact target?_resolves resolve located
      · have unseen : seen.contains element.header.id = false := by
          simpa only [named, Bool.not_eq_eq_eq_not, Bool.not_true] using kept.2
        have lt := countP_lt (list := program.elements)
          (weaker := fun other => !(seen ++ (next.filter (!seen.contains ·)).eraseDups).contains other.header.id)
          (stronger := fun other => !seen.contains other.header.id)
          (fun other _ held => by simp_all) seated (by simp only [unseen, Bool.not_false])
          (by simp only [List.contains_append, named, List.contains_iff_mem.mpr inside, Bool.or_true, Bool.not_true])
        omega

/-- On a program whose flows' targets resolve, `reaches`' search gives at every fuel above the element count the
answer `reaches` gives (`reaches_eq`): the fuel it is given never cuts the search short. -/
theorem reaches_settled {program : Program} (resolve : TargetsResolve program) {sources : List ElementId}
    {target : ElementId} :
    ∀ {more : Nat}, program.elements.length + 1 ≤ more →
      reachesAt program more sources target = Kernel.Admission.Flow.reaches program sources target := by
  intro more bound
  rw [reaches_eq]
  induction more with
  | zero => omega
  | succ fewer ih =>
    rcases Nat.lt_or_ge fewer (program.elements.length + 1) with short | long
    · have equal : program.elements.length + 1 = fewer + 1 := by omega
      rw [equal]
    · rw [← ih long]
      refine reachesGo_step resolve (fun id held => ?_) ?_
      · obtain ⟨_, _, located⟩ := List.mem_filterMap.mp held
        exact target?_resolves resolve located
      · simp only [List.contains_nil, Bool.not_false, List.countP_true]
        omega

end Kernel.Laws.Admission.Flow
