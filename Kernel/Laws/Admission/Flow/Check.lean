module

public import Kernel.Admission.Flow.Check
public import Kernel.Laws.Admission.Flow.Closure
public import Kernel.Laws.Admission.Flow.Seated
import all Kernel.Admission.Flow.Check

/-! # Laws of flow admission: the walk checker is sound for the declarative walk

KD4: admission's closure walk is an untrusted search, and `Kernel.Admission.Flow.walkChecked` accepts its answer only
when it is closed under the walk's rules. `walkChecked_sound` proves that an accepted answer holds every visit
`Kernel.Laws.Flow.Walked` reaches, by induction on `Walked`, with no fuel or termination argument: a search cut short by
its fuel fails the check. The law gives a visit the whole chain of Calls it lies in, the answer its innermost alone, and
the chain is a path along the answer's entries (`Chained`). `checkedWalk_exposed_sound` reads `exposed` off that answer. A
raise climbs from what the answer says raised (`raised_sound`). The recursive rules are read from
lists checked closed under one step: a parent chain (`ancestor_chain`), a declared set
(`declaredChecked_sound`) and, for `catchers`, the Calls a raise passes outward (`catchersChecked_sound`, the
Call-recursion account of `Catcher.outward`). The same closed sets settle a region's removal (`removesChecked_sound`,
the account of `Removes.called`). The order checks read the fuel searches `ancestors`, `declaredIn` and `reaches` bare;
on an admitted program their fuel never cuts them short (`ancestors_admitted`, `declaredIn_admitted`, `reaches_settled`).

`checkedWalk_covers`, on which each queuing mechanism's proof rests: where the checker accepted a closure, it holds all the
law's account says of a unit the walk follows (`Follows`), its names, removals, uses, openings, endings and what is exposed
of it (`Covers`). `Grounded` is what it needs of the program, which admission establishes
(`Kernel.Laws.AdmissionRegistry.grounded_of_admit`). A mechanism's proof reads a closure by `Covers` alone, and no
statement here reads more of a visit's chain of Calls than the walk's own rules do.

What the closure walk's helpers mean is `Kernel.Laws.Admission.Flow.Closure`'s, which alone sees their bodies; this module
sees the checker's and reads the helpers through its lemmas. The statements assume
admission's well-formed IL (`Canonical`) and what the registry reads of other owners' guarded types (`Faithful`), both
stated there.
-/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Closure Reading besidesChecked callersOf canonicalVisit catchersChecked chainOf checkedWalk
  closureWalk completionSteps declaredChecked entering escaped handler handlerLevel handlersChecked holdsId localCatchers
  onwardVisits raiseSteps running signalled stopsAt tabled took visitKey visitSteps visiting walkChecked writesIn)

/-- A member of the search's answer with a seated visit's identifier looks up that visit. -/
theorem canonicalVisit_of_key {program : Program} (canonical : Canonical program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {member : Kernel.Admission.Flow.Visit}
    (same : visitKey member = visitKey (ofLaw visit)) : canonicalVisit program member = some (ofLaw visit) := by
  cases visit with
  | enters element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | completes element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | passes element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | released element =>
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, canonical.element element seated, Option.map_some, ofLaw]
  | fires boundary =>
    obtain ⟨host, inHost, envelope, ⟨has, inside⟩⟩ := seated
    obtain ⟨found, located⟩ := canonical.boundary host inHost envelope has boundary inside
    cases member <;> simp only [visitKey_enters, visitKey_completes, visitKey_fires, visitKey_passes, visitKey_released, ofLaw,
      Prod.mk.injEq] at same <;> try omega
    simp only [Kernel.Admission.Flow.canonicalVisit, same.2, located, Option.map_some, ofLaw]

/-! ## Declared sets and handlers -/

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

/-- The level a closed chain gives is the law's `HandlerLevel`, and its Scope the one `handlersChecked` hands records up to:
the nearest enclosing Scope that is no Event Sub-Process is the first such of the chain. -/
theorem handlerLevel_eq {program : Program} (canonical : Canonical program) {thrower : Element}
    (seated : thrower ∈ program.elements) {chain : List Element} (checked : chainOf program thrower = some chain)
    {level : Option ElementId} {held : List Element} (holds : Laws.Flow.HandlerLevel program thrower level held) :
    held = handlerLevel program thrower chain ∧
      level = (chain.find? fun scope => !((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome).map (·.header.id) := by
  unfold Kernel.Admission.Flow.handlerLevel
  rcases holds with ⟨scope, encloses, ordinary, ⟨nearest, at_, made⟩⟩ | ⟨every, at_, top, ⟨isTop, made⟩⟩
  · have inside := ancestor_chain canonical seated checked encloses
    split
    · rename_i first found
      obtain ⟨firstOrdinary, before, after, ⟨split, earlier⟩⟩ := List.find?_eq_some_iff_append.mp found
      have firstNot : ¬ Laws.Flow.EventSubProcess first := fun sub => by
        rw [eventSubProcess_iff.mp sub] at firstOrdinary
        cases firstOrdinary
      suffices same : scope = first by rw [made, at_, found, same]; exact ⟨rfl, rfl⟩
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
    · rename_i missing
      rw [made, at_, missing, top_last canonical seated checked isTop]
      exact ⟨rfl, rfl⟩

/-- An Event Sub-Process a throw passes, with none but Event Sub-Processes inside it, is in the chain's leading run of them. -/
theorem passedOut_mem {program : Program} (canonical : Canonical program) {thrower : Element}
    (seated : thrower ∈ program.elements) {chain : List Element} (checked : chainOf program thrower = some chain)
    {passed : Element} (encloses : Laws.Flow.Ancestor program thrower passed) (sub : Laws.Flow.EventSubProcess passed)
    (inside : ∀ inner, Laws.Flow.Ancestor program thrower inner →
      Laws.Flow.Within program inner.header.id passed.header.id → Laws.Flow.EventSubProcess inner) :
    passed ∈ chain.takeWhile fun scope => ((scope.scope?).bind fun (_, payload) => payload.kind.start?).isSome := by
  obtain ⟨before, after, split⟩ := List.append_of_mem (ancestor_chain canonical seated checked encloses)
  have earlier : ∀ member ∈ before,
      (((member.scope?).bind fun (_, payload) => payload.kind.start?).isSome) = true := by
    intro member early
    obtain ⟨first, rest, parted⟩ := List.append_of_mem early
    have inChain : member ∈ chain := split ▸ List.mem_append_left _ early
    have whole : chain = first ++ member :: (rest ++ passed :: after) := by
      rw [split, parted, List.append_assoc, List.cons_append]
    obtain ⟨smaller, tail⟩ := ancestors_suffix ((chainOf_eq checked).1.symm.trans whole)
    have located := ancestors_found ((chainOf_eq checked).1 ▸ inChain)
    have deeper : passed ∈ rest ++ passed :: after := List.mem_append_right _ List.mem_cons_self
    cases named : member.header.parent with
    | none => rw [tail, named, ancestors_none] at deeper; cases deeper
    | some parent =>
      rw [tail, named] at deeper
      exact eventSubProcess_iff.mp (inside member (chain_ancestor canonical seated checked inChain)
        (ancestors_within located named deeper))
  rw [split, List.takeWhile_append_of_pos earlier, List.takeWhile_cons, ite_eq_left (eventSubProcess_iff.mp sub)]
  exact List.mem_append_right _ List.mem_cons_self

/-- A handler declared under a Scope of the chain whose records may reach it, `exitHandlers` lists. -/
theorem exitHandlers_mem {reading : Reading} {program : Program} (canonical : Canonical program) {chain : List Element}
    {exit : List Element} (made : Kernel.Admission.Flow.exitHandlers reading program chain = some exit) {scope found : Element}
    (member : scope ∈ chain) (declared : Laws.Flow.DeclaredIn program (program.children (some scope.header.id)) found)
    (picked : (handler reading found && Kernel.Admission.Flow.handedTo program (some scope.header.id) found) = true) :
    found ∈ exit := by
  induction chain generalizing exit with
  | nil => cases member
  | cons head rest ih =>
    simp only [Kernel.Admission.Flow.exitHandlers, List.foldr_cons] at made
    obtain ⟨later, rested, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨own, closed, rfl⟩ := Option.map_eq_some_iff.mp made
    rcases List.mem_cons.mp member with rfl | inside
    · exact List.mem_append_left _
        (List.mem_filter.mpr ⟨declaredChecked_sound canonical (fun _ child => Laws.IL.mem_children child) closed declared, picked⟩)
    · exact List.mem_append_right _ (ih rested inside)

theorem handlersChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {thrower : Element} (seated : thrower ∈ program.elements)
    {handlers : List Element} (checked : handlersChecked reading program thrower = some handlers) {found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ handlers := by
  obtain ⟨chain, chained, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨all, closed, made⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨isHandler, ⟨level, held, ⟨atLevel, declared, id, ⟨subject, seen, names, located, taken, handed⟩⟩⟩ |
    ⟨exits, scope, ⟨encloses, declared, id, ⟨subject, names, located, handed⟩⟩⟩⟩ := holds
  · obtain ⟨rfl, rfl⟩ := handlerLevel_eq canonical seated chained atLevel
    have inside := declaredChecked_sound canonical handlerLevel_mem closed declared
    have picked := handedTo_of names located handed
    have reached := fun (picked : Kernel.Admission.Flow.handedTo program seen found = true) =>
      Bool.and_eq_true_iff.mpr ⟨handler_of faithful isHandler, Bool.or_eq_true_iff.mpr (taken.imp (fun same => same ▸ picked)
        fun ⟨_, encloses, sub, ⟨inside, same⟩⟩ =>
          List.any_eq_true.mpr ⟨_, passedOut_mem canonical seated chained encloses sub inside, same ▸ picked⟩)⟩
    dsimp only at made
    split at made
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨inside, reached picked⟩)
    · cases made
      exact List.mem_filter.mpr ⟨inside, reached picked⟩
  · dsimp only at made
    rw [ite_eq_left (faithful.exitCompensates _ exits)] at made
    obtain ⟨exit, exited, rfl⟩ := Option.map_eq_some_iff.mp made
    exact List.mem_append_right _ (exitHandlers_mem canonical exited (ancestor_chain canonical seated chained encloses) declared
      (by simp only [handler_of faithful isHandler, handedTo_of names located handed, Bool.and_self]))

/-- The table of who begins which handler reads nothing of the table itself. -/
theorem handlersBegun_begins (reading : Reading) (program : Program) (begins : List (ElementId × List ElementId)) :
    Kernel.Admission.Flow.handlersBegun { reading with begins } program =
      Kernel.Admission.Flow.handlersBegun reading program := by
  unfold Kernel.Admission.Flow.handlersBegun Kernel.Admission.Flow.handlersChecked Kernel.Admission.Flow.exitHandlers
  rw [handler_begins]

/-- Where the table lists a throw, it lists every handler the law says the throw may begin: the entry is that of its settled
handlers. -/
theorem tabled_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {thrower : Element} (seated : thrower ∈ program.elements)
    {handlers : List ElementId} (listed : tabled reading thrower.header.id = some handlers) {found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found.header.id ∈ handlers := by
  have entry := tabled_mem listed
  rw [faithful.begins] at entry
  unfold Kernel.Admission.Flow.handlersBegun at entry
  obtain ⟨other, throws, made⟩ := List.mem_filterMap.mp entry
  obtain ⟨settled, checked, same⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨id, rfl⟩ := Prod.mk.injEq .. ▸ same
  cases unique canonical (List.mem_filter.mp throws).1 seated id
  exact List.mem_map.mpr ⟨found, handlersChecked_sound canonical faithful seated checked holds, rfl⟩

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
        rw [callersOf_of located]
        exact calls_callers member calls
      | @outward origin call process visit located member calls _ outer =>
        intro held
        refine outer (holdsId_mem canonical inside member (closed origin held call ?_))
        rw [callersOf_of located]
        exact calls_callers member calls
    obtain ⟨source, held, listed⟩ := key catcher start
    exact List.mem_flatMap.mpr ⟨source, held, listed⟩
  · cases rest

/-! ## One step of the walk -/

/-- What the checker takes a handler's completion to make of the throws is `fellows`, and then the table lists every throw. -/
private theorem fellows_checked {reading : Reading} {program : Program} (faithful : Faithful reading program) {element thrower : Element}
    {continued : List Kernel.Admission.Flow.Visit}
    (made : (if handler reading element then
        if (program.elements.filter reading.compensates).all fun thrower => (tabled reading thrower.header.id).isSome then
          some (Kernel.Admission.Flow.fellows reading program element) else none
      else some []) = some continued)
    (isHandler : Laws.Flow.Handler element) (member : thrower ∈ program.elements) (compensates : Laws.Flow.Compensates program thrower) :
    ∃ handlers, tabled reading thrower.header.id = some handlers ∧ Kernel.Admission.Flow.fellows reading program element = continued := by
  rw [ite_eq_left (handler_of faithful isHandler)] at made
  split at made
  · rename_i every
    obtain ⟨handlers, listed⟩ := Option.isSome_iff_exists.mp
      (List.all_eq_true.mp every _ (List.mem_filter.mpr ⟨member, faithful.compensates _ compensates⟩))
    exact ⟨handlers, listed, Option.some.inj made⟩
  · cases made

theorem besides_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {found : List Kernel.Admission.Flow.Visit} (checked : besidesChecked reading program element = some found)
    {visit : Laws.Flow.Visit} (besides : Laws.Flow.Besides program element visit) : ofLaw visit ∈ found := by
  simp only [Kernel.Admission.Flow.besidesChecked] at checked
  obtain ⟨compensated, compensatedMade, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨continued, continuedMade, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  cases besides with
  | compensated compensates holds =>
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [ite_eq_left (faithful.compensates _ compensates)] at compensatedMade
    obtain ⟨handlers, listed, made⟩ := Option.map_eq_some_iff.mp compensatedMade
    subst made
    have handled := handlersOf_seated holds
    exact List.mem_map.mpr ⟨_, List.mem_filterMap.mpr
      ⟨_, tabled_sound canonical faithful seated listed holds, canonical.element _ handled⟩, rfl⟩
  | @fellow thrower own begun isHandler member compensates ownHolds same holds =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    obtain ⟨handlers, listed, rfl⟩ := fellows_checked faithful continuedMade isHandler member compensates
    exact (fellows_mem (tabled_mem listed) (same ▸ tabled_sound canonical faithful member listed ownHolds)).1 _
      (handlersOf_seated holds) (handler_of faithful holds.1) (tabled_sound canonical faithful member listed holds)
  | @trigger thrower own isHandler member compensates ownHolds same =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    obtain ⟨handlers, listed, rfl⟩ := fellows_checked faithful continuedMade isHandler member compensates
    exact (fellows_mem (tabled_mem listed) (same ▸ tabled_sound canonical faithful member listed ownHolds)).2 _ member
      (faithful.compensates _ compensates) rfl
  | signalled caught => exact List.mem_append_right _ (signalsCaught_mem caught)

/-- What a raise the answer holds leads to, it holds: its own level's catchers and each Call it passes. -/
private theorem raise_steps {reading : Reading} {program : Program} (canonical : Canonical program) {found : Closure}
    (closed : ∀ raise ∈ found.raises, (raiseSteps reading program found.entries raise).any (·.all (took found)) = true)
    {element : Element} (seated : element ∈ program.elements) {top : Option ElementId}
    (held : took found (.raise (element, top)) = true) :
    ∃ own, localCatchers reading program element = some own ∧ ∀ task ∈ visiting own top ++
      Kernel.Admission.Flow.passed (Kernel.Admission.Flow.passing program found.entries (element, top)), took found task = true := by
  obtain ⟨⟨other, within⟩, inside, same⟩ := List.any_eq_true.mp held
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨id, rfl⟩ := same
  obtain ⟨steps, made, every⟩ := (Option.any_eq_true _ _).mp (closed _ inside)
  simp only [Kernel.Admission.Flow.raiseSteps, id, canonical.element element seated, Option.bind_some] at made
  obtain ⟨own, located, rfl⟩ := Option.map_eq_some_iff.mp made
  exact ⟨own, located, List.all_eq_true.mp every⟩

theorem passed_mem {calls : List Kernel.Admission.Flow.Raise} {call : Element} {top : Option ElementId}
    (inside : (call, top) ∈ calls) : Kernel.Admission.Flow.Task.visit (.passes call, top) ∈ Kernel.Admission.Flow.passed calls ∧
      Kernel.Admission.Flow.Task.raise (call, top) ∈ Kernel.Admission.Flow.passed calls := by
  rw [passed_eq]
  exact ⟨List.mem_flatMap.mpr ⟨_, inside, List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨_, inside, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

/-- A raise the answer holds, it holds every catcher of, each in its called instance: along the chain the raise lies in, a
path of the answer's entries, or outside every one through every Call (`CatcherAlong`). -/
theorem raised_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {found : Closure}
    (closed : ∀ raise ∈ found.raises, (raiseSteps reading program found.entries raise).any (·.all (took found)) = true)
    {chain tag : List ElementId} {element : Element} {visit : Laws.Flow.Visit}
    (catcher : Laws.Flow.CatcherAlong program chain element visit tag) :
    element ∈ program.elements → Chained found.entries chain → took found (.raise (element, chain.head?)) = true →
      took found (.visit (ofLaw visit, tag.head?)) = true ∧ Chained found.entries tag := by
  induction catcher with
  | blind catcher =>
    intro seated _ held
    refine ⟨?_, trivial⟩
    induction catcher with
    | here holds =>
      obtain ⟨own, located, every⟩ := raise_steps canonical closed seated held
      exact every _ (List.mem_append_left _ (visiting_mem (localCatchers_sound canonical faithful seated located holds)))
    | @caller element call process located member calls =>
      obtain ⟨_, _, every⟩ := raise_steps canonical closed seated held
      refine every _ (List.mem_append_right _ (passed_mem (passing_blind ?_)).1)
      rw [callersOf_of located]
      exact calls_callers member calls
    | @outward element call process visit located member calls _ outer =>
      obtain ⟨_, _, every⟩ := raise_steps canonical closed seated held
      refine outer member (every _ (List.mem_append_right _ (passed_mem (passing_blind ?_)).2))
      rw [callersOf_of located]
      exact calls_callers member calls
  | here holds =>
    intro seated chained held
    obtain ⟨own, located, every⟩ := raise_steps canonical closed seated held
    exact ⟨every _ (List.mem_append_left _ (visiting_mem (localCatchers_sound canonical faithful seated located holds))), chained⟩
  | passes located =>
    intro seated chained held
    obtain ⟨_, _, every⟩ := raise_steps canonical closed seated held
    exact ⟨every _ (List.mem_append_right _ (passed_mem (passing_within located chained.1)).1), chained.2⟩
  | outward located _ outer =>
    intro seated chained held
    obtain ⟨_, _, every⟩ := raise_steps canonical closed seated held
    exact outer (element?_mem located) chained.2
      (every _ (List.mem_append_right _ (passed_mem (passing_within located chained.1)).2))

theorem onward_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {element : Element} {visit : Laws.Flow.Visit}
    (onward : Laws.Flow.OnwardVisit program (lawWalk walk) element visit) :
    ofLaw visit ∈ onwardVisits reading program walk element :=
  onwardVisits_mem faithful continuing_mem continuing_nil onward

theorem entering_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {element : Element} {visit : Laws.Flow.Visit} (entered : Laws.Flow.Entering program element visit) :
    ofLaw visit ∈ entering reading program element :=
  entering_mem faithful routing_waits targets_mem entered

theorem written_of {set : NameSet} (holds : set.names ≠ [] ∨ set.all = true) : (!set.names.isEmpty || set.all) = true := by
  rcases holds with named | every
  · cases names : set.names with
    | nil => exact absurd names named
    | cons _ _ => simp only [List.isEmpty_cons, Bool.not_false, Bool.true_or]
  · simp only [every, Bool.or_true]

/-- What a visit writes by the law's account, admission's writes too (`writesIn`), and nothing else. -/
theorem writes_sound {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {chain : List ElementId} {written : Laws.Flow.Visit} {found : Footprint}
    (account : Laws.Flow.VisitFootprint program (lawWalk walk) chain written found)
    (writing : found.writes.names ≠ [] ∨ found.writes.all = true) :
    writesIn reading program walk (ofLaw written) = found.writes := by
  have runs : ∀ element, found = Laws.Flow.runFootprint program element →
      (running reading program element).footprint.writes = found.writes := by
    intro element made
    subst made
    rw [running_writes, faithful.writes]
    rfl
  rcases account with run | ⟨names, _, made⟩
  · cases written with
    | fires boundary =>
      have run : found = { writes := { names := catchWrites boundary.subscription } } := run
      subst run
      simp only [ofLaw, Kernel.Admission.Flow.writesIn, faithful.boundaryWrites]
    | passes element =>
      simp only [ofLaw, Kernel.Admission.Flow.writesIn]
      exact runs element run
    | completes element =>
      simp only [ofLaw, Kernel.Admission.Flow.writesIn]
      exact runs element run
    | released _ => exact run.elim
    | enters element =>
      rcases run with ⟨_, made⟩ | ⟨going, made⟩
      · subst made
        rcases writing with named | every
        · exact (named rfl).elim
        · cases every
      · simp only [ofLaw, Kernel.Admission.Flow.writesIn, stopsAt_eq, stop_false faithful going, Bool.false_eq_true, ite_false]
        exact runs element made
  · subst made
    rcases writing with named | every
    · exact (named rfl).elim
    · cases every

/-! ## Soundness -/

/-- A visit with the key of `element`'s beginning begins it. -/
private theorem entered_of_key {visit : Kernel.Admission.Flow.Visit} {element : Element}
    (same : visitKey visit = visitKey (ofLaw (.enters element))) : Kernel.Admission.Flow.entered visit = some element.header.id := by
  rw [ofLaw, visitKey_enters] at same
  cases visit with
  | enters begun => rw [visitKey_enters] at same; exact congrArg some (congrArg Prod.snd same)
  | completes => rw [visitKey_completes] at same; cases congrArg Prod.fst same
  | fires => rw [visitKey_fires] at same; cases congrArg Prod.fst same
  | passes => rw [visitKey_passes] at same; cases congrArg Prod.fst same
  | released => rw [visitKey_released] at same; cases congrArg Prod.fst same

/-- What `element`'s completion leads to, an answer that holds its steps holds (`OnwardAlong`, `BeyondAlong`). -/
private theorem completion_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk} {found : Closure}
    (climbs : ∀ raise ∈ found.raises, (raiseSteps reading program found.entries raise).any (·.all (took found)) = true)
    {element : Element} (seated : element ∈ program.elements) {chain tag : List ElementId} (chained : Chained found.entries chain)
    {after : List Kernel.Admission.Flow.Task}
    (made : completionSteps reading program walk found.entries chain.head? element = some after)
    (every : ∀ task ∈ after, took found task = true) {visit : Laws.Flow.Visit}
    (step : Laws.Flow.OnwardAlong program (lawWalk walk) chain element visit tag ∨
      Laws.Flow.BeyondAlong program chain element visit tag) :
    took found (.visit (ofLaw visit, tag.head?)) = true ∧ Chained found.entries tag := by
  unfold Kernel.Admission.Flow.completionSteps at made
  obtain ⟨others, beside, rfl⟩ := Option.map_eq_some_iff.mp made
  rcases step with onward | ⟨raises, catcher⟩ | ⟨rfl, besides⟩
  · exact ⟨every _ (List.mem_append_left _ (onwardAlong_mem faithful continuing_mem continuing_nil chained onward)),
      onward_chained chained onward⟩
  · refine raised_sound canonical faithful climbs catcher seated chained
      (every _ (List.mem_append_right _ (List.mem_append_left _ ?_)))
    simp only [faithful.raises _ raises, ite_true, List.mem_singleton]
  · exact ⟨every _ (List.mem_append_right _ (List.mem_append_right _
      (visiting_mem (besides_sound canonical faithful seated beside besides)))), trivial⟩

/-- An answer `walkChecked` accepts holds, by identifier and innermost Call, every visit the law's walk reaches from starts
among `begun`, and the chain of Calls the law gives it is a path along the answer's entries (`Laws.Flow.Walked`, `Chained`):
by induction, each rule's visit is among the checked successors (`visitSteps`, `entrySteps`, `raiseSteps`) of a member, or a
Conditional or a release an accepted writing member wakes. `waits` says that the admission walk may release whatever the
law's unit may. -/
theorem walkChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} {found : Closure}
    (checked : walkChecked reading program walk begun found = true)
    {unit : Laws.Flow.WorkUnit} (walked : unit.walk = lawWalk walk)
    (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {visit : Laws.Flow.Visit} {chain : List ElementId} (reached : Laws.Flow.Walked program unit visit chain) :
    (∃ member ∈ found.taken, visitKey member.1 = visitKey (ofLaw visit) ∧ member.2 = chain.head?) ∧
      Chained found.entries chain := by
  simp only [Kernel.Admission.Flow.walkChecked, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨beginsHeld, closed⟩, enters⟩, climbs⟩, releasing⟩, arming⟩ := checked
  have held : ∀ {visit : Kernel.Admission.Flow.Taken}, took found (.visit visit) = true →
      ∃ member ∈ found.taken, visitKey member.1 = visitKey visit.1 ∧ member.2 = visit.2 := fun holds => by
    obtain ⟨member, inside, same⟩ := List.any_eq_true.mp holds
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    exact ⟨member, inside, same⟩
  have seatedOf : ∀ {visit : Laws.Flow.Visit} {chain : List ElementId}, Laws.Flow.Walked program unit visit chain →
      Seated program visit :=
    walked_seated fun visit begins => (started visit begins).1
  have next : ∀ {visit : Laws.Flow.Visit} {top : Option ElementId}, Seated program visit →
      (∃ member ∈ found.taken, visitKey member.1 = visitKey (ofLaw visit) ∧ member.2 = top) →
        ∃ following, visitSteps reading program walk found.entries top (ofLaw visit) = some following ∧
          ∀ task ∈ following, took found task = true := by
    intro visit top seated ⟨member, inside, same, tagged⟩
    have closing := closed member inside
    rw [canonicalVisit_of_key canonical seated same, Option.bind_some, tagged] at closing
    obtain ⟨following, located, every⟩ := (Option.any_eq_true _ _).mp closing
    exact ⟨following, located, List.all_eq_true.mp every⟩
  have release : ∀ {written : Laws.Flow.Visit} {chain : List ElementId} {top : Option ElementId} {run : Footprint}
      {element : Element},
      Seated program written → (∃ member ∈ found.taken, visitKey member.1 = visitKey (ofLaw written) ∧ member.2 = top) →
        Laws.Flow.VisitFootprint program unit.walk chain written run → element ∈ program.elements →
          Laws.Flow.MayHold program element → (Laws.Flow.ReleaseReads program element).meets run.writes = true →
            (walk.mayWait element || found.taken.any fun other => Kernel.Admission.Flow.entered other.1 == some element.header.id) =
              true → (∃ member ∈ found.taken, visitKey member.1 = visitKey (ofLaw (.released element)) ∧
                member.2 = ([] : List ElementId).head?) ∧ Chained found.entries [] := by
    intro written chain top run element seated ⟨member, inside, same, _⟩ account hosted holds reads allowed
    have every := releasing member inside
    rw [canonicalVisit_of_key canonical seated same, Option.map_some, Option.getD_some,
      writes_sound faithful (walked ▸ account) (Laws.IL.NameSet.holds_of_meets reads)] at every
    exact ⟨held (visit := (ofLaw (.released element), none)) (every _ (visiting_mem
      (releasedBy_mem (mayWait := fun element => walk.mayWait element ||
        found.taken.any fun other => Kernel.Admission.Flow.entered other.1 == some element.header.id)
          hosted holds reads allowed))), trivial⟩
  induction reached with
  | start begins =>
    obtain ⟨_, first, inside, same⟩ := started _ begins
    obtain ⟨member, listed, key, tagged⟩ := held (visit := (first, none)) (beginsHeld _ (visiting_mem inside))
    exact ⟨⟨member, listed, key.trans same, tagged⟩, trivial⟩
  | @completes element chain visit tag earlier step reachedEarlier =>
    obtain ⟨member, chained⟩ := reachedEarlier
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .completes element) seated member
    simp only [ofLaw, Kernel.Admission.Flow.visitSteps] at located
    obtain ⟨after, made, rfl⟩ := Option.map_eq_some_iff.mp located
    rw [walked] at step
    rcases step with onward | beyond | ⟨ascends, nextInstance, rfl, rfl⟩
    · exact (completion_sound canonical faithful climbs seated chained made
        (fun task inside => every task (List.mem_append_left _ inside)) (.inl onward)).imp held id
    · exact (completion_sound canonical faithful climbs seated chained made
        (fun task inside => every task (List.mem_append_left _ inside)) (.inr beyond)).imp held id
    · have ascends : walk.ascends = true := ascends
      refine ⟨held (visit := (.enters element, tag.head?)) (every _ (List.mem_append_right _ ?_)), chained⟩
      simp only [ascends, faithful.nextInstance _ nextInstance, Bool.and_self, ite_true]
      exact visiting_mem List.mem_cons_self
  | @enters element chain visit tag earlier step reachedEarlier =>
    obtain ⟨member, chained⟩ := reachedEarlier
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .enters element) seated member
    simp only [ofLaw, Kernel.Admission.Flow.visitSteps] at located
    have entry : ∀ task ∈ visiting (entering reading program element) chain.head? ++
        (if (Kernel.Admission.Flow.calledEntry program element).isEmpty = true then []
          else [Kernel.Admission.Flow.Task.entry (element.header.id, chain.head?)]), took found task = true := by
      intro task inside
      split at located
      · cases located
        exact every task inside
      · obtain ⟨after, _, rfl⟩ := Option.map_eq_some_iff.mp located
        exact every task (List.mem_append_left _ inside)
    rw [walked] at step
    rcases step with ⟨entered, rfl⟩ | ⟨called, same⟩ | ⟨going, step⟩
    · exact ⟨held (entry _ (List.mem_append_left _ (visiting_mem (entering_sound faithful entered)))), chained⟩
    · have begins := calledEntry_mem called
      have entered : (element.header.id, chain.head?) ∈ found.entries := by
        refine List.contains_iff_mem.mp (entry (.entry (element.header.id, chain.head?)) (List.mem_append_right _ ?_))
        split
        · rename_i none
          rw [List.isEmpty_iff.mp none] at begins
          cases begins
        · exact List.mem_cons_self
      obtain ⟨steps, made, closed⟩ := (Option.any_eq_true _ _).mp (enters _ entered)
      simp only [Kernel.Admission.Flow.entrySteps, canonical.element element seated, Option.map_some, Option.some.injEq] at made
      subst made
      have closed := List.all_eq_true.mp closed
      split at same <;> subst same
      · rename_i onChain
        refine ⟨held (visit := (ofLaw visit, none)) (closed _ (List.mem_append_right _ ?_)), trivial⟩
        rw [recurs_of chained onChain]
        exact visiting_mem begins
      · exact ⟨held (closed _ (List.mem_append_left _ (visiting_mem begins))), entered, chained⟩
    · simp only [stopsAt_eq, stop_false faithful going, Bool.false_eq_true, ite_false] at located
      obtain ⟨after, made, rfl⟩ := Option.map_eq_some_iff.mp located
      exact (completion_sound canonical faithful climbs seated chained made
        (fun task inside => every task (List.mem_append_right _ inside)) step).imp held id
  | @released element chain earlier reachedEarlier =>
    obtain ⟨member, chained⟩ := reachedEarlier
    obtain ⟨following, located, every⟩ := next (visit := .released element) (seatedOf earlier) member
    simp only [ofLaw, Kernel.Admission.Flow.visitSteps, Option.some.injEq] at located
    subst located
    exact ⟨held (every _ (visiting_mem List.mem_cons_self)), chained⟩
  | @fires boundary chain flow target earlier outgoing targets reachedEarlier =>
    obtain ⟨member, chained⟩ := reachedEarlier
    obtain ⟨following, located, every⟩ := next (seatedOf earlier) member
    simp only [ofLaw, Kernel.Admission.Flow.visitSteps, Option.some.injEq] at located
    subst located
    exact ⟨held (every _ (visiting_mem (firedVisits_eq ▸ List.mem_map.mpr ⟨target, targets_mem outgoing targets, rfl⟩))), chained⟩
  | @arms written visit chain run earlier account writing caught reachedEarlier =>
    rcases arming with quiet | armed
    · exfalso
      obtain ⟨⟨member, inside, same, _⟩, _⟩ := reachedEarlier
      rw [walked] at account
      have writes := List.any_eq_false.mp (Bool.not_eq_eq_eq_not.mp quiet) member inside
      rw [canonicalVisit_of_key canonical (seatedOf earlier) same, Option.map_some, Option.getD_some,
        writes_sound faithful account writing] at writes
      exact writes (written_of writing)
    · exact ⟨held (visit := (ofLaw visit, none)) (armed _ (visiting_mem (conditionalCatches_mem caught))), trivial⟩
  | releases earlier account hosted holds reads beside reachedEarlier =>
    exact release (seatedOf earlier) reachedEarlier.1 account hosted holds reads
      (Bool.or_eq_true_iff.mpr (.inl (waits _ hosted beside)))
  | @releasesOwn written chain tag run element earlier account hosted holds reads _ reachedEarlier own =>
    refine release (seatedOf earlier) reachedEarlier.1 account hosted holds reads (Bool.or_eq_true_iff.mpr (.inr ?_))
    obtain ⟨⟨member, inside, same, _⟩, _⟩ := own
    exact List.any_eq_true.mpr ⟨member, inside, beq_iff_eq.mpr (entered_of_key same)⟩

/-- `checkedWalk`'s answer, when checked, holds every visit the law's walk reaches from its starts. -/
theorem checkedWalk_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (checked : (checkedWalk reading program walk begun).checked = true) {unit : Laws.Flow.WorkUnit}
    (walked : unit.walk = lawWalk walk) (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {visit : Laws.Flow.Visit} (reached : Laws.Flow.Reaches program unit visit) :
    ∃ member ∈ (checkedWalk reading program walk begun).taken, visitKey member.1 = visitKey (ofLaw visit) :=
  let ⟨_, walkedTo⟩ := reached
  let ⟨⟨member, inside, key, _⟩, _⟩ := walkChecked_sound canonical faithful checked walked waits started walkedTo
  ⟨member, inside, key⟩

/-- Two of the program's own visits with one identifier are one visit. -/
theorem owned_unique {program : Program} (canonical : Canonical program) {member : Kernel.Admission.Flow.Visit}
    {visit : Laws.Flow.Visit} (owned : Owned program member) (seated : Seated program visit)
    (same : Kernel.Admission.Flow.visitKey member = Kernel.Admission.Flow.visitKey (ofLaw visit)) : member = ofLaw visit := by
  obtain ⟨own, rfl, ownSeated⟩ := owned
  have first := canonicalVisit_of_key canonical seated same
  rw [canonicalVisit_of_key canonical ownSeated rfl] at first
  exact Option.some.inj first

/-- `checkedWalk`'s `exposed`, when checked, holds every element the law's walk begins or completes outside every called
instance a Call of the walk started (`Laws.Flow.Exposes`). A visit's key names its element alone, whose envelope the
clause reads, so the starts are the program's own (`Owned`). -/
theorem checkedWalk_exposed_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (checked : (checkedWalk reading program walk begun).checked = true) {unit : Laws.Flow.WorkUnit}
    (walked : unit.walk = lawWalk walk) (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (owned : ∀ visit ∈ begun, Owned program visit)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {element : Element} (exposes : Laws.Flow.Exposes program unit element) :
    element.header.id ∈ (checkedWalk reading program walk begun).exposed := by
  have taken {visit : Laws.Flow.Visit} (shared : Laws.Flow.Shared program unit visit) :
      (ofLaw visit, none) ∈ (closureWalk reading program walk begun).taken := by
    obtain ⟨⟨member, inside, key, tagged⟩, _⟩ := walkChecked_sound canonical faithful checked walked waits started shared
    have same := owned_unique canonical ((closureWalk_owns owned).1 member inside)
      (walked_seated (fun visit begins => (started visit begins).1) shared) key
    obtain ⟨_, _⟩ := member
    cases same; cases tagged; exact inside
  simp only [Kernel.Admission.Flow.checkedWalk]
  rcases exposes with begins | ⟨hosts, completes⟩
  · exact List.mem_filterMap.mpr ⟨_, taken begins, rfl⟩
  · exact List.mem_filterMap.mpr ⟨_, taken completes, by simp [ofLaw, Kernel.Admission.Flow.exposes, hosts]⟩

/-- The resumptions a checked closure lists are the program's own. -/
theorem checkedWalk_wakes {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} (owned : ∀ visit ∈ begun, Owned program visit) :
    ∀ visit ∈ (checkedWalk reading program walk begun).wakes, Owned program visit :=
  (closureWalk_owns (reading := reading) (walk := walk) owned).2

/-- The elements declared under a level are closed within the fuel `declaredChecked` gives them. -/
theorem declaredChecked_settled {reading : Reading} {program : Program} (ground : Grounded reading program) {level : List Element}
    (seated : ∀ element ∈ level, element ∈ program.elements) : (declaredChecked program level).isSome = true := by
  unfold Kernel.Admission.Flow.declaredChecked
  simp only
  split
  · rfl
  · rename_i open_
    refine absurd (Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun element atLevel => ?_,
      List.all_eq_true.mpr fun scope inside => ?_⟩) open_
    · exact holdsId_of_mem (declaredIn_of ground.canonical ground.headed ground.ended seated (.here atLevel))
    · cases has : scope.scope? with
      | none => rfl
      | some pair =>
        exact List.all_eq_true.mpr fun child held => holdsId_of_mem
          (declaredIn_of ground.canonical ground.headed ground.ended seated (.inside (declaredIn_sound inside) has held))

/-- `exitHandlers` settles every chain of an admitted program. -/
theorem exitHandlers_settled {reading : Reading} {program : Program} (ground : Grounded reading program) (chain : List Element) :
    (Kernel.Admission.Flow.exitHandlers reading program chain).isSome = true := by
  induction chain with
  | nil => rfl
  | cons head rest ih =>
    simp only [Kernel.Admission.Flow.exitHandlers, List.foldr_cons] at ih ⊢
    obtain ⟨later, rested⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨own, closed⟩ := Option.isSome_iff_exists.mp
      (declaredChecked_settled ground (fun _ child => Laws.IL.mem_children (parent := some head.header.id) child))
    rw [rested, Option.bind_some, closed, Option.map_some, Option.isSome_some]

/-- The table lists every throw of an admitted program with the handlers the law says it may begin. -/
theorem begins_handlers {reading : Reading} {program : Program} (ground : Grounded reading program) :
    BeginsHandlers reading program := fun thrower seated compensates => by
  obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ground.ended seated)
  obtain ⟨declared, settled⟩ := Option.isSome_iff_exists.mp
    (declaredChecked_settled ground (handlerLevel_mem (thrower := thrower) (chain := chain)))
  obtain ⟨handlers, checked⟩ : ∃ handlers, Kernel.Admission.Flow.handlersChecked reading program thrower = some handlers := by
    unfold Kernel.Admission.Flow.handlersChecked
    rw [chained, Option.bind_some, settled, Option.bind_some]
    split
    · obtain ⟨exit, exited⟩ := Option.isSome_iff_exists.mp (exitHandlers_settled ground chain)
      rw [exited, Option.map_some]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have entry : (thrower.header.id, handlers.map (·.header.id)) ∈ reading.begins := by
    rw [ground.faithful.begins]
    exact List.mem_filterMap.mpr
      ⟨thrower, List.mem_filter.mpr ⟨seated, ground.faithful.compensates _ compensates⟩, by rw [checked, Option.map_some]⟩
  obtain ⟨listed, tabled⟩ := Option.isSome_iff_exists.mp (tabled_isSome entry)
  exact ⟨listed, tabled, fun _ holds => tabled_sound ground.canonical ground.faithful seated tabled holds⟩

/-- A handler the law says a throw may begin, `handlersOf` lists. -/
theorem handlersOf_of {reading : Reading} {program : Program} (ground : Grounded reading program) {thrower found : Element}
    (seated : thrower ∈ program.elements) (compensates : Laws.Flow.Compensates program thrower)
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ Kernel.Admission.Flow.handlersOf reading program thrower :=
  let ⟨_, listed, lists⟩ := begins_handlers ground thrower seated compensates
  handlersOf_mem ground.canonical listed (handlersOf_seated holds) (lists _ holds)

/-- A catcher the law says a raise may reach, `catchers` lists. -/
theorem catchers_of {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit} (catcher : Laws.Flow.Catcher program element visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.catchers reading program element := by
  obtain ⟨origins, made⟩ := Option.isSome_iff_exists.mp (originsOf_settled (program := program) element)
  obtain ⟨_, owned, _⟩ := originsOf_sound seated made
  have level : ∀ {member : Element}, member ∈ program.elements → (localCatchers reading program member).isSome = true := by
    intro member inside
    unfold Kernel.Admission.Flow.localCatchers
    rw [Option.isSome_map]
    exact chainOf_settled ground.ended inside
  have settled : catchersChecked reading program element = some (origins.flatMap fun origin =>
      ((localCatchers reading program origin).getD []) ++ (callersOf program origin).map Kernel.Admission.Flow.Visit.passes) := by
    unfold Kernel.Admission.Flow.catchersChecked
    rw [made, Option.bind_some]
    exact ite_eq_left (List.all_eq_true.mpr fun origin held => level (owned origin held))
  obtain ⟨origin, held, listed⟩ := List.mem_flatMap.mp (catchersChecked_sound ground.canonical ground.faithful seated settled catcher)
  refine catchers_around made held ((List.mem_append.mp listed).imp (fun own => ?_) fun passed => ?_)
  · obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ground.ended (owned origin held))
    unfold Kernel.Admission.Flow.localCatchers at own
    rw [chained, Option.map_some, Option.getD_some] at own
    exact ⟨chain, chained, own⟩
  · obtain ⟨call, calls, same⟩ := List.mem_map.mp passed
    exact ⟨call, calls, same.symm⟩

/-- What the law says a completion makes beside its own way, `beyond` lists. -/
theorem beyond_of {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit} (beyond : Laws.Flow.Beyond program element visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.beyond reading program element true :=
  beyond_lists ground seated (catchers_of ground seated) (begins_handlers ground) beyond

/-! ## A law walk within an admission walk -/

theorem WalkWithin.refl (walk : Kernel.Admission.Flow.Walk) : WalkWithin (lawWalk walk) walk := ⟨fun _ => id, rfl, fun _ => id⟩

private theorem goes_on {law : Laws.Flow.Walk} {walk : Kernel.Admission.Flow.Walk} (within : WalkWithin law walk)
    {element : Element} (going : ¬ Laws.Flow.Stops law element) : ¬ Laws.Flow.Stops (lawWalk walk) element :=
  fun stopped => going ⟨within.stop element stopped.1, stopped.2⟩

private theorem withdraws_widen {law : Laws.Flow.Walk} {walk : Kernel.Admission.Flow.Walk} (within : WalkWithin law walk)
    {program : Program} {chain : List ElementId} {visit : Laws.Flow.Visit} {region : Laws.Flow.Region}
    (removed : Laws.Flow.VisitWithdraws program law chain visit region) :
    Laws.Flow.VisitWithdraws program (lawWalk walk) chain visit region := by
  cases visit with
  | enters element => exact removed.imp id fun ⟨going, escapes⟩ => ⟨goes_on within going, escapes⟩
  | completes element => exact removed
  | fires boundary => exact removed
  | passes element => exact removed
  | released element => exact removed

private theorem run_widen {law : Laws.Flow.Walk} {walk : Kernel.Admission.Flow.Walk} (within : WalkWithin law walk)
    {program : Program} {visit : Laws.Flow.Visit} {found : Footprint} (run : Laws.Flow.VisitRun program law visit found) :
    ∃ wider, Laws.Flow.VisitRun program (lawWalk walk) visit wider ∧ NamesWithin found.reads wider.reads ∧
      NamesWithin found.writes wider.writes := by
  cases visit with
  | enters element =>
    rcases run with ⟨_, rfl⟩ | ⟨going, rfl⟩
    · by_cases stopped : Laws.Flow.Stops (lawWalk walk) element
      · exact ⟨_, .inl ⟨stopped, rfl⟩, .refl _, .refl _⟩
      · exact ⟨_, .inr ⟨stopped, rfl⟩, beginReads_within, .empty _⟩
    · exact ⟨_, .inr ⟨goes_on within going, rfl⟩, .refl _, .refl _⟩
  | completes element => exact ⟨found, run, .refl _, .refl _⟩
  | fires boundary => exact ⟨found, run, .refl _, .refl _⟩
  | passes element => exact ⟨found, run, .refl _, .refl _⟩
  | released element => cases run

/-- What a visit of the law's walk reads and writes, a wider walk's visit does: where the law stops and the wider walk does
not, the element's whole run stands for what it reads as it begins. -/
private theorem account_widen {law : Laws.Flow.Walk} {walk : Kernel.Admission.Flow.Walk} (within : WalkWithin law walk)
    {program : Program} {chain : List ElementId} {visit : Laws.Flow.Visit} {found : Footprint}
    (account : Laws.Flow.VisitFootprint program law chain visit found) :
    ∃ wider, Laws.Flow.VisitFootprint program (lawWalk walk) chain visit wider ∧ NamesWithin found.reads wider.reads ∧
      NamesWithin found.writes wider.writes := by
  rcases account with run | ⟨names, lifetime | woken, made⟩
  · obtain ⟨wider, ran, more⟩ := run_widen within run
    exact ⟨wider, .inl ran, more⟩
  · refine ⟨found, .inr ⟨names, .inl ?_, made⟩, .refl _, .refl _⟩
    cases lifetime with
    | opens held conditioned => exact .opens held conditioned
    | evaluates held => exact .evaluates held
    | runsThrough going held conditioned => exact .runsThrough (goes_on within going) held conditioned
    | completes held conditioned => exact .completes held conditioned
    | removes removed removes located carries conditioned =>
      exact .removes (withdraws_widen within removed) removes located carries conditioned
  · obtain ⟨run, caught, subscription, ⟨trigger, ran, waits, ⟨truth, rest⟩⟩⟩ := woken
    obtain ⟨wider, ran, -, more⟩ := run_widen within ran
    refine ⟨found, .inr ⟨names, .inr ⟨wider, caught, subscription, trigger, ran, waits, ?_, rest⟩, made⟩, .refl _, .refl _⟩
    obtain ⟨own, guarding, has, ⟨conditioned, filtered, meets⟩⟩ := truth
    exact ⟨own, guarding, has, conditioned, fun name named => more.2 name (filtered name named),
      meets.imp id (Laws.IL.NameSet.meets_mono more.1 more.2)⟩

/-- A visit a unit reaches, the same unit with the admission walk's wider reading reaches too. -/
theorem walked_widen {program : Program} {unit : Laws.Flow.WorkUnit} {walk : Kernel.Admission.Flow.Walk}
    (within : WalkWithin unit.walk walk) {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) :
    Laws.Flow.Walked program { unit with walk := lawWalk walk } visit chain := by
  have onward : ∀ {element : Element} {chain tag : List ElementId} {visit : Laws.Flow.Visit},
      Laws.Flow.OnwardAlong program unit.walk chain element visit tag →
        Laws.Flow.OnwardAlong program (lawWalk walk) chain element visit tag := by
    intro element chain tag visit step
    cases step with
    | blind step =>
      refine .blind ?_
      cases step with
      | next continues => exact .next continues
      | parent up nowhere quiet named into located =>
        exact .parent (within.ascends.symm.trans up) nowhere quiet named (within.into _ into) located
      | caller up nowhere quiet parentless processed member calls into =>
        exact .caller (within.ascends.symm.trans up) nowhere quiet parentless processed member calls (within.into _ into)
    | next continues => exact .next continues
    | parent up nowhere quiet named into located =>
      exact .parent (within.ascends.symm.trans up) nowhere quiet named (within.into _ into) located
    | starter up nowhere quiet parentless into located =>
      exact .starter (within.ascends.symm.trans up) nowhere quiet parentless (within.into _ into) located
  induction reached with
  | start begins => exact .start begins
  | completes _ step ih =>
    refine .completes ih ?_
    rcases step with step | beyond | ⟨up, rest⟩
    · exact .inl (onward step)
    · exact .inr (.inl beyond)
    · exact .inr (.inr ⟨within.ascends.symm.trans up, rest⟩)
  | enters _ step ih =>
    refine .enters ih ?_
    rcases step with entered | called | ⟨going, step⟩
    · exact .inl entered
    · exact .inr (.inl called)
    · exact .inr (.inr ⟨goes_on within going, step.imp onward id⟩)
  | fires _ outgoing targets ih => exact .fires ih outgoing targets
  | released _ ih => exact .released ih
  | arms _ account writing caught ih =>
    obtain ⟨wider, held, -, more⟩ := account_widen within account
    refine .arms ih held ?_ caught
    by_cases every : wider.writes.all = true
    · exact .inr every
    · refine .inl ?_
      rcases writing with some_ | all
      · obtain ⟨name, _, named⟩ := List.exists_cons_of_ne_nil some_
        exact List.ne_nil_of_mem ((more.2 name (.inr (named ▸ List.mem_cons_self))).resolve_left every)
      · exact absurd (more.1 all) every
  | releases _ account hosted holds reads beside ih =>
    obtain ⟨wider, held, -, more⟩ := account_widen within account
    exact .releases ih held hosted holds (Laws.IL.NameSet.meets_mono more.1 more.2 reads) beside
  | releasesOwn _ account hosted holds reads _ ih own =>
    obtain ⟨wider, held, -, more⟩ := account_widen within account
    exact .releasesOwn ih held hosted holds (Laws.IL.NameSet.meets_mono more.1 more.2 reads) own

/-! ## The account of a unit -/

/-- `closure` holds all `account` says of a unit: every name it reads and writes, every region it may remove, every element
it begins or completes outside its own called instances or a use of the thing standing there, every use, and the elements whose beginning
and completion open and end things. -/
structure Covers (program : Program) (account : Laws.Flow.Account) (closure : Kernel.Admission.Flow.Closure) : Prop where
  footprint : ∀ found, account.footprint found →
    NamesWithin found.reads closure.footprint.reads ∧ NamesWithin found.writes closure.footprint.writes
  withdraws : ∀ region, account.withdraws region → ∃ withdrawal ∈ closure.withdraws, regionOf withdrawal = region
  exposed : ∀ id, account.exposed id → id ∈ closure.exposed ∨ ∃ use ∈ closure.uses, use.id = id
  uses : ∀ used, account.uses used → ∃ use ∈ closure.uses,
    (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true)
  opened : ∀ id, account.opens (.subscriptions id) → id ∈ closure.begun
  recorded : ∀ id, account.opens (.records id) → ∃ done ∈ closure.completed, done = id ∨ Laws.Flow.Encompasses program done id
  ended : ∀ id, account.ends (.subscriptions id) →
    id ∈ closure.completed ∧ (program.element? id).any (·.envelope?.isSome) = true
  kept : ∀ id, ¬ account.ends (.records id)


theorem checkedWalk_taken {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} :
    (checkedWalk reading program walk begun).taken = (closureWalk reading program walk begun).taken := by rfl

theorem checkedWalk_begun {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} :
    (checkedWalk reading program walk begun).begun = (closureWalk reading program walk begun).begun := by rfl

theorem checkedWalk_completed {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} :
    (checkedWalk reading program walk begun).completed = (closureWalk reading program walk begun).completed := by rfl

/-- What an escaping Error's end of the instance adds to the walk's account, it reads. -/
theorem checkedWalk_writes {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} :
    (checkedWalk reading program walk begun).footprint.writes = (closureWalk reading program walk begun).footprint.writes :=
  footprint_reads _ _

section
variable {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit}
  {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit walk begun)
  (checked : (checkedWalk reading program walk begun).checked = true)
include ground follows checked

/-- Every visit the law's unit reaches, the checked walk took and counted, in the innermost called instance of its chain, a
path along the walk's entries. -/
theorem walked_counted {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) :
    Seated program visit ∧ Chained (closureWalk reading program walk begun).entries chain ∧
      (ofLaw visit, chain.head?) ∈ (closureWalk reading program walk begun).taken ∧
        Counted reading program walk (closureWalk reading program walk begun) (ofLaw visit) := by
  have wide := walked_widen follows.within reached
  have seated : Seated program visit := walked_seated (fun visit begins => (follows.started visit begins).1) reached
  obtain ⟨⟨member, inside, key, tagged⟩, chained⟩ := walkChecked_sound ground.canonical ground.faithful checked
    (unit := { unit with walk := lawWalk walk }) rfl follows.waits
    (fun visit begins => ⟨(follows.started visit begins).1, _, (follows.started visit begins).2, rfl⟩) wide
  have same := owned_unique ground.canonical ((closureWalk_owns follows.owned).1 member inside) seated key
  have taken : (ofLaw visit, chain.head?) ∈ (closureWalk reading program walk begun).taken := by
    obtain ⟨_, _⟩ := member
    cases same; cases tagged; exact inside
  exact ⟨seated, chained, taken, closureWalk_counts.1 _ taken⟩

/-- A region a visit of the unit removes, the checked walk lists, and it read what the removal ends. -/
theorem withdraws_covered {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) {region : Laws.Flow.Region}
    (removed : Laws.Flow.VisitWithdraws program unit.walk chain visit region) :
    ∃ withdrawal ∈ (checkedWalk reading program walk begun).withdraws, regionOf withdrawal = region ∧
      ∃ withdrawals, withdrawal ∈ withdrawals ∧ NamesWithin (Kernel.Admission.Flow.endedBy reading program withdrawals)
        (checkedWalk reading program walk begun).footprint.reads := by
  obtain ⟨seated, chained, taken, counted⟩ := walked_counted ground follows checked reached
  obtain ⟨withdrawal, either, same⟩ := withdraws_removed ground seated chained taken (withdraws_widen follows.within removed)
  rcases either with own | escapes
  · exact ⟨withdrawal, List.mem_append_right _ (counted.removed withdrawal own), same, _, own,
      counted.ended.trans (footprint_left _ _).1⟩
  · exact ⟨withdrawal, List.mem_append_left _ escapes, same, _, escapes,
      (footprint_right _ { reads := Kernel.Admission.Flow.endedBy reading program _ }).1⟩

theorem footprint_covered {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) {found : Footprint}
    (account : Laws.Flow.VisitFootprint program unit.walk chain visit found) :
    NamesWithin found.reads (checkedWalk reading program walk begun).footprint.reads ∧
      NamesWithin found.writes (checkedWalk reading program walk begun).footprint.writes := by
  rw [checkedWalk_writes]
  obtain ⟨seated, _, _, counted⟩ := walked_counted ground follows checked reached
  have more : ∀ {names : NameSet}, NamesWithin names (closureWalk reading program walk begun).footprint.reads →
      NamesWithin names (checkedWalk reading program walk begun).footprint.reads := fun within =>
    within.trans (footprint_left _ _).1
  have runs : ∀ {run : Footprint}, Laws.Flow.VisitRun program (lawWalk walk) visit run →
      NamesWithin run.reads (closureWalk reading program walk begun).footprint.reads ∧
        NamesWithin run.writes (closureWalk reading program walk begun).footprint.writes := fun run =>
    let ⟨reads, writes⟩ := run_counted ground.faithful run
    ⟨reads.trans counted.reads, writes.trans counted.writes⟩
  rcases account with run | ⟨names, read, rfl⟩
  · obtain ⟨wider, ran, reads, writes⟩ := run_widen follows.within run
    exact ⟨more (reads.trans (runs ran).1), writes.trans (runs ran).2⟩
  refine ⟨?_, .empty _⟩
  rcases read with lifetime | woken
  · cases lifetime with
    | opens held conditioned =>
      exact more ((((subscriptionNames_holds (heldSubscriptions_mem held)).1 _ conditioned).left).trans counted.lifetime)
    | evaluates held =>
      exact more ((((subscriptionNames_holds (heldSubscriptions_mem held)).2 rfl).left).trans counted.lifetime)
    | @runsThrough element _ _ going held conditioned =>
      have goes : stopsAt reading walk element = false :=
        stopsAt_eq ▸ stop_false ground.faithful (goes_on follows.within going)
      have lifetime := counted.lifetime
      simp only [ofLaw, lifetimeNames, goes, Bool.false_eq_true, ite_false] at lifetime
      exact more ((((subscriptionNames_holds (heldSubscriptions_mem held)).1 _ conditioned).right).trans lifetime)
    | completes held conditioned =>
      exact more (((subscriptionNames_holds (heldSubscriptions_mem held)).1 _ conditioned).trans counted.lifetime)
    | removes removed removes located carries conditioned =>
      obtain ⟨withdrawal, _, rfl, ⟨_, inside, ended⟩⟩ := withdraws_covered ground follows checked reached removed
      exact (endedBy_holds ground.canonical ground.faithful (begins_handlers ground) inside removes located carries conditioned).trans ended
  · obtain ⟨run, caught, subscription, ⟨trigger, ran, waits, ⟨truth, has, conditioned, rfl⟩⟩⟩ := woken
    obtain ⟨wider, ran, _, writes⟩ := run_widen follows.within ran
    exact more ((wokenReads_holds (writes.trans (runs ran).2) waits truth has conditioned).trans closureWalk_counts.2)

/-- What the unit runs, the checked walk completed. -/
theorem acts_counted {element : Element} (act : Laws.Flow.Acts program unit element) :
    element ∈ program.elements ∧ element.header.id ∈ (checkedWalk reading program walk begun).completed := by
  rcases act with ⟨chain, reached⟩ | ⟨⟨chain, reached⟩, going⟩ <;>
    obtain ⟨seated, _, _, counted⟩ := walked_counted ground follows checked reached
  · exact ⟨seated, counted.completed element (.inl rfl)⟩
  · exact ⟨seated, counted.completed element
      (.inr ⟨rfl, stopsAt_eq ▸ stop_false ground.faithful (goes_on follows.within going)⟩)⟩

/-- What the unit begins or completes outside every called instance of its own, the checked walk exposes. -/
theorem exposes_counted {element : Element} (exposes : Laws.Flow.Exposes program unit element) :
    element.header.id ∈ (checkedWalk reading program walk begun).exposed :=
  checkedWalk_exposed_sound ground.canonical ground.faithful checked (unit := { unit with walk := lawWalk walk }) rfl follows.waits
    follows.owned (fun visit begins => ⟨(follows.started visit begins).1, _, (follows.started visit begins).2, rfl⟩)
    (exposes.imp (walked_widen follows.within) (.imp id (walked_widen follows.within)))

/-- **A checked closure covers the account of its unit.** -/
theorem checkedWalk_covers : Covers program (unit.account program) (checkedWalk reading program walk begun) := by
  have acts {element : Element} := acts_counted ground follows checked (element := element)
  have uses : ∀ used, unit.uses program used → ∃ use ∈ (checkedWalk reading program walk begun).uses,
      (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true) := by
    intro used uses
    refine usesOf_sound ground.faithful routing_waits (acts := Laws.Flow.Acts program unit) (names := Laws.Flow.Writing program unit)
      (fun element act => ⟨ground.canonical.element element (acts act).1, (acts act).2⟩) ?_ ?_ uses
    · rintro names ⟨visit, chain, found, reached, account, rfl⟩
      exact checkedWalk_writes ▸ (footprint_covered ground follows checked reached account).2
    · exact fun element found act compensates handles => handlersOf_of ground (acts act).1 compensates handles
  exact {
    footprint := fun found ⟨visit, chain, reached, account⟩ =>
      footprint_covered ground follows checked reached account
    withdraws := fun region ⟨visit, chain, reached, removed⟩ =>
      let ⟨withdrawal, inside, same, _⟩ := withdraws_covered ground follows checked reached removed
      ⟨withdrawal, inside, same⟩
    exposed := fun id exposed => by
      rcases exposed with ⟨element, rfl, exposes⟩ | ⟨used, acted, rfl⟩
      · exact .inl (exposes_counted ground follows checked exposes)
      · obtain ⟨use, inside, thing, _⟩ := uses used acted
        refine .inr ⟨use, inside, ?_⟩
        rw [← thing]
        simp only [useOf]
        split <;> rfl
    uses
    opened := fun id ⟨element, same, chain, reached⟩ => by
      obtain ⟨_, _, _, counted⟩ := walked_counted ground follows checked reached
      exact same ▸ (counted.begun element rfl).1
    recorded := fun id ⟨element, act, records⟩ => ⟨element.header.id, (acts act).2, records⟩
    ended := fun id ⟨element, same, hosts, act⟩ => by
      subst same
      exact ⟨(acts act).2, by simp only [ground.canonical.element element (acts act).1, Option.any_some, hosts]⟩
    kept := fun _ none => none }

/-- A unit a token of which may end, the checked closure says so (`InstanceClosure.completes`). -/
theorem checkedWalk_ends (ends : Laws.Flow.Ends program unit) : (checkedWalk reading program walk begun).ends = true := by
  obtain ⟨element, ⟨chain, reached⟩, going, ⟨nowhere, childless⟩⟩ := ends
  obtain ⟨_, _, _, counted⟩ := walked_counted ground follows checked reached
  refine counted.ends element rfl (stopsAt_eq ▸ stop_false ground.faithful (goes_on follows.within going)) ?_
  unfold endsHere
  rw [continuing_nil nowhere, List.nil_append, begunInside_eq]
  cases typed : element.scope? with
  | none => rfl
  | some found =>
    obtain ⟨header, payload⟩ := found
    simp only [Option.map_some, Option.getD_some, List.isEmpty_iff]
    exact List.eq_nil_iff_forall_not_mem.mpr fun child inside =>
      childless header payload child typed (enteredChildren_iff.mp inside)

end

/-- Where the law's walk stops at an element, admission's does too, but where the law knows a closing join admission
missed: nothing a broadcast resumes hangs on a Gateway. -/
@[expose] def HaltsWith (reading : Reading) (program : Program) (law : Laws.Flow.Walk) (walk : Kernel.Admission.Flow.Walk) : Prop :=
  ∀ element ∈ program.elements, Laws.Flow.Stops law element →
    stopsAt reading walk element = true ∨ (element.event? = none ∧ element.envelope? = none)

/-- Every resumption the law says a unit leaves open, its checked closure lists. -/
theorem wakes_listed {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit}
    {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit walk begun)
    (checked : (checkedWalk reading program walk begun).checked = true) (halts : HaltsWith reading program unit.walk walk)
    {visit : Laws.Flow.Visit} (woken : Laws.Flow.Wakes program unit visit) :
    Seated program visit ∧ ofLaw visit ∈ (checkedWalk reading program walk begun).wakes := by
  obtain ⟨element, ⟨_, reached⟩, opens⟩ := woken
  obtain ⟨seated, _, _, counted⟩ := walked_counted ground follows checked reached
  have listed := opened_mem (halts element seated) opens
  refine ⟨?_, (counted.begun element rfl).2 _ listed⟩
  obtain ⟨own, same, held⟩ := opened_own seated _ listed
  cases own <;> cases visit <;> cases same <;> exact held

end Kernel.Laws.Admission.Flow
