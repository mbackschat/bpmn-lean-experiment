module

public import Kernel.Admission.Flow.Check
public import Kernel.Laws.Admission.Flow.Closure
public import Kernel.Laws.Admission.Flow.Seated
import all Kernel.Admission.Flow.Check

/-! # Laws of flow admission: the walk checker is sound for the declarative walk

KD4: admission's closure walk is an untrusted search, and `Kernel.Admission.Flow.walkChecked` accepts its answer only
when it is closed under the walk's rules. `walkChecked_sound` proves that an accepted answer holds every visit
`Kernel.Laws.Flow.Walked` reaches, with the called instances it lies in, by induction on `Walked`, with no fuel or
termination argument: a search cut short by its fuel fails the check. `checkedWalk_exposed_sound` reads `exposed` off
that answer. A raise inside a called instance is read along the Calls that started it (`catchersAlong_sound`). The
recursive rules are read from lists checked closed under one step: a parent chain (`ancestor_chain`), a declared set
(`declaredChecked_sound`) and the Calls a raise passes outward (`catchersChecked_sound`, the Call-recursion account of
`Catcher.outward`). The same closed sets settle a region's removal (`removesChecked_sound`,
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
open Kernel.Admission.Flow (Reading besidesChecked callersOf canonicalVisit catchersChecked chainOf checkedWalk
  closureWalk contribution declaredChecked entering handler handlerLevel handlersChecked holdsId localCatchers
  onwardVisits signalled visitKey walkChecked walkNext writesIn)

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

theorem handlersChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {thrower : Element} (seated : thrower ∈ program.elements)
    {handlers : List Element} (checked : handlersChecked reading program thrower = some handlers) {found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ handlers := by
  obtain ⟨isHandler, level, held, ⟨atLevel, declared, id, ⟨subject, names, located, handed⟩⟩⟩ := holds
  obtain ⟨chain, chained, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨all, closed, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  obtain ⟨rfl, rfl⟩ := handlerLevel_eq canonical seated chained atLevel
  exact List.mem_filter.mpr ⟨declaredChecked_sound canonical handlerLevel_mem closed declared,
    by simp only [handler_of faithful isHandler, handedTo_of names located handed, Bool.and_self]⟩

/-- Where the checker settles the handlers a throw may begin, the walk's bare search found the same. -/
theorem handlersOf_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {thrower : Element} (seated : thrower ∈ program.elements)
    {handlers : List Element} (checked : handlersChecked reading program thrower = some handlers) {found : Element}
    (holds : Laws.Flow.HandlersOf program thrower found) : found ∈ Kernel.Admission.Flow.handlersOf reading program thrower := by
  have inside := handlersChecked_sound canonical faithful seated checked holds
  obtain ⟨chain, chained, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨all, closed, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  rw [(chainOf_eq chained).1] at closed inside
  simp only [Kernel.Admission.Flow.declaredChecked] at closed
  split at closed
  · cases closed
    rw [handlersOf_eq]
    exact inside
  · cases closed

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
        rwa [holdsId_congr same] at ownIn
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
        rwa [holdsId_congr same] at ownIn
      refine List.mem_flatMap.mpr ⟨_, chosen, ?_⟩
      simp only [located, Option.getD_some, holdsOwn, ite_true]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · cases continuedMade
  | signalled caught => exact List.mem_append_right _ (signalsCaught_mem caught)

/-- A raise's catchers along the called instances `chain` names are in the checked list, each with its chain: its own
level's, the innermost instance's Call, passed, and that Call's along the rest (`CatcherAlong`). -/
theorem catchersAlong_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {chain tag : List ElementId} {element : Element} {visit : Laws.Flow.Visit}
    (catcher : Laws.Flow.CatcherAlong program chain element visit tag) :
    element ∈ program.elements → ∀ {found : List Kernel.Admission.Flow.Taken},
      Kernel.Admission.Flow.catchersAlongChecked reading program element chain = some found → (ofLaw visit, tag) ∈ found := by
  induction catcher with
  | blind catcher =>
    intro seated found checked
    simp only [Kernel.Admission.Flow.catchersAlongChecked] at checked
    obtain ⟨catchers, located, made⟩ := Option.map_eq_some_iff.mp checked
    subst made
    exact List.mem_map.mpr ⟨_, catchersChecked_sound canonical faithful seated located catcher, rfl⟩
  | @here id rest element visit holds =>
    intro seated found checked
    simp only [Kernel.Admission.Flow.catchersAlongChecked] at checked
    obtain ⟨own, located, tail⟩ := Option.bind_eq_some_iff.mp checked
    have inner : (ofLaw visit, id :: rest) ∈ own.map (·, id :: rest) :=
      List.mem_map.mpr ⟨_, localCatchers_sound canonical faithful seated located holds, rfl⟩
    split at tail
    · obtain ⟨outer, _, made⟩ := Option.map_eq_some_iff.mp tail
      subst made
      exact List.mem_append_left _ inner
    · simp only [Option.some.injEq] at tail
      subst tail
      exact inner
  | @passes id rest element call located =>
    intro seated found checked
    simp only [Kernel.Admission.Flow.catchersAlongChecked, located] at checked
    obtain ⟨own, _, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨outer, _, made⟩ := Option.map_eq_some_iff.mp tail
    subst made
    exact List.mem_append_right _ List.mem_cons_self
  | @outward id rest chain element call visit located _ outer =>
    intro seated found checked
    simp only [Kernel.Admission.Flow.catchersAlongChecked, located] at checked
    obtain ⟨own, _, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨found', made', made⟩ := Option.map_eq_some_iff.mp tail
    subst made
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (outer (element?_mem located) made'))

/-- What a completion makes beside its own way, along the called instances `chain` names, is in the checked list, each
visit with its chain (`BeyondAlong`). -/
theorem beyondAlong_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {element : Element} (seated : element ∈ program.elements)
    {chain tag : List ElementId} {found : List Kernel.Admission.Flow.Taken}
    (checked : Kernel.Admission.Flow.beyondAlongChecked reading program element chain = some found)
    {visit : Laws.Flow.Visit} (beyond : Laws.Flow.BeyondAlong program chain element visit tag) :
    (ofLaw visit, tag) ∈ found := by
  simp only [Kernel.Admission.Flow.beyondAlongChecked] at checked
  obtain ⟨raised, raisedMade, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨others, othersMade, made⟩ := Option.map_eq_some_iff.mp rest
  subst made
  rcases beyond with ⟨raises, catcher⟩ | ⟨rfl, besides⟩
  · refine List.mem_append_left _ ?_
    split at raisedMade
    · exact catchersAlong_sound canonical faithful catcher seated raisedMade
    · rename_i quiet
      exact absurd (faithful.raises _ raises) quiet
  · exact List.mem_append_right _
      (List.mem_map.mpr ⟨_, besides_sound canonical faithful seated othersMade besides, rfl⟩)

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
      (contribution reading program element).footprint.writes = found.writes := by
    intro element made
    subst made
    rw [contribution_writes, faithful.writes]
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
      · simp only [ofLaw, Kernel.Admission.Flow.writesIn, stop_false faithful going, Bool.false_eq_true, ite_false]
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

/-- An answer `walkChecked` accepts holds, by identifier and chain, every visit the law's walk reaches from starts among
`begun`, in whatever called instance (`Laws.Flow.Walked`): by induction, each rule's visit is among the checked
successors (`walkNext`) of a member, or a Conditional or a release an accepted writing member wakes. `waits` says that
the admission walk may release whatever the law's unit may. -/
theorem walkChecked_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} {taken : List Kernel.Admission.Flow.Taken}
    (checked : walkChecked reading program walk begun taken = true)
    {unit : Laws.Flow.WorkUnit} (walked : unit.walk = lawWalk walk)
    (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {visit : Laws.Flow.Visit} {chain : List ElementId} (reached : Laws.Flow.Walked program unit visit chain) :
    ∃ member ∈ taken, visitKey member.1 = visitKey (ofLaw visit) ∧ member.2 = chain := by
  simp only [Kernel.Admission.Flow.walkChecked, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨⟨beginsHeld, closed⟩, releasing⟩, arming⟩ := checked
  have held : ∀ {visit : Kernel.Admission.Flow.Taken},
      taken.any (fun found => visitKey found.1 == visitKey visit.1 && found.2 == visit.2) = true →
        ∃ member ∈ taken, visitKey member.1 = visitKey visit.1 ∧ member.2 = visit.2 := fun holds => by
    obtain ⟨member, inside, same⟩ := List.any_eq_true.mp holds
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    exact ⟨member, inside, same⟩
  have seatedOf : ∀ {visit : Laws.Flow.Visit} {chain : List ElementId}, Laws.Flow.Walked program unit visit chain →
      Seated program visit :=
    walked_seated fun visit begins => (started visit begins).1
  have next : ∀ {visit : Laws.Flow.Visit} {chain : List ElementId}, Seated program visit →
      (∃ member ∈ taken, visitKey member.1 = visitKey (ofLaw visit) ∧ member.2 = chain) →
        ∃ following, walkNext reading program walk chain (ofLaw visit) = some following ∧
          ∀ successor ∈ following, ∃ member ∈ taken, visitKey member.1 = visitKey successor.1 ∧
            member.2 = successor.2 := by
    intro visit chain seated ⟨member, inside, same, tagged⟩
    have closing := closed member inside
    rw [canonicalVisit_of_key canonical seated same, Option.bind_some, tagged] at closing
    obtain ⟨following, located, every⟩ := (Option.any_eq_true _ _).mp closing
    exact ⟨following, located, fun successor listed => held (List.all_eq_true.mp every successor listed)⟩
  have release : ∀ {written : Laws.Flow.Visit} {chain : List ElementId} {found : Footprint} {element : Element},
      Seated program written → (∃ member ∈ taken, visitKey member.1 = visitKey (ofLaw written) ∧ member.2 = chain) →
        Laws.Flow.VisitFootprint program unit.walk chain written found → element ∈ program.elements →
          Laws.Flow.MayHold program element → (Laws.Flow.ReleaseReads program element).meets found.writes = true →
            (walk.mayWait element || taken.any fun found => Kernel.Admission.Flow.entered found.1 == some element.header.id) =
              true → ∃ member ∈ taken, visitKey member.1 = visitKey (ofLaw (.released element)) ∧ member.2 = [] := by
    intro written chain found element seated ⟨member, inside, same, _⟩ account hosted holds reads allowed
    have every := releasing member inside
    rw [canonicalVisit_of_key canonical seated same, Option.map_some, Option.getD_some,
      writes_sound faithful (walked ▸ account) (Laws.IL.NameSet.holds_of_meets reads)] at every
    exact held (visit := (ofLaw (.released element), []))
      (every _ (releasedBy_mem (mayWait := fun element => walk.mayWait element ||
        taken.any fun found => Kernel.Admission.Flow.entered found.1 == some element.header.id) canonical hosted holds reads allowed))
  induction reached with
  | start begins =>
    obtain ⟨_, first, inside, same⟩ := started _ begins
    obtain ⟨member, listed, key, tagged⟩ := held (visit := (first, [])) (beginsHeld first inside)
    exact ⟨member, listed, key.trans same, tagged⟩
  | @completes element chain visit tag earlier step reachedEarlier =>
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .completes element) seated reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext] at located
    obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
    subst made
    refine every (ofLaw visit, tag) ?_
    rw [walked] at step
    rcases step with onward | beyond | ⟨ascends, nextInstance, same, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (onwardAlong_mem faithful continuing_mem continuing_nil onward))
    · exact List.mem_append_left _ (List.mem_append_right _ (beyondAlong_sound canonical faithful seated besideMade beyond))
    · subst same
      have ascends : walk.ascends = true := ascends
      refine List.mem_append_right _ ?_
      simp only [ascends, faithful.nextInstance _ nextInstance, Bool.and_self, ite_true, List.mem_singleton, ofLaw]
  | @enters element chain visit tag earlier step reachedEarlier =>
    have seated : element ∈ program.elements := seatedOf earlier
    obtain ⟨following, located, every⟩ := next (visit := .enters element) seated reachedEarlier
    refine every (ofLaw visit, tag) ?_
    simp only [ofLaw, Kernel.Admission.Flow.walkNext] at located
    rw [walked] at step
    rcases step with ⟨entered, same⟩ | ⟨called, same⟩ | ⟨going, onward | beyond⟩
    · rw [same]
      have member : (ofLaw visit, chain) ∈ (entering reading program element).map (·, chain) ++
          (Kernel.Admission.Flow.calledEntry program element).map (·, Kernel.Admission.Flow.calledChain element.header.id chain) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨_, entering_sound faithful entered, rfl⟩)
      split at located
      · simp only [Option.some.injEq] at located
        subst located
        exact member
      · obtain ⟨beside, _, made⟩ := Option.map_eq_some_iff.mp located
        subst made
        exact List.mem_append_left _ (List.mem_append_left _ member)
    · rw [same, ← calledChain_eq]
      have member : (ofLaw visit, Kernel.Admission.Flow.calledChain element.header.id chain) ∈ (entering reading program element).map (·, chain) ++
          (Kernel.Admission.Flow.calledEntry program element).map (·, Kernel.Admission.Flow.calledChain element.header.id chain) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, calledEntry_mem called, rfl⟩)
      split at located
      · simp only [Option.some.injEq] at located
        subst located
        exact member
      · obtain ⟨beside, _, made⟩ := Option.map_eq_some_iff.mp located
        subst made
        exact List.mem_append_left _ (List.mem_append_left _ member)
    · simp only [stop_false faithful going, Bool.false_eq_true, ite_false] at located
      obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
      subst made
      exact List.mem_append_left _ (List.mem_append_right _ (onwardAlong_mem faithful continuing_mem continuing_nil onward))
    · simp only [stop_false faithful going, Bool.false_eq_true, ite_false] at located
      obtain ⟨beside, besideMade, made⟩ := Option.map_eq_some_iff.mp located
      subst made
      exact List.mem_append_right _ (beyondAlong_sound canonical faithful seated besideMade beyond)
  | @released element chain earlier reachedEarlier =>
    obtain ⟨following, located, every⟩ := next (visit := .released element) (seatedOf earlier) reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext, Option.some.injEq] at located
    subst located
    exact every _ (List.mem_singleton.mpr rfl)
  | @fires boundary chain flow target earlier outgoing targets reachedEarlier =>
    obtain ⟨following, located, every⟩ := next (seatedOf earlier) reachedEarlier
    simp only [ofLaw, Kernel.Admission.Flow.walkNext, Option.some.injEq] at located
    subst located
    exact every _ (firedAlong_eq ▸ List.mem_map.mpr ⟨target, targets_mem outgoing targets, rfl⟩)
  | @arms written visit chain found earlier account writing caught reachedEarlier =>
    rcases arming with quiet | armed
    · exfalso
      obtain ⟨member, inside, same, _⟩ := reachedEarlier
      rw [walked] at account
      have writes := List.any_eq_false.mp (Bool.not_eq_eq_eq_not.mp quiet) member inside
      rw [canonicalVisit_of_key canonical (seatedOf earlier) same, Option.map_some, Option.getD_some,
        writes_sound faithful account writing] at writes
      exact writes (written_of writing)
    · exact held (visit := (ofLaw visit, [])) (armed _ (conditionalCatches_mem caught))
  | releases earlier account hosted holds reads beside reachedEarlier =>
    exact release (seatedOf earlier) reachedEarlier account hosted holds reads
      (Bool.or_eq_true_iff.mpr (.inl (waits _ hosted beside)))
  | @releasesOwn written chain tag found element earlier account hosted holds reads _ reachedEarlier own =>
    refine release (seatedOf earlier) reachedEarlier account hosted holds reads (Bool.or_eq_true_iff.mpr (.inr ?_))
    obtain ⟨member, inside, same, _⟩ := own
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
  let ⟨member, inside, key, _⟩ := walkChecked_sound canonical faithful checked walked waits started walkedTo
  ⟨member, inside, key⟩

/-- `checkedWalk`'s `exposed`, when checked, holds every element the law's walk begins outside every called instance a
Call of the walk started (`Laws.Flow.Shared`). -/
theorem checkedWalk_exposed_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (faithful : Faithful reading program) {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (checked : (checkedWalk reading program walk begun).checked = true) {unit : Laws.Flow.WorkUnit}
    (walked : unit.walk = lawWalk walk) (waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true)
    (started : ∀ visit, unit.start visit → Seated program visit ∧ ∃ first ∈ begun, visitKey first = visitKey (ofLaw visit))
    {element : Element} (shared : Laws.Flow.Shared program unit (.enters element)) :
    element.header.id ∈ (checkedWalk reading program walk begun).exposed := by
  obtain ⟨member, inside, key, tagged⟩ := walkChecked_sound canonical faithful checked walked waits started shared
  simp only [Kernel.Admission.Flow.checkedWalk]
  refine List.mem_filterMap.mpr ⟨member, inside, ?_⟩
  obtain ⟨visit, chain⟩ := member
  simp only at key tagged
  subst tagged
  exact entered_of_key key

/-- The resumptions a checked closure lists are the program's own. -/
theorem checkedWalk_wakes {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} (owned : ∀ visit ∈ begun, Owned program visit) :
    ∀ visit ∈ (checkedWalk reading program walk begun).wakes, Owned program visit :=
  (closureWalk_owns (reading := reading) (walk := walk) owned).2

/-- Two of the program's own visits with one identifier are one visit. -/
theorem owned_unique {program : Program} (canonical : Canonical program) {member : Kernel.Admission.Flow.Visit}
    {visit : Laws.Flow.Visit} (owned : Owned program member) (seated : Seated program visit)
    (same : Kernel.Admission.Flow.visitKey member = Kernel.Admission.Flow.visitKey (ofLaw visit)) : member = ofLaw visit := by
  obtain ⟨own, rfl, ownSeated⟩ := owned
  have first := canonicalVisit_of_key canonical seated same
  rw [canonicalVisit_of_key canonical ownSeated rfl] at first
  exact Option.some.inj first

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

/-- A handler the law says a throw may begin, `handlersOf` lists. -/
theorem handlersOf_of {reading : Reading} {program : Program} (ground : Grounded reading program) {thrower found : Element}
    (seated : thrower ∈ program.elements) (holds : Laws.Flow.HandlersOf program thrower found) :
    found ∈ Kernel.Admission.Flow.handlersOf reading program thrower := by
  obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ground.ended seated)
  obtain ⟨declared, settled⟩ := Option.isSome_iff_exists.mp
    (declaredChecked_settled ground (handlerLevel_mem (thrower := thrower) (chain := chain)))
  obtain ⟨handlers, checked⟩ : ∃ handlers, Kernel.Admission.Flow.handlersChecked reading program thrower = some handlers := by
    unfold Kernel.Admission.Flow.handlersChecked
    rw [chained, Option.bind_some, settled, Option.map_some]
    exact ⟨_, rfl⟩
  exact handlersOf_sound ground.canonical ground.faithful seated checked holds

theorem begins_handlers {reading : Reading} {program : Program} (ground : Grounded reading program) :
    BeginsHandlers reading program := fun thrower seated compensates => by
  refine ⟨(Kernel.Admission.Flow.handlersOf reading program thrower).map (·.header.id), ?_,
    fun handler holds => List.mem_map.mpr ⟨handler, handlersOf_of ground seated holds, rfl⟩⟩
  rw [ground.faithful.begins]
  exact handlersBegun_mem seated (ground.faithful.compensates _ compensates)

/-- A catcher the law says a raise may reach, `catchers` lists at the fuel the walk gives it. -/
theorem catchers_of {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit} (catcher : Laws.Flow.Catcher program element visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.catchers reading program element (program.elements.length + 1) := by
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
  refine catchers_around ground seated made held ((List.mem_append.mp listed).imp (fun own => ?_) fun passed => ?_)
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
  beyond_lists ground seated (catchers_of ground seated) (handlersOf_of ground) beyond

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
it begins outside its own called instances or a use of the thing standing there, every use, and the elements whose beginning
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


section
variable {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit}
  {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit walk begun)
  (checked : (checkedWalk reading program walk begun).checked = true)
include ground follows checked

/-- Every visit the law's unit reaches, the checked walk took and counted, with its chain. -/
theorem walked_counted {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) :
    Seated program visit ∧ (ofLaw visit, chain) ∈ (closureWalk reading program walk begun).taken ∧
      Counted reading program walk (closureWalk reading program walk begun) (ofLaw visit) chain := by
  have wide := walked_widen follows.within reached
  have seated : Seated program visit := walked_seated (fun visit begins => (follows.started visit begins).1) reached
  obtain ⟨member, inside, key, tagged⟩ := walkChecked_sound ground.canonical ground.faithful checked
    (unit := { unit with walk := lawWalk walk }) rfl follows.waits
    (fun visit begins => ⟨(follows.started visit begins).1, _, (follows.started visit begins).2, rfl⟩) wide
  have same := owned_unique ground.canonical ((closureWalk_owns follows.owned).1 member inside) seated key
  have taken : (ofLaw visit, chain) ∈ (closureWalk reading program walk begun).taken := by
    obtain ⟨_, _⟩ := member
    cases same; cases tagged; exact inside
  exact ⟨seated, taken, closureWalk_counts.1 _ taken⟩

theorem footprint_covered {visit : Laws.Flow.Visit} {chain : List ElementId}
    (reached : Laws.Flow.Walked program unit visit chain) {found : Footprint}
    (account : Laws.Flow.VisitFootprint program unit.walk chain visit found) :
    NamesWithin found.reads (checkedWalk reading program walk begun).footprint.reads ∧
      NamesWithin found.writes (checkedWalk reading program walk begun).footprint.writes := by
  obtain ⟨seated, _, counted⟩ := walked_counted ground follows checked reached
  show NamesWithin _ (closureWalk reading program walk begun).footprint.reads ∧
    NamesWithin _ (closureWalk reading program walk begun).footprint.writes
  have runs : ∀ {run : Footprint}, Laws.Flow.VisitRun program (lawWalk walk) visit run →
      NamesWithin run.reads (closureWalk reading program walk begun).footprint.reads ∧
        NamesWithin run.writes (closureWalk reading program walk begun).footprint.writes := fun run =>
    let ⟨reads, writes⟩ := run_counted ground.faithful run
    ⟨reads.trans counted.reads, writes.trans counted.writes⟩
  obtain ⟨wider, account, reads, writes⟩ := account_widen follows.within account
  suffices held : NamesWithin wider.reads (closureWalk reading program walk begun).footprint.reads ∧
      NamesWithin wider.writes (closureWalk reading program walk begun).footprint.writes from
    ⟨reads.trans held.1, writes.trans held.2⟩
  rcases account with run | ⟨names, read, rfl⟩
  · exact runs run
  refine ⟨?_, .empty _⟩
  rcases read with lifetime | ⟨run, wakes, subscription, ⟨trigger, ran, caught, others⟩⟩
  · cases lifetime with
    | opens held conditioned =>
      exact (((subscriptionNames_holds (heldSubscriptions_mem held)).1 _ conditioned).left).trans counted.lifetime
    | evaluates held =>
      exact (((subscriptionNames_holds (heldSubscriptions_mem held)).2 rfl).left).trans counted.lifetime
    | @runsThrough element _ _ going held conditioned =>
      have goes : stopsAt reading walk element = false := stop_false ground.faithful going
      have lifetime := counted.lifetime
      simp only [ofLaw, lifetimeNames, goes, Bool.false_eq_true, ite_false] at lifetime
      exact (((subscriptionNames_holds (heldSubscriptions_mem held)).1 _ conditioned).right).trans lifetime
    | completes held conditioned =>
      exact ((subscriptionNames_holds (heldSubscriptions_mem held)).1 _ conditioned).trans counted.lifetime
    | removes removed removes located carries conditioned =>
      obtain ⟨withdrawal, inside, rfl⟩ := withdraws_removed ground seated removed
      exact (endedBy_holds ground.canonical (begins_handlers ground) inside removes located carries conditioned).trans counted.ended
  · obtain ⟨truth, has, conditioned, rfl⟩ := others
    exact (wokenReads_holds (runs ran).2 caught truth has conditioned).trans closureWalk_counts.2

/-- What the unit runs, the checked walk completed. -/
theorem acts_counted {element : Element} (act : Laws.Flow.Acts program unit element) :
    element ∈ program.elements ∧ element.header.id ∈ (checkedWalk reading program walk begun).completed := by
  rcases act with ⟨chain, reached⟩ | ⟨⟨chain, reached⟩, going⟩ <;>
    obtain ⟨seated, _, counted⟩ := walked_counted ground follows checked reached
  · exact ⟨seated, counted.completed element (.inl rfl)⟩
  · exact ⟨seated, counted.completed element
      (.inr ⟨rfl, stop_false ground.faithful (goes_on follows.within going)⟩)⟩

/-- What the unit begins outside every called instance of its own, the checked walk exposes. -/
theorem shared_counted {element : Element} (shared : Laws.Flow.Shared program unit (.enters element)) :
    element.header.id ∈ (checkedWalk reading program walk begun).exposed :=
  checkedWalk_exposed_sound ground.canonical ground.faithful checked (unit := { unit with walk := lawWalk walk }) rfl follows.waits
    (fun visit begins => ⟨(follows.started visit begins).1, _, (follows.started visit begins).2, rfl⟩)
    (walked_widen follows.within shared)

/-- **A checked closure covers the account of its unit.** -/
theorem checkedWalk_covers : Covers program (unit.account program) (checkedWalk reading program walk begun) := by
  have acts {element : Element} := acts_counted ground follows checked (element := element)
  have uses : ∀ used, unit.uses program used → ∃ use ∈ (checkedWalk reading program walk begun).uses,
      (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true) := by
    intro used uses
    refine usesOf_sound ground.faithful routing_waits (acts := Laws.Flow.Acts program unit) (names := Laws.Flow.Writing program unit)
      (fun element act => ⟨ground.canonical.element element (acts act).1, (acts act).2⟩) ?_ ?_ uses
    · rintro names ⟨visit, chain, found, reached, account, rfl⟩
      exact (footprint_covered ground follows checked reached account).2
    · exact fun element found act _ handles => handlersOf_of ground (acts act).1 handles
  exact {
    footprint := fun found ⟨visit, chain, reached, account⟩ => footprint_covered ground follows checked reached account
    withdraws := fun region ⟨visit, chain, reached, removed⟩ => by
      obtain ⟨seated, _, counted⟩ := walked_counted ground follows checked reached
      obtain ⟨withdrawal, inside, same⟩ := withdraws_removed ground seated (withdraws_widen follows.within removed)
      exact ⟨withdrawal, counted.removed withdrawal inside, same⟩
    exposed := fun id exposed => by
      rcases exposed with ⟨element, rfl, shared⟩ | ⟨used, acted, rfl⟩
      · exact .inl (shared_counted ground follows checked shared)
      · obtain ⟨use, inside, thing, _⟩ := uses used acted
        refine .inr ⟨use, inside, ?_⟩
        rw [← thing]
        simp only [useOf]
        split <;> rfl
    uses
    opened := fun id ⟨element, same, chain, reached⟩ => by
      obtain ⟨_, _, counted⟩ := walked_counted ground follows checked reached
      exact same ▸ (counted.begun element rfl).1
    recorded := fun id ⟨element, act, records⟩ => ⟨element.header.id, (acts act).2, records⟩
    ended := fun id ⟨element, same, hosts, act⟩ => by
      subst same
      exact ⟨(acts act).2, by simp only [ground.canonical.element element (acts act).1, Option.any_some, hosts]⟩
    kept := fun _ none => none }

/-- A unit a token of which may end, the checked closure says so (`InstanceClosure.completes`). -/
theorem checkedWalk_ends (ends : Laws.Flow.Ends program unit) : (checkedWalk reading program walk begun).ends = true := by
  obtain ⟨element, ⟨chain, reached⟩, going, ⟨nowhere, childless⟩⟩ := ends
  obtain ⟨_, _, counted⟩ := walked_counted ground follows checked reached
  refine counted.ends element rfl (stop_false ground.faithful (goes_on follows.within going)) ?_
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
  obtain ⟨seated, _, counted⟩ := walked_counted ground follows checked reached
  have listed := opened_mem (halts element seated) opens
  refine ⟨?_, (counted.begun element rfl).2 _ listed⟩
  obtain ⟨own, same, held⟩ := opened_own seated _ listed
  cases own <;> cases visit <;> cases same <;> exact held

end Kernel.Laws.Admission.Flow
