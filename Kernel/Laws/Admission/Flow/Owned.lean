module

public import Kernel.Laws.Admission.Flow.Covers
import all Kernel.Admission.Flow
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Check

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Reading Closure Taken)

/-! ## The search takes only the program's own visits -/

/-- `visit` visits an element of the program, or a boundary one of them declares. -/
@[expose] def Owned (program : Program) (visit : Kernel.Admission.Flow.Visit) : Prop :=
  ∃ own, ofLaw own = visit ∧ Seated program own

theorem Owned.enters {program : Program} {element : Element} (member : element ∈ program.elements) :
    Owned program (.enters element) := ⟨.enters element, rfl, member⟩
theorem Owned.completes {program : Program} {element : Element} (member : element ∈ program.elements) :
    Owned program (.completes element) := ⟨.completes element, rfl, member⟩
theorem Owned.passes {program : Program} {element : Element} (member : element ∈ program.elements) :
    Owned program (.passes element) := ⟨.passes element, rfl, member⟩
theorem Owned.released {program : Program} {element : Element} (member : element ∈ program.elements) :
    Owned program (.released element) := ⟨.released element, rfl, member⟩
theorem Owned.fires {program : Program} {host : Element} {boundary : Boundary} (member : host ∈ program.elements)
    (inside : boundary ∈ (host.envelope?.map (·.boundaries)).getD []) : Owned program (.fires boundary) := by
  cases has : host.envelope? with
  | none => rw [has] at inside; cases inside
  | some envelope => rw [has] at inside; exact ⟨.fires boundary, rfl, host, member, envelope, has, inside⟩

theorem Owned.element {program : Program} {element : Element} {visit : Kernel.Admission.Flow.Visit}
    (owned : Owned program visit) (same : visit = .enters element ∨ visit = .completes element ∨ visit = .released element ∨
      visit = .passes element) : element ∈ program.elements := by
  obtain ⟨own, rfl, seated⟩ := owned
  cases own <;> simp_all [ofLaw, Seated]

private theorem flowTargets_own {program : Program} {flows : List FlowId} :
    ∀ target ∈ Kernel.Admission.Flow.flowTargets program flows, target ∈ program.elements := fun _ inside => by
  unfold Kernel.Admission.Flow.flowTargets at inside
  obtain ⟨_, _, found⟩ := List.mem_filterMap.mp inside
  obtain ⟨_, _, located⟩ := Option.bind_eq_some_iff.mp found
  exact element?_mem located

private theorem starting_own {level : List Element} {starts : Subscription → Bool} :
    ∀ start ∈ Kernel.Admission.Flow.startingSubProcesses level starts, start ∈ level := fun _ inside => by
  unfold Kernel.Admission.Flow.startingSubProcesses at inside
  exact (List.mem_filter.mp inside).1

private theorem ancestors_own {program : Program} {fuel : Nat} {parent : Option ElementId} :
    ∀ member ∈ Kernel.Admission.Flow.ancestors program fuel parent, member ∈ program.elements := fun _ inside =>
  element?_mem (ancestors_found inside)

private theorem calledLevel_own {program : Program} {element : Element} :
    ∀ child ∈ Kernel.Admission.Flow.calledLevel program element, child ∈ program.elements := fun _ inside => by
  unfold Kernel.Admission.Flow.calledLevel at inside
  cases called : element.activity?.bind fun (_, payload) => payload.work.call? with
  | none => simp only [called, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
  | some work =>
    simp only [called, Option.map_some, Option.getD_some] at inside
    obtain ⟨_, _, child⟩ := List.mem_flatMap.mp inside
    exact mem_processChildren child

private theorem callers_own {program : Program} {process : CalledProcess} :
    ∀ call ∈ Kernel.Admission.Flow.callers program process, call ∈ program.elements := fun _ inside => by
  unfold Kernel.Admission.Flow.callers at inside
  exact (List.mem_filter.mp inside).1

private theorem handlersOf_own {reading : Reading} {program : Program} {thrower : Element} :
    ∀ handler ∈ Kernel.Admission.Flow.handlersOf reading program thrower, handler ∈ program.elements := fun _ inside => by
  unfold Kernel.Admission.Flow.handlersOf at inside
  refine declaredIn_mem ?_ _ (List.mem_filter.mp inside).1
  intro member held
  split at held
  · exact mem_children held
  · exact mem_siblings held

private theorem catching_own {program : Program} {picks : Subscription → Bool} :
    ∀ visit ∈ program.elements.flatMap (Kernel.Admission.Flow.catching picks), Owned program visit := fun visit inside => by
  obtain ⟨element, member, caught⟩ := List.mem_flatMap.mp inside
  unfold Kernel.Admission.Flow.catching at caught
  simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff, List.mem_map, List.mem_filter] at caught
  rcases caught with (⟨_, _, rfl⟩ | ⟨boundary, ⟨held, _⟩, rfl⟩) | ⟨_, _, rfl⟩
  · exact .completes member
  · exact .fires member held
  · exact .enters member

theorem conditionalCatches_own {program : Program} :
    ∀ visit ∈ Kernel.Admission.Flow.conditionalCatches program, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.conditionalCatches at inside
  exact catching_own visit inside

private theorem signalsCaught_own {program : Program} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.signalsCaught program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.signalsCaught at inside
  split at inside
  · exact catching_own visit inside
  · cases inside

private theorem levelCatchers_own {reading : Reading} {program : Program} {element : Element} (member : element ∈ program.elements) :
    ∀ visit ∈ Kernel.Admission.Flow.catchers.levelCatchers reading program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.catchers.levelCatchers at inside
  have chained : ∀ host ∈ (if element.envelope?.isSome then [element] else []) ++
      Kernel.Admission.Flow.ancestors program program.elements.length element.header.parent, host ∈ program.elements := by
    intro host held
    rcases List.mem_append.mp held with own | above
    · split at own
      · exact List.mem_singleton.mp own ▸ member
      · cases own
    · exact ancestors_own host above
  rcases List.mem_append.mp inside with atHost | level
  · obtain ⟨host, held, caught⟩ := List.mem_flatMap.mp atHost
    rcases List.mem_append.mp caught with boundary | start
    · obtain ⟨boundary, kept, same⟩ := List.mem_flatMap.mp boundary
      simp only [List.mem_cons, List.not_mem_nil, or_false] at same
      rcases same with rfl | rfl
      · exact .fires (chained host held) (List.mem_filter.mp kept).1
      · exact .passes (chained host held)
    · cases has : host.scope? with
      | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at start
      | some pair =>
        simp only [has, Option.map_some, Option.getD_some] at start
        obtain ⟨started, starting, rfl⟩ := List.mem_map.mp start
        exact .enters (mem_children (starting_own _ starting))
  · obtain ⟨started, starting, rfl⟩ := List.mem_map.mp level
    exact .enters (mem_siblings (starting_own _ starting))

private theorem catchers_own {reading : Reading} {program : Program} : ∀ {fuel : Nat} {element : Element},
    element ∈ program.elements → ∀ visit ∈ Kernel.Admission.Flow.catchers reading program element fuel, Owned program visit := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ inside; simp only [Kernel.Admission.Flow.catchers, List.not_mem_nil] at inside
  | succ fuel ih =>
    intro element member visit inside
    simp only [Kernel.Admission.Flow.catchers] at inside
    rcases List.mem_append.mp inside with own | outward
    · exact levelCatchers_own member visit own
    · revert outward
      cases Kernel.Program.processOf _ _ with
      | none => intro outward; cases outward
      | some process =>
        intro outward
        obtain ⟨call, calling, either⟩ := List.mem_flatMap.mp outward
        have called := callers_own call calling
        rcases List.mem_cons.mp either with rfl | further
        · exact .passes called
        · exact ih called visit further

private theorem catchersAlong_own {reading : Reading} {program : Program} : ∀ {chain : List ElementId} {element : Element},
    element ∈ program.elements → ∀ taken ∈ Kernel.Admission.Flow.catchersAlong reading program element chain,
      Owned program taken.1 := by
  intro chain
  induction chain with
  | nil =>
    intro element member taken inside
    simp only [Kernel.Admission.Flow.catchersAlong] at inside
    obtain ⟨visit, caught, rfl⟩ := List.mem_map.mp inside
    exact catchers_own member visit caught
  | cons id rest ih =>
    intro element member taken inside
    simp only [Kernel.Admission.Flow.catchersAlong] at inside
    rcases List.mem_append.mp inside with own | outward
    · obtain ⟨visit, caught, rfl⟩ := List.mem_map.mp own
      exact levelCatchers_own member visit caught
    · split at outward
      · rename_i call located
        rcases List.mem_cons.mp outward with rfl | further
        · exact .passes (element?_mem located)
        · exact ih (element?_mem located) taken further
      · cases outward

private theorem besides_own {reading : Reading} {program : Program} {element : Element} {completes : Bool} :
    ∀ visit ∈ Kernel.Admission.Flow.beyond.besides reading program element completes, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.beyond.besides at inside
  rcases List.mem_append.mp inside with handled | caught
  · rcases List.mem_append.mp handled with compensated | continued
    · split at compensated
      · obtain ⟨handler, held, rfl⟩ := List.mem_map.mp compensated
        exact .enters (handlersOf_own handler held)
      · cases compensated
    · split at continued
      · obtain ⟨thrower, throws, either⟩ := List.mem_flatMap.mp continued
        rcases List.mem_append.mp either with fellow | trigger
        · obtain ⟨handler, held, rfl⟩ := List.mem_map.mp fellow
          exact .enters (handlersOf_own handler held)
        · exact List.mem_singleton.mp trigger ▸ .completes (List.mem_filter.mp throws).1
      · cases continued
  · exact signalsCaught_own visit caught

theorem beyondAlong_own {reading : Reading} {program : Program} {element : Element} {chain : List ElementId}
    (member : element ∈ program.elements) :
    ∀ taken ∈ Kernel.Admission.Flow.beyondAlong reading program element chain, Owned program taken.1 := fun taken inside => by
  unfold Kernel.Admission.Flow.beyondAlong at inside
  rcases List.mem_append.mp inside with raised | besides
  · split at raised
    · exact catchersAlong_own member taken raised
    · cases raised
  · obtain ⟨visit, made, rfl⟩ := List.mem_map.mp besides
    exact besides_own visit made

theorem onwardAlong_own {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {element : Element}
    {chain : List ElementId} :
    ∀ taken ∈ Kernel.Admission.Flow.onwardAlong reading program walk element chain, Owned program taken.1 := fun taken inside => by
  have next : ∀ target ∈ Kernel.Admission.Flow.continuing program element, target ∈ program.elements := fun target held => by
    unfold Kernel.Admission.Flow.continuing at held
    exact flowTargets_own target held
  unfold Kernel.Admission.Flow.onwardAlong at inside
  split at inside
  · obtain ⟨visit, made, rfl⟩ := List.mem_map.mp inside
    unfold Kernel.Admission.Flow.onwardVisits at made
    rcases List.mem_append.mp made with onward | ascent
    · obtain ⟨target, held, rfl⟩ := List.mem_map.mp onward
      exact .enters (next target held)
    · split at ascent
      · split at ascent
        · split at ascent
          · obtain ⟨scope, located, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ascent)
            exact .completes (element?_mem located)
          · cases ascent
        · revert ascent
          cases Kernel.Program.processOf _ _ with
          | none => intro ascent; cases ascent
          | some process =>
            intro ascent
            obtain ⟨call, calling, rfl⟩ := List.mem_map.mp ascent
            exact .completes (callers_own call (List.mem_filter.mp calling).1)
      · cases ascent
  · rcases List.mem_append.mp inside with onward | ascent
    · obtain ⟨target, held, rfl⟩ := List.mem_map.mp onward
      exact .enters (next target held)
    · split at ascent
      · split at ascent
        · split at ascent
          · obtain ⟨scope, located, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ascent)
            exact .completes (element?_mem located)
          · cases ascent
        · split at ascent
          · obtain ⟨scope, located, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ascent)
            exact .completes (element?_mem located)
          · cases ascent
      · cases ascent

theorem firedAlong_own {program : Program} {boundary : Boundary} {chain : List ElementId} :
    ∀ taken ∈ Kernel.Admission.Flow.firedAlong program boundary chain, Owned program taken.1 := fun taken inside => by
  unfold Kernel.Admission.Flow.firedAlong at inside
  obtain ⟨target, held, rfl⟩ := List.mem_map.mp inside
  exact .enters (flowTargets_own target held)

theorem calledEntry_own {program : Program} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.calledEntry program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.calledEntry at inside
  rcases List.mem_append.mp inside with starts | conditions
  · obtain ⟨child, held, rfl⟩ := List.mem_map.mp starts
    unfold Kernel.Admission.Flow.calledStarts at held
    exact .enters (calledLevel_own child (List.mem_filter.mp held).1)
  · obtain ⟨child, held, rfl⟩ := List.mem_map.mp conditions
    exact .enters (calledLevel_own child (starting_own child held))

theorem entering_own {reading : Reading} {program : Program} {element : Element} (member : element ∈ program.elements) :
    ∀ visit ∈ Kernel.Admission.Flow.entering reading program element, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.entering at inside
  rcases List.mem_append.mp inside with made | empty
  · rcases List.mem_append.mp made with made | nested
    · rcases List.mem_append.mp made with conditions | arms
      · obtain ⟨boundary, held, rfl⟩ := List.mem_map.mp conditions
        exact .fires member (List.mem_filter.mp held).1
      · split at arms
        · obtain ⟨arm, held, made⟩ := List.mem_flatMap.mp arms
          split at made
          · exact List.mem_singleton.mp made ▸ .completes (flowTargets_own arm held)
          · cases made
        · cases arms
    · cases has : element.scope? with
      | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at nested
      | some pair =>
        obtain ⟨header, _⟩ := pair
        simp only [has, Option.map_some, Option.getD_some] at nested
        rcases List.mem_append.mp nested with children | starts
        · obtain ⟨child, held, rfl⟩ := List.mem_map.mp children
          rw [enteredChildren_eq] at held
          exact .enters (mem_children (List.mem_filter.mp held).1)
        · obtain ⟨child, held, rfl⟩ := List.mem_map.mp starts
          exact .enters (mem_children (starting_own child held))
  · split at empty
    · exact List.mem_singleton.mp empty ▸ .completes member
    · cases empty

theorem releasedBy_own {program : Program} {written : NameSet} {mayWait : Element → Bool} :
    ∀ visit ∈ Kernel.Admission.Flow.releasedBy program written mayWait, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.releasedBy at inside
  obtain ⟨element, held, rfl⟩ := List.mem_map.mp inside
  exact .released (List.mem_filter.mp held).1

/-- Every visit `found` took is the program's own. -/
@[expose] def OwnsAll (program : Program) (list : List Taken) : Prop := ∀ taken ∈ list, Owned program taken.1

private theorem search_owns {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} :
    ∀ (fuel : Nat) (frontier : List Taken) (seen : List ((Nat × ElementId) × List ElementId)) (found : Closure)
      (armed : Bool), OwnsAll program found.taken → OwnsAll program frontier →
        OwnsAll program (Kernel.Admission.Flow.closureWalk.go reading program walk fuel frontier seen found armed).taken := by
  intro fuel
  induction fuel with
  | zero => intro frontier _ found _ took _; cases frontier <;> exact took
  | succ fuel ih =>
    intro frontier seen found armed took waiting
    cases frontier with
    | nil => exact took
    | cons head rest =>
      obtain ⟨visit, chain⟩ := head
      have own : Owned program visit := waiting _ List.mem_cons_self
      have later : OwnsAll program rest := fun taken inside => waiting taken (List.mem_cons_of_mem _ inside)
      have grown : OwnsAll program ((visit, chain) :: found.taken) := fun taken inside => by
        rcases List.mem_cons.mp inside with rfl | earlier
        · exact own
        · exact took taken earlier
      have extends_ : ∀ {next released : List Taken} {arms : Bool}, OwnsAll program next → OwnsAll program released →
          OwnsAll program (rest ++ if arms = true then
            next ++ released ++ (Kernel.Admission.Flow.conditionalCatches program).map (·, []) else next ++ released) := by
        intro next released arms ownNext ownReleased taken inside
        rcases List.mem_append.mp inside with earlier | made
        · exact later taken earlier
        · have either : ∀ taken ∈ next ++ released, Owned program taken.1 := fun taken held =>
            (List.mem_append.mp held).elim (ownNext taken) (ownReleased taken)
          split at made
          · rcases List.mem_append.mp made with made | armed
            · exact either taken made
            · obtain ⟨caught, held, rfl⟩ := List.mem_map.mp armed
              exact conditionalCatches_own caught held
          · exact either taken made
      have releases : ∀ {written : NameSet} {mayWait : Element → Bool} {fresh : Kernel.Admission.Flow.Visit → Bool},
          OwnsAll program (((Kernel.Admission.Flow.releasedBy program written mayWait).filter fresh).map (·, [])) := by
        intro _ _ _ taken inside
        obtain ⟨released, held, rfl⟩ := List.mem_map.mp inside
        exact releasedBy_own released (List.mem_filter.mp held).1
      have along : ∀ {visits : List Kernel.Admission.Flow.Visit} {tag : List ElementId}, (∀ visit ∈ visits, Owned program visit) →
          OwnsAll program (visits.map (·, tag)) := fun owns taken inside => by
        obtain ⟨visit, held, rfl⟩ := List.mem_map.mp inside
        exact owns visit held
      have both : ∀ {first second : List Taken}, OwnsAll program first → OwnsAll program second →
          OwnsAll program (first ++ second) := fun one two taken inside => (List.mem_append.mp inside).elim (one taken) (two taken)
      rw [Kernel.Admission.Flow.closureWalk.go]
      split
      · exact ih _ _ _ _ took later
      · cases visit with
        | fires boundary => exact ih _ _ _ _ grown (extends_ firedAlong_own releases)
        | passes element => exact ih _ _ _ _ grown (extends_ (fun _ inside => (nomatch inside)) releases)
        | released element =>
          exact ih _ _ _ _ grown (extends_ (fun _ inside => List.mem_singleton.mp inside ▸
            .enters (own.element (.inr (.inr (.inl rfl))))) releases)
        | completes element =>
          have member := own.element (.inr (.inl rfl))
          refine ih _ _ _ _ grown (extends_ (both (both onwardAlong_own (beyondAlong_own member)) fun taken inside => ?_) releases)
          split at inside
          · exact List.mem_singleton.mp inside ▸ .enters member
          · cases inside
        | enters element =>
          have member := own.element (.inl rfl)
          have entry := both (along (tag := chain) (entering_own (reading := reading) member))
            (along (tag := Kernel.Admission.Flow.calledChain element.header.id chain) (calledEntry_own (element := element)))
          dsimp only
          split
          · exact ih _ _ _ _ grown (extends_ entry releases)
          · exact ih _ _ _ _ grown (extends_ (both entry (both onwardAlong_own (beyondAlong_own member))) releases)

/-- **The search takes only the program's own visits**, from starts that are. -/
theorem closureWalk_owns {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} (starts : ∀ visit ∈ begun, Owned program visit) :
    OwnsAll program (Kernel.Admission.Flow.closureWalk reading program walk begun).taken := by
  unfold Kernel.Admission.Flow.closureWalk
  refine search_owns _ _ _ _ _ (fun _ inside => (nomatch inside)) fun taken inside => ?_
  obtain ⟨visit, held, rfl⟩ := List.mem_map.mp inside
  exact starts visit held

/-- Two of the program's own visits with one identifier are one visit. -/
theorem owned_unique {program : Program} (canonical : Canonical program) {member : Kernel.Admission.Flow.Visit}
    {visit : Laws.Flow.Visit} (owned : Owned program member) (seated : Seated program visit)
    (same : Kernel.Admission.Flow.visitKey member = Kernel.Admission.Flow.visitKey (ofLaw visit)) : member = ofLaw visit := by
  obtain ⟨own, rfl, ownSeated⟩ := owned
  have first := canonicalVisit_of_key canonical seated same
  rw [canonicalVisit_of_key canonical ownSeated rfl] at first
  exact Option.some.inj first

end Kernel.Laws.Admission.Flow
