module

public import Kernel.Laws.Admission.Flow.Concurrency
public import Kernel.Laws.IL.Reads
import all Kernel.Admission.Flow
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Check

/-! # Laws of the closure search: what the answer holds of each visit it took

`closureWalk_counts`: whatever the search took, its account counts, the visit's names, removals, openings and completions
(`Counted`); nothing is taken and left out of the account. `closureWalk_owns`: it takes the program's own visits alone, so
a visit's key names one visit (`owned_unique`). `Kernel.Laws.Admission.Flow.Covered` reads both into
`checkedWalk_covers`. -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Reading Closure Withdrawal closureWalk checkedWalk runsThrough contribution contributionAlong
  interruption removal earlyEnd opened subscriptionNames heldSubscriptions endedBy wokenReads Taken callers callersOf callerClosure
  originsOf around leavingOn)

/-! ## What one visit leaves in the answer -/

/-- Whether the admission walk stops at `element`. -/
@[expose] def stopsAt (reading : Reading) (walk : Kernel.Admission.Flow.Walk) (element : Element) : Bool :=
  walk.stop element && !runsThrough reading element

/-- What a visit's run reads and writes, by the walk's account. -/
@[expose] def ranNames (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) :
    Kernel.Admission.Flow.Visit → Footprint
  | .fires boundary => { writes := { names := reading.fires boundary } }
  | .passes element => (contribution reading program element).footprint
  | .completes element => (contribution reading program element).footprint
  | .released _ => {}
  | .enters element =>
    if stopsAt reading walk element then { reads := beginReads program element }
    else (contribution reading program element).footprint

/-- The regions a visit removes, by the walk's account. -/
@[expose] def removedBy (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) (chain : List ElementId) :
    Kernel.Admission.Flow.Visit → List Withdrawal
  | .fires boundary => interruption program boundary
  | .passes _ => []
  | .released _ => []
  | .completes element => earlyEnd reading element ++ (contributionAlong reading program element chain).withdraws
  | .enters element =>
    (if stopsAt reading walk element then [] else (contributionAlong reading program element chain).withdraws) ++
      removal reading element

/-- The names of the subscriptions a visit opens or ends by beginning or completing its element. -/
@[expose] def lifetimeNames (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) :
    Kernel.Admission.Flow.Visit → NameSet
  | .enters element => (subscriptionNames program true (heldSubscriptions program true element)).union
      (if stopsAt reading walk element then {} else subscriptionNames program false (heldSubscriptions program false element))
  | .completes element => subscriptionNames program false (heldSubscriptions program false element)
  | .fires _ => {}
  | .passes _ => {}
  | .released _ => {}

/-- Whether a token that runs through `element` may end there: it goes on nowhere and, a Scope, begins nothing. -/
@[expose] def endsHere (program : Program) (element : Element) : Bool :=
  (Kernel.Admission.Flow.continuing program element ++
    ((element.scope?).map fun (header, _) => program.enteredChildren header.id).getD []).isEmpty

/-- The answer `found` holds everything the visit `visit` does: what its run reads and writes, the regions it removes, the
names of what it opens or ends, and the elements it begins and runs. -/
structure Counted (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) (found : Closure)
    (visit : Kernel.Admission.Flow.Visit) (chain : List ElementId) : Prop where
  reads : NamesWithin (ranNames reading program walk visit).reads found.footprint.reads
  writes : NamesWithin (ranNames reading program walk visit).writes found.footprint.writes
  lifetime : NamesWithin (lifetimeNames reading program walk visit) found.footprint.reads
  removed : ∀ withdrawal ∈ removedBy reading program walk chain visit, withdrawal ∈ found.withdraws
  ended : NamesWithin (endedBy program (removedBy reading program walk chain visit)) found.footprint.reads
  begun : ∀ element, visit = .enters element → element.header.id ∈ found.begun ∧
    ∀ wakes ∈ opened program element (stopsAt reading walk element), wakes ∈ found.wakes
  completed : ∀ element, (visit = .completes element ∨ (visit = .enters element ∧ stopsAt reading walk element = false)) →
    element.header.id ∈ found.completed
  ends : ∀ element, visit = .enters element → stopsAt reading walk element = false → endsHere program element = true →
    found.ends = true

/-- `after` holds what `before` does. -/
structure Keeps (before after : Closure) : Prop where
  reads : NamesWithin before.footprint.reads after.footprint.reads
  writes : NamesWithin before.footprint.writes after.footprint.writes
  withdraws : ∀ withdrawal ∈ before.withdraws, withdrawal ∈ after.withdraws
  begun : ∀ id ∈ before.begun, id ∈ after.begun
  completed : ∀ id ∈ before.completed, id ∈ after.completed
  wakes : ∀ visit ∈ before.wakes, visit ∈ after.wakes
  ends : before.ends = true → after.ends = true

theorem Counted.keep {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {before after : Closure}
    {visit : Kernel.Admission.Flow.Visit} {chain : List ElementId} (counted : Counted reading program walk before visit chain)
    (keeps : Keeps before after) : Counted reading program walk after visit chain where
  reads := counted.reads.trans keeps.reads
  writes := counted.writes.trans keeps.writes
  lifetime := counted.lifetime.trans keeps.reads
  removed withdrawal inside := keeps.withdraws _ (counted.removed withdrawal inside)
  ended := counted.ended.trans keeps.reads
  begun element same := ⟨keeps.begun _ (counted.begun element same).1, fun wakes inside =>
    keeps.wakes _ ((counted.begun element same).2 wakes inside)⟩
  completed element ran := keeps.completed _ (counted.completed element ran)
  ends element same goes nowhere := keeps.ends (counted.ends element same goes nowhere)

/-- Every visit `found` took is counted in it. -/
@[expose] def Counts (reading : Reading) (program : Program) (walk : Kernel.Admission.Flow.Walk) (found : Closure) : Prop :=
  ∀ taken ∈ found.taken, Counted reading program walk found taken.1 taken.2

theorem Counts.step {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {before after : Closure}
    (counts : Counts reading program walk before) {visit : Kernel.Admission.Flow.Visit} {chain : List ElementId}
    (took : after.taken = (visit, chain) :: before.taken) (keeps : Keeps before after)
    (counted : Counted reading program walk after visit chain) : Counts reading program walk after := by
  intro taken inside
  rw [took] at inside
  rcases List.mem_cons.mp inside with rfl | earlier
  · exact counted
  · exact (counts taken earlier).keep keeps

/-- The answer the walk gives for `found`: what its writes evaluate is read. -/
@[expose] def Woken (program : Program) (found : Closure) : Prop :=
  NamesWithin (wokenReads program found.footprint.writes) found.footprint.reads

private theorem finished {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {found : Closure}
    (counts : Counts reading program walk found) {answer : Closure}
    (made : answer = { found with footprint := found.footprint.union { reads := wokenReads program found.footprint.writes } }) :
    Counts reading program walk answer ∧ Woken program answer := by
  subst made
  have same := footprint_reads found.footprint (wokenReads program found.footprint.writes)
  refine ⟨fun taken inside => (counts taken inside).keep ⟨(footprint_left _ _).1, ?_,
    fun _ => id, fun _ => id, fun _ => id, fun _ => id, id⟩, ?_⟩
  · show NamesWithin _ (found.footprint.union _).writes
    rw [same]
    exact NamesWithin.refl _
  · show NamesWithin (wokenReads program (found.footprint.union _).writes) _
    rw [same]
    exact (footprint_right found.footprint { reads := wokenReads program found.footprint.writes }).1

private theorem take_new {α : Type} (new old : List α) : (new ++ old).take ((new ++ old).length - old.length) = new := by
  rw [List.length_append, Nat.add_sub_cancel, List.take_left]

/-- One more visit counts in the answer, whose footprint is `base`, which holds the earlier one and the visit's run, with the
names its subscriptions' openings and endings read. -/
private theorem visit_counts {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {found after : Closure} (counts : Counts reading program walk found) {visit : Kernel.Admission.Flow.Visit}
    {chain : List ElementId} (took : after.taken = (visit, chain) :: found.taken) (base : Footprint)
    (foot : after.footprint = base.union
      { reads := (lifetimeNames reading program walk visit).union (endedBy program (removedBy reading program walk chain visit)) })
    (kept : NamesWithin found.footprint.reads base.reads ∧ NamesWithin found.footprint.writes base.writes)
    (ran : NamesWithin (ranNames reading program walk visit).reads base.reads ∧
      NamesWithin (ranNames reading program walk visit).writes base.writes)
    (removed : after.withdraws = removedBy reading program walk chain visit ++ found.withdraws)
    (begun : (∀ id ∈ found.begun, id ∈ after.begun) ∧ ∀ element, visit = .enters element → element.header.id ∈ after.begun)
    (opens : (∀ wakes ∈ found.wakes, wakes ∈ after.wakes) ∧ ∀ element, visit = .enters element →
      ∀ wakes ∈ opened program element (stopsAt reading walk element), wakes ∈ after.wakes)
    (completed : (∀ id ∈ found.completed, id ∈ after.completed) ∧ ∀ element,
      (visit = .completes element ∨ (visit = .enters element ∧ stopsAt reading walk element = false)) →
        element.header.id ∈ after.completed)
    (ends : (found.ends = true → after.ends = true) ∧ ∀ element, visit = .enters element →
      stopsAt reading walk element = false → endsHere program element = true → after.ends = true) :
    Counts reading program walk after := by
  have reads : ∀ {names : NameSet}, NamesWithin names base.reads → NamesWithin names after.footprint.reads :=
    fun within => foot ▸ within.trans (footprint_left _ _).1
  have writes : ∀ {names : NameSet}, NamesWithin names base.writes → NamesWithin names after.footprint.writes :=
    fun within => foot ▸ within.trans (footprint_left _ _).2
  have added : NamesWithin ((lifetimeNames reading program walk visit).union
      (endedBy program (removedBy reading program walk chain visit))) after.footprint.reads :=
    foot ▸ (footprint_right base { reads := _ }).1
  refine counts.step took
    ⟨reads kept.1, writes kept.2, fun _ inside => removed ▸ List.mem_append_right _ inside, begun.1, completed.1, opens.1, ends.1⟩
    ⟨reads ran.1, writes ran.2, (NamesWithin.refl _).left.trans added, fun _ inside => removed ▸ List.mem_append_left _ inside,
      (NamesWithin.refl _).right.trans added, fun element same => ⟨begun.2 element same, opens.2 element same⟩, completed.2, ends.2⟩

private theorem search_counts {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} :
    ∀ (fuel : Nat) (frontier : List Taken) (seen : List ((Nat × ElementId) × List ElementId)) (found : Closure)
      (armed : Bool), Counts reading program walk found →
        Counts reading program walk (Kernel.Admission.Flow.closureWalk.go reading program walk fuel frontier seen found armed) ∧
          Woken program (Kernel.Admission.Flow.closureWalk.go reading program walk fuel frontier seen found armed) := by
  intro fuel
  induction fuel with
  | zero => intro frontier _ found _ counts; cases frontier <;> exact finished counts rfl
  | succ fuel ih =>
    intro frontier seen found armed counts
    cases frontier with
    | nil => exact finished counts rfl
    | cons head rest =>
      obtain ⟨visit, chain⟩ := head
      rw [Kernel.Admission.Flow.closureWalk.go]
      split
      · exact ih _ _ _ _ counts
      · cases visit with
        | fires boundary =>
          refine ih _ _ _ _ (visit_counts counts (visit := .fires boundary) (chain := chain) rfl (found.footprint.union { writes := { names := reading.fires boundary } })
            (by dsimp only [lifetimeNames, removedBy]; rw [take_new])
            (footprint_left _ _) (footprint_right _ _) rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩
            ⟨id, fun _ same => (nomatch same)⟩)
        | passes element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .passes element) (chain := chain) rfl (found.footprint.union (contribution reading program element).footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [take_new]; rfl)
            (footprint_left _ _) (footprint_right _ _) rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩
            ⟨id, fun _ same => (nomatch same)⟩)
        | released element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .released element) (chain := chain) rfl (found.footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [Nat.sub_self, List.take_zero])
            ⟨NamesWithin.refl _, NamesWithin.refl _⟩ ⟨NamesWithin.empty _, NamesWithin.empty _⟩ rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩
            ⟨id, fun _ same => (nomatch same)⟩)
        | completes element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .completes element) (chain := chain) rfl
            (found.footprint.union (contribution reading program element).footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [← List.append_assoc, take_new]; rfl)
            (footprint_left _ _) (footprint_right _ _) (List.append_assoc ..).symm ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => List.mem_cons_of_mem _, fun _ same => ?_⟩ ⟨id, fun _ same => (nomatch same)⟩)
          rcases same with same | same
          · cases same; exact List.mem_cons_self
          · cases same.1
        | enters element =>
          have begins : ∀ other : Element, Kernel.Admission.Flow.Visit.enters element = .enters other →
              other.header.id ∈ element.header.id :: found.begun := fun _ same => by cases same; exact List.mem_cons_self
          have opens : ∀ other : Element, Kernel.Admission.Flow.Visit.enters element = .enters other →
              ∀ wakes ∈ opened program other (stopsAt reading walk other),
                wakes ∈ found.wakes ++ opened program element (stopsAt reading walk element) := fun _ same wakes inside => by
            cases same; exact List.mem_append_right _ inside
          cases halted : stopsAt reading walk element with
          | true =>
            have halted' : (walk.stop element && !runsThrough reading element) = true := halted
            simp only [halted', ite_true]
            refine ih _ _ _ _ (visit_counts counts (visit := .enters element) (chain := chain) rfl
              (found.footprint.union { reads := beginReads program element })
              (by dsimp only [lifetimeNames, removedBy]; rw [take_new, halted]; rfl)
              (footprint_left _ _) ?_
              (by dsimp only [removedBy]; rw [halted]; rfl) ⟨fun _ => List.mem_cons_of_mem _, begins⟩
              ⟨fun _ => List.mem_append_left _, halted ▸ opens⟩ ⟨fun _ => id, fun _ same => ?_⟩
              ⟨id, fun _ same goes => by cases same; rw [halted] at goes; cases goes⟩)
            · simp only [ranNames, halted, ite_true]
              exact footprint_right found.footprint { reads := beginReads program element }
            · rcases same with same | ⟨same, runs⟩
              · cases same
              · cases same; rw [halted] at runs; cases runs
          | false =>
            have halted' : (walk.stop element && !runsThrough reading element) = false := halted
            simp only [halted', Bool.false_eq_true, ite_false]
            refine ih _ _ _ _ (visit_counts counts (visit := .enters element) (chain := chain) rfl
              (found.footprint.union (contribution reading program element).footprint)
              (by dsimp only [lifetimeNames, removedBy]; rw [← List.append_assoc, take_new, halted]; rfl)
              (footprint_left _ _) ?_
              (by dsimp only [removedBy]; rw [halted]; exact (List.append_assoc ..).symm) ⟨fun _ => List.mem_cons_of_mem _, begins⟩
              ⟨fun _ => List.mem_append_left _, halted ▸ opens⟩ ⟨fun _ => List.mem_cons_of_mem _, fun _ same => ?_⟩
              ⟨fun ended => Bool.or_eq_true_iff.mpr (.inl ended), fun _ same _ nowhere => by
                cases same; exact Bool.or_eq_true_iff.mpr (.inr nowhere)⟩)
            · simp only [ranNames, halted, Bool.false_eq_true, ite_false]
              exact footprint_right _ _
            · rcases same with same | ⟨same, _⟩
              · cases same
              · cases same; exact List.mem_cons_self

theorem closureWalk_counts {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} :
    Counts reading program walk (closureWalk reading program walk begun) ∧
      Woken program (closureWalk reading program walk begun) := by
  unfold closureWalk
  exact search_counts _ _ _ _ _ fun _ inside => (nomatch inside)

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

theorem flowTargets_own {program : Program} {flows : List FlowId} :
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

theorem beyond_own {reading : Reading} {program : Program} {element : Element} (member : element ∈ program.elements)
    {completes : Bool} : ∀ visit ∈ Kernel.Admission.Flow.beyond reading program element completes, Owned program visit :=
  fun visit inside => by
    unfold Kernel.Admission.Flow.beyond at inside
    rcases List.mem_append.mp inside with raised | besides
    · split at raised
      · exact catchers_own member visit raised
      · cases raised
    · exact besides_own visit besides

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

theorem onwardVisits_own {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} {element : Element} :
    ∀ visit ∈ Kernel.Admission.Flow.onwardVisits reading program walk element, Owned program visit := fun visit inside =>
  onwardAlong_own (chain := []) (visit, []) (by
    unfold Kernel.Admission.Flow.onwardAlong
    exact List.mem_map.mpr ⟨visit, inside, rfl⟩)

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

/-- Every resumption `opened` lists is the program's own. -/
theorem opened_own {program : Program} {element : Element} (member : element ∈ program.elements) {halts : Bool} :
    ∀ visit ∈ opened program element halts, Owned program visit := fun visit inside => by
  unfold Kernel.Admission.Flow.opened at inside
  simp only [List.mem_append] at inside
  rcases inside with (((caught | attached) | arms) | started) | called
  · split at caught
    · exact List.mem_singleton.mp caught ▸ .completes member
    · cases caught
  · split at attached
    · obtain ⟨boundary, held, rfl⟩ := List.mem_map.mp attached
      exact .fires member (List.mem_filter.mp held).1
    · cases attached
  · split at arms
    · obtain ⟨arm, held, rfl⟩ := List.mem_map.mp arms
      exact .completes (flowTargets_own arm (List.mem_filter.mp held).1)
    · cases arms
  · cases has : element.scope? with
    | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at started
    | some pair =>
      simp only [has, Option.map_some, Option.getD_some] at started
      obtain ⟨start, held, rfl⟩ := List.mem_map.mp started
      exact .enters (mem_children (starting_own start held))
  · obtain ⟨start, held, rfl⟩ := List.mem_map.mp called
    exact .enters (calledLevel_own start (starting_own start held))

/-- Every visit `found` took is the program's own. -/
@[expose] def OwnsAll (program : Program) (list : List Taken) : Prop := ∀ taken ∈ list, Owned program taken.1

private theorem search_owns {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk} :
    ∀ (fuel : Nat) (frontier : List Taken) (seen : List ((Nat × ElementId) × List ElementId)) (found : Closure)
      (armed : Bool), OwnsAll program found.taken → (∀ visit ∈ found.wakes, Owned program visit) → OwnsAll program frontier →
        OwnsAll program (Kernel.Admission.Flow.closureWalk.go reading program walk fuel frontier seen found armed).taken ∧
          ∀ visit ∈ (Kernel.Admission.Flow.closureWalk.go reading program walk fuel frontier seen found armed).wakes,
            Owned program visit := by
  intro fuel
  induction fuel with
  | zero => intro frontier _ found _ took woken _; cases frontier <;> exact ⟨took, woken⟩
  | succ fuel ih =>
    intro frontier seen found armed took woken waiting
    cases frontier with
    | nil => exact ⟨took, woken⟩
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
      · exact ih _ _ _ _ took woken later
      · cases visit with
        | fires boundary => exact ih _ _ _ _ grown woken (extends_ firedAlong_own releases)
        | passes element => exact ih _ _ _ _ grown woken (extends_ (fun _ inside => (nomatch inside)) releases)
        | released element =>
          exact ih _ _ _ _ grown woken (extends_ (fun _ inside => List.mem_singleton.mp inside ▸
            .enters (own.element (.inr (.inr (.inl rfl))))) releases)
        | completes element =>
          have member := own.element (.inr (.inl rfl))
          refine ih _ _ _ _ grown woken (extends_ (both (both onwardAlong_own (beyondAlong_own member)) fun taken inside => ?_) releases)
          split at inside
          · exact List.mem_singleton.mp inside ▸ .enters member
          · cases inside
        | enters element =>
          have member := own.element (.inl rfl)
          have entry := both (along (tag := chain) (entering_own (reading := reading) member))
            (along (tag := Kernel.Admission.Flow.calledChain element.header.id chain) (calledEntry_own (element := element)))
          have opens : ∀ (halts : Bool), ∀ visit ∈ found.wakes ++ opened program element halts, Owned program visit :=
            fun _ visit inside => (List.mem_append.mp inside).elim (woken visit) (opened_own member visit)
          dsimp only
          split
          · exact ih _ _ _ _ grown (opens _) (extends_ entry releases)
          · exact ih _ _ _ _ grown (opens _) (extends_ (both entry (both onwardAlong_own (beyondAlong_own member))) releases)

/-- **The search takes only the program's own visits** and leaves only its own resumptions open, from starts that are. -/
theorem closureWalk_owns {reading : Reading} {program : Program} {walk : Kernel.Admission.Flow.Walk}
    {begun : List Kernel.Admission.Flow.Visit} (starts : ∀ visit ∈ begun, Owned program visit) :
    OwnsAll program (Kernel.Admission.Flow.closureWalk reading program walk begun).taken ∧
      ∀ visit ∈ (Kernel.Admission.Flow.closureWalk reading program walk begun).wakes, Owned program visit := by
  unfold Kernel.Admission.Flow.closureWalk
  refine search_owns _ _ _ _ _ (fun _ inside => (nomatch inside)) (fun _ inside => (nomatch inside)) fun taken inside => ?_
  obtain ⟨visit, held, rfl⟩ := List.mem_map.mp inside
  exact starts visit held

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

/-! ## What the walk's readings find, both ways

The pairs of a mechanism read these where a reading that says more than the law would free a pair: what a broadcast took,
which Scopes two units share. -/

theorem catching_of {picks : Subscription → Bool} {element : Element} {visit : Kernel.Admission.Flow.Visit}
    (inside : visit ∈ Kernel.Admission.Flow.catching picks element) :
    ∃ own, ofLaw own = visit ∧ Laws.Flow.Catching (fun subscription => picks subscription = true) element own := by
  unfold Kernel.Admission.Flow.catching at inside
  simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff, List.mem_map, List.mem_filter,
    Option.filter_eq_some_iff, Option.bind_eq_some_iff] at inside
  rcases inside with (⟨subscription, ⟨⟨⟨header, payload⟩, has, caught⟩, picked⟩, rfl⟩ | ⟨boundary, ⟨held, picked⟩, rfl⟩) |
    ⟨subscription, ⟨⟨⟨header, payload⟩, has, caught⟩, picked⟩, rfl⟩
  · exact ⟨.completes element, rfl, .caught has caught picked⟩
  · cases has : element.envelope? with
    | none => rw [has] at held; cases held
    | some envelope => exact ⟨.fires boundary, rfl, .attached has (by simpa only [has, Option.map_some, Option.getD_some] using held) picked⟩
  · exact ⟨.enters element, rfl, .started ⟨header, payload, has, caught⟩ picked⟩

theorem callers_calls {program : Program} {call : Element} {process : CalledProcess} (inside : call ∈ callers program process) :
    call ∈ program.elements ∧ Laws.Flow.Calls program call process := by
  unfold Kernel.Admission.Flow.callers at inside
  obtain ⟨member, calls⟩ := List.mem_filter.mp inside
  obtain ⟨work, isCall, bound⟩ := (Option.any_eq_true _ _).mp calls
  obtain ⟨⟨header, payload⟩, has, isCall⟩ := Option.bind_eq_some_iff.mp isCall
  obtain ⟨found, boundIn, same⟩ := List.any_eq_true.mp bound
  exact ⟨member, header, payload, work, has, isCall, found, boundIn, beq_iff_eq.mp same⟩

/-- What `anchors` lists of a visit, the law says it hangs on. -/
theorem anchors_of {program : Program} {visit : Laws.Flow.Visit} {id : ElementId}
    (inside : id ∈ Kernel.Admission.Flow.anchors program (ofLaw visit)) : Laws.Flow.Anchors program visit id := by
  cases visit with
  | completes caught =>
    simp only [ofLaw, Kernel.Admission.Flow.anchors] at inside
    rcases List.mem_cons.mp inside with rfl | armed
    · exact .inl rfl
    · obtain ⟨flow, held, found⟩ := List.mem_filterMap.mp armed
      obtain ⟨member, target⟩ := List.mem_filter.mp held
      split at found
      · rename_i waits
        cases found
        obtain ⟨gateway, located, waits⟩ := (Option.any_eq_true _ _).mp waits
        exact .inr ⟨flow, member, beq_iff_eq.mp target, rfl, gateway, located, waits_of_routing waits⟩
      · cases found
  | fires boundary =>
    simp only [ofLaw, Kernel.Admission.Flow.anchors, Option.mem_toList, Option.map_eq_some_iff] at inside
    obtain ⟨⟨host, record⟩, located, rfl⟩ := inside
    exact ⟨host, record, located, rfl⟩
  | enters started =>
    simp only [ofLaw, Kernel.Admission.Flow.anchors] at inside
    split at inside
    · rename_i parent named
      exact .inl (by rw [named, List.mem_singleton.mp inside])
    · rename_i named
      cases located : program.processOf started.header with
      | none => rw [located] at inside; cases inside
      | some process =>
        simp only [located, Option.map_some, Option.getD_some] at inside
        obtain ⟨call, held, rfl⟩ := List.mem_map.mp inside
        obtain ⟨member, calls⟩ := callers_calls held
        exact .inr ⟨named, process, call, located, member, calls, rfl⟩
  | passes _ => cases inside
  | released _ => cases inside

/-- Every resumption an element the law's walk reaches leaves open, `opened` lists. -/
theorem opened_mem {program : Program} {element : Element} {stops : Prop} {halts : Bool} {visit : Laws.Flow.Visit}
    (halted : stops → halts = true ∨ (element.event? = none ∧ element.envelope? = none))
    (opens : Laws.Flow.Opened program element stops visit) : ofLaw visit ∈ opened program element halts := by
  unfold Kernel.Admission.Flow.opened
  cases opens with
  | caught stopped has listens signals =>
    rcases halted stopped with halts | ⟨none, _⟩
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
      have signals : Kernel.Admission.Flow.signalled _ = true := signals
      simp only [halts, has, Option.bind_some, listens, Option.any_some, signals, Bool.and_self, ite_true, ofLaw,
        List.mem_singleton]
    · rw [none] at has; cases has
  | attached stopped has inside signals =>
    rcases halted stopped with halts | ⟨_, none⟩
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      simp only [halts, ite_true, has, Option.map_some, Option.getD_some, ofLaw]
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, signals⟩, rfl⟩
    · rw [none] at has; cases has
  | arm waits outgoing targets has listens signals =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    have signals : Kernel.Admission.Flow.signalled _ = true := signals
    simp only [routing_waits waits, ite_true, ofLaw]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨targets_mem outgoing targets, by
      simp only [has, Option.bind_some, listens, Option.any_some, signals]⟩, rfl⟩
  | start has inside starting signals =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [has, Option.map_some, Option.getD_some, ofLaw]
    exact List.mem_map.mpr ⟨_, startingSubProcesses_mem inside starting signals, rfl⟩
  | called level inside starting signals =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, startingSubProcesses_mem (calledLevel_mem level inside) starting signals, rfl⟩)

/-- Every element `originsOf` gives is the element or a Call around it (`Laws.Flow.Encloses`). -/
theorem originsOf_encloses {program : Program} (canonical : Canonical program)
    (tops : ∀ member ∈ program.elements, ∀ process, program.processOf member.header = some process →
      ∃ top, Laws.Flow.Top program member top ∧ program.processOf top.header = some process)
    {element : Element} (seated : element ∈ program.elements) {origins : List Element}
    (checked : originsOf program element = some origins) :
    ∀ member ∈ origins, member = element ∨ Laws.Flow.Encloses program element.header.id member.header.id := by
  have upward : ∀ {member call : Element}, member ∈ program.elements → call ∈ callersOf program member →
      call ∈ program.elements ∧ Laws.Flow.Encloses program member.header.id call.header.id := by
    intro member call inside calls
    cases located : program.processOf member.header with
    | none => simp only [Kernel.Admission.Flow.callersOf, located, Option.map_none, Option.getD_none, List.not_mem_nil] at calls
    | some process =>
      rw [callersOf_of located] at calls
      obtain ⟨seated, calls⟩ := callers_calls calls
      obtain ⟨_, top, same⟩ := tops member inside process located
      exact ⟨seated, .call (canonical.element member inside) top same seated calls⟩
  simp only [Kernel.Admission.Flow.originsOf] at checked
  split at checked
  · cases checked
    suffices grows : ∀ {fuel : Nat} {found : List Element},
        (∀ member ∈ found, member ∈ program.elements ∧
          (member = element ∨ Laws.Flow.Encloses program element.header.id member.header.id)) →
        ∀ member ∈ callerClosure program fuel found, member = element ∨
          Laws.Flow.Encloses program element.header.id member.header.id from
      grows fun member inside => by rw [List.mem_singleton.mp inside]; exact ⟨seated, .inl rfl⟩
    intro fuel
    induction fuel with
    | zero => exact fun held member inside => (held member inside).2
    | succ _ ih =>
      intro found held member inside
      simp only [Kernel.Admission.Flow.callerClosure] at inside
      split at inside
      · exact (held member inside).2
      · refine ih (fun other grown => ?_) member inside
        rcases List.mem_append.mp grown with old | fresh
        · exact held other old
        · obtain ⟨base, baseIn, calls⟩ := List.mem_flatMap.mp (List.mem_filter.mp fresh).1
          obtain ⟨baseSeated, around⟩ := held base baseIn
          obtain ⟨callSeated, encloses⟩ := upward baseSeated calls
          refine ⟨callSeated, .inr ?_⟩
          rcases around with rfl | around
          · exact encloses
          · exact .trans around encloses
  · cases checked

/-! ## `reaches` finds every way a token may go -/

/-- `reaches` at a given fuel: its search from the same start along the same flows, the law's handle on the fuel the
executable search keeps inside (`reaches_eq`). -/
def reachesAt (program : Program) (fuel : Nat) (sources : List ElementId) (target : ElementId) : Bool :=
  Kernel.Admission.Flow.reaches.go program target fuel [] ((sources.flatMap (leavingOn program)).filterMap program.target?)

theorem reaches_eq {program : Program} {sources : List ElementId} {target : ElementId} :
    Kernel.Admission.Flow.reaches program sources target =
      reachesAt program (program.elements.length + 1) sources target := by
  unfold Kernel.Admission.Flow.reaches reachesAt
  rfl

private theorem reachesGo_step {program : Program} (resolve : TargetsResolve program) {target : ElementId} :
    ∀ {fuel : Nat} {seen next : List ElementId}, (∀ id ∈ next, ∃ element ∈ program.elements, element.header.id = id) →
      program.elements.countP (fun element => !seen.contains element.header.id) < fuel →
      Kernel.Admission.Flow.reaches.go program target (fuel + 1) seen next =
        Kernel.Admission.Flow.reaches.go program target fuel seen next := by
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

/-- A way of `length` steps around from an element to `target` that enters none of `seen`. -/
private inductive Way (program : Program) (seen : List ElementId) (target : ElementId) : Nat → ElementId → Prop where
  | here : target ∉ seen → Way program seen target 0 target
  | step {id next : ElementId} {flow : FlowId} {length : Nat} : id ∉ seen → flow ∈ around program id →
      program.target? flow = some next → Way program seen target length next → Way program seen target (length + 1) id

/-- A way either avoids `fresh` too or has a last element in it, after which it does. -/
private theorem way_leaves {program : Program} {seen fresh : List ElementId} {target : ElementId} (outside : target ∉ fresh)
    {length : Nat} {id : ElementId} (way : Way program seen target length id) :
    Way program (seen ++ fresh) target length id ∨ ∃ last ∈ fresh, ∃ flow ∈ around program last, ∃ next,
      program.target? flow = some next ∧ ∃ shorter < length, Way program (seen ++ fresh) target shorter next := by
  have both {id : ElementId} (first : id ∉ seen) (second : id ∉ fresh) : id ∉ seen ++ fresh := fun held =>
    (List.mem_append.mp held).elim first second
  induction way with
  | here unseen => exact .inl (.here (both unseen outside))
  | @step id next flow length unseen around leads _ ih =>
    rcases ih with clear | ⟨last, held, flow', ⟨around', next', leads', ⟨shorter, fewer, rest⟩⟩⟩
    · by_cases inside : id ∈ fresh
      · exact .inr ⟨id, inside, flow, around, next, leads, length, Nat.lt_succ_self _, clear⟩
      · exact .inl (.step (both unseen inside) around leads clear)
    · exact .inr ⟨last, held, flow', around', next', leads', shorter, Nat.lt_succ_of_lt fewer, rest⟩

private theorem reachesGo_of {program : Program} {target : ElementId} :
    ∀ {fuel length : Nat} {seen next : List ElementId} {id : ElementId}, length < fuel → id ∈ next →
      Way program seen target length id → Kernel.Admission.Flow.reaches.go program target fuel seen next = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ short; omega
  | succ fuel ih =>
    intro length seen next id short start way
    simp only [Kernel.Admission.Flow.reaches.go]
    by_cases arrived : target ∈ next
    · simp only [List.contains_iff_mem.mpr arrived, Bool.true_or]
    · have unseen : id ∉ seen := by cases way <;> assumption
      have fresh : id ∈ (next.filter (!seen.contains ·)).eraseDups :=
        List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨start, by simpa using unseen⟩)
      have outside : target ∉ (next.filter (!seen.contains ·)).eraseDups := fun held =>
        arrived (List.mem_filter.mp (List.mem_eraseDups.mp held)).1
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      simp only [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem fresh), Bool.not_false, Bool.true_and]
      have onward : ∃ last ∈ (next.filter (!seen.contains ·)).eraseDups, ∃ flow ∈ around program last, ∃ next',
          program.target? flow = some next' ∧ ∃ shorter < length,
            Way program (seen ++ (next.filter (!seen.contains ·)).eraseDups) target shorter next' := by
        rcases way_leaves outside way with clear | leaves
        · have : id ∉ seen ++ (next.filter (!seen.contains ·)).eraseDups := by cases clear <;> assumption
          exact absurd (List.mem_append_right _ fresh) this
        · exact leaves
      obtain ⟨last, held, flow, ⟨around, next', leads, ⟨shorter, fewer, rest⟩⟩⟩ := onward
      exact ih (length := shorter) (by omega)
        (List.mem_filterMap.mpr ⟨flow, List.mem_flatMap.mpr ⟨last, held, around⟩, leads⟩) rest

/-- **`reaches` finds every way** along which a token leaving one of its sources may go (`Laws.Flow.Goes`). -/
theorem reaches_of {program : Program} (resolve : TargetsResolve program) {sources : List ElementId} {source target : ElementId}
    (listed : source ∈ sources) (goes : Laws.Flow.Goes program source target) :
    Kernel.Admission.Flow.reaches program sources target = true := by
  have way : ∃ first, first ∈ (sources.flatMap (leavingOn program)).filterMap program.target? ∧
      ∃ length, Way program [] target length first := by
    have extend : ∀ {length : Nat} {first middle next : ElementId} {flow : FlowId}, Way program [] middle length first →
        flow ∈ around program middle → program.target? flow = some next → Way program [] next (length + 1) first := by
      intro length first middle next flow way around leads
      induction way with
      | here _ => exact .step List.not_mem_nil around leads (.here List.not_mem_nil)
      | step unseen around' leads' _ ih => exact .step unseen around' leads' ih
    induction goes with
    | @first flow target stepped leads =>
      exact ⟨target, List.mem_filterMap.mpr ⟨flow, List.mem_flatMap.mpr ⟨source, listed, stepsOn_mem stepped⟩, leads⟩, 0,
        .here List.not_mem_nil⟩
    | next _ stepped leads ih =>
      obtain ⟨first, start, length, way⟩ := ih
      exact ⟨first, start, length + 1, extend way (stepsAround_mem stepped) leads⟩
  obtain ⟨first, start, length, way⟩ := way
  rw [← reaches_settled resolve (more := program.elements.length + 1 + length) (by omega)]
  unfold reachesAt
  exact reachesGo_of (length := length) (by omega) start way

/-! ## A removal admission lists, the law has -/

theorem interruption_sound {program : Program} {boundary : Boundary} {withdrawal : Kernel.Admission.Flow.Withdrawal}
    (listed : withdrawal ∈ Kernel.Admission.Flow.interruption program boundary) :
    Laws.Flow.Interruption program boundary (regionOf withdrawal) := by
  unfold Kernel.Admission.Flow.interruption at listed
  split at listed
  · rename_i interrupting
    obtain ⟨⟨host, record⟩, located, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp listed)
    exact ⟨interrupting, host, record, located, rfl⟩
  · cases listed

theorem removal_sound {reading : Reading} {element : Element}
    (interrupts : reading.interrupts element = true → Laws.Flow.Interrupts element)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} (listed : withdrawal ∈ Kernel.Admission.Flow.removal reading element) :
    Laws.Flow.Removal element (regionOf withdrawal) := by
  unfold Kernel.Admission.Flow.removal at listed
  split at listed
  · rename_i either
    cases List.mem_singleton.mp listed
    refine ⟨(Bool.or_eq_true_iff.mp either).imp interrupts fun ends => ?_, rfl⟩
    obtain ⟨thrown, has, ends⟩ := (Option.any_eq_true _ _).mp ends
    obtain ⟨⟨header, payload⟩, typed, throws⟩ := Option.bind_eq_some_iff.mp has
    exact ⟨thrown, ⟨header, payload, typed, throws⟩, ends⟩
  · cases listed

theorem mayRemove_of_surely {program : Program} {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (removes : Kernel.Admission.Flow.surelyRemoves program withdrawal id = true) :
    Kernel.Admission.Flow.mayRemove program withdrawal id = true := by
  unfold Kernel.Admission.Flow.surelyRemoves at removes
  unfold Kernel.Admission.Flow.mayRemove
  cases settled : Kernel.Admission.Flow.removesChecked program withdrawal id with
  | none => rfl
  | some answer => simpa only [settled, Option.getD_some] using removes

/-- The Signal admission reads a throw throws is the law's. -/
theorem thrownSignal_iff {element : Element} {signal : SignalTrigger} :
    Kernel.Admission.Flow.thrownSignal element = some signal ↔
      ∃ thrown, Laws.Flow.Thrown element thrown ∧ (throwView thrown).signal = some signal := by
  unfold Kernel.Admission.Flow.thrownSignal
  constructor
  · intro found
    obtain ⟨thrown, has, signals⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨header, payload⟩, typed, throws⟩ := Option.bind_eq_some_iff.mp has
    exact ⟨thrown, ⟨header, payload, typed, throws⟩, signals⟩
  · rintro ⟨thrown, ⟨header, payload, typed, throws⟩, signals⟩
    simp only [typed, Option.bind_some, throws, signals]

/-! ## What one write wakes, and what a completion queues -/

theorem queuedBeside_eq {reading : Reading} {program : Program} {element : Element} :
    Kernel.Admission.Flow.queuedBeside reading program element = Kernel.Admission.Flow.beyond reading program element true ++
      if ((element.envelope?).bind (·.multiInstance)).isSome then [.enters element] else [] := by
  unfold Kernel.Admission.Flow.queuedBeside
  rfl

/-- A wake the law says a write may cause, `writeWakes` lists. -/
theorem writeWakes_mem {program : Program} (canonical : Canonical program) {written : NameSet} {visit : Laws.Flow.Visit}
    (wakes : Laws.Flow.WriteWakes program written visit) :
    Seated program visit ∧ ofLaw visit ∈ Kernel.Admission.Flow.writeWakes program written := by
  unfold Kernel.Admission.Flow.writeWakes
  cases wakes with
  | conditional catching makes =>
    exact ⟨programCatching_seated catching, List.mem_append_left _ (List.mem_filter.mpr
      ⟨conditionalCatches_mem catching, mayMakeTrue_of (fun _ => id) id makes⟩)⟩
  | release seated holds reads =>
    exact ⟨seated, List.mem_append_right _ (releasedBy_mem canonical seated holds reads rfl)⟩

/-- A visit some write may wake is a Conditional resumption or the release of an element that may hold. -/
theorem wakeable_mem {program : Program} (canonical : Canonical program) {visit : Laws.Flow.Visit}
    (wakes : Laws.Flow.Wakeable program visit) :
    Seated program visit ∧ ofLaw visit ∈ Kernel.Admission.Flow.conditionalCatches program ++ Kernel.Admission.Flow.releasable program := by
  obtain ⟨written, wakes⟩ := wakes
  refine ⟨(writeWakes_mem canonical wakes).1, ?_⟩
  cases wakes with
  | conditional catching _ => exact List.mem_append_left _ (conditionalCatches_mem catching)
  | release seated holds _ =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨seated, mayHold_of canonical seated holds⟩, rfl⟩)

/-- A wake the law says `element` holds is a Conditional resumption of its own or its own release. -/
theorem owns_mem {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit} (owns : Laws.Flow.Owns program element visit) :
    Seated program visit ∧ ofLaw visit ∈ Kernel.Admission.Flow.catching Kernel.Admission.Flow.conditional element ++
      if Kernel.Admission.Flow.mayHold program element then [.released element] else [] := by
  cases owns with
  | conditional caught => exact ⟨catching_seated seated caught, List.mem_append_left _ (catching_mem (picks := Kernel.Admission.Flow.conditional) caught)⟩
  | release holds =>
    refine ⟨seated, List.mem_append_right _ ?_⟩
    rw [ite_eq_left (mayHold_of canonical seated holds)]
    exact List.mem_cons_self

theorem conditional_of {subscription : Subscription} (picked : Laws.Flow.Conditional subscription) :
    Kernel.Admission.Flow.conditional subscription = true := by
  unfold Kernel.Admission.Flow.conditional
  exact picked

/-- The none starts of the level a Call opens, as the law states its entry begins them. -/
theorem calledStarts_iff {program : Program} {element child : Element} :
    child ∈ Kernel.Admission.Flow.calledStarts program element ↔ ∃ level, Laws.Flow.CalledLevel program element level ∧
      child ∈ level ∧ ∃ header payload, child.start? = some (header, payload) ∧ payload.subscription = none := by
  unfold Kernel.Admission.Flow.calledStarts
  rw [List.mem_filter]
  constructor
  · rintro ⟨inside, starts⟩
    obtain ⟨⟨header, payload⟩, has, plain⟩ := (Option.any_eq_true _ _).mp starts
    unfold Kernel.Admission.Flow.calledLevel at inside
    cases called : element.activity?.bind fun (_, payload) => payload.work.call? with
    | none => simp only [called, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
    | some work =>
      simp only [called, Option.map_some, Option.getD_some] at inside
      obtain ⟨process, bound, held⟩ := List.mem_flatMap.mp inside
      exact ⟨_, ⟨work, called, process, bound, rfl⟩, held, header, payload, has, Option.isNone_iff_eq_none.mp plain⟩
  · rintro ⟨level, called, inside, ⟨header, payload, has, plain⟩⟩
    exact ⟨calledLevel_mem called inside, by simp only [has, Option.any_some, plain, Option.isNone_none]⟩

end Kernel.Laws.Admission.Flow
