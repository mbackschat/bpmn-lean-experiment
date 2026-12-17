module

public import Kernel.Laws.Admission.Flow.Concurrency
public import Kernel.Laws.IL.Reads
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Check

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Reading Closure Withdrawal closureWalk checkedWalk runsThrough contribution contributionAlong
  interruption removal earlyEnd opened subscriptionNames heldSubscriptions endedBy wokenReads Taken)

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

/-- `after` holds what `before` does. -/
structure Keeps (before after : Closure) : Prop where
  reads : NamesWithin before.footprint.reads after.footprint.reads
  writes : NamesWithin before.footprint.writes after.footprint.writes
  withdraws : ∀ withdrawal ∈ before.withdraws, withdrawal ∈ after.withdraws
  begun : ∀ id ∈ before.begun, id ∈ after.begun
  completed : ∀ id ∈ before.completed, id ∈ after.completed
  wakes : ∀ visit ∈ before.wakes, visit ∈ after.wakes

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
    fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩, ?_⟩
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
        element.header.id ∈ after.completed) : Counts reading program walk after := by
  have reads : ∀ {names : NameSet}, NamesWithin names base.reads → NamesWithin names after.footprint.reads :=
    fun within => foot ▸ within.trans (footprint_left _ _).1
  have writes : ∀ {names : NameSet}, NamesWithin names base.writes → NamesWithin names after.footprint.writes :=
    fun within => foot ▸ within.trans (footprint_left _ _).2
  have added : NamesWithin ((lifetimeNames reading program walk visit).union
      (endedBy program (removedBy reading program walk chain visit))) after.footprint.reads :=
    foot ▸ (footprint_right base { reads := _ }).1
  refine counts.step took
    ⟨reads kept.1, writes kept.2, fun _ inside => removed ▸ List.mem_append_right _ inside, begun.1, completed.1, opens.1⟩
    ⟨reads ran.1, writes ran.2, (NamesWithin.refl _).left.trans added, fun _ inside => removed ▸ List.mem_append_left _ inside,
      (NamesWithin.refl _).right.trans added, fun element same => ⟨begun.2 element same, opens.2 element same⟩, completed.2⟩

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
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩)
        | passes element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .passes element) (chain := chain) rfl (found.footprint.union (contribution reading program element).footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [take_new]; rfl)
            (footprint_left _ _) (footprint_right _ _) rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩)
        | released element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .released element) (chain := chain) rfl (found.footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [Nat.sub_self, List.take_zero])
            ⟨NamesWithin.refl _, NamesWithin.refl _⟩ ⟨NamesWithin.empty _, NamesWithin.empty _⟩ rfl ⟨fun _ => id, fun _ same => (nomatch same)⟩ ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => same.elim (fun same => (nomatch same)) fun same => (nomatch same.1)⟩)
        | completes element =>
          refine ih _ _ _ _ (visit_counts counts (visit := .completes element) (chain := chain) rfl
            (found.footprint.union (contribution reading program element).footprint)
            (by dsimp only [lifetimeNames, removedBy]; rw [← List.append_assoc, take_new]; rfl)
            (footprint_left _ _) (footprint_right _ _) (List.append_assoc ..).symm ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => id, fun _ same => (nomatch same)⟩
            ⟨fun _ => List.mem_cons_of_mem _, fun _ same => ?_⟩)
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
          cases stops : stopsAt reading walk element with
          | true =>
            have stops' : (walk.stop element && !runsThrough reading element) = true := stops
            simp only [stops', ite_true]
            refine ih _ _ _ _ (visit_counts counts (visit := .enters element) (chain := chain) rfl
              (found.footprint.union { reads := beginReads program element })
              (by dsimp only [lifetimeNames, removedBy]; rw [take_new, stops]; rfl)
              (footprint_left _ _) ?_
              (by dsimp only [removedBy]; rw [stops]; rfl) ⟨fun _ => List.mem_cons_of_mem _, begins⟩
              ⟨fun _ => List.mem_append_left _, stops ▸ opens⟩ ⟨fun _ => id, fun _ same => ?_⟩)
            · simp only [ranNames, stops, ite_true]
              exact footprint_right found.footprint { reads := beginReads program element }
            · rcases same with same | ⟨same, runs⟩
              · cases same
              · cases same; rw [stops] at runs; cases runs
          | false =>
            have stops' : (walk.stop element && !runsThrough reading element) = false := stops
            simp only [stops', Bool.false_eq_true, ite_false]
            refine ih _ _ _ _ (visit_counts counts (visit := .enters element) (chain := chain) rfl
              (found.footprint.union (contribution reading program element).footprint)
              (by dsimp only [lifetimeNames, removedBy]; rw [← List.append_assoc, take_new, stops]; rfl)
              (footprint_left _ _) ?_
              (by dsimp only [removedBy]; rw [stops]; exact (List.append_assoc ..).symm) ⟨fun _ => List.mem_cons_of_mem _, begins⟩
              ⟨fun _ => List.mem_append_left _, stops ▸ opens⟩ ⟨fun _ => List.mem_cons_of_mem _, fun _ same => ?_⟩)
            · simp only [ranNames, stops, Bool.false_eq_true, ite_false]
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

end Kernel.Laws.Admission.Flow
