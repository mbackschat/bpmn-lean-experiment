module

public import Kernel.Laws.Admission.Flow.Covers
public import Kernel.Laws.Admission.Flow
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Check
import Kernel.Laws.IL.Types.Work

/-! # Laws of the checked closure: it covers the account of its unit

`checkedWalk_covers`, on which each queuing mechanism's proof rests: where the checker accepted a closure, it holds all the
law's account says of a unit the walk follows (`Follows`), its names, removals, uses, openings, endings and what is exposed
of it (`Covers`). `Grounded` is what it needs of the program, which admission establishes
(`Kernel.Laws.AdmissionRegistry.grounded_of_admit`). A mechanism's proof reads a closure by `Covers` alone, and no
statement here reads more of a visit's chain of Calls than the walk's own rules do. -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Reading Closure chainOf originsOf callerClosure callersOf holdsId mayRemove ancestors
  declaredIn raisedCodes caughtWithin escapesAlong besidesChecked checkedWalk closureWalk
  declaredChecked localCatchers catchersChecked subscriptionNames heldSubscriptions endedBy wokenReads contribution)

/-! ## Parent chains that end -/

/-- A chain that ends within `fuel` Scopes holds its start and every member's parent, at any fuel that reaches its end. -/
theorem ancestors_closed {program : Program} {fuel : Nat} {parent : Option ElementId}
    (ends : Laws.Flow.ChainEnds program fuel parent) : ∀ {more : Nat}, fuel ≤ more →
      (∀ id, parent = some id → ∃ member ∈ ancestors program more parent, member.header.id = id) ∧
        ∀ member ∈ ancestors program more parent, ∀ id, member.header.parent = some id →
          ∃ other ∈ ancestors program more parent, other.header.id = id := by
  induction ends with
  | top => intro more _; exact ⟨fun _ none => (nomatch none), fun _ inside => by rw [ancestors_none] at inside; cases inside⟩
  | @up smaller id element found _ ih =>
    intro more bound
    obtain ⟨fewer, rfl⟩ : ∃ fewer, more = fewer + 1 := ⟨more - 1, by omega⟩
    obtain ⟨first, rest⟩ := ih (more := fewer) (by omega)
    simp only [ancestors, found]
    refine ⟨fun _ same => ?_, fun member inside parent named => ?_⟩
    · cases same; exact ⟨element, List.mem_cons_self, element?_header found⟩
    · rcases List.mem_cons.mp inside with rfl | later
      · obtain ⟨other, held, same⟩ := first parent named
        exact ⟨other, List.mem_cons_of_mem _ held, same⟩
      · obtain ⟨other, held, same⟩ := rest member later parent named
        exact ⟨other, List.mem_cons_of_mem _ held, same⟩

/-- The last of a chain that ends has no parent. -/
theorem ancestors_last {program : Program} {fuel : Nat} {parent : Option ElementId}
    (ends : Laws.Flow.ChainEnds program fuel parent) : ∀ {more : Nat}, fuel ≤ more →
      ∀ last, (ancestors program more parent).getLast? = some last → last.header.parent = none := by
  induction ends with
  | top => intro _ _ _ has; rw [ancestors_none] at has; cases has
  | @up smaller id element found deeper ih =>
    intro more bound last has
    obtain ⟨fewer, rfl⟩ : ∃ fewer, more = fewer + 1 := ⟨more - 1, by omega⟩
    simp only [ancestors, found] at has
    cases rest : ancestors program fewer element.header.parent with
    | nil =>
      rw [rest, List.getLast?_singleton] at has
      cases has
      cases parent : element.header.parent with
      | none => rfl
      | some above =>
        obtain ⟨_, held, _⟩ := (ancestors_closed deeper (more := fewer) (by omega)).1 above parent
        rw [rest] at held; cases held
    | cons first others =>
      rw [rest, List.getLast?_cons_cons] at has
      exact ih (more := fewer) (by omega) last (rest ▸ has)

/-- Admission's parent chains: each ends within fewer Scopes than the program has elements. -/
@[expose] def ChainsEnd (program : Program) : Prop :=
  ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent

theorem ancestors_ancestor {program : Program} (canonical : Canonical program) {element member : Element}
    (seated : element ∈ program.elements)
    (inside : member ∈ ancestors program program.elements.length element.header.parent) :
    Laws.Flow.Ancestor program element member := by
  refine ⟨?_, ancestors_found inside⟩
  cases parent : element.header.parent with
  | none => rw [parent, ancestors_none] at inside; cases inside
  | some id => exact ancestors_within (canonical.element element seated) parent (parent ▸ inside)

theorem ancestors_top {program : Program} (canonical : Canonical program) (ended : ChainsEnd program) {element : Element}
    (seated : element ∈ program.elements) : Laws.Flow.Top program element
      (((ancestors program program.elements.length element.header.parent).getLast?).getD element) := by
  cases last : (ancestors program program.elements.length element.header.parent).getLast? with
  | none =>
    refine .inl ⟨?_, rfl⟩
    cases parent : element.header.parent with
    | none => rfl
    | some id =>
      obtain ⟨_, held, _⟩ := (ancestors_closed (ended element seated) (more := program.elements.length) (by omega)).1 id parent
      rw [List.getLast?_eq_none_iff.mp last] at held; cases held
  | some top =>
    exact .inr ⟨ancestors_ancestor canonical seated (List.mem_of_getLast? last),
      ancestors_last (ended element seated) (more := program.elements.length) (by omega) top last⟩

/-- An element's process is that of the top of its parent chain. -/
theorem top_process {program : Program} (canonical : Canonical program) (ended : ChainsEnd program) {element : Element}
    (seated : element ∈ program.elements) {process : CalledProcess} (located : program.processOf element.header = some process) :
    ∃ top, Laws.Flow.Top program element top ∧ program.processOf top.header = some process := by
  suffices climbs : ∀ {fuel : Nat} {parent : Option ElementId}, Laws.Flow.ChainEnds program fuel parent →
      ∀ {element : Element}, element ∈ program.elements → element.header.parent = parent →
        ∃ top ∈ program.elements, Laws.Flow.Top program element top ∧
          processAt program element.header.id = processAt program top.header.id by
    obtain ⟨top, inside, above, same⟩ := climbs (ended element seated) seated rfl
    rw [processAt_element (canonical.element element seated), processAt_element (canonical.element top inside)] at same
    exact ⟨top, above, same ▸ located⟩
  intro fuel parent ends
  induction ends with
  | top => exact fun {element} seated top => ⟨element, seated, .inl ⟨top, rfl⟩, rfl⟩
  | @up _ id scope found _ ih =>
    intro element seated named
    have inner : Laws.Flow.Within program element.header.id id := .parent (canonical.element element seated) named
    obtain ⟨top, inside, above, same⟩ := ih (element?_mem found) rfl
    refine ⟨top, inside, .inr ?_, (processAt_child canonical ended seated named).trans (element?_header found ▸ same)⟩
    rcases above with ⟨parentless, rfl⟩ | ⟨⟨within, located⟩, parentless⟩
    · exact ⟨⟨(element?_header found).symm ▸ inner, canonical.element _ inside⟩, parentless⟩
    · exact ⟨⟨.trans inner ((element?_header found) ▸ within), located⟩, parentless⟩

/-- The Calls around an element are the program's own. -/
theorem callersOf_own {program : Program} {member call : Element} (calls : call ∈ callersOf program member) :
    call ∈ program.elements := by
  cases located : program.processOf member.header with
  | none => rw [callersOf_root located] at calls; cases calls
  | some process =>
    rw [callersOf_of located] at calls
    exact (callers_calls calls).1

/-! ## What a removal settles -/

/-- Every chain of an admitted program is closed within the fuel `chainOf` gives it. -/
theorem chainOf_settled {program : Program} (ended : ChainsEnd program) {element : Element} (seated : element ∈ program.elements) :
    (chainOf program element).isSome = true := by
  obtain ⟨first, rest⟩ := ancestors_closed (ended element seated) (more := program.elements.length) (by omega)
  unfold Kernel.Admission.Flow.chainOf
  simp only
  split
  · rfl
  · rename_i open_
    refine absurd (List.all_eq_true.mpr fun member inside => ?_) open_
    cases parent : member.header.parent with
    | none => rfl
    | some id =>
      have held : ∃ other ∈ ancestors program program.elements.length element.header.parent, other.header.id = id := by
        rcases List.mem_cons.mp inside with rfl | inside
        · exact first id parent
        · exact rest member inside id parent
      obtain ⟨other, held, same⟩ := held
      simp only [Option.all_some, Bool.or_eq_true]
      exact .inl (List.any_eq_true.mpr ⟨other, held, beq_iff_eq.mpr same⟩)

/-- The Calls around an element are closed within the fuel `originsOf` gives them: each round finds an element not yet
held. -/
theorem originsOf_settled {program : Program} (element : Element) : (originsOf program element).isSome = true := by
  have closes : ∀ {fuel : Nat} {found : List Element},
      program.elements.countP (fun other => !holdsId found other) ≤ fuel →
      ∀ member ∈ callerClosure program fuel found, ∀ call ∈ callersOf program member,
        holdsId (callerClosure program fuel found) call = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro found few member _ call calls
      have held := List.countP_eq_zero.mp (Nat.le_zero.mp few) call (callersOf_own calls)
      simpa only [Kernel.Admission.Flow.callerClosure, Bool.not_eq_true', Bool.not_eq_false] using held
    | succ fuel ih =>
      intro found few
      simp only [Kernel.Admission.Flow.callerClosure]
      split
      · rename_i none
        intro member inside call calls
        cases held : holdsId found call with
        | true => rfl
        | false =>
          have fresh : call ∈ (found.flatMap (callersOf program)).filter (!holdsId found ·) :=
            List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨member, inside, calls⟩, by simp only [held, Bool.not_false]⟩
          rw [List.isEmpty_iff.mp none] at fresh
          cases fresh
      · rename_i some_
        refine ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ few))
        obtain ⟨call, fresh⟩ := List.exists_mem_of_ne_nil _ fun empty => some_ (List.isEmpty_iff.mpr empty)
        obtain ⟨called, missing⟩ := List.mem_filter.mp fresh
        obtain ⟨member, _, calls⟩ := List.mem_flatMap.mp called
        refine countP_lt (fun other _ missed => ?_) (callersOf_own calls) missing ?_
        · simp only [Kernel.Admission.Flow.holdsId, List.any_append, Bool.not_or, Bool.and_eq_true] at missed ⊢
          exact missed.1
        · simp only [Kernel.Admission.Flow.holdsId, List.any_append, Bool.not_eq_false', Bool.or_eq_true]
          exact .inr (List.any_eq_true.mpr ⟨call, fresh, BEq.rfl⟩)
  unfold Kernel.Admission.Flow.originsOf
  simp only
  split
  · rfl
  · rename_i open_
    exact absurd (List.all_eq_true.mpr fun member inside => List.all_eq_true.mpr fun call calls =>
      closes List.countP_le_length member inside call calls) open_

/-- **A removal settles, and what it removes the law's region removes.** With `removesChecked_sound`, `mayRemove` and
`surelyRemoves` both read the law's `Removes` on an admitted program. -/
theorem removes_of_may {program : Program} (canonical : Canonical program) (ended : ChainsEnd program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId} (may : mayRemove program withdrawal id = true) :
    Laws.Flow.Removes program (regionOf withdrawal) id := by
  unfold Kernel.Admission.Flow.mayRemove Kernel.Admission.Flow.removesChecked at may
  split at may
  · rename_i every
    exact .everything every
  · split at may
    · cases may
    · rename_i element located
      have seated := element?_mem located
      obtain ⟨origins, made⟩ := Option.isSome_iff_exists.mp (originsOf_settled (program := program) element)
      obtain ⟨_, owned, _⟩ := originsOf_sound seated made
      rw [made, Option.bind_some] at may
      simp only at may
      split at may
      · rw [Option.getD_some] at may
        obtain ⟨_, inside, holds⟩ := List.any_eq_true.mp may
        obtain ⟨origin, held, rfl⟩ := List.mem_map.mp inside
        obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ended (owned origin held))
        rw [chained, Option.map_some, Option.getD_some] at holds
        have removed : Laws.Flow.Removes program (regionOf withdrawal) origin.header.id := by
          have self := canonical.element origin (owned origin held)
          unfold Kernel.Admission.Flow.regionHolds at holds
          split at holds
          · rename_i root rooted
            rcases Bool.or_eq_true_iff.mp holds with own | within
            · obtain ⟨inclusive, same⟩ := Bool.and_eq_true_iff.mp own
              exact .host (rooted.trans (congrArg some (beq_iff_eq.mp same).symm)) inclusive self
            · obtain ⟨scope, listed, same⟩ := List.any_eq_true.mp within
              cases beq_iff_eq.mp same
              obtain ⟨around, found⟩ := chain_ancestor canonical (owned origin held) chained listed
              exact .inside rooted self found around
          · rename_i rootless
            obtain ⟨source, sourced, same⟩ : ∃ source, program.element? withdrawal.source = some source ∧
                (program.processOf source.header).map (·.definition) = (program.processOf origin.header).map (·.definition) := by
              cases sourced : program.element? withdrawal.source with
              | none => rw [sourced] at holds; cases holds
              | some source => rw [sourced] at holds; exact ⟨source, rfl, beq_iff_eq.mp holds⟩
            exact .level rootless sourced self same
        have outward : ∀ {around : List Element}, (∀ member ∈ around, member ∈ program.elements ∧
              (Laws.Flow.Removes program (regionOf withdrawal) member.header.id →
                Laws.Flow.Removes program (regionOf withdrawal) id)) → ∀ {fuel : Nat},
            ∀ member ∈ callerClosure program fuel around, Laws.Flow.Removes program (regionOf withdrawal) member.header.id →
              Laws.Flow.Removes program (regionOf withdrawal) id := by
          intro around starts fuel
          induction fuel generalizing around with
          | zero => exact fun member inside => (starts member inside).2
          | succ _ ih =>
            intro member inside
            simp only [Kernel.Admission.Flow.callerClosure] at inside
            split at inside
            · exact (starts member inside).2
            · refine ih (fun other grown => ?_) member inside
              rcases List.mem_append.mp grown with old | fresh
              · exact starts other old
              · obtain ⟨base, baseIn, calls⟩ := List.mem_flatMap.mp (List.mem_filter.mp fresh).1
                obtain ⟨baseSeated, goes⟩ := starts base baseIn
                cases process : program.processOf base.header with
                | none => rw [callersOf_root process] at calls; cases calls
                | some process =>
                  rw [callersOf_of process] at calls
                  obtain ⟨callSeated, calls⟩ := callers_calls calls
                  exact ⟨callSeated, fun removed =>
                    goes (.called (canonical.element base baseSeated) process callSeated calls removed)⟩
        simp only [Kernel.Admission.Flow.originsOf] at made
        split at made
        · cases made
          refine outward (fun member inside => ?_) origin held removed
          rw [List.mem_singleton.mp inside]
          exact ⟨seated, fun removed => element?_header located ▸ removed⟩
        · cases made
      · rename_i unsettled
        refine absurd (List.all_eq_true.mpr fun _ inside => ?_) unsettled
        obtain ⟨origin, held, rfl⟩ := List.mem_map.mp inside
        rw [Option.isSome_map]
        exact chainOf_settled ended (owned origin held)

/-! ## A catcher admission trusts, the law has -/

theorem caughtWithin_sound {reading : Reading} {program : Program} (canonical : Canonical program) (ended : ChainsEnd program)
    (catchesError : ∀ subscription code, reading.catchesError subscription code = true →
      Laws.Flow.CatchesError subscription code)
    {element : Element} (seated : element ∈ program.elements) {code : Option String}
    (caught : caughtWithin reading program element code = true) : Laws.Flow.CaughtWithin program element code := by
  unfold Kernel.Admission.Flow.caughtWithin at caught
  obtain ⟨visit, inside, takes⟩ := List.any_eq_true.mp caught
  obtain ⟨subscription, has, read⟩ := (Option.any_eq_true _ _).mp takes
  clear takes
  have takes := catchesError subscription code read
  have raise : Laws.Flow.CatchesRaise subscription := let ⟨trigger, same, _⟩ := takes; .inl ⟨trigger, same⟩
  simp only [Kernel.Admission.Flow.catchers] at inside
  rcases List.mem_append.mp inside with own | outward
  · unfold Kernel.Admission.Flow.catchers.levelCatchers at own
    have onChain : ∀ host ∈ (if element.envelope?.isSome then [element] else []) ++
        ancestors program program.elements.length element.header.parent, Laws.Flow.OnChain program element host := by
      intro host held
      rcases List.mem_append.mp held with own | above
      · split at own
        · rename_i is; exact .inl ⟨List.mem_singleton.mp own, is⟩
        · cases own
      · exact .inr (ancestors_ancestor canonical seated above)
    have starts : ∀ {level : List Element} {start : Element}, start ∈ Kernel.Admission.Flow.startingSubProcesses level
        reading.catchesRaise → visit = .enters start → start ∈ level ∧ Laws.Flow.EventSubProcessStart start subscription := by
      intro level start starting same
      unfold Kernel.Admission.Flow.startingSubProcesses at starting
      subst same
      refine ⟨(List.mem_filter.mp starting).1, ?_⟩
      obtain ⟨⟨header, payload⟩, isScope, started⟩ := Option.bind_eq_some_iff.mp has
      exact ⟨header, payload, isScope, started⟩
    rcases List.mem_append.mp own with atHost | level
    · obtain ⟨host, held, made⟩ := List.mem_flatMap.mp atHost
      rcases List.mem_append.mp made with attached | start
      · obtain ⟨boundary, kept, same⟩ := List.mem_flatMap.mp attached
        simp only [List.mem_cons, List.not_mem_nil, or_false] at same
        rcases same with rfl | rfl
        · have hosted := (List.mem_filter.mp kept).1
          cases hasEnvelope : host.envelope? with
          | none => rw [hasEnvelope] at hosted; cases hosted
          | some envelope =>
            rw [hasEnvelope] at hosted
            cases has
            exact ⟨.fires boundary, _, .boundary (onChain host held) hasEnvelope hosted raise, rfl, takes⟩
        · cases has
      · cases isScope : host.scope? with
        | none => rw [isScope] at start; cases start
        | some pair =>
          obtain ⟨header, payload⟩ := pair
          rw [isScope] at start
          obtain ⟨started, starting, same⟩ := List.mem_map.mp start
          obtain ⟨child, begins⟩ := starts starting same.symm
          subst same
          exact ⟨.enters started, _, .inner (onChain host held) isScope child begins raise, has, takes⟩
    · obtain ⟨started, starting, same⟩ := List.mem_map.mp level
      obtain ⟨child, begins⟩ := starts starting same.symm
      subst same
      refine ⟨.enters started, _, .level (ancestors_top canonical ended seated) ?_ begins raise, has, takes⟩
      have same : (((if element.envelope?.isSome then [element] else []) ++
          ancestors program program.elements.length element.header.parent).getLast?).getD element =
            ((ancestors program program.elements.length element.header.parent).getLast?).getD element := by
        rw [List.getLast?_append]
        cases (ancestors program program.elements.length element.header.parent).getLast? with
        | some _ => rfl
        | none => split <;> rfl
      exact same ▸ child
  · exfalso
    revert outward
    cases Kernel.Program.processOf _ _ with
    | none => intro outward; cases outward
    | some process =>
      intro outward
      obtain ⟨call, _, either⟩ := List.mem_flatMap.mp outward
      rcases List.mem_cons.mp either with rfl | none
      · cases has
      · cases none

/-! ## An Error the law says a run may raise, the search lists -/

/-- An element the law declares in a level or a Scope under it, `declaredIn` lists at the fuel the checks give it. -/
theorem declaredIn_of {program : Program} (canonical : Canonical program) (headed : ScopesHeaded program)
    (ended : ChainsEnd program) {level : List Element} (seated : ∀ element ∈ level, element ∈ program.elements)
    {element : Element} (declared : Laws.Flow.DeclaredIn program level element) :
    element ∈ declaredIn program program.elements.length level := by
  have deeper : ∀ {fuel : Nat} {level : List Element} {scope child : Element} {header : Header} {payload : ScopePayload},
      scope ∈ declaredIn program fuel level → scope.scope? = some (header, payload) →
        child ∈ program.children (some header.id) → child ∈ declaredIn program (fuel + 1) level := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ inside _ _; simp only [declaredIn, List.not_mem_nil] at inside
    | succ fuel ih =>
      intro level scope child header payload inside isScope held
      rw [declaredIn] at inside ⊢
      obtain ⟨first, atLevel, either⟩ := List.mem_flatMap.mp inside
      refine List.mem_flatMap.mpr ⟨first, atLevel, List.mem_cons_of_mem _ ?_⟩
      rcases List.mem_cons.mp either with rfl | further
      · simp only [isScope, Option.map_some, Option.getD_some, declaredIn]
        exact List.mem_flatMap.mpr ⟨child, held, List.mem_cons_self⟩
      · cases firstScope : first.scope? with
        | none => simp only [firstScope, Option.map_none, Option.getD_none, List.not_mem_nil] at further
        | some pair =>
          simp only [firstScope, Option.map_some, Option.getD_some] at further ⊢
          exact ih further isScope held
  induction declared with
  | @here element atLevel =>
    have positive : 0 < program.elements.length := List.length_pos_of_mem (seated element atLevel)
    obtain ⟨fewer, same⟩ : ∃ fewer, program.elements.length = fewer + 1 := ⟨program.elements.length - 1, by omega⟩
    rw [same, declaredIn]
    exact List.mem_flatMap.mpr ⟨element, atLevel, List.mem_cons_self⟩
  | inside _ isScope held ih =>
    rw [← declaredIn_admitted canonical headed ended seated (Nat.le_succ _)]
    exact deeper ih isScope held

theorem declared_seated {program : Program} {level : List Element} (seated : ∀ element ∈ level, element ∈ program.elements)
    {element : Element} (declared : Laws.Flow.DeclaredIn program level element) : element ∈ program.elements := by
  cases declared with
  | here inside => exact seated element inside
  | inside _ _ held => exact mem_children held

/-- A Call binds one process: two its selector picks are one (`work.call.ambiguous`). -/
@[expose] def CallsOne (program : Program) : Prop :=
  ∀ element ∈ program.elements, ∀ work, Laws.Flow.WorkOf element work → ∀ call, work.call? = some call →
    ∀ first ∈ program.calledProcessFor program.options.calledElementResolution (program.callerDeployment element.header) call,
      ∀ second ∈ program.calledProcessFor program.options.calledElementResolution (program.callerDeployment element.header) call,
        first = second

/-- What the walk reads of other owners' guarded types where a removal turns on what does not hold: the Errors a run may
raise, and the other direction of two readings `Faithful` states one way, a catch's and a loop's next instance. -/
structure Exact (reading : Reading) (program : Program) : Prop where
  thrown : ∀ element record, Laws.Flow.Thrown element (.error record) → reading.errorCode element = some record.code
  work : ∀ element work, Laws.Flow.WorkOf element work →
    ((∃ task, work = .service task) ∨ ∃ task, work = .send task) → reading.errorCode element = some none
  catches : ∀ subscription code, reading.catchesError subscription code = true → Laws.Flow.CatchesError subscription code
  next : ∀ element, reading.nextInstance element = true → Laws.Flow.NextInstance program element
  interrupts : ∀ element, reading.interrupts element = true → Laws.Flow.Interrupts element
  mayRunNone : ∀ element, reading.mayRunNone element = true → Laws.Flow.MayRunNone element
  escalates : ∀ element, Laws.Flow.Escalates element → reading.escalates element = true

/-- `Laws.Flow.RaisesError` through at most `depth` Calls. -/
private inductive RaisesWithin (program : Program) : Nat → Element → Option String → Prop where
  | own {depth : Nat} {element : Element} {code : Option String} :
      ((∃ record : ErrorThrow, Laws.Flow.Thrown element (.error record) ∧ code = record.code) ∨
        ∃ work, Laws.Flow.WorkOf element work ∧ ((∃ task, work = .service task) ∨ ∃ task, work = .send task) ∧ code = none) →
      RaisesWithin program depth element code
  | call {depth : Nat} {element inner : Element} {work : Work} {call : CallWork} {process : CalledProcess}
      {code : Option String} : Laws.Flow.WorkOf element work → work.call? = some call →
      process ∈ program.calledProcessFor program.options.calledElementResolution
        (program.callerDeployment element.header) call →
      Laws.Flow.DeclaredIn program (program.processChildren process) inner → RaisesWithin program depth inner code →
      ¬ Laws.Flow.CaughtWithin program inner code → RaisesWithin program (depth + 1) element code

private theorem raises_within {program : Program} {element : Element} {code : Option String}
    (raises : Laws.Flow.RaisesError program element code) : ∃ depth, RaisesWithin program depth element code := by
  induction raises with
  | thrown throws => exact ⟨0, .own (.inl ⟨_, throws, rfl⟩)⟩
  | work works kind => exact ⟨0, .own (.inr ⟨_, works, kind, rfl⟩)⟩
  | call works called bound declared _ uncaught ih =>
    obtain ⟨depth, inner⟩ := ih
    exact ⟨depth + 1, .call works called bound declared inner uncaught⟩

/-- An Error the law raises from `element` is among `raisedCodes`, or a process already on the path raises it with fewer
Calls in between: the search leaves a process on its path out, since its codes are only filtered further on the way back. -/
private theorem raisedCodes_holds {reading : Reading} {program : Program} (canonical : Canonical program)
    (headed : ScopesHeaded program) (ended : ChainsEnd program) (single : CallsOne program) (errors : Exact reading program) :
    ∀ depth : Nat, ∀ {element : Element} {code : Option String}, element ∈ program.elements →
      RaisesWithin program depth element code → ∀ {fuel : Nat} {seen : List DefinitionRef},
        program.processes.countP (fun process => !seen.contains process.definition) < fuel →
          code ∈ raisedCodes reading program fuel seen element ∨
            ∃ process ∈ program.processes, process.definition ∈ seen ∧ ∃ inner,
              Laws.Flow.DeclaredIn program (program.processChildren process) inner ∧
                ¬ Laws.Flow.CaughtWithin program inner code ∧ ∃ less < depth, RaisesWithin program less inner code := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro element code seated raises fuel seen short
    obtain ⟨fuel, rfl⟩ : ∃ fewer, fuel = fewer + 1 := ⟨fuel - 1, by omega⟩
    cases raises with
    | own raised =>
      left
      rw [raisedCodes]
      rcases raised with ⟨record, throws, rfl⟩ | ⟨work, works, kind, rfl⟩
      · obtain ⟨header, payload, isEvent, throwing⟩ := throws
        simp only [activity?_of_event isEvent, Option.bind_none, errors.thrown element record ⟨header, payload, isEvent, throwing⟩, Option.toList_some,
          List.mem_singleton]
      · have coded := errors.work element work works kind
        obtain ⟨header, payload, isActivity, rfl⟩ := works
        have none : element.activity?.bind (fun (_, payload) => payload.work.call?) = none := by
          rw [isActivity]
          rcases kind with ⟨task, same⟩ | ⟨task, same⟩ <;> simp only [Option.bind_some, same, call?_service, call?_send]
        simp only [none, coded, Option.toList_some, List.mem_singleton]
    | @call less _ inner work call process _ works called bound declared raised uncaught =>
      have inProgram : process ∈ program.processes := calledProcessFor_mem bound
      have level : ∀ child ∈ program.processChildren process, child ∈ program.elements := fun _ => mem_processChildren
      by_cases onPath : process.definition ∈ seen
      · exact .inr ⟨process, inProgram, onPath, inner, declared, uncaught, less, Nat.lt_succ_self _, raised⟩
      have lt := countP_lt (list := program.processes)
        (weaker := fun other => !(process.definition :: seen).contains other.definition)
        (stronger := fun other => !seen.contains other.definition) (fun other _ held => by simp_all) inProgram
        (by simpa using onPath) (by simp)
      suffices claim : ∀ within : Nat, within ≤ less → ∀ {inner : Element},
          Laws.Flow.DeclaredIn program (program.processChildren process) inner → RaisesWithin program within inner code →
            ¬ Laws.Flow.CaughtWithin program inner code →
              code ∈ raisedCodes reading program (fuel + 1) seen element ∨
                ∃ process ∈ program.processes, process.definition ∈ seen ∧ ∃ inner,
                  Laws.Flow.DeclaredIn program (program.processChildren process) inner ∧
                    ¬ Laws.Flow.CaughtWithin program inner code ∧ ∃ fewer < less + 1, RaisesWithin program fewer inner code from
        claim less (Nat.le_refl _) declared raised uncaught
      intro within
      induction within using Nat.strongRecOn with
      | ind within again =>
        intro bounded inner declared raised uncaught
        have innerSeated := declared_seated level declared
        rcases ih within (by omega) innerSeated raised (fuel := fuel) (seen := process.definition :: seen) (by omega) with
          listed | ⟨other, otherIn, path, ⟨deeper, deepDeclared, deepUncaught, ⟨fewer, less', deepRaised⟩⟩⟩
        · left
          obtain ⟨header, payload, isActivity, rfl⟩ := works
          rw [raisedCodes]
          simp only [isActivity, Option.bind_some, called]
          refine List.mem_flatMap.mpr ⟨process, List.mem_filter.mpr ⟨bound, by simpa using onPath⟩,
            List.mem_flatMap.mpr ⟨inner, declaredIn_of canonical headed ended level declared, List.mem_filter.mpr ⟨listed, ?_⟩⟩⟩
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
          exact Bool.eq_false_iff.mpr fun caught =>
            uncaught (caughtWithin_sound canonical ended errors.catches innerSeated caught)
        · rcases List.mem_cons.mp path with same | earlier
          · have alike : other ∈ program.calledProcessFor program.options.calledElementResolution
                (program.callerDeployment element.header) call := by
              exact calledProcessFor_same bound otherIn same
            have one := single element seated work works call called other alike process bound
            subst one
            exact again fewer less' (by omega) deepDeclared deepRaised deepUncaught
          · exact .inr ⟨other, otherIn, earlier, deeper, deepDeclared, deepUncaught, fewer, by omega, deepRaised⟩

/-- **An Error the law says escapes along a chain, admission says escapes.** -/
theorem escapesAlong_of {reading : Reading} {program : Program} (canonical : Canonical program)
    (headed : ScopesHeaded program) (ended : ChainsEnd program) (single : CallsOne program) (errors : Exact reading program)
    {element : Element} (seated : element ∈ program.elements) {chain : List ElementId}
    (escapes : Laws.Flow.EscapesAlong program chain element) : escapesAlong reading program element chain = true := by
  obtain ⟨code, raises, uncaught, along⟩ := escapes
  obtain ⟨depth, raised⟩ := raises_within raises
  have listed : code ∈ raisedCodes reading program (program.processes.length + 1) [] element := by
    rcases raisedCodes_holds canonical headed ended single errors depth seated raised (fuel := program.processes.length + 1)
      (seen := []) (by simp only [List.contains_nil, Bool.not_false, List.countP_true]; omega) with listed | ⟨_, _, none, _⟩
    · exact listed
    · cases none
  unfold Kernel.Admission.Flow.escapesAlong
  refine List.any_eq_true.mpr ⟨code, listed, ?_⟩
  have missed : ∀ {element : Element}, element ∈ program.elements → ¬ Laws.Flow.CaughtWithin program element code →
      (!caughtWithin reading program element code) = true := fun seated uncaught => by
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
    exact Bool.eq_false_iff.mpr fun caught => uncaught (caughtWithin_sound canonical ended errors.catches seated caught)
  rw [missed seated uncaught, Bool.true_and]
  refine List.all_eq_true.mpr fun id inside => ?_
  cases located : program.element? id with
  | none => rfl
  | some call => exact missed (element?_mem located) (along id inside call located)

/-! ## A law walk within an admission walk -/

/-- `law` goes nowhere `walk` does not: it stops wherever `walk` does and ascends alike, `walk` into at least what `law`
does. It may stop at more, at a join closing a block admission's search missed (`Kernel.Admission.Flow.Level.closingJoin`). -/
structure WalkWithin (law : Laws.Flow.Walk) (walk : Kernel.Admission.Flow.Walk) : Prop where
  stop : ∀ element, walk.stop element = true → law.stop element
  ascends : law.ascends = walk.ascends
  into : ∀ id, law.ascendsInto id → walk.ascendsInto id = true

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

/-! ## The names of what opens and ends -/

/-- Opening or ending `subscription` among `subscriptions` reads what the law says it does. -/
theorem subscriptionNames_holds {program : Program} {opening : Bool} {subscriptions : List Subscription}
    {subscription : Subscription} (inside : subscription ∈ subscriptions) :
    (∀ trigger, subscription.trigger.condition? = some trigger →
      NamesWithin (conditionNames program.options.conditionalRetrigger opening trigger)
        (subscriptionNames program opening subscriptions)) ∧
    (opening = true → NamesWithin (armingReads subscription.trigger) (subscriptionNames program opening subscriptions)) := by
  unfold Kernel.Admission.Flow.subscriptionNames
  have held := NamesWithin.member (reads := fun subscription : Subscription =>
    (((subscription.trigger.condition?).map (conditionNames program.options.conditionalRetrigger opening)).getD {}).union
      (if opening then armingReads subscription.trigger else {})) inside
  refine ⟨fun trigger conditioned => .trans ?_ held, fun opens => .trans ?_ held⟩
  · simp only [conditioned, Option.map_some, Option.getD_some]
    exact (NamesWithin.refl _).left
  · simp only [opens, ite_true]
    exact (NamesWithin.refl _).right

theorem heldSubscriptions_mem {program : Program} {opening : Bool} {element : Element} {subscription : Subscription}
    (held : Laws.Flow.Held program opening element subscription) : subscription ∈ heldSubscriptions program opening element := by
  have starts : ∀ {level : List Element} {start : Element}, start ∈ level → Laws.Flow.EventSubProcessStart start subscription →
      subscription ∈ level.filterMap fun child => (child.scope?).bind fun (_, payload) => payload.kind.start? := by
    rintro level start inside ⟨header, payload, isScope, starting⟩
    exact List.mem_filterMap.mpr ⟨start, inside, by simp only [isScope, Option.bind_some, starting]⟩
  simp only [Kernel.Admission.Flow.heldSubscriptions]
  cases held with
  | boundary has inside =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨_, inside, rfl⟩
  | caught has listens =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp only [has, Option.bind_some, listens, Option.toList_some, List.mem_singleton]
  | start opens inside starting =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rcases opens with ⟨header, payload, isScope, rfl⟩ | ⟨header, payload, work, ⟨process, isActivity, called, ⟨bound, rfl⟩⟩⟩
    · simp only [isScope]
      exact starts inside starting
    · simp only [scope?_of_activity isActivity]
      refine List.mem_append_left _ (starts (calledLevel_mem ⟨work, ?_, process, bound, rfl⟩ inside) starting)
      simp only [isActivity, Option.bind_some, called]
  | root opens rooted inside starting =>
    obtain ⟨starts', parentless, outside⟩ := rooted
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [scope?_of_start starts']
    refine List.mem_append_right _ ?_
    simp only [opens, starts', parentless, outside, Option.isNone_none, Bool.not_false, Bool.and_self, ite_true]
    exact starts inside starting
  | arm waits outgoing targets has listens =>
    refine List.mem_append_right _ ?_
    simp only [routing_waits waits, ite_true]
    exact List.mem_filterMap.mpr ⟨_, targets_mem outgoing targets, by simp only [has, Option.bind_some, listens]⟩

/-- Removing an element one of `withdrawals` may remove reads the condition of every Conditional it carries. -/
theorem endedBy_holds {program : Program} (canonical : Canonical program) {withdrawals : List Kernel.Admission.Flow.Withdrawal}
    {withdrawal : Kernel.Admission.Flow.Withdrawal} (inside : withdrawal ∈ withdrawals) {id : ElementId} {element : Element}
    (removes : Laws.Flow.Removes program (regionOf withdrawal) id) (located : program.element? id = some element)
    {subscription : Subscription} (carries : Laws.Flow.Carries element subscription) {trigger : ConditionTrigger}
    (conditioned : subscription.trigger.condition? = some trigger) :
    NamesWithin (conditionNames program.options.conditionalRetrigger false trigger) (endedBy program withdrawals) := by
  have may : withdrawals.any (Kernel.Admission.Flow.mayRemove program · element.header.id) = true :=
    List.any_eq_true.mpr ⟨withdrawal, inside, by rw [element?_header located]; exact mayRemove_of_removes canonical removes⟩
  have some_ : withdrawals.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem inside)
  have named : subscription ∈ (((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
      (element.event?.bind (·.2.catch?)).toList ++
        ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional := by
    refine List.mem_filter.mpr ⟨?_, by simp only [Kernel.Admission.Flow.conditional, conditioned, Option.isSome_some]⟩
    rcases carries with ⟨envelope, boundary, has, ⟨held, rfl⟩⟩ | ⟨header, payload, has, listens⟩ | ⟨header, payload, has, starts⟩
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      simp only [has, Option.map_some, Option.getD_some]
      exact List.mem_map.mpr ⟨_, held, rfl⟩
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [has, Option.bind_some, listens, Option.toList_some, List.mem_singleton]
    · refine List.mem_append_right _ ?_
      simp only [has, Option.bind_some, starts, Option.toList_some, List.mem_singleton]
  unfold Kernel.Admission.Flow.endedBy
  simp only [some_, Bool.false_eq_true, ite_false]
  refine ((subscriptionNames_holds named).1 trigger conditioned).trans ?_
  have folded := NamesWithin.member (member := element) (members := program.elements)
    (reads := fun element => if withdrawals.any (Kernel.Admission.Flow.mayRemove program · element.header.id) then
      subscriptionNames program false ((((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
        (element.event?.bind (·.2.catch?)).toList ++
          ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional)
      else {}) (element?_mem located)
  simp only [may, ite_true] at folded
  refine folded.trans ?_
  suffices same : ∀ (rest : List Element) (one two : NameSet), NamesWithin one two →
      NamesWithin (rest.foldl (fun found element => found.union
        (if withdrawals.any (Kernel.Admission.Flow.mayRemove program · element.header.id) then
          subscriptionNames program false ((((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
            (element.event?.bind (·.2.catch?)).toList ++
              ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional)
        else {})) one)
        (rest.foldl (fun found element =>
          if withdrawals.any (Kernel.Admission.Flow.mayRemove program · element.header.id) then
            found.union (subscriptionNames program false ((((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++
              (element.event?.bind (·.2.catch?)).toList ++
                ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList).filter Kernel.Admission.Flow.conditional))
          else found) two) from same _ _ _ (.refl _)
  intro rest
  induction rest with
  | nil => exact fun _ _ within => within
  | cons first rest ih =>
    intro one two within
    refine ih _ _ ?_
    dsimp only
    split
    · exact .union within.left (NamesWithin.refl _).right
    · exact .union within (.empty _)

/-- What a write may make true, admission evaluates (`wokenReads`). -/
theorem wokenReads_holds {program : Program} {written more : NameSet} (within : NamesWithin written more)
    {visit : Laws.Flow.Visit} (caught : Laws.Flow.ProgramCatching program Laws.Flow.Conditional visit)
    (truth : Laws.Flow.MayMakeTrue program written visit) {subscription : Subscription}
    (has : Laws.Flow.visitSubscription visit = some subscription) {trigger : ConditionTrigger}
    (conditioned : subscription.trigger.condition? = some trigger) :
    NamesWithin (expressionReads trigger.condition) (wokenReads program more) := by
  have same : Kernel.Admission.Flow.visitSubscription (ofLaw visit) = some subscription := by cases visit <;> exact has
  unfold Kernel.Admission.Flow.wokenReads
  have held := NamesWithin.member (reads := fun visit => ((((Kernel.Admission.Flow.visitSubscription visit).bind
      (·.trigger.condition?)).map fun trigger => expressionReads trigger.condition).getD {}))
    (List.mem_filter.mpr ⟨conditionalCatches_mem caught, mayMakeTrue_of within.2 within.1 truth⟩)
  simpa only [same, Option.bind_some, conditioned, Option.map_some, Option.getD_some] using held

/-! ## A checked closure covers its unit -/

/-- What admission establishes of a program that the walk's account reads: canonical identifiers, the owners' readings, the
parent chains' ends, Scopes' own headers and one process per Call. -/
structure Grounded (reading : Reading) (program : Program) : Prop where
  canonical : Canonical program
  faithful : Faithful reading program
  errors : Exact reading program
  headed : ScopesHeaded program
  ended : ChainsEnd program
  single : CallsOne program

/-- `unit` is what an admission walk from `begun` follows: within `walk`, releasing no more than it, from starts among
`begun`. -/
structure Follows (program : Program) (unit : Laws.Flow.WorkUnit) (walk : Kernel.Admission.Flow.Walk)
    (begun : List Kernel.Admission.Flow.Visit) : Prop where
  within : WalkWithin unit.walk walk
  waits : ∀ element ∈ program.elements, unit.mayWait element → walk.mayWait element = true
  started : ∀ visit, unit.start visit → Seated program visit ∧ ofLaw visit ∈ begun
  owned : ∀ visit ∈ begun, Owned program visit

/-- Every region a visit removes, the admission walk lists (`removedBy`). -/
theorem withdraws_removed {reading : Reading} {program : Program} (ground : Grounded reading program)
    {walk : Kernel.Admission.Flow.Walk} {visit : Laws.Flow.Visit} {chain : List ElementId} (seated : Seated program visit)
    {region : Laws.Flow.Region} (removed : Laws.Flow.VisitWithdraws program (lawWalk walk) chain visit region) :
    ∃ withdrawal ∈ removedBy reading program walk chain (ofLaw visit), regionOf withdrawal = region := by
  have unhandled : ∀ {element : Element}, element ∈ program.elements → Laws.Flow.UnhandledAlong program chain element region →
      ∃ withdrawal ∈ (Kernel.Admission.Flow.contributionAlong reading program element chain).withdraws,
        regionOf withdrawal = region := by
    rintro element seated ⟨fails, escapes, rfl⟩
    have escaping := escapesAlong_of ground.canonical ground.headed ground.ended ground.single ground.errors seated escapes
    refine ⟨{ source := element.header.id, root := none, inclusive := false, everything := true }, ?_, rfl⟩
    simp only [Kernel.Admission.Flow.contributionAlong, fails, escaping, BEq.rfl, Bool.and_self, ite_true, List.mem_singleton]
  cases visit with
  | fires boundary =>
    obtain ⟨interrupting, host, record, ⟨located, rfl⟩⟩ := removed
    refine ⟨{ source := host.header.id, root := some host.header.id, inclusive := true }, ?_, rfl⟩
    simp only [ofLaw, removedBy, Kernel.Admission.Flow.interruption, interrupting, ite_true, located, Option.map_some,
      Option.toList_some, List.mem_singleton]
  | passes _ => cases removed
  | released _ => cases removed
  | completes element =>
    simp only [ofLaw, removedBy]
    rcases removed with escapes | ⟨single, rfl, loop, ⟨loops, conditioned, waits⟩⟩
    · obtain ⟨withdrawal, inside, same⟩ := unhandled seated escapes
      exact ⟨withdrawal, List.mem_append_right _ inside, same⟩
    · refine ⟨{ source := element.header.id, root := some element.header.id, inclusive := true }, List.mem_append_left _ ?_, rfl⟩
      have quiet : reading.nextInstance element = false :=
        Bool.eq_false_iff.mpr fun next => single (ground.errors.next element next)
      have loops : (element.envelope?).bind (·.multiInstance) = some loop := loops
      simp only [Kernel.Admission.Flow.earlyEnd, quiet, loops, Option.any_some, conditioned, waits, Bool.not_false,
        Bool.and_self, ite_true, List.mem_singleton]
  | enters element =>
    simp only [ofLaw, removedBy]
    rcases removed with ⟨either, rfl⟩ | ⟨going, escapes⟩
    · refine ⟨{ source := element.header.id, root := element.header.parent, inclusive := false }, List.mem_append_right _ ?_, rfl⟩
      have holds : (reading.interrupts element || Kernel.Admission.Flow.terminates element) = true := by
        rcases either with interrupting | ⟨thrown, ⟨header, payload, has, throws⟩, terminates⟩
        · exact Bool.or_eq_true_iff.mpr (.inl (ground.faithful.interrupts element interrupting))
        · simp only [Kernel.Admission.Flow.terminates, has, Option.bind_some, throws, Option.any_some, terminates, Bool.or_true]
      simp only [Kernel.Admission.Flow.removal, holds, ite_true, List.mem_singleton]
    · obtain ⟨withdrawal, inside, same⟩ := unhandled seated escapes
      refine ⟨withdrawal, List.mem_append_left _ ?_, same⟩
      have goes : stopsAt reading walk element = false := stop_false ground.faithful going
      simpa only [goes, Bool.false_eq_true, ite_false] using inside

/-- What a visit's run reads and writes, the admission walk counts (`ranNames`): an element the law's walk stops at and
admission's runs through reads at least what it reads as it begins. -/
theorem run_counted {reading : Reading} {program : Program} (faithful : Faithful reading program)
    {walk : Kernel.Admission.Flow.Walk} {visit : Laws.Flow.Visit} {found : Footprint}
    (run : Laws.Flow.VisitRun program (lawWalk walk) visit found) :
    NamesWithin found.reads (ranNames reading program walk (ofLaw visit)).reads ∧
      NamesWithin found.writes (ranNames reading program walk (ofLaw visit)).writes := by
  have runs : ∀ element, (contribution reading program element).footprint = Laws.Flow.runFootprint program element := by
    intro element
    simp only [Kernel.Admission.Flow.contribution, faithful.writes, Laws.Flow.runFootprint]
  cases visit with
  | fires boundary =>
    have run : found = { writes := { names := catchWrites boundary.subscription } } := run
    subst run
    simp only [ofLaw, ranNames, faithful.boundaryWrites]
    exact ⟨.refl _, .refl _⟩
  | passes element => cases run; simp only [ofLaw, ranNames, runs]; exact ⟨.refl _, .refl _⟩
  | completes element => cases run; simp only [ofLaw, ranNames, runs]; exact ⟨.refl _, .refl _⟩
  | released _ => cases run
  | enters element =>
    simp only [ofLaw, ranNames]
    rcases run with ⟨_, rfl⟩ | ⟨going, rfl⟩
    · split
      · exact ⟨.refl _, .refl _⟩
      · rw [runs]; exact ⟨beginReads_within, .empty _⟩
    · have goes : stopsAt reading walk element = false := stop_false faithful going
      simp only [goes, Bool.false_eq_true, ite_false, runs]
      exact ⟨.refl _, .refl _⟩

/-- What an element the checked walk runs makes beside its own way is settled: the checker refuses an answer where it is
not. -/
theorem besides_checked {reading : Reading} {program : Program} (ground : Grounded reading program)
    {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit}
    (checked : (checkedWalk reading program walk begun).checked = true) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit} {chain : List ElementId}
    (taken : (ofLaw visit, chain) ∈ (closureWalk reading program walk begun).taken)
    (ran : visit = .completes element ∨ (visit = .enters element ∧ stopsAt reading walk element = false)) :
    (besidesChecked reading program element).isSome = true := by
  have checked : Kernel.Admission.Flow.walkChecked reading program walk begun
    (closureWalk reading program walk begun).taken = true := checked
  simp only [Kernel.Admission.Flow.walkChecked, Bool.and_eq_true, List.all_eq_true] at checked
  have closing := checked.1.1.2 _ taken
  have beside : ∀ {beside : List Kernel.Admission.Flow.Taken},
      Kernel.Admission.Flow.beyondAlongChecked reading program element chain = some beside →
        (besidesChecked reading program element).isSome = true := fun made => by
    unfold Kernel.Admission.Flow.beyondAlongChecked at made
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_, besides, _⟩ := Option.map_eq_some_iff.mp rest
    rw [besides]; rfl
  have own : Seated program visit := by rcases ran with rfl | ⟨rfl, _⟩ <;> exact seated
  simp only [canonicalVisit_of_key ground.canonical own rfl, Option.bind_some] at closing
  obtain ⟨following, next, _⟩ := (Option.any_eq_true _ _).mp closing
  rcases ran with rfl | ⟨rfl, goes⟩
  · simp only [ofLaw, Kernel.Admission.Flow.walkNext] at next
    obtain ⟨_, made, _⟩ := Option.map_eq_some_iff.mp next
    exact beside made
  · have goes : (walk.stop element && !Kernel.Admission.Flow.runsThrough reading element) = false := goes
    simp only [ofLaw, Kernel.Admission.Flow.walkNext, goes, Bool.false_eq_true, ite_false] at next
    obtain ⟨_, made, _⟩ := Option.map_eq_some_iff.mp next
    exact beside made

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
      exact (endedBy_holds ground.canonical inside removes located carries conditioned).trans counted.ended
  · obtain ⟨truth, has, conditioned, rfl⟩ := others
    exact (wokenReads_holds (runs ran).2 caught truth has conditioned).trans closureWalk_counts.2

/-- **A checked closure covers the account of its unit.** -/
theorem checkedWalk_covers : Covers program (unit.account program) (checkedWalk reading program walk begun) := by
  have acts : ∀ {element : Element}, Laws.Flow.Acts program unit element → element ∈ program.elements ∧
      element.header.id ∈ (closureWalk reading program walk begun).completed ∧
        (besidesChecked reading program element).isSome = true := by
    rintro element (⟨chain, reached⟩ | ⟨⟨chain, reached⟩, going⟩)
    · obtain ⟨seated, taken, counted⟩ := walked_counted ground follows checked reached
      exact ⟨seated, counted.completed element (.inl rfl), besides_checked ground checked seated taken (.inl rfl)⟩
    · obtain ⟨seated, taken, counted⟩ := walked_counted ground follows checked reached
      have goes : stopsAt reading walk element = false := stop_false ground.faithful (goes_on follows.within going)
      exact ⟨seated, counted.completed element (.inr ⟨rfl, goes⟩), besides_checked ground checked seated taken (.inr ⟨rfl, goes⟩)⟩
  have uses : ∀ used, unit.uses program used → ∃ use ∈ (checkedWalk reading program walk begun).uses,
      (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true) := by
    intro used uses
    refine usesOf_sound ground.faithful routing_waits (acts := Laws.Flow.Acts program unit) (names := Laws.Flow.Writing program unit)
      (fun element act => ⟨ground.canonical.element element (acts act).1, (acts act).2.1⟩) ?_ ?_ uses
    · rintro names ⟨visit, chain, found, reached, account, rfl⟩
      exact (footprint_covered ground follows checked reached account).2
    · intro element found act compensates handles
      obtain ⟨seated, _, beside⟩ := acts act
      obtain ⟨_, made⟩ := Option.isSome_iff_exists.mp beside
      simp only [Kernel.Admission.Flow.besidesChecked, ground.faithful.compensates element compensates, ite_true] at made
      obtain ⟨_, handlers, _⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨_, checkedHandlers, _⟩ := Option.map_eq_some_iff.mp handlers
      exact handlersOf_sound ground.canonical ground.faithful seated checkedHandlers handles
  exact {
    footprint := fun found ⟨visit, chain, reached, account⟩ => footprint_covered ground follows checked reached account
    withdraws := fun region ⟨visit, chain, reached, removed⟩ => by
      obtain ⟨seated, _, counted⟩ := walked_counted ground follows checked reached
      obtain ⟨withdrawal, inside, same⟩ := withdraws_removed ground seated (withdraws_widen follows.within removed)
      exact ⟨withdrawal, counted.removed withdrawal inside, same⟩
    exposed := fun id exposed => by
      rcases exposed with ⟨element, rfl, shared⟩ | ⟨used, acted, rfl⟩
      · exact .inl (checkedWalk_exposed_sound ground.canonical ground.faithful checked
          (unit := { unit with walk := lawWalk walk }) rfl follows.waits
          (fun visit begins => ⟨(follows.started visit begins).1, _, (follows.started visit begins).2, rfl⟩)
          (walked_widen follows.within shared))
      · obtain ⟨use, inside, thing, _⟩ := uses used acted
        refine .inr ⟨use, inside, ?_⟩
        rw [← thing]
        simp only [useOf]
        split <;> rfl
    uses
    opened := fun id ⟨element, same, chain, reached⟩ => by
      obtain ⟨_, _, counted⟩ := walked_counted ground follows checked reached
      exact same ▸ (counted.begun element rfl).1
    recorded := fun id ⟨element, act, records⟩ => ⟨element.header.id, (acts act).2.1, records⟩
    ended := fun id ⟨element, same, hosts, act⟩ => by
      subst same
      exact ⟨(acts act).2.1, by simp only [ground.canonical.element element (acts act).1, Option.any_some, hosts]⟩
    kept := fun _ none => none }

/-- A unit a token of which may end, the checked closure says so (`InstanceClosure.completes`). -/
theorem checkedWalk_ends (ends : Laws.Flow.Ends program unit) : (checkedWalk reading program walk begun).ends = true := by
  obtain ⟨element, ⟨chain, reached⟩, going, ⟨nowhere, childless⟩⟩ := ends
  obtain ⟨_, _, counted⟩ := walked_counted ground follows checked reached
  refine counted.ends element rfl (stop_false ground.faithful (goes_on follows.within going)) ?_
  unfold endsHere
  rw [continuing_nil nowhere, List.nil_append]
  cases typed : element.scope? with
  | none => rfl
  | some found =>
    obtain ⟨header, payload⟩ := found
    simp only [Option.map_some, Option.getD_some, List.isEmpty_iff]
    exact List.eq_nil_iff_forall_not_mem.mpr fun child inside =>
      childless header payload child typed (enteredChildren_iff.mp inside)

end

/-! ## What a completion makes beside itself, listed before any walk checks it

A check begins a walk from what one completion makes (`beyond`), which the walk's checker does not hold to the law. On an
admitted program the searches it reads settle. -/

/-- The elements declared under a level are closed within the fuel `declaredChecked` gives them. -/
theorem declaredChecked_settled {reading : Reading} {program : Program} (ground : Grounded reading program) {level : List Element}
    (seated : ∀ element ∈ level, element ∈ program.elements) : (declaredChecked program level).isSome = true := by
  have nested : ∀ {level : List Element} {scope element : Element} {header : Header} {payload : ScopePayload},
      Laws.Flow.DeclaredIn program level scope → scope.scope? = some (header, payload) →
        Laws.Flow.DeclaredIn program (program.children (some header.id)) element → Laws.Flow.DeclaredIn program level element := by
    intro level scope element header payload around has inner
    induction inner with
    | here child => exact .inside around has child
    | inside _ has' child ih => exact .inside ih has' child
  have declared : ∀ {fuel : Nat} {level : List Element} {element : Element}, element ∈ declaredIn program fuel level →
      Laws.Flow.DeclaredIn program level element := by
    intro fuel
    induction fuel with
    | zero => intro _ _ inside; simp only [declaredIn, List.not_mem_nil] at inside
    | succ _ ih =>
      intro level element inside
      rw [declaredIn] at inside
      obtain ⟨first, atLevel, either⟩ := List.mem_flatMap.mp inside
      rcases List.mem_cons.mp either with rfl | further
      · exact .here atLevel
      · cases has : first.scope? with
        | none => simp only [has, Option.map_none, Option.getD_none, List.not_mem_nil] at further
        | some pair =>
          simp only [has, Option.map_some, Option.getD_some] at further
          exact nested (.here atLevel) has (ih further)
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
          (declaredIn_of ground.canonical ground.headed ground.ended seated (.inside (declared inside) has held))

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

/-- A catcher the law says a raise may reach, `catchers` lists at the fuel the walk gives it: the Calls around the raise
are reached within as many rounds as the program has elements. -/
theorem catchers_of {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit} (catcher : Laws.Flow.Catcher program element visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.catchers reading program element (program.elements.length + 1) := by
  have level : ∀ {member : Element}, member ∈ program.elements →
      localCatchers reading program member = some (Kernel.Admission.Flow.catchers.levelCatchers reading program member) := by
    intro member inside
    obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ground.ended inside)
    have same := (chainOf_eq chained).1
    unfold Kernel.Admission.Flow.localCatchers Kernel.Admission.Flow.catchers.levelCatchers
    rw [chained, Option.map_some, ← same]
    have last : (((if member.envelope?.isSome then [member] else []) ++ chain).getLast?).getD member = (chain.getLast?).getD member := by
      split
      · rw [List.getLast?_append]; cases chain.getLast? <;> rfl
      · rfl
    simp only [last]
  have step : ∀ {member call : Element}, member ∈ program.elements → call ∈ callersOf program member → ∀ fuel,
      ∀ visit ∈ Kernel.Admission.Flow.Visit.passes call :: Kernel.Admission.Flow.catchers reading program call fuel,
        visit ∈ Kernel.Admission.Flow.catchers reading program member (fuel + 1) := by
    intro member call inside calls fuel visit listed
    cases located : program.processOf member.header with
    | none => rw [callersOf_root located] at calls; cases calls
    | some process =>
      rw [callersOf_of located] at calls
      obtain ⟨top, above, same⟩ := top_process ground.canonical ground.ended inside located
      obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ground.ended inside)
      have last : (((if member.envelope?.isSome then [member] else []) ++
          ancestors program program.elements.length member.header.parent).getLast?).getD member = top := by
        rw [← (chainOf_eq chained).1, ← top_last ground.canonical inside chained above]
        split
        · rw [List.getLast?_append]; cases chain.getLast? <;> rfl
        · rfl
      rw [Kernel.Admission.Flow.catchers]
      simp only [last, same, Option.map_some, Option.getD_some]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨call, calls, listed⟩)
  have grows : ∀ {fuel more : Nat} {member : Element}, fuel ≤ more → ∀ visit ∈ Kernel.Admission.Flow.catchers reading program member fuel,
      visit ∈ Kernel.Admission.Flow.catchers reading program member more := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ inside; simp only [Kernel.Admission.Flow.catchers, List.not_mem_nil] at inside
    | succ fuel ih =>
      intro more member bound visit inside
      obtain ⟨fewer, rfl⟩ : ∃ fewer, more = fewer + 1 := ⟨more - 1, by omega⟩
      rw [Kernel.Admission.Flow.catchers] at inside ⊢
      rcases List.mem_append.mp inside with own | outward
      · exact List.mem_append_left _ own
      · refine List.mem_append_right _ ?_
        revert outward
        cases Kernel.Program.processOf _ _ with
        | none => exact id
        | some process =>
          intro outward
          obtain ⟨call, calls, listed⟩ := List.mem_flatMap.mp outward
          refine List.mem_flatMap.mpr ⟨call, calls, ?_⟩
          rcases List.mem_cons.mp listed with rfl | further
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih (Nat.le_of_succ_le_succ bound) _ further)
  have rounds : ∀ {fuel depth : Nat} {found : List Element}, (∀ member ∈ found, member ∈ program.elements ∧ ∀ rest,
        ∀ visit ∈ Kernel.Admission.Flow.catchers reading program member rest,
          visit ∈ Kernel.Admission.Flow.catchers reading program element (depth + rest)) →
      ∀ member ∈ callerClosure program fuel found, ∀ rest, ∀ visit ∈ Kernel.Admission.Flow.catchers reading program member rest,
        visit ∈ Kernel.Admission.Flow.catchers reading program element (depth + fuel + rest) := by
    intro fuel
    induction fuel with
    | zero => exact fun held member inside => (held member inside).2
    | succ fuel ih =>
      intro depth found held member inside rest visit listed
      simp only [Kernel.Admission.Flow.callerClosure] at inside
      split at inside
      · exact grows (by omega) _ ((held member inside).2 rest visit listed)
      · rw [show depth + (fuel + 1) + rest = depth + 1 + fuel + rest by omega]
        refine ih (depth := depth + 1) (fun other grown => ?_) member inside rest visit listed
        rcases List.mem_append.mp grown with old | fresh
        · exact ⟨(held other old).1, fun rest visit listed => grows (by omega) _ ((held other old).2 rest visit listed)⟩
        · obtain ⟨base, baseIn, calls⟩ := List.mem_flatMap.mp (List.mem_filter.mp fresh).1
          obtain ⟨baseSeated, goes⟩ := held base baseIn
          refine ⟨callersOf_own calls, fun rest visit listed => ?_⟩
          rw [show depth + 1 + rest = depth + (rest + 1) by omega]
          exact goes _ _ (step baseSeated calls rest visit (List.mem_cons_of_mem _ listed))
  obtain ⟨origins, made⟩ := Option.isSome_iff_exists.mp (originsOf_settled (program := program) element)
  obtain ⟨_, owned, _⟩ := originsOf_sound seated made
  have settled : catchersChecked reading program element = some (origins.flatMap fun origin =>
      ((localCatchers reading program origin).getD []) ++ (callersOf program origin).map Kernel.Admission.Flow.Visit.passes) := by
    unfold Kernel.Admission.Flow.catchersChecked
    rw [made, Option.bind_some]
    exact ite_eq_left (List.all_eq_true.mpr fun origin held => by rw [level (owned origin held)]; rfl)
  obtain ⟨origin, held, listed⟩ := List.mem_flatMap.mp (catchersChecked_sound ground.canonical ground.faithful seated settled catcher)
  simp only [Kernel.Admission.Flow.originsOf] at made
  split at made
  · cases made
    have reached := rounds (fuel := program.elements.length) (depth := 0) (found := [element])
      (fun member inside => by rw [List.mem_singleton.mp inside]; exact ⟨seated, fun _ _ => by simp only [Nat.zero_add]; exact id⟩)
      origin held 1 (ofLaw visit)
    rw [Nat.zero_add] at reached
    refine reached ?_
    rcases List.mem_append.mp listed with own | passed
    · rw [level (owned origin held), Option.getD_some] at own
      rw [Kernel.Admission.Flow.catchers]
      exact List.mem_append_left _ own
    · obtain ⟨call, calls, same⟩ := List.mem_map.mp passed
      exact step (owned origin held) calls 0 _ (same ▸ List.mem_cons_self)
  · cases made

/-- An Error a run may raise and nothing catches, `contribution` counts as removing the whole instance. -/
theorem unhandled_counted {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {region : Laws.Flow.Region} (unhandled : Laws.Flow.Unhandled program element region) :
    ∃ withdrawal ∈ (contribution reading program element).withdraws, regionOf withdrawal = region := by
  obtain ⟨fails, ⟨code, raises, escapes⟩, rfl⟩ := unhandled
  have escaping := escapesAlong_of ground.canonical ground.headed ground.ended ground.single ground.errors seated
    (chain := []) ⟨code, raises, escapes, nofun⟩
  refine ⟨{ source := element.header.id, root := none, inclusive := false, everything := true }, ?_, rfl⟩
  unfold Kernel.Admission.Flow.escapesAlong at escaping
  simp only [List.all_nil, Bool.and_true] at escaping
  simp only [Kernel.Admission.Flow.contribution, Kernel.Admission.Flow.unhandled, Kernel.Admission.Flow.escapes, fails, escaping,
    BEq.rfl, Bool.and_self, ite_true, List.mem_singleton]

theorem contribution_run {reading : Reading} {program : Program} (faithful : Faithful reading program) (element : Element) :
    (contribution reading program element).footprint = Laws.Flow.runFootprint program element := by
  simp only [Kernel.Admission.Flow.contribution, faithful.writes, Laws.Flow.runFootprint]

/-- What the law says a completion makes beside its own way, `beyond` lists. -/
theorem beyond_of {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) {visit : Laws.Flow.Visit} (beyond : Laws.Flow.Beyond program element visit) :
    ofLaw visit ∈ Kernel.Admission.Flow.beyond reading program element true := by
  unfold Kernel.Admission.Flow.beyond
  rcases beyond with ⟨raises, catcher⟩ | besides
  · refine List.mem_append_left _ ?_
    rw [ite_eq_left (ground.faithful.raises _ raises)]
    exact catchers_of ground seated catcher
  refine List.mem_append_right _ ?_
  unfold Kernel.Admission.Flow.beyond.besides
  have fellows : ∀ {thrower own : Element} {visit : Kernel.Admission.Flow.Visit}, Laws.Flow.Handler element →
      thrower ∈ program.elements → Laws.Flow.Compensates thrower → Laws.Flow.HandlersOf program thrower own →
      own.header.id = element.header.id →
      visit ∈ (Kernel.Admission.Flow.handlersOf reading program thrower).map Kernel.Admission.Flow.Visit.enters ++ [.completes thrower] →
      visit ∈ (program.elements.filter fun thrower => reading.compensates thrower &&
          (Kernel.Admission.Flow.handlersOf reading program thrower).any (·.header.id == element.header.id)).flatMap fun thrower =>
          (Kernel.Admission.Flow.handlersOf reading program thrower).map Kernel.Admission.Flow.Visit.enters ++ [.completes thrower] := by
    intro thrower own visit _ member compensates holds same listed
    refine List.mem_flatMap.mpr ⟨thrower, List.mem_filter.mpr ⟨member, ?_⟩, listed⟩
    rw [ground.faithful.compensates _ compensates, Bool.true_and]
    exact List.any_eq_true.mpr ⟨own, handlersOf_of ground member holds, beq_iff_eq.mpr same⟩
  cases besides with
  | compensated compensates holds =>
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [ite_eq_left (ground.faithful.compensates _ compensates)]
    exact List.mem_map.mpr ⟨_, handlersOf_of ground seated holds, rfl⟩
  | fellow isHandler member compensates ownHolds same holds =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of ground.faithful isHandler, Bool.and_self, ite_true]
    exact fellows isHandler member compensates ownHolds same
      (List.mem_append_left _ (List.mem_map.mpr ⟨_, handlersOf_of ground member holds, rfl⟩))
  | trigger isHandler member compensates ownHolds same =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [handler_of ground.faithful isHandler, Bool.and_self, ite_true]
    exact fellows isHandler member compensates ownHolds same (List.mem_append_right _ List.mem_cons_self)
  | signalled caught => exact List.mem_append_right _ (signalsCaught_mem caught)

end Kernel.Laws.Admission.Flow
