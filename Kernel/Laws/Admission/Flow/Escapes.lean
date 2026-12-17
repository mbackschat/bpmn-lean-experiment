module

public import Kernel.Laws.Admission.Flow.Owned
import all Kernel.Admission.Flow.Closure
import Kernel.Laws.IL.Types.Work

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Reading ancestors declaredIn raisedCodes caughtWithin escapesAlong)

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
          listed | ⟨other, otherIn, path, deeper, deepDeclared, deepUncaught, fewer, less', deepRaised⟩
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

end Kernel.Laws.Admission.Flow
