module

public import Kernel.Admission.Flow.Occurrences
public import Kernel.Laws.Admission.Flow.Check
public import Kernel.Laws.Admission.Flow.Level
import all Kernel.Admission.Flow.Occurrences

/-! # Laws of what may be open twice

Where admission answers that an element, its level or a holder is open once at a time, the law does, and where it says that one
resumption ends another or that two are never pending together, the law does (`Kernel.Laws.Flow`). Each is stated in the direction
the concurrency checks (`Kernel.Laws.Admission.Flow.Concurrency`) excuse a pair by. -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Closure Reading ancestors awaitsStimulus callers callersOf catchersChecked chainOf
  checkedWalk closureWalk handler handlersEnded mayRemove onwardVisits opened originsOf reaches routing runsThrough)
open Kernel.Admission.Flow.Occurrences (anchorOf arrivesTwice atOrAround beginsTwice closedAt concurrentLevel contested
  alwaysAround enclosingAcross excludes firstWithdrawals handlesOnce heldAgain heldBeside heldTwice holders holdsAlone holdsWriter
 jointly lasting levelOnce openTwice pendingApart preempts prevents recordsOnce regionOnce removesEvery runsOnce runsTwice sharedBy solitary
  withdrawsHostBoundary)
open Kernel.Admission.Flow.Level (entryBlock)

/-- A member of the list from the outermost enclosing Scope down to `element` is `element` or encloses it. -/
theorem around_encloses {program : Program} (canonical : Canonical program) {element member : Element}
    (seated : element ∈ program.elements)
    (inside : member ∈ element :: ancestors program program.elements.length element.header.parent) :
    member = element ∨ Laws.Flow.Ancestor program element member := by
  rcases List.mem_cons.mp inside with same | above
  · exact .inl same
  · refine .inr ⟨?_, ancestors_found above⟩
    cases parent : element.header.parent with
    | none => rw [parent, ancestors_none] at above; cases above
    | some id => exact ancestors_within (canonical.element element seated) parent (parent ▸ above)

/-- **What a split's walk is told is not held, the law says is not.** -/
theorem heldBeside_sound {reading : Reading} {program : Program} (canonical : Canonical program)
    (twice : ∀ element ∈ program.elements, Laws.Flow.LevelTwice program element → levelOnce reading program element = false)
    {source : ElementId} {element : Element} (seated : element ∈ program.elements)
    (held : Laws.Flow.HeldBeside program source element) : heldBeside reading program source element = true := by
  refine Decidable.byContradiction fun denied => held ?_
  simp only [Bool.not_eq_true] at denied
  unfold Kernel.Admission.Flow.Occurrences.heldBeside at denied
  dsimp only at denied
  split at denied
  · rename_i origin located
    have fires : Laws.Flow.OriginOf program source origin ∧ origin ∈ program.elements := by
      cases found : program.element? source with
      | some first =>
        rw [found] at located
        cases Option.some.inj located
        exact ⟨.inl found, element?_mem found⟩
      | none =>
        rw [found] at located
        obtain ⟨⟨host, boundary⟩, attached, same⟩ := Option.map_eq_some_iff.mp located
        cases same
        exact ⟨.inr ⟨found, boundary, attached⟩, (boundary?_declared attached).1⟩
    suffices go : ∀ {inner outer : List Element},
        (∀ member ∈ inner, member = element ∨ Laws.Flow.Ancestor program element member) →
          (∀ member ∈ outer, member = origin ∨ Laws.Flow.Ancestor program origin member) →
            inner.getLast? = some element →
              Kernel.Admission.Flow.Occurrences.heldBeside.innermost reading program inner outer = false →
                ∃ origin held fired, Laws.Flow.OriginOf program source origin ∧
                  (held = element ∨ Laws.Flow.Ancestor program element held) ∧
                  (fired = origin ∨ Laws.Flow.Ancestor program origin fired) ∧ held ∈ program.siblings fired.header ∧
                  (held.header.id = fired.header.id → held = element ∧
                    ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Laws.Flow.Associated element)) ∧
                  ¬ Laws.Flow.LevelTwice program fired ∧
                  ¬ Laws.Flow.Beside program (program.siblings fired.header) (.inl held.header.id) (.inl fired.header.id) by
      refine go (fun member inside => around_encloses canonical seated (List.mem_reverse.mp inside))
        (fun member inside => around_encloses canonical fires.2 (List.mem_reverse.mp inside)) ?_ denied
      rw [List.getLast?_reverse, List.head?_cons]
    intro inner
    induction inner with
    | nil => intro _ _ _ last _; cases last
    | cons held inner ih =>
      intro outer encloses around last denied
      cases outer with
      | nil => cases denied
      | cons fired outer =>
        unfold Kernel.Admission.Flow.Occurrences.heldBeside.innermost at denied
        split at denied
        · rename_i both
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff] at both
          refine ih (fun member inside => encloses member (List.mem_cons_of_mem _ inside))
            (fun member inside => around member (List.mem_cons_of_mem _ inside)) ?_ denied
          obtain ⟨next, rest, rfl⟩ := List.exists_cons_of_ne_nil both.1.2
          rwa [List.getLast?_cons_cons] at last
        · simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at denied
          obtain ⟨⟨⟨level, own⟩, once⟩, apart⟩ := denied
          have foundAt : ∀ {base member : Element}, base ∈ program.elements →
              member = base ∨ Laws.Flow.Ancestor program base member → member ∈ program.elements := by
            intro base member inBase either
            rcases either with rfl | ⟨_, located⟩
            · exact inBase
            · exact element?_mem located
          have heldIn := foundAt seated (encloses held List.mem_cons_self)
          have firedIn := foundAt fires.2 (around fired List.mem_cons_self)
          obtain ⟨other, inLevel, same⟩ := List.any_eq_true.mp level
          have sibling := unique canonical (mem_siblings inLevel) heldIn (by simpa only [beq_iff_eq] using same)
          refine ⟨origin, held, fired, fires.1, encloses held List.mem_cons_self, around fired List.mem_cons_self,
            sibling ▸ inLevel, fun alike => ?_, fun open_ => ?_, besideIn_sound (fun other inside => canonical.element other (mem_siblings inside)) apart⟩
          · simp only [alike, BEq.rfl, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
              List.isEmpty_iff] at own
            obtain ⟨rfl, whole⟩ := own
            rw [List.getLast?_singleton] at last
            obtain rfl := Option.some.inj last
            refine ⟨rfl, fun ⟨loops, associated⟩ => ?_⟩
            rw [holdsInput_of associated, Bool.and_true, Option.isSome_eq_false_iff,
              Option.isNone_iff_eq_none] at whole
            exact loops whole
          · rw [twice fired firedIn open_] at once
            cases once
  · cases denied

theorem reaches_arrives {program : Program} (resolve : TargetsResolve program) {source : Element} {target : ElementId}
    (arrives : Laws.Flow.Arrives program source target) :
    (source.header.id == target || Kernel.Admission.Flow.reaches program
      (source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id)) target) = true := by
  refine Bool.or_eq_true_iff.mpr ?_
  rcases arrives with same | goes | ⟨envelope, boundary, ⟨has, inside, goes⟩⟩
  · exact .inl (beq_iff_eq.mpr same)
  · exact .inr (reaches_of resolve List.mem_cons_self goes)
  · refine .inr (reaches_of resolve (List.mem_cons_of_mem _ ?_) goes)
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨boundary, inside, rfl⟩

/-- Two tokens the law lets arrive at `element` in one occurrence of its level but for the blocks `closed` begins,
`arrivesTwice` finds, where the blocks it passes over are among them. -/
theorem arrivesTwice_joined {program : Program} (resolve : TargetsResolve program) {element : Element} {joined : Bool}
    {closed : ElementId → Prop} (twice : Laws.Flow.ArrivesTwice program closed element)
    (splits : joined = true → ∀ source, (Kernel.Admission.Flow.Level.sourceBlock program source).isSome = true → closed source)
    (entries : joined = true → ∀ source scope, program.element? source = some scope →
      (Kernel.Admission.Flow.Level.entryBlock program scope).isSome = true → closed source) :
    arrivesTwice program element joined = true := by
  have parted : ∀ {source : ElementId}, ¬ closed source →
      (!(joined && (Kernel.Admission.Flow.Level.sourceBlock program source).isSome)) = true := by
    intro source open_
    refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun both => ?_
    obtain ⟨on, found⟩ := Bool.and_eq_true_iff.mp both
    exact open_ (splits on source found)
  have leads {flow : FlowId} (leads : Laws.Flow.LeadsTo program flow element.header.id) :
      ((program.target? flow).bind program.element?).any (fun source => source.header.id == element.header.id ||
        Kernel.Admission.Flow.reaches program (source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id))
          element.header.id) = true := by
    obtain ⟨target, ⟨next, located, found⟩, arrives⟩ := leads
    simp only [located, Option.bind_some, found, Option.any_some, reaches_arrives resolve arrives]
  unfold Kernel.Admission.Flow.Occurrences.arrivesTwice
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases twice with ⟨open_, first, inFirst, ⟨second, inSecond, distinct, ⟨begunFirst, begunSecond, arrivesFirst, arrivesSecond⟩⟩⟩ |
    ⟨other, inOther, ⟨forks, open_, flowA, inA, ⟨flowB, inB, apart, ⟨leadsA, leadsB⟩⟩⟩ |
      ⟨envelope, boundary, ⟨has, inside, ⟨continues, flow, inFlow, leadsTo⟩ |
        ⟨open_, flowA, inA, ⟨flowB, inB, apart, ⟨leadsA, leadsB⟩⟩⟩⟩⟩⟩
  · have begins : ∀ {child : Element}, child ∈ program.siblings element.header →
        child.start?.isSome = true ∨ ((program.siblings element.header).any (·.start?.isSome) = false ∧
          child.beginsImplicitly = true) →
        child ∈ if (program.siblings element.header).any (·.start?.isSome) = true then
            (program.siblings element.header).filter (·.start?.isSome)
          else (program.siblings element.header).filter (·.beginsImplicitly) := by
      intro child inside begun
      rcases begun with started | ⟨none, implicit⟩
      · rw [ite_eq_left (List.any_eq_true.mpr ⟨child, inside, started⟩)]
        exact List.mem_filter.mpr ⟨inside, started⟩
      · rw [ite_eq_right (by simp only [none, Bool.false_eq_true, not_false_eq_true])]
        exact List.mem_filter.mpr ⟨inside, implicit⟩
    refine .inl ⟨two_le_length (List.mem_filter.mpr ⟨begins inFirst begunFirst, reaches_arrives resolve arrivesFirst⟩)
      (List.mem_filter.mpr ⟨begins inSecond begunSecond, reaches_arrives resolve arrivesSecond⟩)
      (fun same => distinct (same ▸ rfl)), Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun both => ?_⟩
    obtain ⟨on, found⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨block, found⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨scope, named, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨parent, above, located⟩ := Option.bind_eq_some_iff.mp named
    exact open_ parent above (entries on parent scope located (Option.isSome_iff_exists.mpr ⟨block, found⟩))
  · refine .inr (List.any_eq_true.mpr ⟨other, inOther, Bool.or_eq_true_iff.mpr (.inl ?_)⟩)
    have concurrent : (other.gateway?.all fun (_, payload) => (routing payload).concurrent) = true := by
      cases gateway : other.gateway? with
      | none => rfl
      | some found =>
        obtain ⟨header, payload⟩ := found
        simpa only [Option.all_some] using concurrent_of_forking (forks header payload gateway)
    simp only [concurrent, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨two_le_length (List.mem_filter.mpr ⟨inA, leads leadsA⟩) (List.mem_filter.mpr ⟨inB, leads leadsB⟩) apart, parted open_⟩
  · refine .inr (List.any_eq_true.mpr ⟨other, inOther, Bool.or_eq_true_iff.mpr (.inr ?_)⟩)
    simp only [has, Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨boundary, inside, Bool.or_eq_true_iff.mpr (.inl ?_)⟩
    simp only [continues, Bool.not_false, Bool.true_and]
    exact List.any_eq_true.mpr ⟨flow, inFlow, leads leadsTo⟩
  · refine .inr (List.any_eq_true.mpr ⟨other, inOther, Bool.or_eq_true_iff.mpr (.inr ?_)⟩)
    simp only [has, Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨boundary, inside, Bool.or_eq_true_iff.mpr (.inr ?_)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨two_le_length (List.mem_filter.mpr ⟨inA, leads leadsA⟩) (List.mem_filter.mpr ⟨inB, leads leadsB⟩) apart, parted open_⟩

/-- Two tokens the law lets arrive at `element` in one occurrence of its level, `arrivesTwice` finds. -/
theorem arrivesTwice_of {program : Program} (resolve : TargetsResolve program) {element : Element}
    (twice : Laws.Flow.ArrivesTwice program (fun _ => False) element) : arrivesTwice program element = true :=
  arrivesTwice_joined resolve twice (fun off => nomatch off) (fun off => nomatch off)

/-- Two tokens the law lets wait at `element` at once, `arrivesTwice` finds past the blocks admission recognizes, each of
which is a block of the law's. -/
theorem waitsTwice_of {program : Program} (resolve : TargetsResolve program) {element : Element}
    (twice : Laws.Flow.WaitsTwice program element) : arrivesTwice program element true = true := by
  refine arrivesTwice_joined resolve twice (fun _ source found => ?_) (fun _ source scope located found => ?_)
  · obtain ⟨⟨join, regions⟩, found⟩ := Option.isSome_iff_exists.mp found
    exact .inl ⟨join, regions, sourceBlock_sound found⟩
  · obtain ⟨⟨join, regions⟩, found⟩ := Option.isSome_iff_exists.mp found
    exact .inr ⟨scope, join, regions, located, entryBlock_sound found⟩

/-- What the law says may be open twice at once, `runsTwice` finds at any fuel. -/
theorem runsTwice_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (faithful : Faithful reading program) (errors : Exact reading program) {element : Element}
    (twice : Laws.Flow.RunsTwice program element) : ∀ fuel, runsTwice reading program fuel element = true := by
  induction twice with
  | loop looped notNext =>
    rintro (_ | fuel)
    · rfl
    · have quiet := Bool.eq_false_iff.mpr fun next => notNext (errors.next _ next)
      simp only [Kernel.Admission.Flow.Occurrences.runsTwice, show (_ : Option _).bind _ = some _ from looped, Option.isSome_some, quiet,
        Bool.not_false, Bool.and_self, Bool.true_or]
  | handler handles =>
    rintro (_ | fuel)
    · rfl
    · simp only [Kernel.Admission.Flow.Occurrences.runsTwice, handler_of faithful handles, Bool.true_or, Bool.or_true]
  | started starts notInterrupts =>
    rintro (_ | fuel)
    · rfl
    · have quiet := Bool.eq_false_iff.mpr fun interrupting => notInterrupts (errors.interrupts _ interrupting)
      obtain ⟨subscription, header, payload, ⟨has, starts⟩⟩ := starts
      simp only [Kernel.Admission.Flow.Occurrences.runsTwice, has, Option.bind_some, starts, Option.isSome_some, quiet,
        Bool.not_false, Bool.and_self, Bool.true_or, Bool.or_true]
  | arrives arriving =>
    rintro (_ | fuel)
    · rfl
    · simp only [Kernel.Admission.Flow.Occurrences.runsTwice, arrivesTwice_of resolve arriving, Bool.true_or, Bool.or_true]
  | within named found _ ih =>
    rintro (_ | fuel)
    · rfl
    · simp only [Kernel.Admission.Flow.Occurrences.runsTwice, named, found, Option.any_some, ih fuel, Bool.or_true]
  | caller top located seated calls _ ih =>
    rintro (_ | fuel)
    · rfl
    · refine Bool.or_eq_true_iff.mpr (.inr ?_)
      simp only [top, located, Option.map_some, Option.getD_some]
      exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨_, calls_callers seated calls, ih fuel⟩))
  | callers top located seated seated' distinct calls calls' =>
    rintro (_ | fuel)
    · rfl
    · refine Bool.or_eq_true_iff.mpr (.inr ?_)
      simp only [top, located, Option.map_some, Option.getD_some]
      refine Bool.or_eq_true_iff.mpr (.inl (decide_eq_true ?_))
      exact two_le_length (calls_callers seated calls) (calls_callers seated' calls') fun same => distinct (same ▸ rfl)

/-- A level the law says may be open twice at once, `levelOnce` refuses. -/
theorem levelOnce_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (faithful : Faithful reading program) (errors : Exact reading program) {element : Element}
    (twice : Laws.Flow.LevelTwice program element) : levelOnce reading program element = false := by
  unfold Kernel.Admission.Flow.Occurrences.levelOnce
  rcases twice with ⟨parent, scope, named, ⟨found, twice⟩⟩ |
    ⟨top, process, located, ⟨call, seated, calls, twice⟩ | ⟨first, seated, second, ⟨seated', distinct, calls, calls'⟩⟩⟩
  · simp only [named, found, Option.any_some, runsTwice_of resolve faithful errors twice, Bool.not_true]
  · simp only [top, located, Option.map_some, Option.getD_some, Bool.and_eq_false_iff]
    exact .inr (List.all_eq_false.mpr ⟨call, calls_callers seated calls, by
      simp only [runsTwice_of resolve faithful errors twice, Bool.not_true, Bool.false_eq_true, not_false_eq_true]⟩)
  · simp only [top, located, Option.map_some, Option.getD_some, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
    exact .inl (two_le_length (calls_callers seated calls) (calls_callers seated' calls') fun same => distinct (same ▸ rfl))

/-- What `enclosingAcross` lists, the law says encloses the element. -/
theorem enclosingAcross_encloses {program : Program} (canonical : Canonical program) (ended : ChainsEnd program)
    {element : Element} (seated : element ∈ program.elements) {found : List ElementId}
    (checked : enclosingAcross program element = some found) {id : ElementId} (inside : id ∈ found) :
    Laws.Flow.Encloses program element.header.id id := by
  unfold Kernel.Admission.Flow.Occurrences.enclosingAcross at checked
  obtain ⟨origins, made, checked⟩ := Option.bind_eq_some_iff.mp checked
  split at checked
  · rename_i chained
    cases checked
    obtain ⟨origin, held, inside⟩ := List.mem_flatMap.mp inside
    have around := originsOf_encloses canonical (fun member inside _ => top_process canonical ended inside) seated made origin held
    have inElements := (originsOf_sound seated made).2.1 origin held
    have outward : Laws.Flow.Encloses program origin.header.id id := by
      rcases List.mem_append.mp inside with above | called
      · obtain ⟨chain, has⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp chained origin held)
        rw [has, Option.getD_some] at above
        obtain ⟨member, listed, rfl⟩ := List.mem_map.mp above
        exact .within (chain_ancestor canonical inElements has listed).1
      · obtain ⟨call, listed, rfl⟩ := List.mem_map.mp called
        cases located : program.processOf origin.header with
        | none => rw [callersOf_root located] at listed; cases listed
        | some process =>
          rw [callersOf_of located] at listed
          obtain ⟨top, above, same⟩ := top_process canonical ended inElements located
          obtain ⟨inside, calls⟩ := callers_calls listed
          exact .call (canonical.element origin inElements) above same inside calls
    rcases around with rfl | around
    · exact outward
    · exact .trans around outward
  · cases checked

theorem sharedBy_encloses {program : Program} (canonical : Canonical program) (ended : ChainsEnd program)
    {left right : Option Element} {id : ElementId} (inside : id ∈ sharedBy program left right) :
    (∃ element, left = some element ∧ (element ∈ program.elements → Laws.Flow.Encloses program element.header.id id)) ∧
      ∃ element, right = some element ∧ (element ∈ program.elements → Laws.Flow.Encloses program element.header.id id) := by
  have one : ∀ {element : Option Element}, id ∈ (element.bind (enclosingAcross program)).getD [] →
      ∃ found, element = some found ∧ (found ∈ program.elements → Laws.Flow.Encloses program found.header.id id) := by
    intro element held
    cases element with
    | none => cases held
    | some element =>
      cases checked : enclosingAcross program element with
      | none => simp only [Option.bind_some, checked, Option.getD_none, List.not_mem_nil] at held
      | some found =>
        simp only [Option.bind_some, checked, Option.getD_some] at held
        exact ⟨element, rfl, fun seated => enclosingAcross_encloses canonical ended seated checked held⟩
  unfold Kernel.Admission.Flow.Occurrences.sharedBy at inside
  obtain ⟨first, second⟩ := List.mem_filter.mp inside
  exact ⟨one first, one (List.contains_iff_mem.mp second)⟩

/-- A level the law says may hold two tokens at once, `concurrentLevel` finds. -/
theorem concurrentLevel_of {reading : Reading} {program : Program} (faithful : Faithful reading program)
    (errors : Exact reading program) {alongFlows : Bool} {level : List Element}
    (concurrent : Laws.Flow.ConcurrentLevel alongFlows level) : concurrentLevel reading alongFlows level = true := by
  unfold Kernel.Admission.Flow.Occurrences.concurrentLevel
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
  rcases concurrent with starts | ⟨none, implicit⟩ | ⟨element, inside, holds⟩
  · exact .inl (.inl starts)
  · exact .inl (.inr ⟨none, implicit⟩)
  · refine .inr (List.any_eq_true.mpr ⟨element, inside, ?_⟩)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rcases holds with compensated | ⟨header, payload, gateway, ⟨forks, many⟩⟩ | ⟨none, many⟩ |
      ⟨envelope, boundary, has, ⟨listed, leaves⟩⟩ | ⟨⟨subscription, header, payload, ⟨has, starts⟩⟩, notInterrupts, flows⟩
    · exact .inl (.inl (.inl (.inl compensated)))
    · refine .inl (.inl (.inl (.inr ?_)))
      simp only [gateway, Option.any_some, concurrent_of_forking forks, decide_eq_true many, Bool.and_self]
    · exact .inl (.inl (.inr ⟨by rw [none]; rfl, many⟩))
    · refine .inl (.inr ?_)
      simp only [has, Option.map_some, Option.getD_some]
      refine List.any_eq_true.mpr ⟨boundary, listed, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine leaves.imp (fun ⟨quiet, flows⟩ => ⟨quiet, Bool.eq_false_iff.mpr fun both => ?_⟩) id
      obtain ⟨along, empty⟩ := Bool.and_eq_true_iff.mp both
      exact flows ⟨along, List.isEmpty_iff.mp empty⟩
    · refine .inr ⟨⟨?_, Bool.eq_false_iff.mpr fun interrupting => notInterrupts (errors.interrupts _ interrupting)⟩,
        Bool.eq_false_iff.mpr fun both => ?_⟩
      · simp only [has, Option.bind_some, starts, Option.isSome_some]
      · obtain ⟨along, handles⟩ := Bool.and_eq_true_iff.mp both
        exact flows ⟨along, handler_sound faithful handles⟩

/-- An element's Scopes, as the searches of the excuses walk them. -/
theorem ancestors_of {program : Program} (canonical : Canonical program) (ended : ChainsEnd program) {element scope : Element}
    (seated : element ∈ program.elements) (around : Laws.Flow.Ancestor program element scope) :
    scope ∈ ancestors program program.elements.length element.header.parent := by
  obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ended seated)
  exact (chainOf_eq chained).1 ▸ ancestor_chain canonical seated chained around

/-- **Where admission finds a level solitary, the law does.** -/
theorem solitary_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) (alone : solitary reading program element = true) :
    Laws.Flow.Solitary program element := by
  unfold Kernel.Admission.Flow.Occurrences.solitary at alone
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at alone
  obtain ⟨⟨root, level⟩, scopes⟩ := alone
  refine ⟨_, ancestors_top ground.canonical ground.ended seated, root, fun concurrent => ?_, fun scope around => ?_⟩
  · rw [concurrentLevel_of ground.faithful ground.errors concurrent] at level
    cases level
  · have holds := List.all_eq_true.mp scopes scope (ancestors_of ground.canonical ground.ended seated around)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at holds
    refine ⟨holds.1, fun concurrent => ?_⟩
    rw [concurrentLevel_of ground.faithful ground.errors concurrent] at holds
    cases holds.2

/-- **Where admission finds an element runs once along one token's path, the law does.** -/
theorem runsOnce_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element} (seated : element ∈ program.elements)
    (once : runsOnce reading program element = true) : Laws.Flow.RunsOnce program element := by
  unfold Kernel.Admission.Flow.Occurrences.runsOnce at once
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at once
  obtain ⟨⟨root, level⟩, scopes⟩ := once
  refine ⟨_, ancestors_top ground.canonical ground.ended seated, root, fun concurrent => ?_, fun scope around => ?_⟩
  · rw [concurrentLevel_of ground.faithful ground.errors concurrent] at level
    cases level
  · have holds := List.all_eq_true.mp scopes scope (ancestors_of ground.canonical ground.ended seated around)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at holds
    obtain ⟨⟨⟨loopless, notHandler⟩, left⟩, quiet⟩ := holds
    refine ⟨loopless, fun handles => ?_, ⟨fun goes => ?_, fun envelope boundary has listed goes => ?_, fun concurrent => ?_⟩⟩
    · rw [handler_of ground.faithful handles] at notHandler; cases notHandler
    · rw [reaches_of resolve List.mem_cons_self goes] at left; cases left
    · rw [reaches_of resolve (List.mem_cons_of_mem _ (by
        simp only [has, Option.map_some, Option.getD_some]
        exact List.mem_map.mpr ⟨boundary, listed, rfl⟩)) goes] at left
      cases left
    · rw [concurrentLevel_of ground.faithful ground.errors concurrent] at quiet; cases quiet

/-- A Scope or Call the law says may be open twice, `openTwice` finds. -/
theorem openTwice_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {id : ElementId} (twice : Laws.Flow.HeldTwice program id) :
    openTwice reading program id = true := by
  obtain ⟨holder, located, either⟩ := twice
  unfold Kernel.Admission.Flow.Occurrences.openTwice Kernel.Admission.Flow.Occurrences.heldTwice
  rw [located, Option.any_some]
  refine Bool.or_eq_true_iff.mpr (either.imp (fun twice => runsTwice_of resolve ground.faithful ground.errors twice _) ?_)
  rintro ⟨process, calls, first, ⟨seated, second, seated', ⟨distinct, one, two⟩⟩⟩
  obtain ⟨header, payload, work, ⟨has, isCall, bound, ⟨boundIn, same⟩⟩⟩ := calls
  simp only [has, Option.bind_some, isCall, Option.map_some, Option.getD_some]
  refine List.any_eq_true.mpr ⟨bound, boundIn, decide_eq_true ?_⟩
  have alike : ∀ {call : Element}, Laws.Flow.Calls program call process → Laws.Flow.Calls program call bound :=
    fun ⟨header, payload, work, ⟨has, isCall, other, ⟨otherIn, equal⟩⟩⟩ =>
      ⟨header, payload, work, ⟨has, isCall, other, ⟨otherIn, equal.trans same.symm⟩⟩⟩
  exact two_le_length (calls_callers seated (alike one)) (calls_callers seated' (alike two)) fun same => distinct (same ▸ rfl)

/-- What `anchorOf` finds, the law says the visit hangs on. -/
theorem anchorOf_anchor {program : Program} {visit : Laws.Flow.Visit} (seated : Seated program visit) {anchor : Element}
    (found : anchorOf program (ofLaw visit) = some anchor) :
    Laws.Flow.AnchorOf program visit anchor ∧ anchor ∈ program.elements := by
  cases visit with
  | completes caught => cases found; exact ⟨rfl, seated⟩
  | fires boundary =>
    obtain ⟨⟨host, record⟩, located, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨⟨record, located⟩, (boundary?_declared located).1⟩
  | enters started => cases found; exact ⟨rfl, seated⟩
  | passes _ => cases found
  | released held => cases found; exact ⟨rfl, seated⟩

theorem ofLaw_injective {visit other : Laws.Flow.Visit} (same : ofLaw visit = ofLaw other) : visit = other := by
  cases visit <;> cases other <;> cases same <;> rfl

theorem anchor_of {program : Program} {visit : Laws.Flow.Visit} {anchor : Element}
    (anchors : Laws.Flow.AnchorOf program visit anchor) : anchorOf program (ofLaw visit) = some anchor := by
  cases visit with
  | completes _ => exact congrArg some anchors.symm
  | fires boundary =>
    obtain ⟨record, located⟩ := anchors
    simp only [ofLaw, anchorOf, located, Option.map_some]
  | enters _ => exact congrArg some anchors.symm
  | passes _ => exact anchors.elim
  | released _ => exact congrArg some anchors.symm

/-- **Where admission finds a subscription closed while `thrower` runs, the law does.** -/
theorem closedAt_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {thrower : Element}
    (seated : thrower ∈ program.elements) {visit : Laws.Flow.Visit} (seated' : Seated program visit)
    (closed : closedAt reading program thrower (ofLaw visit) = true) : Laws.Flow.ClosedAt program thrower visit := by
  unfold Kernel.Admission.Flow.Occurrences.closedAt at closed
  obtain ⟨held, found, holds⟩ := (Option.any_eq_true _ _).mp closed
  have kept : (∀ element, visit ≠ .enters element) ∧ anchorOf program (ofLaw visit) = some held := by
    split at found
    · cases found
    · rename_i entered
      exact ⟨fun element same => entered element (congrArg ofLaw same), found⟩
  obtain ⟨alone, along⟩ := Bool.and_eq_true_iff.mp holds
  obtain ⟨holder, inside, apart⟩ := List.any_eq_true.mp along
  simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, bne_iff_ne, ne_eq] at apart
  obtain ⟨anchored, held'⟩ := anchorOf_anchor seated' kept.2
  refine ⟨kept.1, held, anchored, solitary_sound ground held' alone, holder, ?_, apart.1.1, ⟨apart.1.2, apart.2⟩⟩
  exact (List.mem_cons.mp inside).imp id fun around => ancestors_ancestor ground.canonical seated around

/-- What admission says a resumption's first visit removes, the law does. -/
theorem firstWithdrawals_sound {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit : Laws.Flow.Visit} {withdrawal : Kernel.Admission.Flow.Withdrawal}
    (listed : withdrawal ∈ firstWithdrawals reading program (ofLaw visit)) :
    Laws.Flow.FirstWithdrawal program visit (regionOf withdrawal) := by
  cases visit with
  | fires boundary => exact interruption_sound listed
  | enters started => exact removal_sound (ground.errors.interrupts _) listed
  | completes _ => cases listed
  | passes _ => cases listed
  | released _ => cases listed

/-- A first visit admission says surely removes an element, the law says removes it. -/
theorem firstRemoves_sound {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit : Laws.Flow.Visit} {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (listed : withdrawal ∈ firstWithdrawals reading program (ofLaw visit))
    (removes : Kernel.Admission.Flow.surelyRemoves program withdrawal id = true) :
    Laws.Flow.FirstWithdrawal program visit (regionOf withdrawal) ∧ Laws.Flow.Removes program (regionOf withdrawal) id :=
  ⟨firstWithdrawals_sound ground listed, removes_of_surely ground.canonical ground.ended removes⟩

/-- A boundary the law says a resumption withdraws, `withdrawsHostBoundary` finds. -/
theorem withdrawsHostBoundary_of {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit other : Laws.Flow.Visit} (withdraws : Laws.Flow.WithdrawsBoundary program visit other) :
    withdrawsHostBoundary reading program (ofLaw visit) (ofLaw other) = true := by
  cases visit <;> cases other <;> first | exact withdraws.elim | skip
  obtain ⟨takes, host, record, ⟨located, inside, single⟩⟩ := withdraws
  have entered := ground.faithful.interrupts _ takes
  simp only [ofLaw, withdrawsHostBoundary, entered, located, Option.any_some, inside,
    BEq.rfl, single, Option.isNone_none, Bool.and_self]

/-- A boundary `withdrawsHostBoundary` says a resumption withdraws, the law does. -/
theorem withdrawsHostBoundary_sound {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit other : Laws.Flow.Visit} (found : withdrawsHostBoundary reading program (ofLaw visit) (ofLaw other) = true) :
    Laws.Flow.WithdrawsBoundary program visit other := by
  cases visit <;> cases other <;> first | (cases found; done) | skip
  simp only [ofLaw, withdrawsHostBoundary, Bool.and_eq_true] at found
  obtain ⟨takes, hosted⟩ := found
  obtain ⟨⟨host, record⟩, located, holds⟩ := (Option.any_eq_true _ _).mp hosted
  obtain ⟨inside, single⟩ := Bool.and_eq_true_iff.mp holds
  exact ⟨ground.errors.interrupts _ takes, host, record, located, beq_iff_eq.mp inside, Option.isNone_iff_eq_none.mp single⟩

/-- An element the law says holds two occurrences of a subscription apart, `holders` lists. -/
theorem holders_mem {reading : Reading} {program : Program} (ground : Grounded reading program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {holder : ElementId} (holds : Laws.Flow.Holder program visit holder) :
    holder ∈ holders reading program (ofLaw visit) := by
  obtain ⟨anchor, anchored, open_, apart⟩ := holds
  have found := anchor_of anchored
  have quiet : solitary reading program anchor = false :=
    Bool.eq_false_iff.mpr fun alone => open_ (solitary_sound ground (anchorOf_anchor seated found).2 alone)
  unfold Kernel.Admission.Flow.Occurrences.holders
  simp only [found, Option.filter_some, quiet, Bool.not_false, ite_true, Option.map_some, Option.getD_some]
  rcases apart with named | ⟨parentless, process, call, ⟨called, inside, calls, rfl⟩⟩
  · simp only [named, List.mem_singleton]
  · simp only [parentless, called, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨call, calls_callers inside calls, rfl⟩

/-- A handler admission takes to run once per trigger, the law does. -/
theorem handlesOnce_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element}
    (once : handlesOnce reading program element = true) : Laws.Flow.HandlesOnce program element := by
  unfold Kernel.Admission.Flow.Occurrences.handlesOnce at once
  dsimp only at once
  split at once
  · rename_i handles
    obtain ⟨single, records⟩ := Bool.and_eq_true_iff.mp once
    obtain ⟨id, listed⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp single)
    rw [listed, List.all_cons, List.all_nil, Bool.and_true] at records
    obtain ⟨subject, located, records⟩ := (Option.any_eq_true _ _).mp records
    have named := element?_header located
    have seated := element?_mem located
    have subjects : ∀ {other : ElementId}, Laws.Flow.SubjectOf program element other → other = id := fun holds =>
      List.mem_singleton.mp (listed ▸ List.mem_eraseDups.mpr (subjectsOf_mem holds))
    refine ⟨handler_sound ground.faithful handles, subject, ?_, named.symm ▸ located, ⟨?_, fun other holds => (subjects holds).trans named.symm⟩⟩
    · rw [named]
      exact subjectsOf_subject (List.mem_eraseDups.mp (listed ▸ List.mem_cons_self))
    · unfold Kernel.Admission.Flow.Occurrences.recordsOnce at records
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at records
      obtain ⟨⟨alone, root⟩, scopes⟩ := records
      refine ⟨fun twice => ?_, ⟨_, ancestors_top ground.canonical ground.ended seated, root⟩, fun scope around => ?_⟩
      · rw [runsTwice_of resolve ground.faithful ground.errors twice] at alone
        cases alone
      · have holds := List.all_eq_true.mp scopes scope (around.elim (fun same => same ▸ List.mem_cons_self) fun above =>
          List.mem_cons_of_mem _ (ancestors_of ground.canonical ground.ended seated above))
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at holds
        refine ⟨holds.1, fun goes => ?_, fun envelope boundary has inside goes => ?_⟩
        · rw [reaches_of resolve List.mem_cons_self goes] at holds; cases holds.2
        · rw [reaches_of resolve (List.mem_cons_of_mem _ (by
            simp only [has, Option.map_some, Option.getD_some]
            exact List.mem_map.mpr ⟨boundary, inside, rfl⟩)) goes] at holds
          cases holds.2
  · cases once

/-- An element the law says may be held twice in one place, `heldAgain` finds. -/
theorem heldAgain_of {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {element : Element} (again : Laws.Flow.HeldAgain program element) : heldAgain reading program element = true := by
  unfold Kernel.Admission.Flow.Occurrences.heldAgain
  rcases again with ⟨handles, more⟩ | ⟨⟨subscription, header, payload, has, starts⟩, notInterrupts, other⟩
  · rw [ite_eq_left (handler_of ground.faithful handles), Bool.eq_false_iff.mpr fun once => more (handlesOnce_sound resolve ground once)]
    rfl
  · rw [ite_eq_right fun handles => other (handler_sound ground.faithful handles),
      Bool.eq_false_iff.mpr fun interrupting => notInterrupts (ground.errors.interrupts _ interrupting)]
    simp only [has, Option.bind_some, starts, Option.isSome_some, Bool.not_false, Bool.and_self]

/-- An element the law says may begin twice, `beginsTwice` finds. -/
theorem beginsTwice_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (faithful : Faithful reading program) (errors : Exact reading program) {element : Element}
    (twice : Laws.Flow.BeginsTwice program element) : beginsTwice reading program element = true := by
  unfold Kernel.Admission.Flow.Occurrences.beginsTwice
  rcases twice with handles | ⟨⟨subscription, header, payload, ⟨has, starts⟩⟩, notInterrupts⟩ | arriving | level
  · simp only [handler_of faithful handles, Bool.true_or]
  · have quiet := Bool.eq_false_iff.mpr fun interrupting => notInterrupts (errors.interrupts _ interrupting)
    simp only [has, Option.bind_some, starts, Option.isSome_some, quiet, Bool.not_false, Bool.and_self, Bool.true_or, Bool.or_true]
  · simp only [arrivesTwice_of resolve arriving, Bool.true_or, Bool.or_true]
  · simp only [levelOnce_of resolve faithful errors level, Bool.not_false, Bool.or_true]

/-- A region admission says stands once, the law does. -/
theorem regionOnce_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {withdrawal : Kernel.Admission.Flow.Withdrawal} {holder : Element}
    (once : regionOnce reading program withdrawal holder = true) : Laws.Flow.RegionOnce program (regionOf withdrawal) holder := by
  obtain ⟨source, root, inclusive, everything⟩ := withdrawal
  cases root with
  | none =>
    intro twice
    rw [show regionOnce reading program ⟨source, none, inclusive, everything⟩ holder = levelOnce reading program holder from rfl,
      levelOnce_of resolve ground.faithful ground.errors twice] at once
    cases once
  | some root =>
    cases inclusive with
    | true =>
      intro twice
      rw [show regionOnce reading program ⟨source, some root, true, everything⟩ holder = !beginsTwice reading program holder from rfl,
        beginsTwice_of resolve ground.faithful ground.errors twice] at once
      cases once
    | false =>
      intro twice
      rw [show regionOnce reading program ⟨source, some root, false, everything⟩ holder =
          !runsTwice reading program (program.elements.length + 1) holder from rfl,
        runsTwice_of resolve ground.faithful ground.errors twice] at once
      cases once

/-- An element admission says stands once, the law does. -/
theorem standsOnce_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {element : Element} {fuel : Nat} (once : (!runsTwice reading program fuel element) = true) : ¬ Laws.Flow.RunsTwice program element :=
  fun twice => by rw [runsTwice_of resolve ground.faithful ground.errors twice] at once; cases once

/-- What admission says a first visit removes in every occurrence, the law does. -/
theorem removesEvery_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {visit : Laws.Flow.Visit} {withdrawal : Kernel.Admission.Flow.Withdrawal} {element : Element}
    (listed : withdrawal ∈ firstWithdrawals reading program (ofLaw visit))
    (removes : removesEvery reading program withdrawal element = true) :
    Laws.Flow.FirstWithdrawal program visit (regionOf withdrawal) ∧ Laws.Flow.RemovesEvery program (regionOf withdrawal) element := by
  obtain ⟨surely, stands⟩ := Bool.and_eq_true_iff.mp removes
  obtain ⟨first, removed⟩ := firstRemoves_sound ground listed surely
  refine ⟨first, removed, (Bool.or_eq_true_iff.mp stands).imp (standsOnce_sound resolve ground) fun region => ?_⟩
  obtain ⟨holder, located, holds⟩ := (Option.any_eq_true _ _).mp region
  obtain ⟨same, once⟩ := Bool.and_eq_true_iff.mp holds
  exact ⟨holder, located, beq_iff_eq.mp same, regionOnce_sound resolve ground once⟩

theorem preempts_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {visit : Laws.Flow.Visit} {element : Element} (preempted : preempts reading program (ofLaw visit) element = true) :
    Laws.Flow.Preempts program visit element := by
  obtain ⟨withdrawal, listed, removes⟩ := List.any_eq_true.mp preempted
  obtain ⟨elsewhere, removes⟩ := Bool.and_eq_true_iff.mp removes
  obtain ⟨first, removed⟩ := removesEvery_sound resolve ground listed removes
  have other : withdrawal.root ≠ some element.header.id := by simpa only [bne_iff_ne, ne_eq] using elsewhere
  exact ⟨regionOf withdrawal, first, other, removed⟩

theorem prevents_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {first second : Laws.Flow.Visit} (seated : Seated program second)
    (holds : prevents reading program (ofLaw first) (ofLaw second) = true) : Laws.Flow.Prevents program first second := by
  unfold Kernel.Admission.Flow.Occurrences.prevents at holds
  obtain ⟨anchor, found, holds⟩ := (Option.any_eq_true _ _).mp holds
  refine ⟨anchor, (anchorOf_anchor seated found).1, ?_⟩
  rcases Bool.or_eq_true_iff.mp holds with taken | withdraws
  · obtain ⟨withdrawal, listed, holds⟩ := List.any_eq_true.mp taken
    exact .inl ⟨_, removesEvery_sound resolve ground listed holds⟩
  · obtain ⟨withdraws, once⟩ := Bool.and_eq_true_iff.mp withdraws
    exact .inr ⟨withdrawsHostBoundary_sound ground withdraws, standsOnce_sound resolve ground once⟩

theorem excludes_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {first second : Laws.Flow.Visit} (seated : Seated program first) (seated' : Seated program second)
    (holds : excludes reading program (ofLaw first) (ofLaw second) = true) : Laws.Flow.Excludes program first second := by
  unfold Kernel.Admission.Flow.Occurrences.excludes at holds
  obtain ⟨one, ends⟩ := Bool.and_eq_true_iff.mp holds
  refine ⟨prevents_sound resolve ground seated' one, (Bool.or_eq_true_iff.mp ends).imp (prevents_sound resolve ground seated) fun removed => ?_⟩
  obtain ⟨anchor, found, removed⟩ := (Option.any_eq_true _ _).mp removed
  exact ⟨anchor, (anchorOf_anchor seated' found).1, preempts_sound resolve ground removed⟩

theorem contested_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {visit other : Laws.Flow.Visit} (seated : Seated program visit) (seated' : Seated program other)
    (contest : contested reading program (ofLaw visit) (ofLaw other) = true) : Laws.Flow.Contested program visit other := by
  unfold Kernel.Admission.Flow.Occurrences.contested at contest
  simp only [Bool.or_eq_true] at contest
  rcases contest with (first | second) | gateway
  · exact .inl (excludes_sound resolve ground seated seated' first)
  · exact .inr (.inl (excludes_sound resolve ground seated' seated second))
  · obtain ⟨id, one, holds⟩ := List.any_eq_true.mp gateway
    obtain ⟨two, waits⟩ := Bool.and_eq_true_iff.mp holds
    obtain ⟨element, located, waits⟩ := (Option.any_eq_true _ _).mp waits
    obtain ⟨waits, once⟩ := Bool.and_eq_true_iff.mp waits
    exact .inr (.inr ⟨id, element, anchors_of one, anchors_of (List.contains_iff_mem.mp two), located,
      waits_of_routing waits, standsOnce_sound resolve ground once⟩)

theorem loopless_sound {element : Element}
    (loopless : (!(((element.envelope?).bind (·.multiInstance)).isSome && Kernel.Admission.Flow.holdsInput element)) = true) :
    ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Laws.Flow.Associated element) := by
  rintro ⟨loops, associated⟩
  rw [holdsInput_of associated, Option.isSome_iff_ne_none.mpr loops] at loopless
  cases loopless

theorem holdsAlone_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element}
    (alone : holdsAlone reading program element = true) : Laws.Flow.HoldsAlone program element := by
  unfold Kernel.Admission.Flow.Occurrences.holdsAlone at alone
  obtain ⟨once, loopless⟩ := Bool.and_eq_true_iff.mp alone
  refine ⟨fun twice => ?_, loopless_sound loopless⟩
  rw [beginsTwice_of resolve ground.faithful ground.errors twice] at once
  cases once

theorem around_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {element scope : Element}
    (seated : element ∈ program.elements) (seated' : scope ∈ program.elements)
    (inside : (ancestors program program.elements.length element.header.parent).any (·.header.id == scope.header.id) = true) :
    Laws.Flow.Ancestor program element scope := by
  obtain ⟨found, listed, same⟩ := List.any_eq_true.mp inside
  have around := ancestors_ancestor ground.canonical seated listed
  exact unique ground.canonical (element?_mem around.2) seated' (beq_iff_eq.mp same) ▸ around

/-- What `alwaysAround` finds, the law says always encloses the element. -/
theorem alwaysAround_sound {program : Program} (canonical : Canonical program) (ended : ChainsEnd program) {id : ElementId} :
    ∀ {fuel : Nat} {element : Element}, element ∈ program.elements → alwaysAround program id fuel element = true →
      Laws.Flow.AlwaysEncloses program id element.header.id := by
  intro fuel
  induction fuel with
  | zero => intro _ _ always; cases always
  | succ fuel deeper =>
    intro element seated always
    unfold Kernel.Admission.Flow.Occurrences.alwaysAround at always
    rcases Bool.or_eq_true_iff.mp always with around | called
    · obtain ⟨scope, listed, same⟩ := List.any_eq_true.mp around
      exact .within (beq_iff_eq.mp same ▸ (ancestors_ancestor canonical seated listed).1)
    · split at called
      · cases called
      · rename_i process located
        obtain ⟨top, isTop, same⟩ := top_process canonical ended seated located
        refine .called isTop same fun call seated' calls other => ?_
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp called call (calls_callers seated' calls)) with itself | inside
        · exact absurd (beq_iff_eq.mp itself) other
        · exact deeper seated' inside

/-- A Scope or Call admission takes to hold two units in one occurrence always encloses both and is open once. -/
theorem jointly_holds {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {left right : Option Element} {id : ElementId} (inside : id ∈ jointly reading program left right) :
    ((∃ element, left = some element ∧ (element ∈ program.elements → Laws.Flow.AlwaysEncloses program id element.header.id)) ∧
      ∃ element, right = some element ∧ (element ∈ program.elements → Laws.Flow.AlwaysEncloses program id element.header.id)) ∧
      ¬ Laws.Flow.HeldTwice program id := by
  obtain ⟨_, holds⟩ := List.mem_filter.mp inside
  obtain ⟨both, once⟩ := Bool.and_eq_true_iff.mp holds
  obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp both
  have one : ∀ {unit : Option Element}, (unit.any (alwaysAround program id (program.elements.length + 1))) = true →
      ∃ element, unit = some element ∧ (element ∈ program.elements → Laws.Flow.AlwaysEncloses program id element.header.id) := by
    intro unit always
    cases unit with
    | none => cases always
    | some element => exact ⟨element, rfl, fun seated => alwaysAround_sound ground.canonical ground.ended seated always⟩
  refine ⟨⟨one first, one second⟩, fun twice => ?_⟩
  rw [openTwice_of resolve ground twice] at once
  cases once

/-- A holder admission takes to hold what `element` begins whatever else is open, the law does. -/
theorem lasting_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program) (ground : Grounded reading program)
    {element : Option Element} {shared : List ElementId} {id : ElementId} (inside : id ∈ lasting reading program element shared) :
    id ∈ shared ∧ ∃ found, element = some found ∧ (found ∈ program.elements → Laws.Flow.Lasts program found.header.id id) := by
  obtain ⟨listed, holds⟩ := List.mem_filter.mp inside
  obtain ⟨once, around⟩ := Bool.and_eq_true_iff.mp holds
  obtain ⟨found, named, around⟩ := (Option.any_eq_true _ _).mp around
  refine ⟨listed, found, named, fun seated => ⟨?_, fun twice => ?_⟩⟩
  · exact (Bool.or_eq_true_iff.mp around).imp (fun same => (beq_iff_eq.mp same).symm)
      (alwaysAround_sound ground.canonical ground.ended seated)
  · rw [openTwice_of resolve ground twice] at once
    cases once

/-- **Two wakes admission says can never be pending together, the law does.** -/
theorem pendingApart_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {visit other : Laws.Flow.Visit} (seated : Seated program visit)
    (seated' : Seated program other) (apart : pendingApart reading program (ofLaw visit) (ofLaw other) = true) :
    Laws.Flow.PendingApart program visit other := by
  have closes : ∀ {visit other : Laws.Flow.Visit}, Seated program visit → Seated program other →
      (!(ofLaw visit matches .enters _) && (anchorOf program (ofLaw visit)).any fun anchor =>
        closedAt reading program anchor (ofLaw other)) = true →
      ∃ anchor, (∀ element, visit ≠ .enters element) ∧ Laws.Flow.AnchorOf program visit anchor ∧
        Laws.Flow.ClosedAt program anchor other := by
    intro visit other seated seated' holds
    obtain ⟨waits, holds⟩ := Bool.and_eq_true_iff.mp holds
    obtain ⟨anchor, found, holds⟩ := (Option.any_eq_true _ _).mp holds
    obtain ⟨anchored, inside⟩ := anchorOf_anchor seated found
    have rests : ∀ element, visit ≠ .enters element := fun _ same => by rw [same] at waits; cases waits
    exact ⟨anchor, rests, anchored, closedAt_sound ground inside seated' holds⟩
  have within : ∀ {visit other : Laws.Flow.Visit}, Seated program visit → Seated program other →
      (match ofLaw visit with
        | .released held => holdsAlone reading program held && (anchorOf program (ofLaw other)).any (atOrAround program held)
        | _ => false) = true → Laws.Flow.ReleasedAround program visit other := by
    intro visit other seated seated' holds
    cases visit with
    | released held =>
      obtain ⟨alone, holds⟩ := Bool.and_eq_true_iff.mp holds
      obtain ⟨anchor, found, holds⟩ := (Option.any_eq_true _ _).mp holds
      obtain ⟨anchored, inside⟩ := anchorOf_anchor seated' found
      exact ⟨held, anchor, rfl, holdsAlone_sound resolve ground alone, anchored,
        (Bool.or_eq_true_iff.mp holds).imp beq_iff_eq.mp (around_sound ground inside seated)⟩
    | enters _ => cases holds
    | completes _ => cases holds
    | fires _ => cases holds
    | passes _ => cases holds
  unfold Kernel.Admission.Flow.Occurrences.pendingApart at apart
  simp only [Bool.or_eq_true] at apart
  rcases apart with ((first | second) | third) | fourth
  · exact .inl (closes seated seated' first)
  · exact .inr (.inl (closes seated' seated second))
  · exact .inr (.inr (.inl (within seated seated' third)))
  · exact .inr (.inr (.inr (within seated' seated fourth)))

/-- A release admission drops while `writer` runs, the law says is closed there. -/
theorem closedRelease_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {writer held : Element}
    (seated : writer ∈ program.elements) (seated' : held ∈ program.elements)
    (closed : (closedAt reading program writer (.released held) || holdsWriter reading program writer held) = true) :
    Laws.Flow.ClosedRelease program writer (.released held) := by
  refine ⟨held, rfl, (Bool.or_eq_true_iff.mp closed).imp
    (closedAt_sound ground seated (visit := .released held) seated') fun holds => ?_⟩
  unfold Kernel.Admission.Flow.Occurrences.holdsWriter at holds
  simp only [Bool.and_eq_true] at holds
  exact ⟨solitary_sound ground seated' holds.1.1, loopless_sound holds.1.2,
    around_sound ground seated seated' holds.2⟩

theorem contested_symm {program : Program} {visit other : Laws.Flow.Visit} (contest : Laws.Flow.Contested program visit other) :
    Laws.Flow.Contested program other visit := by
  rcases contest with one | two | ⟨id, gateway, left, ⟨right, rest⟩⟩
  · exact .inr (.inl one)
  · exact .inl two
  · exact .inr (.inr ⟨id, gateway, right, left, rest⟩)

end Kernel.Laws.Admission.Flow
