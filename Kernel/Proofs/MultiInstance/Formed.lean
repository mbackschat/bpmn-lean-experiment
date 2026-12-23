module

public import Kernel.Proofs.MultiInstance.Framed
public import Kernel.Proofs.MultiInstance.Hooks
public import Kernel.Proofs.MultiInstance.Continued
public import Kernel.Proofs.MultiInstance.Awaited
public import Kernel.Laws.MultiInstance
public import Kernel.Laws.Scopes

/-! # Proofs: what the Multi-Instance hooks keep of the lane's slot invariant

What setting a body's slot record keeps of the lane's slot invariant but its numbering (`RunsFramed`,
`Kernel.Proofs.MultiInstance.Framed`), the pair `Framed` with `WellFormed`, and what the numbering lane supplies the
lane's statements (`NumberingKept`). `Kernel.Proofs.MultiInstance.Registered` composes them under the registered hooks.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.MultiInstance

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed Within scopeIds)
open Kernel.Laws.MultiInstance (LoopOf Owned BodyOwns InstancesUnowned InstancesUncalled RunsKeyed
  NumberedInOrder InstancesPlaced BeginsQueued IdsUnique SequentialSlots OutputsFit)

/-! ## What the Multi-Instance hooks keep

A hook sets a body's slot record (`MultiInstance.setRun`) after entering and queuing its instances, which adds only
fresh scope occurrences (`Laws.MultiInstance.Begun`), or after leaving a completed instance's scope occurrence
(`Laws.MultiInstance.leftWith`). The record it sets keeps what `RunPlaced` asks of the one it replaces, since an opened
slot is active in a scope occurrence entered for it below the body's (`Laws.MultiInstance.EnteredFor`), and the slot
shapes of its loop's mode, since a sequential body opens a slot only while none is active and then the first waiting one
(`Laws.MultiInstance.opening_idle`). -/

/-- `RunFramed` but the slot shapes, which an opening changes by the loop's mode (`opens_shaped`). -/
structure RunPlaced (s : State) (run : MultiInstanceRun) : Prop where
  owned : Owned s run
  bodyOwns : BodyOwns s run
  unowned : InstancesUnowned s run
  uncalled : InstancesUncalled s run

/-- `RunFramed` but the slot shapes. -/
theorem RunFramed.placed {program : Program} {s : State} {run : MultiInstanceRun} (framed : RunFramed program s run) :
    RunPlaced s run :=
  ⟨framed.owned, framed.bodyOwns, framed.unowned, framed.uncalled⟩

/-- `RunPlaced` with the slot shapes of every loop the body's element carries. -/
theorem RunPlaced.framed {program : Program} {s : State} {run : MultiInstanceRun} (placed : RunPlaced s run)
    (shaped : ∀ loop, LoopOf program run.element loop → SlotsShaped run loop) : RunFramed program s run :=
  ⟨placed.owned, shaped, placed.bodyOwns, placed.unowned, placed.uncalled⟩

/-- `RunPlaced` reads only the scope occurrences and the occurrences. -/
theorem RunPlaced.transport {s t : State} {run : MultiInstanceRun} (placed : RunPlaced s run)
    (scopes : t.scopes = s.scopes) (occurrences : t.occurrences = s.occurrences) : RunPlaced t run := by
  refine ⟨⟨occurrences ▸ placed.owned.body, by rw [scopes]; exact placed.owned.bodyScope,
    fun index scope slot => scopes ▸ placed.owned.instanceScopes index scope slot, placed.owned.ownScopes⟩,
    fun entry inside named => placed.bodyOwns entry (scopes ▸ inside) named,
    fun scope active entry inside named => placed.unowned scope active entry (scopes ▸ inside) named,
    fun scope active entry inside named => placed.uncalled scope active entry (scopes ▸ inside) named⟩

/-- `RunPlaced` of a run with no active instance reads only the scope occurrences and that its body stands: a state with
the same scope occurrences and no fewer occurrences keeps it. -/
theorem RunPlaced.grow {s t : State} {run : MultiInstanceRun} (placed : RunPlaced s run)
    (scopes : t.scopes = s.scopes) (occurrences : ∀ o ∈ s.occurrences, o ∈ t.occurrences) : RunPlaced t run := by
  obtain ⟨body, inside, rest⟩ := placed.owned.body
  refine ⟨⟨⟨body, occurrences _ inside, rest⟩, by rw [scopes]; exact placed.owned.bodyScope,
    fun index scope slot => scopes ▸ placed.owned.instanceScopes index scope slot, placed.owned.ownScopes⟩,
    fun entry inside named => placed.bodyOwns entry (scopes ▸ inside) named,
    fun scope active entry inside named => placed.unowned scope active entry (scopes ▸ inside) named,
    fun scope active entry inside named => placed.uncalled scope active entry (scopes ▸ inside) named⟩

/-- Setting a body's slot record that keeps what `RunFramed` asks of it, in a state with one record per body
occurrence whose records of other occurrences keep it, keeps the invariant. -/
theorem setRun_framed {program : Program} {s : State} {next : MultiInstanceRun} (keyed : RunsKeyed s)
    (others : ∀ run ∈ s.slots.multiInstances, run.occurrence ≠ next.occurrence → RunFramed program s run)
    (fresh : RunFramed program s next) : RunsFramed program (Feature.MultiInstance.setRun s next) := by
  have same := Laws.MultiInstance.setRun_eq s next
  have move : ∀ {run}, RunFramed program s run → RunFramed program (Feature.MultiInstance.setRun s next) run :=
    fun each => (each.placed.transport (by rw [same]) (by rw [same])).framed each.shaped
  refine ⟨setRun_keyed keyed next, fun run member => ?_⟩
  rcases mem_setRun member with ⟨held, differs⟩ | rfl
  · exact move (others run held differs)
  · exact move fresh

/-- The record whose slot keeps an instance's writes (R-04) keeps what `RunFramed` asks of the run. -/
theorem RunFramed.awaiting {program : Program} {s : State} {run : MultiInstanceRun} (each : RunFramed program s run)
    (index : Nat) (writes : List (String × Value)) :
    RunFramed program s { run with awaiting := run.awaiting.insert index writes } := by
  have view := awaiting_instances run index writes
  refine ⟨⟨each.owned.body, each.owned.bodyScope, fun i scope slot => each.owned.instanceScopes i scope (view ▸ slot),
    fun first second scope one two => each.owned.ownScopes first second scope (view ▸ one) (view ▸ two)⟩,
    fun loop looped => ?_, each.bodyOwns, fun scope active => each.unowned scope (view ▸ active),
    fun scope active => each.uncalled scope (view ▸ active)⟩
  obtain ⟨sequential, parallel, fits⟩ := each.shaped loop looped
  refine ⟨fun mode => ?_, fun mode slot inside => parallel mode slot (view ▸ inside),
    fun output inside => fits output (view ▸ inside)⟩
  obtain ⟨filled, current, waiting, parts⟩ := sequential mode
  exact ⟨filled, current, waiting, view.trans parts.1, parts.2⟩

/-- No scope occurrence of a well-formed state carries a key it has not issued. -/
theorem issued_fresh {program : Program} {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (fresh : ¬ Laws.State.ScopeIssued s scope) : scope ∉ scopeIds s := fun inside => by
  obtain ⟨entry, member, named⟩ := List.mem_map.mp inside
  have below := formed.issued.scopes entry member
  rw [named] at below
  exact fresh below

/-- Entering a body's instances and queuing or staging them (R-01) keeps the invariant: they add only fresh scope
occurrences and keep every occurrence, scope occurrence and slot. -/
theorem begun_framed {program : Program} {ctx : Ctx}
    {loop : MultiInstance} {state queued : State} {run : MultiInstanceRun} {instances : List Iteration} {count : Nat}
    {running : ActiveIndex} (formed : WellFormed program state) (framed : RunsFramed program state)
    (begun : Laws.MultiInstance.Shaped ctx loop state run queued instances count running)
    (grown : ∀ o ∈ state.occurrences, o ∈ queued.occurrences) :
    RunsFramed program queued :=
  framed.carry (.grow (fun entry inside => (begun.scopes entry inside).imp_right (issued_fresh formed)) begun.kept
    (congrArg (·.multiInstances) begun.slots) grown)

/-- The slot record entering and queuing a body's instances sets keeps what `RunPlaced` asks of the one it opens. -/
theorem begun_placed {program : Program} {ctx : Ctx}
    {loop : MultiInstance} {state queued : State} {run : MultiInstanceRun} {instances : List Iteration} {count : Nat}
    {running : ActiveIndex} (formed : WellFormed program state)
    (begun : Laws.MultiInstance.Shaped ctx loop state run queued instances count running)
    (grown : ∀ o ∈ state.occurrences, o ∈ queued.occurrences) (placed : RunPlaced state run) : RunPlaced queued (Laws.MultiInstance.begunRun run instances count running) := by
  have opens := begun.opens
  have old : ∀ scope, scope ∈ scopeIds state → ∀ entry ∈ queued.scopes, entry.id = scope → entry ∈ state.scopes :=
    fun _ known entry inside named =>
      (begun.scopes entry inside).resolve_right fun fresh => issued_fresh formed fresh (named ▸ known)
  have activeOld : ∀ scope, Iteration.active scope ∈ run.instances → scope ∈ scopeIds state := fun scope active => by
    obtain ⟨index, slot⟩ := List.mem_iff_getElem?.mp active
    obtain ⟨entry, inside, named, _⟩ := placed.owned.instanceScopes index scope slot
    exact List.mem_map.mpr ⟨entry, inside, named⟩
  have slotOf : ∀ (index : Nat) (scope : ScopeOccurrenceId), instances[index]? = some (.active scope) →
      Laws.MultiInstance.EnteredFor queued run scope ∨ run.instances[index]? = some (.active scope) := by
    intro index scope slot
    by_cases inside : index ∈ Feature.MultiInstance.opening loop.mode run
    · obtain ⟨found, slot', entered⟩ := opens.opened index inside
      have same : instances[index]? = some (.active found) := by simpa using slot'
      rw [slot] at same
      obtain rfl := Iteration.active.inj (Option.some.inj same)
      exact .inl entered
    · exact .inr ((opens.unopened index inside).symm.trans (by simpa using slot))
  refine ⟨⟨?_, ?_, fun index scope slot => ?_, fun first second scope one two => ?_⟩, fun entry inside named =>
    placed.bodyOwns entry (old run.scope placed.owned.bodyScope entry inside named) named,
    fun scope active entry inside named => ?_, fun scope active entry inside named => ?_⟩
  · obtain ⟨o, present, named, rest⟩ := placed.owned.body
    exact ⟨o, grown o present, named, rest⟩
  · obtain ⟨entry, inside, named⟩ := List.mem_map.mp placed.owned.bodyScope
    exact List.mem_map.mpr ⟨entry, begun.kept entry inside, named⟩
  · rcases slotOf index scope (by simpa using slot) with entered | earlier
    · obtain ⟨entry, inside, named⟩ := List.mem_map.mp entered.1
      exact ⟨entry, inside, named, (entered.2.1 entry inside named).1⟩
    · obtain ⟨entry, inside, named, link⟩ := placed.owned.instanceScopes index scope earlier
      exact ⟨entry, begun.kept entry inside, named, link⟩
  · by_cases opened : first ∈ Feature.MultiInstance.opening loop.mode run
    · exact opens.apart first second scope opened one two
    · by_cases other : second ∈ Feature.MultiInstance.opening loop.mode run
      · exact (opens.apart second first scope other two one).symm
      · exact placed.owned.ownScopes first second scope ((opens.unopened first opened).symm.trans one)
          ((opens.unopened second other).symm.trans two)
  · obtain ⟨index, slot⟩ := List.mem_iff_getElem?.mp active
    rcases slotOf index scope (by simpa using slot) with entered | earlier
    · exact (entered.2.1 entry inside named).2
    · have was := List.mem_of_getElem? earlier
      exact placed.unowned scope was entry (old scope (activeOld scope was) entry inside named) named
  · obtain ⟨index, slot⟩ := List.mem_iff_getElem?.mp active
    rcases begun.counted index scope (by simpa using slot) with earlier | ⟨fresh, -⟩
    · have was := List.mem_of_getElem? earlier
      exact placed.uncalled scope was entry (old scope (activeOld scope was) entry inside named) named
    · exact begun.uncalled entry inside fun known => issued_fresh formed fresh (named ▸ List.mem_map_of_mem known)

/-- A sequential body's slots split at its running instance: every slot before it is filled, every one after it waits,
and a slot active in the running instance's scope occurrence is the one after the filled ones. -/
theorem sequential_split {run : MultiInstanceRun} {index : Nat} {scope : ScopeOccurrenceId}
    (shaped : SequentialSlots run) (slot : run.instances[index]? = some (.active scope)) :
    ∃ filled waiting, run.instances = filled ++ .active scope :: waiting ∧ index = filled.length ∧
      (∀ slot ∈ filled, ∃ how : Laws.State.InstanceEnd, slot = how.slot) ∧ ∀ slot ∈ waiting, slot = .waiting := by
  obtain ⟨filled, current, ⟨waiting, split, rest⟩⟩ := shaped
  obtain ⟨done, short, _, idle⟩ := rest
  have found := slot
  rw [split] at found
  have notFilled : ¬ index < filled.length := fun lower => by
    rw [List.append_assoc, List.getElem?_append_left lower] at found
    obtain ⟨how, same⟩ := done _ (List.mem_of_getElem? found)
    exact how.slot_ne_active _ same.symm
  have notWaiting : ¬ filled.length + current.length ≤ index := fun upper => by
    rw [List.getElem?_append_right (by simpa using upper)] at found
    cases idle _ (List.mem_of_getElem? found)
  rcases current with _ | ⟨only, _ | ⟨extra, more⟩⟩
  · simp at notWaiting
    omega
  · have at_ : index = filled.length := by simp at notWaiting; omega
    subst at_
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at found
    simp at found
    subst found
    exact ⟨filled, waiting, by simp [split], rfl, done, idle⟩
  · simp at short

/-- The slot record an opening sets has the slot shapes of its loop's mode, from a record that had a sequential body's
shape, and keeps the filled slots' outputs. -/
theorem opens_shaped {s : State} {base next : MultiInstanceRun} {loop : MultiInstance}
    (opens : Laws.MultiInstance.Opens s base next loop) (indexed : base.Indexed)
    (sequential : loop.mode = .sequential → SequentialSlots base) (fits : OutputsFit base loop) : SlotsShaped next loop := by
  have slotOf : ∀ (index : Nat) (slot : Iteration), next.instances[index]? = some slot →
      (∃ scope, slot = .active scope) ∨
        (index ∉ Feature.MultiInstance.opening loop.mode base ∧ base.instances[index]? = some slot) := by
    intro index slot found
    by_cases inside : index ∈ Feature.MultiInstance.opening loop.mode base
    · obtain ⟨scope, slot', _⟩ := opens.opened index inside
      rw [found] at slot'
      exact .inl ⟨scope, Option.some.inj slot'⟩
    · exact .inr ⟨inside, (opens.unopened index inside).symm.trans found⟩
  refine ⟨fun mode => ?_, fun mode slot member => ?_, fun output member => ?_⟩
  · have unopened := opens.unopened
    rw [mode] at unopened
    have same : (∀ index, index ∉ Feature.MultiInstance.opening .sequential base) →
        next.instances = base.instances := fun none => List.ext_getElem? fun index => unopened index (none index)
    by_cases running : ∃ scope, Iteration.active scope ∈ base.instances
    · have equal := same fun index inside => by simp [Laws.MultiInstance.opening_running indexed running] at inside
      obtain ⟨filled, current, ⟨waiting, split, rest⟩⟩ := sequential mode
      exact ⟨filled, current, waiting, equal.trans split, rest⟩
    · have idle : ∀ scope, Iteration.active scope ∉ base.instances := fun scope active => running ⟨scope, active⟩
      obtain ⟨filled, current, ⟨waiting, split, rest⟩⟩ := sequential mode
      obtain ⟨done, _, active, waits⟩ := rest
      have noCurrent : current = [] := List.eq_nil_iff_forall_not_mem.mpr fun slot inside => by
        obtain ⟨scope, rfl⟩ := active slot inside
        exact idle scope (by rw [split]; simp [inside])
      subst noCurrent
      simp only [List.append_nil] at split
      have notWaiting : ∀ (index : Nat) (slot : Iteration), filled[index]? = some slot → slot ≠ .waiting := fun index slot found same => by
        obtain ⟨how, rfl⟩ := done slot (List.mem_of_getElem? found)
        exact how.slot_ne_waiting same
      rcases waiting with _ | ⟨first, rest⟩
      · have equal := same fun index inside => by
          have waiting := ((Laws.MultiInstance.opening_idle indexed idle).mp inside).1
          rw [split, List.append_nil] at waiting
          exact notWaiting index _ waiting rfl
        exact ⟨filled, [], [], equal.trans (by rw [split]; simp), done, by simp, by simp, by simp⟩
      · have first_eq : first = .waiting := waits first (List.mem_cons_self ..)
        subst first_eq
        have opened : filled.length ∈ Feature.MultiInstance.opening .sequential base :=
          (Laws.MultiInstance.opening_idle indexed idle).mpr ⟨by rw [split]; simp, fun earlier lower found => by
            rw [split, List.getElem?_append_left lower] at found
            exact notWaiting earlier _ found rfl⟩
        have onlyOne : ∀ index ∈ Feature.MultiInstance.opening .sequential base, index = filled.length := by
          intro index inside
          obtain ⟨waiting, least⟩ := (Laws.MultiInstance.opening_idle indexed idle).mp inside
          rcases Nat.lt_trichotomy index filled.length with lower | equal | upper
          · rw [split, List.getElem?_append_left lower] at waiting
            exact (notWaiting index _ waiting rfl).elim
          · exact equal
          · exact (least filled.length upper (by rw [split]; simp)).elim
        obtain ⟨scope, slot, _⟩ := opens.opened filled.length (by rw [mode]; exact opened)
        have below : filled.length < base.instances.length := by rw [split]; simp
        refine ⟨filled, [.active scope], rest, ?_, done, by simp, by simp, fun slot inside => waits slot
          (List.mem_cons_of_mem _ inside)⟩
        have set : next.instances = base.instances.set filled.length (.active scope) := by
          refine List.ext_getElem? fun index => ?_
          by_cases at_ : index = filled.length
          · subst at_
            rw [List.getElem?_set_self below]
            exact slot
          · rw [List.getElem?_set_ne (Ne.symm at_)]
            exact unopened index fun inside => at_ (onlyOne index inside)
        rw [set, split]
        simp
  · obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    rcases slotOf index slot found with ⟨scope, rfl⟩ | ⟨outside, earlier⟩
    · exact fun same => by cases same
    · intro same
      subst same
      rw [mode] at outside
      exact outside ((Laws.MultiInstance.opening_parallel indexed).mpr earlier)
  · obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    rcases slotOf index _ found with ⟨scope, same⟩ | ⟨_, earlier⟩
    · cases same
    · have strings : next.strings = base.strings := by rw [opens.kept]
      exact strings ▸ fits output (List.mem_of_getElem? earlier)

/-- The slot record an instance's completion sets keeps the slot shapes of its loop's mode: a sequential body's running
slot becomes its last filled one. -/
theorem recorded_shaped {program : Program} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat}
    {scope : ScopeOccurrenceId} {how : Laws.State.InstanceEnd} {results : List String} (shaped : SlotsShaped run loop)
    (slot : run.instances[index]? = some (.active scope)) (fresh : Laws.MultiInstance.OutputFits program run how)
    (looped : LoopOf program run.element loop) :
    SlotsShaped (Laws.MultiInstance.recorded run index how results) loop := by
  have view : (Laws.MultiInstance.recorded run index how results).instances =
      run.instances.set index how.slot := ((Laws.MultiInstance.recorded_instances run index how results).trans (Laws.State.endedBy_instances_of slot how))
  refine ⟨fun mode => ?_, fun mode slot member same => ?_, recorded_fits shaped.2.2 fresh looped view⟩
  · obtain ⟨filled, waiting, ⟨split, at_, ⟨done, waits⟩⟩⟩ := sequential_split (shaped.1 mode) slot
    refine ⟨filled ++ [how.slot], [], waiting, ?_, fun slot inside => ?_, by simp, by simp, waits⟩
    · rw [view, split, at_]
      simp
    · rcases List.mem_append.mp inside with old | new
      · exact done slot old
      · exact ⟨how, List.mem_singleton.mp new⟩
  · subst same
    rw [view] at member
    rcases List.mem_or_eq_of_mem_set member with old | new
    · exact shaped.2.1 mode _ old rfl
    · exact how.slot_ne_waiting new.symm

/-- Leaving an active instance's scope occurrence and recording its slot with an output that fits keeps the invariant:
the body stays outside the left scope occurrence, which lies directly below its own, and so do its other instances,
which are siblings of the left one; a body of another occurrence has no instance there, since an instance's scope
occurrence lies directly below one body scope occurrence, which one body occurrence owns. -/
theorem leftWith_framed {program : Program} {s : State} {run : MultiInstanceRun} {index : Nat}
    {scope : ScopeOccurrenceId} {how : Laws.State.InstanceEnd} {results : List String} (formed : WellFormed program s)
    (framed : RunsFramed program s) (member : run ∈ s.slots.multiInstances)
    (slot : run.instances[index]? = some (.active scope)) (fits : Laws.MultiInstance.OutputFits program run how) :
    RunsFramed program (Laws.MultiInstance.leftWith le s scope (Laws.MultiInstance.recorded run index how results)) := by
  have each := framed.framed run member
  obtain ⟨placed, placedIn, placedNamed, placedLink⟩ := each.owned.instanceScopes index scope slot
  have present : scope ∈ scopeIds s := List.mem_map.mpr ⟨placed, placedIn, placedNamed⟩
  have away : ¬ Within s run.scope scope := placedNamed ▸ Laws.State.parent_not_within formed placedIn placedLink
  have left := Laws.State.leaveScope_left (le := le) formed present
  obtain ⟨_, bodiesEq, _⟩ := Laws.State.leaveScope_slots s scope
  obtain ⟨fewer, _⟩ := cleared_bodies formed present (Laws.State.clearInside_cleared formed present [])
  rw [← bodiesEq] at fewer
  have entryOf : ∀ entry ∈ (s.leaveScope le scope).scopes, entry ∈ s.scopes := fun _ inside =>
    left.scopesSubset inside
  have others : ∀ other ∈ (s.leaveScope le scope).slots.multiInstances,
      other.occurrence ≠ (Laws.MultiInstance.recorded run index how results).occurrence →
      RunFramed program (s.leaveScope le scope) other := by
    intro other inside differs
    refine leaveScope_framed formed present framed inside fun active => differs ?_
    obtain ⟨at_, found⟩ := List.mem_iff_getElem?.mp active
    have theirs := framed.framed other (fewer.subset inside)
    obtain ⟨entry, entryIn, entryNamed, entryLink⟩ := theirs.owned.instanceScopes at_ scope found
    obtain rfl := Laws.State.scope_unique formed.distinct entryIn placedIn (entryNamed.trans placedNamed.symm)
    rw [placedLink] at entryLink
    obtain ⟨body, bodyIn, bodyNamed⟩ := List.mem_map.mp each.owned.bodyScope
    have mine := each.bodyOwns body bodyIn bodyNamed
    rw [theirs.bodyOwns body bodyIn (bodyNamed.trans (Option.some.inj entryLink))] at mine
    exact Option.some.inj mine
  refine setRun_framed (fewer.map _ |>.nodup framed.keyed) others ?_
  have notHere : ∀ (other : Nat) (found : ScopeOccurrenceId),
      (Laws.MultiInstance.recorded run index how results).instances[other]? = some (.active found) →
      other ≠ index ∧ run.instances[other]? = some (.active found) := fun other found active => by
    have differs : other ≠ index := fun same => by
      rw [same, show (Laws.MultiInstance.recorded run index how results).instances =
        run.instances.set index how.slot from ((Laws.MultiInstance.recorded_instances run index how results).trans (Laws.State.endedBy_instances_of slot how)),
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot).1] at active
      exact how.slot_ne_active _ (Option.some.inj active)
    exact ⟨differs, by
      rw [show (Laws.MultiInstance.recorded run index how results).instances =
        run.instances.set index how.slot from ((Laws.MultiInstance.recorded_instances run index how results).trans (Laws.State.endedBy_instances_of slot how)), List.getElem?_set_ne (Ne.symm differs)] at active
      exact active⟩
  have activeOf : ∀ found, Iteration.active found ∈ (Laws.MultiInstance.recorded run index how results).instances →
      Iteration.active found ∈ run.instances := fun found active => by
    obtain ⟨other, at_⟩ := List.mem_iff_getElem?.mp active
    exact List.mem_of_getElem? (notHere other found at_).2
  refine ⟨⟨?_, ?_, fun other found active => ?_, fun first second found one two => ?_⟩, fun loop looped =>
    recorded_shaped (each.shaped loop looped) slot fits looped, fun entry inside named => each.bodyOwns entry
    (entryOf entry inside) named, fun found active entry inside named => each.unowned found (activeOf found active)
    entry (entryOf entry inside) named, fun found active entry inside named => each.uncalled found (activeOf found active)
    entry (entryOf entry inside) named⟩
  · obtain ⟨o, stands, named, rest⟩ := each.owned.body
    exact ⟨o, (left.occurrences o).mpr ⟨stands, (outside_body formed each away).1 o stands named⟩, named, rest⟩
  · obtain ⟨entry, inside, named⟩ := List.mem_map.mp each.owned.bodyScope
    exact List.mem_map.mpr ⟨entry, (left.scopes entry).mpr ⟨inside, fun within => away (named ▸ within)⟩, named⟩
  · obtain ⟨differs, earlier⟩ := notHere other found active
    obtain ⟨entry, inside, named, link⟩ := each.owned.instanceScopes other found earlier
    refine ⟨entry, (left.scopes entry).mpr ⟨inside, fun within => differs ?_⟩, named, link⟩
    have same := (outside_body formed each away).2 entry inside (named ▸ List.mem_of_getElem? earlier) within
    rw [named.symm.trans same] at earlier
    exact each.owned.ownScopes other index scope earlier slot
  · exact each.owned.ownScopes first second found (notHere first found one).2 (notHere second found two).2

/-! ## The supplies -/

/-- `WellFormed` and the lane's slot invariant but its numbering. -/
def Framed (program : Program) (s : State) : Prop :=
  WellFormed program s ∧ RunsFramed program s

/-- What the numbering lane supplies: after a committed input from a well-formed state that keeps the slot invariant,
and after a committed start, every running body numbers its instances in item order and each instance is the one
occurrence of the Activity in its scope occurrence, and the instance begins still queued are in order, under a program
whose identifiers are unique. The registered hooks supply it (`registered_numberingKept`). -/
structure NumberingKept (hooks : Hooks) : Prop where
  step : ∀ program input before after, IdsUnique program → Laws.Step.AtRest hooks program before →
    RunsFormed program before → Step.step hooks program (some before) input = .ok after →
      (∀ run ∈ after.slots.multiInstances, NumberedInOrder after run ∧ InstancesPlaced after run) ∧
        BeginsQueued program after
  start : ∀ program input after, IdsUnique program → Step.step hooks program none input = .ok after →
    (∀ run ∈ after.slots.multiInstances, NumberedInOrder after run ∧ InstancesPlaced after run) ∧
      BeginsQueued program after

/-! ## What the Multi-Instance hooks keep of a running body's snapshot

`Snapshots` (`Kernel.Proofs.MultiInstance.Since`) through each Multi-Instance hook, by what it sets, from the operations
record of `WellFormed` (`Laws.MultiInstance.MultiInstanceOps`). -/

section Snapshots

open Kernel.Laws.State (key)
open Kernel.Laws.MultiInstance (SnapshotFixed recorded)

/-- Generating instances, beginning or staging them, from a record that keeps `Snapshots` sets one that keeps its
snapshot and slot count. -/
theorem generate_snapshots (mi : ∀ program, Laws.MultiInstance.MultiInstanceOps program (WellFormed program) Laws.State.Settled)
    {ctx : Ctx} {loop : MultiInstance} {items : Array Value} {priorities : List (Option Int)} {b state : State}
    {base : MultiInstanceRun} (coherent : Laws.State.Coherent base)
    (entering : Laws.MultiInstance.Entering (WellFormed ctx.program) Laws.State.Settled base state base.instances [])
    (kept : Snapshots b state)
    (fixed : ∀ earlier ∈ b.slots.multiInstances, earlier.occurrence = base.occurrence → SnapshotFixed earlier base)
    (generated : (∀ earlier ∈ b.slots.multiInstances, earlier.occurrence ≠ base.occurrence) → 0 < base.instances.length) :
    Snapshots b (Feature.MultiInstance.generate ctx loop items base priorities state) := by
  obtain ⟨queued, instances, count, tail⟩ :
      ∃ queued instances count running, Feature.MultiInstance.generate ctx loop items base priorities state =
        Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running) ∧
        Laws.MultiInstance.Shaped ctx loop state base queued instances count running := by
    cases staged : ctx.program.stagesInstances base.element
    · obtain ⟨queued, instances, count, tail⟩ := Laws.MultiInstance.beginInstances_shape (ctx := ctx)
        (loop := loop) (items := items) (mi ctx.program) coherent entering
      obtain ⟨running, ran, shaped⟩ := tail
      exact ⟨queued, instances, count, running,
        (Laws.MultiInstance.generate_begins ctx loop items base priorities state staged).trans ran, shaped⟩
    · exact Laws.MultiInstance.stageInstances_shape (items := items) (priorities := priorities) (mi ctx.program) coherent entering staged
  obtain ⟨running, ran, shaped⟩ := tail
  have opened := opens_fixed shaped.opens
  rw [ran]
  refine (kept.shrink fun _ inside => shaped.slots ▸ inside).setRun (fun earlier member same => ?_) fun apart => ?_
  · exact snapshotFixed_trans (fixed earlier member (same.trans opened.occurrence)) opened
  · rw [opened.count]
    exact generated fun earlier member same => apart earlier member (same.trans opened.occurrence.symm)

/-- `Hooks.enterBody` keeps `Snapshots`: it holds the occurrence, or enters the body's scope occurrence,
setting no record. -/
theorem enterBody_snapshots {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {b state after : State} {result : Option ScopeOccurrenceId} (kept : Snapshots b state)
    (ran : Feature.MultiInstance.enterBody ctx header envelope loop occurrence state = .ok (after, result)) :
    Snapshots b after := by
  rcases Laws.MultiInstance.enterBody_spec ran with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rw [Laws.Hooks.hold_eq, Laws.State.putHeld_eq]
    exact kept.same rfl
  · rw [Laws.State.enterScope_eq]
    exact kept.same rfl

/-- `Hooks.behaveBody` keeps `Snapshots`: it completes an empty body, or sets the record of the body its entry entered,
every slot waiting, of which there is at least one, keyed by the occurrence whose start the draft journalled last when
it was begun, which no body of `b` is keyed by. -/
theorem behaveBody_snapshots (mi : ∀ program, Laws.MultiInstance.MultiInstanceOps program (WellFormed program) Laws.State.Settled)
    {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence}
    {scope : ScopeOccurrenceId} {b begunState entered state after : State} (formed : WellFormed ctx.program state)
    (kept : Snapshots b state) (unstarted : Unstarted b begunState) (begunMember : occurrence ∈ begunState.occurrences)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (newest : begunState.draft.started.getLast?.map (·.occurrence) = some (key begunState occurrence))
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some scope))
    (frame : Laws.Step.BeginFrame entered state)
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop occurrence scope state = .ok after) :
    Snapshots b after := by
  have fresh : ∀ earlier ∈ b.slots.multiInstances, earlier.occurrence ≠ occurrence.id := fun earlier inside same => by
    obtain ⟨fact, last, named⟩ := Option.map_eq_some_iff.mp newest
    exact unstarted.unstarted earlier inside occurrence begunMember same.symm
      (named ▸ List.mem_map_of_mem (List.mem_of_getLast? last))
  rcases Laws.MultiInstance.behaveBody_spec ran with ⟨writes, rfl⟩ | ⟨locals, strings, rest⟩
  · rw [Laws.State.signal_eq]
    exact kept.same rfl
  obtain ⟨count, items, ⟨positive, counters⟩, ⟨facts, priorities, rfl⟩⟩ := rest
  have entered := Proofs.MultiInstance.behaveBody_entering (mi ctx.program) entry formed member begun frame.scopes
    (congrArg (·.multiInstances) frame.slots) locals strings count items facts counters
  refine generate_snapshots mi entered.coherent entered.entering
    (kept.same (by
      rw [Laws.State.recordWrites_eq]; exact congrArg (·.multiInstances) (Laws.State.bindLocals_same state scope locals).slots))
    (fun earlier inside same => absurd same (fresh earlier inside)) fun _ => ?_
  simpa using positive

/-- `Hooks.completeBody` keeps `Snapshots`: it queues the body's completion. -/
theorem completeBody_snapshots {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {b state after : State} (kept : Snapshots b state)
    (ran : Feature.MultiInstance.completeBody ctx header envelope loop occurrence state = .ok after) : Snapshots b after := by
  obtain ⟨run, _, rfl⟩ := Laws.MultiInstance.completeBody_spec ran
  obtain ⟨writes, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop run state
  rw [same, Laws.State.signal_eq]
  exact kept.same rfl

/-- `Hooks.instanceCompleted` and `Hooks.instanceEnded` keep `Snapshots` for an instance in a scope occurrence that
stands: they record how the instance ended in its body's record, leaving its scope occurrence, then completes the body or enters its next
instances. -/
theorem instanceLeft_snapshots (mi : ∀ program, Laws.MultiInstance.MultiInstanceOps program (WellFormed program) Laws.State.Settled)
    {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId}
    {b state after : State} (formed : WellFormed ctx.program state) (kept : Snapshots b state)
    (stands : scope ∈ scopeIds state) (ended : Laws.MultiInstance.InstanceLeft ctx body scope state after) :
    Snapshots b after := by
  rcases ended with ⟨run, loop, index, found⟩ | ⟨run, loop, index, stood⟩
  rotate_left
  · obtain ⟨writes', priority, rfl⟩ := stood.stood
    have member := Laws.MultiInstance.found_mem stood.found
    have view := awaiting_instances run index writes'
    have same : Laws.MultiInstance.SnapshotFixed run { run with awaiting := run.awaiting.insert index writes' } :=
      ⟨rfl, by rw [view], rfl, rfl, rfl, fun _ _ filled => view ▸ filled⟩
    refine (Snapshots.setRun (next := { run with awaiting := run.awaiting.insert index writes' }) kept
      (fun earlier inside named => snapshotFixed_trans (kept.fixed earlier inside run member named.symm) same)
      fun apart => view ▸ kept.generated run member apart).same ?_
    rw [(stand_moves run index scope writes' priority state).2.2.2.2]
  obtain ⟨how, done⟩ := found
  obtain ⟨results, counted, left, ended⟩ := done.ends
  have member := Laws.MultiInstance.found_mem done.found
  have coherent := formed.settled.coherent run member
  have filled := recorded_fixed (how := how) results (done.slot coherent)
  have fixed : ∀ earlier ∈ b.slots.multiInstances, earlier.occurrence = (recorded run index how results).occurrence →
      SnapshotFixed earlier (recorded run index how results) := fun earlier inside same =>
    snapshotFixed_trans (kept.fixed earlier inside run member (filled.occurrence.symm.trans same.symm)) filled
  have generated : (∀ earlier ∈ b.slots.multiInstances, earlier.occurrence ≠ (recorded run index how results).occurrence) →
      0 < (recorded run index how results).instances.length := fun apart => by
    rw [filled.count]
    exact kept.generated run member fun earlier inside same => apart earlier inside (same.trans filled.occurrence.symm)
  have countedKept : Snapshots b counted := by
    have leftKept : Snapshots b (Laws.MultiInstance.leftWith ctx.positionLe state scope (recorded run index how results)) :=
      (kept.shrink (Laws.State.leaveScope_left formed stands).slots.bodies).setRun fixed generated
    obtain ⟨facts, left⟩ := left
    rcases left with rfl | ⟨target, counts, rule, -, rfl⟩ <;> rw [Laws.State.recordWrites_eq]
    · exact leftKept.same rfl
    · rw [Laws.State.signal_eq]
      exact leftKept.same rfl
  rcases ended with rfl | ⟨items, priorities, rfl⟩
  · obtain ⟨written, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop (recorded run index how results) counted
    rw [same, Laws.State.signal_eq]
    exact countedKept.same rfl
  · obtain ⟨entering, _, present⟩ := counted_entering (mi ctx.program)
      formed stands done left
    exact generate_snapshots mi (done.recorded_coherent coherent results) entering countedKept (fun earlier inside same => countedKept.fixed earlier inside _
      present same.symm) fun apart => countedKept.generated _ present apart

end Snapshots

/-! ## What the Multi-Instance hooks keep of the continuations

`Continued` (`Kernel.Proofs.MultiInstance.Continued`) through each Multi-Instance hook: it keeps or removes occurrences,
queues no begin but its instances', which continue into a body occurrence that has settled and so was issued, and,
beside it, issues no fewer keys (`grown_alongside`). -/

section Continuations

open Kernel.Laws.State (OccurrenceGrows OccurrenceIssued Queued allSignals allQueuedTokens)
open Kernel.Laws.MultiInstance (recorded)

/-- Generating instances keeps every occurrence but the reservations it stages, which continue into the body's
occurrence (R-01), and queues only begins continuing into it, which has settled. -/
theorem generate_continuedFrame
    (mi : ∀ program, Laws.MultiInstance.MultiInstanceOps program (WellFormed program) Laws.State.Settled)
    {ctx : Ctx} {loop : MultiInstance} {items : Array Value} {priorities : List (Option Int)} {state : State} {base : MultiInstanceRun}
    (coherent : Laws.State.Coherent base)
    (entering : Laws.MultiInstance.Entering (WellFormed ctx.program) Laws.State.Settled base state base.instances [])
    (looped : LoopOf ctx.program base.element loop) :
    ContinuedFrame state (Feature.MultiInstance.generate ctx loop items base priorities state) ∧
      ∀ o ∈ (Feature.MultiInstance.generate ctx loop items base priorities state).occurrences,
        o ∈ state.occurrences ∨ o.continuation = .multiInstance base.occurrence := by
  have issued := entering.2.1.1
  cases staged : ctx.program.stagesInstances base.element
  case true =>
    rw [Laws.MultiInstance.generate_staged_eq ctx loop items base priorities state staged, Laws.MultiInstance.setRun_eq]
    have folded := Laws.MultiInstance.keyedFold_signals ctx loop items base state
    obtain ⟨added, queued⟩ := Laws.MultiInstance.stageRequests_moves base.occurrence
      (Laws.MultiInstance.keyedFold ctx loop items base state).2.2.reverse priorities
      (Laws.MultiInstance.keyedFold ctx loop items base state).1
    have back : ∀ o ∈ (Laws.MultiInstance.keyedFold ctx loop items base state).1.occurrences, o ∈ state.occurrences :=
      fun o present => (Laws.MultiInstance.keyedFold_frame ctx loop items base state).1 ▸ present
    have occurrences : ∀ o ∈ (Feature.MultiInstance.stageRequests base.occurrence
        (Laws.MultiInstance.keyedFold ctx loop items base state).2.2.reverse priorities
        (Laws.MultiInstance.keyedFold ctx loop items base state).1).occurrences,
        o ∈ state.occurrences ∨ o.continuation = .multiInstance base.occurrence :=
      fun o present => (added o present).imp_left (back o)
    refine ⟨⟨fun o present => (occurrences o present).imp_right fun on body same => ?_, fun request inside _ _ =>
      .inl ((Laws.MultiInstance.keyedFold_frame ctx loop items base state).2 request (queued request inside))⟩, occurrences⟩
    rw [on] at same
    cases same
    exact issued
  case false =>
  rw [Laws.MultiInstance.generate_begins ctx loop items base priorities state staged]
  obtain ⟨queued, instances, count, tail⟩ := Laws.MultiInstance.beginInstances_spec (ctx := ctx)
    (loop := loop) (items := items) (mi ctx.program) coherent entering staged looped
  obtain ⟨running, ran, begun⟩ := tail
  obtain ⟨requests, requested, asQueued⟩ := begun.queues
  have fromRequests : ∀ request ∈ requests, ∀ body, request.continuation = .multiInstance body →
      OccurrenceIssued queued body := by
    intro request member body on
    obtain ⟨slots, _, rfl, _⟩ := requested
    obtain ⟨slot, _, rfl⟩ := List.mem_map.mp member
    simp only [Laws.MultiInstance.instanceRequest, Continuation.multiInstance.injEq] at on
    exact on ▸ begun.entering.2.1.1
  rw [ran, Laws.MultiInstance.setRun_eq]
  have kept : ∀ o ∈ queued.occurrences, o ∈ state.occurrences := fun o inside => begun.occurrences ▸ inside
  refine ⟨⟨fun o inside => .inl (kept o inside), fun request inside body on => ?_⟩, fun o inside => .inl (kept o inside)⟩
  rcases inside with signal | token
  · change Signal.begin request ∈ allSignals queued at signal
    rw [allSignals, begun.keyed.1] at signal
    rcases List.mem_append.mp signal with keyed | batch
    · exact .inl (.inl (List.mem_append_left _ keyed))
    rcases asQueued with ⟨signals, _⟩ | ⟨_, _, signals, _⟩ <;> rw [signals] at batch
    · rcases List.mem_append.mp batch with old | new
      · exact .inl (.inl (List.mem_append_right _ old))
      · obtain ⟨made, madeIn, same⟩ := List.mem_map.mp new
        cases same
        exact .inr (fromRequests _ madeIn body on)
    · exact .inl (.inl (List.mem_append_right _ batch))
  · change Token.begin request ∈ allQueuedTokens queued at token
    rw [allQueuedTokens, begun.keyed.2] at token
    rcases List.mem_append.mp token with keyed | batch
    · exact .inl (.inr (List.mem_append_left _ keyed))
    rcases asQueued with ⟨_, tokens⟩ | ⟨_, _, _, tokens⟩ <;> rw [tokens] at batch
    · exact .inl (.inr (List.mem_append_right _ batch))
    · rcases List.mem_append.mp batch with old | new
      · exact .inl (.inr (List.mem_append_right _ old))
      · obtain ⟨made, madeIn, same⟩ := List.mem_map.mp (List.mem_reverse.mp new)
        cases same
        exact .inr (fromRequests _ madeIn body on)

/-- `Hooks.enterBody` keeps `Continued` where it issues no fewer keys: it holds the occurrence, or
enters its body's scope occurrence. -/
theorem enterBody_continued {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State} {result : Option ScopeOccurrenceId} (kept : Continued state)
    (grows : OccurrenceGrows state after)
    (ran : Feature.MultiInstance.enterBody ctx header envelope loop occurrence state = .ok (after, result)) :
    Continued after := by
  rcases Laws.MultiInstance.enterBody_spec ran with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rw [Laws.Hooks.hold_eq, Laws.State.putHeld_eq]
    exact kept.same (fun _ issued => issued) rfl rfl rfl
  · exact kept.same grows (by rw [Laws.State.enterScope_eq]) (by rw [Laws.State.enterScope_eq]; rfl)
      (by rw [Laws.State.enterScope_eq]; rfl)

/-- `Hooks.behaveBody` keeps `Continued` where it issues no fewer keys: it completes an empty body, or enters the
instances of the body its entry entered. -/
theorem behaveBody_continued
    (mi : ∀ program, Laws.MultiInstance.MultiInstanceOps program (WellFormed program) Laws.State.Settled)
    {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence}
    {scope : ScopeOccurrenceId} {begunState entered state after : State} (formed : WellFormed ctx.program state)
    (kept : Continued state) (grows : OccurrenceGrows state after) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (looped : LoopOf ctx.program header.id loop)
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some scope))
    (frame : Laws.Step.BeginFrame entered state)
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop occurrence scope state = .ok after) :
    Continued after := by
  rcases Laws.MultiInstance.behaveBody_spec ran with ⟨writes, rfl⟩ | ⟨locals, strings, rest⟩
  · exact kept.signal _
  obtain ⟨count, items, ⟨-, counters⟩, ⟨facts, priorities, rfl⟩⟩ := rest
  have entered := Proofs.MultiInstance.behaveBody_entering (mi ctx.program) entry formed member begun frame.scopes
    (congrArg (·.multiInstances) frame.slots) locals strings count items facts counters
  have same := Laws.State.bindLocals_same state scope locals
  have bound : Continued ((state.bindLocals scope locals).recordWrites facts) := by
    rw [Laws.State.recordWrites_eq]
    exact kept.same (fun _ issued => by rw [Laws.State.bindLocals_eq]; exact issued) same.occurrences same.signals same.tokens
  exact bound.hooked (fun x issued => grows x (by
      rw [Laws.State.recordWrites_eq, Laws.State.bindLocals_eq] at issued; exact issued))
    (generate_continuedFrame mi (loop := loop) entered.coherent entered.entering looped).1

/-- `Hooks.completeBody` keeps `Continued`: it queues the body's completion. -/
theorem completeBody_continued {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State} (kept : Continued state)
    (ran : Feature.MultiInstance.completeBody ctx header envelope loop occurrence state = .ok after) : Continued after := by
  obtain ⟨run, _, rfl⟩ := Laws.MultiInstance.completeBody_spec ran
  obtain ⟨writes, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop run state
  rw [same]
  exact kept.signal _

/-- `Hooks.instanceCompleted` and `Hooks.instanceEnded` keep `Continued` for an instance in a scope occurrence that
stands, where they issue no fewer keys: they leave its scope occurrence, then complete the body or enter its next
instances. -/
theorem instanceLeft_continued
    (mi : ∀ program, Laws.MultiInstance.MultiInstanceOps program (WellFormed program) Laws.State.Settled)
    {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    (formed : WellFormed ctx.program state) (kept : Continued state) (grows : OccurrenceGrows state after)
    (stands : scope ∈ scopeIds state) (ended : Laws.MultiInstance.InstanceLeft ctx body scope state after) : Continued after := by
  rcases ended with ⟨run, loop, index, found⟩ | ⟨run, loop, index, stood⟩
  rotate_left
  · obtain ⟨writes', priority, rfl⟩ := stood.stood
    obtain ⟨added, -, tokens, -⟩ := stand_moves run index scope writes' priority state
    have signals := stand_signals run index scope writes' priority state
    refine kept.hooked grows ⟨fun o inside => (added o inside).imp id fun on body same => ?_,
      fun request inside _ _ => .inl (inside.imp (signals ▸ ·) (tokens ▸ ·))⟩
    rw [on] at same
    cases same
    exact (formed.settled.bodies run (Laws.MultiInstance.found_mem stood.found)).1
  obtain ⟨how, done⟩ := found
  obtain ⟨results, counted, left, ended⟩ := done.ends
  have leftOf := Laws.State.leaveScope_left (le := ctx.positionLe) formed stands
  have back : (∀ o ∈ (Laws.MultiInstance.leftWith ctx.positionLe state scope (recorded run index how results)).occurrences,
      o ∈ state.occurrences) ∧ ∀ request,
      Queued (Laws.MultiInstance.leftWith ctx.positionLe state scope (recorded run index how results)) request →
        Queued state request := by
    unfold Laws.MultiInstance.leftWith
    rw [Laws.MultiInstance.setRun_eq]
    exact ⟨fun _ inside => leftOf.occurrencesSublist.subset inside, fun _ inside => inside.shrink
      (fun _ held => leftOf.signals ▸ held) fun _ held => leftOf.tokensSublist.subset held⟩
  have countedBack : (∀ o ∈ counted.occurrences, o ∈ state.occurrences) ∧
      ∀ request, Queued counted request → Queued state request := by
    obtain ⟨facts, left⟩ := left
    rcases left with rfl | ⟨target, counts, rule, -, rfl⟩ <;> rw [Laws.State.recordWrites_eq]
    · exact back
    · exact ⟨fun o inside => back.1 o (signal_occurrences _ _ ▸ inside),
        fun request inside => back.2 request (queued_signal inside)⟩
  rcases ended with rfl | ⟨items, priorities, rfl⟩
  · obtain ⟨written, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop (recorded run index how results) counted
    rw [same] at grows ⊢
    exact kept.hooked grows ⟨fun o inside => .inl (countedBack.1 o (signal_occurrences _ _ ▸ inside)), fun request inside _ _ =>
      .inl (countedBack.2 request (queued_signal inside))⟩
  · obtain ⟨entering, _, _⟩ := counted_entering (mi ctx.program) formed stands done left
    obtain ⟨frame, staged⟩ := generate_continuedFrame (loop := loop) (items := items) mi
        (done.recorded_coherent (formed.settled.coherent run (Laws.MultiInstance.found_mem done.found)) results) entering done.looped
    refine kept.hooked grows ⟨fun o inside => (staged o inside).imp (countedBack.1 o) fun on body same => ?_,
      fun request inside body on => (frame.queued request inside body on).imp_left (countedBack.2 request)⟩
    rw [on] at same
    cases same
    exact (formed.settled.bodies run (Laws.MultiInstance.found_mem done.found)).1

end Continuations

/-! ## Multi-Instance's anchors invariant (R-04)

The Multi-Instance operations keep `AnchorsAwait` beside `WellFormed`. Setting a body's record keeps every anchor's slot
where the running-scope index reads it (`MultiInstanceRun.activeIndex`): it replaces only the record held under its key
(`Laws.MultiInstance.MultiInstanceOps.runs`), and opens only slots that waited, none in a scope occurrence another slot
runs in (`Laws.MultiInstance.Opens`). Recording an instance leaves its scope occurrence, with the anchors there, and
erases only its own slot's writes; standing an instance's job keeps the writes its new anchor awaits with. -/

section Anchors

/-- Two runs of one body occurrence are one. -/
theorem runs_unique {s : State} {a b : MultiInstanceRun} (aIn : a ∈ s.slots.multiInstances)
    (bIn : b ∈ s.slots.multiInstances) (same : a.occurrence = b.occurrence) : a = b := by
  rw [Laws.State.multiInstances_eq, Laws.State.mem_multiInstanceList] at aIn bIn
  rw [same, bIn] at aIn
  rw [← Laws.State.run_record a, ← Laws.State.run_record b, ← Option.some.inj aIn, same]

theorem findIdx?_of_map {α : Type} {p : α → Bool} {l₁ l₂ : List α} (same : l₁.map p = l₂.map p) :
    l₁.findIdx? p = l₂.findIdx? p := by
  have first : (l₁.map p).findIdx? id = l₁.findIdx? p := List.findIdx?_map
  have second : (l₂.map p).findIdx? id = l₂.findIdx? p := List.findIdx?_map
  rw [← first, ← second, same]

/-- Two coherent runs whose instances run in `x` at the same items read the same item there. -/
theorem activeIndex_agree {a b : MultiInstanceRun} (ca : Laws.State.Coherent a) (cb : Laws.State.Coherent b)
    (length : a.instances.length = b.instances.length) {x : ScopeOccurrenceId}
    (agree : ∀ j : Nat, a.instances[j]? = some (Iteration.active x) ↔ b.instances[j]? = some (Iteration.active x)) :
    a.activeIndex x = b.activeIndex x := by
  rw [ca.activeIndex_eq, cb.activeIndex_eq]
  refine findIdx?_of_map (List.ext_getElem? fun j => ?_)
  rw [List.getElem?_map, List.getElem?_map]
  cases left : a.instances[j]? with
  | none =>
    rw [List.getElem?_eq_none_iff.mpr (length ▸ List.getElem?_eq_none_iff.mp left)]
  | some first =>
    cases right : b.instances[j]? with
    | none =>
      rw [List.getElem?_eq_none_iff.mpr (length.symm ▸ List.getElem?_eq_none_iff.mp right)] at left
      cases left
    | some second =>
      have iff := agree j
      rw [left, right, Option.some.injEq, Option.some.injEq] at iff
      simp only [Option.map_some, Option.some.injEq]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Laws.State.runningIn?_eq, Laws.State.runningIn?_eq]
      exact iff

/-- Recording the instance at `index`, which runs in `scope`, keeps the item the running-scope index reads in any other
scope occurrence. -/
theorem recorded_activeIndex {run : MultiInstanceRun} {index : Nat} {scope x : ScopeOccurrenceId} {how : Laws.State.InstanceEnd}
    {results : List String} (coherent : Laws.State.Coherent run)
    (coherentAfter : Laws.State.Coherent (Laws.MultiInstance.recorded run index how results))
    (slot : run.instances[index]? = some (.active scope)) (apart : x ≠ scope) :
    (Laws.MultiInstance.recorded run index how results).activeIndex x = run.activeIndex x := by
  have view : (Laws.MultiInstance.recorded run index how results).instances = run.instances.set index how.slot := by
    rw [Laws.MultiInstance.recorded_instances, Laws.State.endedBy_instances_of slot]
  refine activeIndex_agree coherentAfter coherent (by rw [view, List.length_set]) fun j => ?_
  rw [view, List.getElem?_set]
  split
  · rename_i same
    subst same
    rw [slot]
    constructor
    · intro held
      split at held
      · exact absurd (Option.some.inj held) (how.slot_ne_active _)
      · cases held
    · intro held
      cases held
      exact absurd (Eq.refl _) apart
  · exact Iff.rfl

/-- A record that opens `base` reads every running item of `base` where `base` does. -/
theorem opens_activeIndex {s : State} {base next : MultiInstanceRun} {loop : MultiInstance}
    (opens : Laws.MultiInstance.Opens s base next loop) (coherentBase : Laws.State.Coherent base)
    (coherentNext : Laws.State.Coherent next) {x : ScopeOccurrenceId} {i : Nat} (indexed : base.activeIndex x = some i) :
    next.activeIndex x = some i := by
  have running := coherentBase.slot_of indexed
  have unopened : i ∉ Feature.MultiInstance.opening loop.mode base := fun opened => by
    have waits := opens.waits i opened
    rw [running] at waits
    cases waits
  have nextRunning := (opens.unopened i unopened).trans running
  refine (activeIndex_agree coherentNext coherentBase opens.length fun j => ?_).trans indexed
  by_cases opened : j ∈ Feature.MultiInstance.opening loop.mode base
  · constructor
    · intro held
      exact absurd ((opens.apart j i x opened held nextRunning) ▸ opened) unopened
    · intro held
      rw [opens.waits j opened] at held
      cases held
  · rw [opens.unopened j opened]

/-- The Multi-Instance operations keep `AnchorsAwait` beside `WellFormed`. -/
theorem anchorsAwait_ops {program : Program}
    (ops : Laws.MultiInstance.BodyOps program (WellFormed program) Laws.State.Settled) :
    Laws.MultiInstance.BodyOps program (fun s => WellFormed program s ∧ AnchorsAwait s) Laws.State.Settled where
  bodies s run holds member := ops.bodies s run holds.1 member
  placed s run holds member := ops.placed s run holds.1 member
  coherent s run holds member := ops.coherent s run holds.1 member
  complete s id leave writes rule holds settled unnamed :=
    ⟨ops.complete s id leave writes rule holds.1 settled unnamed,
      holds.2.same (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq])⟩
  stage s element scope body dueMs priority holds stands unslotted settled looping anchored :=
    have staged := ops.stage s element scope body dueMs priority holds.1 stands unslotted settled looping
      (anchored.mono fun _ => And.left)
    ⟨⟨staged.1, (anchorsAwait_frame program).openInstanceJob holds.1 dueMs priority element scope body
      (holds.2.reserve element scope fun job => absurd job Laws.State.element_ne_job)⟩, staged.2⟩
  standAfter s run index scope writes priority holds member indexed standing anchored := by
    have stood := ops.standAfter s run index scope writes priority holds.1 member indexed standing
      (anchored.mono fun _ => And.left)
    have activeSame : ({ run with awaiting := run.awaiting.insert index writes } : MultiInstanceRun).activeIndex =
        run.activeIndex := funext fun _ => by rw [Laws.State.activeIndex_def, Laws.State.activeIndex_def]
    have set : AnchorsAwait (Feature.MultiInstance.setRun s { run with awaiting := run.awaiting.insert index writes }) :=
      fun o present job body into => by
        rw [Laws.MultiInstance.setRun_eq] at present
        obtain ⟨other, otherIn, owns, rest⟩ := holds.2 o present job body into
        obtain ⟨i, otherIndexed, awaited⟩ := rest
        by_cases same : other.occurrence = run.occurrence
        · have named := runs_unique otherIn member same
          subst other
          refine ⟨_, setRun_mem _ _, owns, i, by rw [activeSame]; exact otherIndexed, ?_⟩
          rw [Std.ExtTreeMap.getElem?_insert]
          split
          · rfl
          · exact awaited
        · exact ⟨other, setRun_keeps otherIn same, owns, i, otherIndexed, awaited⟩
    refine ⟨⟨stood.1, set⟩, ⟨stood.2.1, ?_⟩, stood.2.2⟩
    rw [Laws.MultiInstance.stand_eq]
    exact (anchorsAwait_frame program).openInstanceAfterJob stood.1 _ _ _ _ _ (set.reserve _ _ fun _ body into => by
      cases into
      exact ⟨_, setRun_mem _ _, Eq.refl _, index, by rw [activeSame]; exact indexed,
        by simp only [Std.ExtTreeMap.getElem?_insert_self, Option.isSome_some]⟩)
  begun s occurrence holds member begun := ops.begun s occurrence holds.1 member begun
  housed s occurrence holds member := ops.housed s occurrence holds.1 member
  keys s occurrence holds member := ops.keys s occurrence holds.1 member
  linked s run holds member := ops.linked s run holds.1 member
  issued s holds := ops.issued s holds.1
  keyed s holds := ops.keyed s holds.1
  slotScopesIssued s holds := ops.slotScopesIssued s holds.1
  recordWrites s facts holds :=
    have recorded := ops.recordWrites s facts holds.1
    ⟨⟨recorded.1, (anchorsAwait_frame program).recordWrites facts holds.2⟩, recorded.2⟩
  hold s held holds member begun := ⟨ops.hold s held holds.1 member begun, (anchorsAwait_frame program).hold holds.1 holds.2 member begun⟩
  enterBody s occurrence holds member begun unowned := ⟨ops.enterBody s occurrence holds.1 member begun unowned,
    (anchorsAwait_frame program).enterScope s _ _ _ _ holds.1 (holds.1.owned.occurrenceScopes _ member) (.occurrence member)
      (.inl ⟨occurrence, member, rfl, begun, rfl, rfl, unowned⟩) nofun holds.2⟩
  enter s element parent locals holds stands source anchored :=
    have entered := ops.enter s element parent locals holds.1 stands source (anchored.mono fun _ => And.left)
    ⟨⟨entered.1, (anchorsAwait_frame program).enterScope s element parent locals none holds.1 stands anchored source nofun holds.2⟩,
      entered.2⟩
  bind s scope locals holds stands counters :=
    have bound := ops.bind s scope locals holds.1 stands counters
    ⟨⟨bound.1, holds.2.same (by rw [Laws.State.bindLocals_eq]) (by rw [Laws.State.bindLocals_eq])⟩, bound.2⟩
  begin s request holds bare light stands continued unheld looped anchored :=
    have begun := ops.begin s request holds.1 bare light stands continued unheld looped (anchored.mono fun _ => And.left)
    ⟨⟨begun.1, holds.2.same (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq])⟩, begun.2⟩
  defer s requests holds schedule bare anchored :=
    have deferred := ops.defer s requests holds.1 schedule bare fun request member => (anchored request member).mono fun _ => And.left
    ⟨⟨deferred.1, holds.2.same (by rw [Laws.State.deferBegins_eq]) (by rw [Laws.State.deferBegins_eq])⟩, deferred.2⟩
  record le s run index scope how results holds member slot stands fits := by
    have left := ops.record le s run index scope how results holds.1 member slot stands fits
    refine ⟨⟨left.1, fun o present job body into => ?_⟩, left.2⟩
    have leaving : o ∈ (s.leaveScope le scope).occurrences := by
      unfold Laws.MultiInstance.leftWith at present
      rw [Laws.MultiInstance.setRun_eq] at present
      exact present
    have stays := ((Laws.State.leaveScope_left (le := le) holds.1 stands).occurrences o).mp leaving
    obtain ⟨other, otherIn, owns, rest⟩ :=
      (holds.2 o stays.1 job body into).left holds.1 stands (holds.1.owned.occurrenceScopes o stays.1) stays.2
    obtain ⟨i, otherIndexed, awaited⟩ := rest
    have otherHeld : other ∈ s.slots.multiInstances := by
      rw [(Laws.State.leaveScope_slots s scope).2.1, (Laws.State.clearInside_cleared (le := le) holds.1 stands []).bodies]
        at otherIn
      exact (List.mem_filter.mp otherIn).1
    by_cases same : other.occurrence = run.occurrence
    · have named := runs_unique otherHeld member same
      subst other
      have apart : o.scope ≠ scope := fun named => stays.2 (named ▸ .refl _)
      have coherent := ops.coherent s _ holds.1 member
      have coherentAfter := left.1.settled.coherent (Laws.MultiInstance.recorded run index how results) (setRun_mem _ _)
      refine ⟨Laws.MultiInstance.recorded run index how results, setRun_mem _ _, owns, i,
        (recorded_activeIndex coherent coherentAfter slot apart).trans otherIndexed, ?_⟩
      have differs : index ≠ i := fun named => by
        have running := coherent.slot_of otherIndexed
        rw [← named, slot] at running
        exact apart (Iteration.active.inj (Option.some.inj running)).symm
      show ((Laws.State.endedBy run index how).awaiting[i]?).isSome
      rw [Laws.State.endedBy_def]
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›) differs
      · exact awaited
    · exact ⟨other, setRun_keeps otherIn same, owns, i, otherIndexed, awaited⟩
  runs s base next loop holds settled placed coherent opens anchored linked parented stored := by
    have ran := ops.runs s base next loop holds.1 settled placed coherent opens (anchored.mono fun _ => And.left) linked
      parented stored
    refine ⟨⟨ran.1, fun o present job body into => ?_⟩, ran.2⟩
    rw [Laws.MultiInstance.setRun_eq] at present
    obtain ⟨other, otherIn, owns, rest⟩ := holds.2 o present job body into
    obtain ⟨i, otherIndexed, awaited⟩ := rest
    by_cases same : other.occurrence = next.occurrence
    · have named := stored other otherIn same
      subst other
      refine ⟨next, setRun_mem _ _, same ▸ owns, i,
        opens_activeIndex opens (ops.coherent s _ holds.1 otherIn) coherent otherIndexed, ?_⟩
      rw [opens.kept]
      exact awaited
    · exact ⟨other, setRun_keeps otherIn same, owns, i, otherIndexed, awaited⟩
  write s scope writes rule holds offered :=
    have written := ops.write s scope writes rule holds.1 offered
    ⟨⟨written.1, holds.2.same (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq])⟩, written.2⟩

end Anchors

end Kernel.Proofs.MultiInstance
