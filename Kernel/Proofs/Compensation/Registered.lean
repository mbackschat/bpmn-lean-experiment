module

public import Kernel.Laws.Registry
public import Kernel.Proofs.Step
public import Kernel.Proofs.Compensation.Hooks
public import Kernel.Proofs.Compensation.Roots
public import Kernel.Proofs.Compensation.Raise
public import Kernel.Proofs.Compensation.Readied

/-! # Proofs: the Compensation and Transaction lane under the registered hooks

The compensation hooks keep `WellFormed` with the lane relation `Formed` beside it (`compensationKeeps_formed`), each
hook's result proved from what `Laws.Compensation` says it does and from the operations' fuel induction
(`completed_formed` to `dropWithin_formed`, `Kernel.Proofs.Compensation.Hooks`), so the registered hooks keep both through every
committed input, at a start and in a population run (`RegisteredFormed`, `registered_commits`). A trigger takes out
once (`registered_takesOutOnce`) and handlers start in order (`registered_handlersInOrder`), and both apply to every
compensation `Step` performs, each a `FreshCall` (`registered_dequeued`). The registered hooks register a raise
(`raiseRegistered`), so Cancel propagation and handler failure hold of them (`registered_cancelCompensatesFirst`,
`registered_handlerFailure`). A compensation finds the runs it goes on with (`runs_held`, `hooks_find_runs`), and the compensation hooks keep
the queued readiness work fitting beside the lane relation (`compensationKeeps_fitted`). This is
the lane's one module that imports the registry's Laws module, since it composes the registered hooks, and so stays in
every feature's rebuild cone (guard 15). Nothing executable imports this module.
-/

-- guard-exception(10): `runs_held` and its hook lemmas compose `Laws.Compensation` with the hooks of
-- `Proofs.Compensation.Hooks`, which import `Laws.Propagation`; as their own module (2026-12-18) they fell outside
-- Propagation's rebuild cone and gave `Laws.Compensation` a sixth direct importer (guard 15). The fitting of the queued
-- readiness work (`section Fitting`) stays here for the same reason: as `Proofs.Compensation.Fitting` (2026-12-18) it
-- needed `Laws.Compensation` or `Laws.Registry` as a sixth direct importer to sit in the features' cones.

@[expose] public section

namespace Kernel.Proofs.Compensation

open Kernel
open Kernel.Laws.State (WellFormed scopeIds Counted Untriggered)
open Kernel.Laws.Compensation (Advances BeginsEach ClaimsApart FirstOf Holds Keyed Ready TakesOut claimed)
open Kernel.Proofs.Cancellation (featureOps_frame multiInstanceOps_alongside)
open Kernel.Proofs.Frame (phases_alongside)

section Held

/-! ## A compensation finds the runs it goes on with

`Compensation.advance` fails with `compensation-run-missing` at two places: where the run it is given the key of is
gone, and where a group's nested run ends and no run holds the group's context. `runs_held` shows by a fuel induction
beside `runs_form` that neither arises where the groups' contexts are held (`GroupsHeld`) and no retained or pending
group is empty (`RecordsFilled`), and that what the operations leave holds them again. Between a handler's begin and the
advance that stores its context no run holds it: the induction carries those contexts as `HeldBut`'s, and a nested run
in one of them never ends there, since its group is not empty.
-/

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed scopeIds HoldersIndexed)
open Kernel.Laws.Compensation (Keyed Holds FirstOf BeginsEach Filled Missing)

/-! ## What the operations carry -/

/-- What the runs' operations carry beside `Tame`: no empty group, the running-context index coherent, by which a search
for a context's run finds one (`Laws.State.held_any`), and, `given` what its first state must satisfy for it, the groups'
contexts held but those in `opening`. The lane relation has no empty group at every state a hook starts from, the held
contexts only where the queue says so (`GroupsHeld`), so the two are told apart. -/
structure Carried (given : Prop) (opening : List ScopeOccurrenceId) (s : State) : Prop where
  held : given → HeldBut opening s
  filled : RecordsFilled s
  indexed : HoldersIndexed s.slots.compensation

theorem Carried.same {given : Prop} {opening : List ScopeOccurrenceId} {s t : State} (carried : Carried given opening s)
    (slot : t.slots.compensation = s.slots.compensation) : Carried given opening t := by
  obtain ⟨held, fills, indexed⟩ := carried
  unfold RecordsFilled at fills
  exact ⟨fun holds => (held holds).same (by rw [slot]), by unfold RecordsFilled; rw [slot]; exact fills, slot ▸ indexed⟩

theorem Carried.mono {given : Prop} {opening wider : List ScopeOccurrenceId} {s : State} (carried : Carried given opening s)
    (sub : ∀ x ∈ opening, x ∈ wider) : Carried given wider s :=
  ⟨fun holds run inside grouped => (carried.held holds run inside grouped).imp (sub _) id, carried.filled, carried.indexed⟩

/-- Two runs of one key are one run: the runs are a map under their keys. -/
theorem run_unique {compensation : Compensations} {run other : CompensationRun} (member : run ∈ compensation.runs)
    (inside : other ∈ compensation.runs) (same : run.key = other.key) : run = other := by
  have first := Laws.State.mem_runList.mp member
  have second := Laws.State.mem_runList.mp inside
  rw [same, second, Option.some.injEq] at first
  rw [← Laws.State.toRun_toRecord run, ← Laws.State.toRun_toRecord other, first, same]

/-- A run stored under its key keeps the contexts held when it runs what the run it replaces ran, its own context is held
where it is a group's, and it holds those that leave `opening`. -/
theorem Carried.put {given : Prop} {opening after : List ScopeOccurrenceId} {s : State} (carried : Carried given opening s)
    (next : CompensationRun) (reporting : List ScopeOccurrenceId)
    (covers : ∀ old ∈ s.slots.compensation.runs, old.key = next.key → ∀ context ∈ old.running.keys, context ∈ next.running.keys)
    (own : given → endsGroup next.onEnd = true →
      next.scope ∈ opening ∨ next.scope ∈ after ∨ ∃ owner ∈ s.slots.compensation.runs, next.scope ∈ owner.running.keys)
    (taken : ∀ x ∈ opening, x ∈ after ∨ x ∈ next.running.keys) (pending : ∀ record ∈ next.pending.values, Filled record) :
    Carried given after (stored s (s.slots.compensation.putRun next) reporting) := by
  have moved : ∀ context, (context ∈ opening ∨ ∃ owner ∈ s.slots.compensation.runs, context ∈ owner.running.keys) →
      context ∈ after ∨ ∃ owner ∈ (stored s (s.slots.compensation.putRun next) reporting).slots.compensation.runs,
        context ∈ owner.running.keys := by
    rw [stored_putRun_runs]
    rintro context (opened | ⟨owner, inside, running⟩)
    · exact (taken context opened).imp id fun holds => ⟨next, Laws.State.mem_put_new _ _, holds⟩
    · by_cases same : owner.key = next.key
      · exact .inr ⟨next, Laws.State.mem_put_new _ _, covers owner inside same context running⟩
      · exact .inr ⟨owner, Laws.State.mem_put_old inside same, running⟩
  refine ⟨fun holds run inside grouped => ?_, ⟨fun record member => ?_, fun run inside => ?_⟩,
    Laws.State.putRun_indexed carried.indexed next⟩
  · rw [stored_putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | rfl
    · exact moved _ (carried.held holds run old grouped)
    · rcases own holds grouped with opened | stays | owned
      · exact moved _ (.inl opened)
      · exact .inl stays
      · exact moved _ (.inr owned)
  · rw [stored_putRun_retained] at member
    exact carried.filled.1 record member
  · rw [stored_putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | rfl
    · exact carried.filled.2 run old
    · exact pending

/-- A catcher's drop of the runs it interrupts (`Compensation.dropWithin`) keeps every group's context held. -/
theorem GroupsHeld.dropWithin {ctx : Ctx} {s : State} (held : GroupsHeld s) (children : RunsHoldChildren s)
    (standing : GroupsStanding s) (keyed : Laws.State.ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) :
    GroupsHeld (Feature.Compensation.dropWithin ctx scope s) :=
  held.removed (scope := scope) children standing keyed fun run => by
    rw [Laws.Compensation.dropWithin_spec, dropRuns_stored, Laws.State.dropScopes_eq]
    show run ∈ runList (s.slots.compensation.runMap.filter fun key _ => !(s.inside scope).contains key.scope) ↔ _
    rw [Laws.State.mem_filter_scope (p := fun x => !(s.inside scope).contains x)]
    simp [Laws.State.runs_eq]

theorem Carried.left {given : Prop} {s : State} (carried : Carried given [] s) (tame : Tame s) (context : ScopeOccurrenceId) :
    Carried given [] (s.leaveScope le context) :=
  ⟨fun holds => GroupsHeld.leaveScope le (carried.held holds) tame.runningIn tame.groupsStanding tame.scopesKeyed context,
    ⟨fun record member => carried.filled.1 record (subValues (left_retained s context) member),
      fun run inside => carried.filled.2 run ((left_runs s context).subset inside)⟩,
    Laws.State.leaveScope_indexed carried.indexed context⟩

/-- No group's nested run runs in a context once it is left: such a run stands in its own. -/
theorem left_ungrouped {s : State} (tame : Tame s) (context : ScopeOccurrenceId) :
    ∀ run ∈ (s.leaveScope le context).slots.compensation.runs, run.scope ≠ context := fun run inside same => by
  rw [(Laws.State.leaveScope_compensation (le := le) tame.scopesKeyed context).1, List.mem_filter] at inside
  simp [Laws.State.mem_subtree, same] at inside

/-- Taking a context off the run that holds it keeps the groups' contexts held where no group's nested run runs in it. -/
theorem Carried.unhold {given : Prop} {s : State} (carried : Carried given [] s) (owner : CompensationRun) (context : ScopeOccurrenceId)
    (ungrouped : given → ∀ run ∈ s.slots.compensation.runs, endsGroup run.onEnd = true → run.scope ≠ context) :
    Carried given [] (s.unholdRun owner.key context) := by
  have trims := unhold_trims owner context
  have indexed := Laws.State.unholdContext_indexed carried.indexed owner.key context
  have shape := unhold_mapped s owner context
  rw [unholdRun_stored]
  refine ⟨?_, ?_, indexed⟩ <;> rw [shape]
  · intro holds run inside grouped
    rw [mapped_runs s trims] at inside ⊢
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp inside
    rw [trims.sameEnd] at grouped
    rcases carried.held holds source member grouped with opened | ⟨holder, holderIn, running⟩
    · cases opened
    refine .inr ⟨_, List.mem_map_of_mem holderIn, ?_⟩
    rw [trims.sameScope]
    split
    · rw [Std.ExtTreeMap.mem_keys] at running ⊢
      exact Std.ExtTreeMap.mem_erase.mpr ⟨fun same => ungrouped holds source member grouped
        (Std.LawfulEqOrd.eq_of_compare same).symm, running⟩
    · exact running
  · refine ⟨carried.filled.1, fun run inside => ?_⟩
    rw [mapped_runs s trims] at inside
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp inside
    rw [trims.samePending]
    exact carried.filled.2 source member

/-- A run that holds no context, erased, leaves the groups' contexts held. -/
theorem Carried.erase {given : Prop} {opening : List ScopeOccurrenceId} {s : State} (carried : Carried given opening s)
    {run : CompensationRun} (member : run ∈ s.slots.compensation.runs) (idle : run.running = ∅) :
    Carried given opening (s.eraseRun run.key) := by
  have runs : ∀ other, other ∈ (s.eraseRun run.key).slots.compensation.runs ↔
      other ∈ s.slots.compensation.runs ∧ other.key ≠ run.key := fun other => by
    rw [eraseRun_stored, Laws.State.removeRun_def]
    exact Laws.State.mem_runList_erase
  have indexed := Laws.State.removeRun_indexed carried.indexed run.key
  refine ⟨fun holds other inside grouped => ?_, ⟨fun record held => ?_, fun other inside => carried.filled.2 other ((runs other).mp inside).1⟩, ?_⟩
  · refine (carried.held holds other ((runs other).mp inside).1 grouped).imp id ?_
    rintro ⟨owner, ownerIn, running⟩
    refine ⟨owner, (runs owner).mpr ⟨ownerIn, fun same => ?_⟩, running⟩
    rw [run_unique ownerIn member same, idle] at running
    simp at running
  · rw [eraseRun_stored, Laws.State.removeRun_def] at held
    exact carried.filled.1 record held
  · rw [eraseRun_stored]
    exact indexed

/-! ## The fuel induction -/

/-- What `Compensation.advance` carries at `fuel`, and that it finds its run: where contexts are opening, only for a run
with a record pending, which does not end. -/
def AdvanceHeld (given : Prop) (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ scope trigger opening s, Tame s → RunsReadied precedes s → scope ∈ scopeIds s → AdvanceFree s scope trigger →
    (s.slots.compensation.runMap[({ scope, trigger } : RunKey)]?).isSome → Carried given opening s →
    (opening = [] ∨ ∀ run ∈ s.slots.compensation.runs, Keyed scope trigger run → run.pending ≠ ∅) →
    (∀ t, Feature.Compensation.advance ctx scope trigger s fuel = .ok t → Carried given opening t) ∧
      (given → ¬ Missing (Feature.Compensation.advance ctx scope trigger s fuel))

/-- What `Compensation.release` carries at `fuel`, and that it finds every run it goes on with. -/
def ReleaseHeld (given : Prop) (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ context owner s, Tame s → RunsReadied precedes s → context ∈ scopeIds s → FreeRuns s →
    s.slots.compensation.holder? context = some owner → Carried given [] s →
    (∀ t, Feature.Compensation.release ctx context owner s fuel = .ok t → Carried given [] t) ∧
      (given → ¬ Missing (Feature.Compensation.release ctx context owner s fuel))

/-- What `Compensation.beginHandler` carries at `fuel`, its context opening, and that it finds its group's run. -/
def BeginHeld (given : Prop) (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ trigger scope opening s record, Tame s → RunsReadied precedes s → scope ∈ scopeIds s →
    (∃ run ∈ s.slots.compensation.runs, run.trigger = trigger) → Free s [record] → Filled record → Carried given opening s →
    (∀ t context, Feature.Compensation.beginHandler ctx trigger scope s record fuel = .ok (t, context) →
      Carried given (context :: opening) t) ∧
      (given → ¬ Missing (Feature.Compensation.beginHandler ctx trigger scope s record fuel))

/-- The nested run `Compensation.beginHandler` starts in `context` for the group `record`. -/
def nestedRun (ctx : Ctx) (trigger : OccurrenceName) (record : Compensable) (context : ScopeOccurrenceId) : CompensationRun :=
  { trigger, scope := context,
    pending := Feature.Compensation.recordsOf ((Feature.Compensation.begunChildren record context).mergeSort
      (Feature.Compensation.retainedBefore ctx)),
    leave := none, onEnd := .group,
    joins := Feature.Compensation.joinsOf ctx ((Feature.Compensation.begunChildren record context).mergeSort
      (Feature.Compensation.retainedBefore ctx)) }

/-- What the advance of a group's nested run starts from, the run stored in a context entered afresh below `scope`
(`Compensation.beginHandler`): `AdvanceKept`'s premises, its context opening, the run of its key waiting with a record
pending, so it ends in no advance that begins it, and no other run in its context. -/
theorem nested_opened {given : Prop} {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {trigger : OccurrenceName}
    {scope : ScopeOccurrenceId} {opening : List ScopeOccurrenceId} {s : State} {record : Compensable}
    {pair : State × ScopeOccurrenceId} (tame : Tame s) (readied : RunsReadied precedes s) (stands : scope ∈ scopeIds s)
    (free : Free s [record]) (filled : Filled record) (group : record.handler = none) (carried : Carried given opening s)
    (entered : s.enterScope record.subject scope record.snapshot.toList none = pair) :
    Tame (withRun pair.1 (nestedRun ctx trigger record pair.2)) ∧
      RunsReadied precedes (withRun pair.1 (nestedRun ctx trigger record pair.2)) ∧
      pair.2 ∈ scopeIds (withRun pair.1 (nestedRun ctx trigger record pair.2)) ∧
      AdvanceFree (withRun pair.1 (nestedRun ctx trigger record pair.2)) pair.2 trigger ∧
      Carried given (pair.2 :: opening) (withRun pair.1 (nestedRun ctx trigger record pair.2)) ∧
      (∀ run ∈ (withRun pair.1 (nestedRun ctx trigger record pair.2)).slots.compensation.runs, Keyed pair.2 trigger run →
        run.pending ≠ ∅) ∧
      ∀ other ∈ pair.1.slots.compensation.runs, other.scope ≠ pair.2 := by
  obtain ⟨-, slots, -⟩ := entered_eq s record.subject scope record.snapshot.toList
  obtain ⟨unissued, -, -⟩ := entered_fresh tame record.subject stands record.snapshot.toList
  rw [entered] at slots unissued
  have keys : ∀ other ∈ pair.1.slots.compensation.runs, other.scope ≠ pair.2 := fun other inside same => by
    rw [slots] at inside
    exact unissued (same ▸ tame.runsIssued other inside)
  have listed : ∀ child, child ∈ (nestedRun ctx trigger record pair.2).pending.values →
      child ∈ Feature.Compensation.begunChildren record pair.2 := fun child inside =>
    List.mem_mergeSort.mp ((recordsOf_fewer _).subset inside)
  have waiting : (nestedRun ctx trigger record pair.2).pending ≠ ∅ := fun none => by
    obtain ⟨child, inside⟩ := List.exists_mem_of_ne_nil _ (Laws.Compensation.begunChildren_ne_nil pair.2 filled group)
    have key := Laws.Compensation.mem_recordsOf_keys.mpr
      ⟨child, (List.mem_mergeSort (le := Feature.Compensation.retainedBefore ctx)).mpr inside, rfl⟩
    unfold nestedRun at none
    dsimp only at none
    rw [none] at key
    simp at key
  have opened := grouped_advances (element := record.subject) (locals := record.snapshot.toList)
    (run := nestedRun ctx trigger record pair.2) tame readied stands free (by rw [entered]; rfl) rfl rfl
    (by unfold nestedRun; dsimp only; rw [Laws.Compensation.recordsOf_eq]; exact Laws.State.Keyed.keyedOn_ofList _)
    (by unfold nestedRun; dsimp only
        exact (recordsOf_fewer _).trans (Laws.State.Fewer.of_perm (List.mergeSort_perm _ _)))
  rw [entered] at opened
  have opening' : Carried given (pair.2 :: opening) (withRun pair.1 (nestedRun ctx trigger record pair.2)) :=
    (carried.same (t := pair.1) (by rw [slots])).put _ _
      (fun old inside same => absurd (Laws.State.key_eq_iff.mp same).1 (keys old inside))
      (fun _ _ => .inr (.inl List.mem_cons_self)) (fun x inside => .inl (List.mem_cons_of_mem _ inside))
      fun child inside => Laws.Compensation.begunChildren_filled pair.2 filled
        (by rw [← childrenCompletions_one]; exact free.1) child (listed child inside)
  refine ⟨opened.1, opened.2.1, opened.2.2.1, opened.2.2.2.1, opening', fun run inside keyed => ?_, keys⟩
  simp only [withRun, stored, Laws.State.putRun_runs] at inside
  rcases Laws.State.mem_put_or inside with old | rfl
  · exact absurd keyed.1 (keys run old)
  · exact waiting

/-- `Compensation.beginHandler` carries what `BeginHeld` says, given what the advance of a group's nested run does. -/
theorem begin_held {given : Prop} {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (advances : AdvanceHeld given precedes ctx less) : BeginHeld given precedes ctx (less + 1) := by
  intro trigger scope opening s record tame readied stands source free filled carried
  have nested : record.handler = none →
      (∀ t, Feature.Compensation.advance ctx (s.enterScope record.subject scope record.snapshot.toList none).2 trigger
          ((s.enterScope record.subject scope record.snapshot.toList none).1.storeRun (nestedRun ctx trigger record
            (s.enterScope record.subject scope record.snapshot.toList none).2)) less = .ok t →
          Carried given ((s.enterScope record.subject scope record.snapshot.toList none).2 :: opening) t) ∧
        (given → ¬ Missing (Feature.Compensation.advance ctx (s.enterScope record.subject scope record.snapshot.toList none).2 trigger
          ((s.enterScope record.subject scope record.snapshot.toList none).1.storeRun (nestedRun ctx trigger record
            (s.enterScope record.subject scope record.snapshot.toList none).2)) less)) := fun group => by
    generalize entered : s.enterScope record.subject scope record.snapshot.toList none = pair at *
    obtain ⟨tame', readied', stands', ⟨free', opening', waits, -⟩⟩ :=
      nested_opened (ctx := ctx) (trigger := trigger) tame readied stands free filled group carried entered
    rw [storeRun_stored]
    refine advances _ _ _ _ tame' readied' stands' free' ?_ opening' (.inr waits)
    have found := storeRun_found pair.1 (nestedRun ctx trigger record pair.2)
    rw [storeRun_stored, Laws.State.key_mk] at found
    exact Option.isSome_iff_exists.mpr ⟨_, found⟩
  refine ⟨fun t context ran => ?_, fun holds failed => ?_⟩
  · obtain ⟨less', entered, began, ⟨facts, same, rfl, begun⟩⟩ := Laws.Compensation.beginHandler_spec ran
    obtain rfl : less' = less := (Nat.succ.inj same).symm
    refine Carried.same (s := began) ?_ (by rw [Laws.State.recordWrites_eq])
    rcases begun with ⟨group, entering, advanced⟩ | ⟨handler, element, _, ⟨_, rest⟩⟩
    · have held := (nested group).1 began
      rw [entering] at held
      exact held advanced
    · obtain ⟨_, _, entering, rfl⟩ := rest
      obtain ⟨-, slots, -⟩ := entered_eq s handler scope record.snapshot.toList
      rw [entering] at slots
      have children := Laws.Compensation.begunChildren_filled context filled
        (by rw [← childrenCompletions_one]; exact free.1)
      have retained : Carried given (context :: opening) (entered.retain [] (Feature.Compensation.begunChildren record context)) := by
        have before := (carried.same (t := entered) (by rw [slots])).mono (wider := context :: opening)
          fun x inside => List.mem_cons_of_mem _ inside
        rw [retain_stored]
        refine ⟨before.held, ⟨fun other inside => ?_, before.filled.2⟩, before.indexed⟩
        simp only [stored, Laws.State.without_nil] at inside
        rcases Laws.Compensation.mem_adding inside with old | new
        · exact before.filled.1 other old
        · exact children other new
      split
      · exact retained.same (by rw [(Laws.State.openHandlerJob_shape _ _ _ _ _).2])
      · exact retained.same (by rw [Laws.State.signal_eq])
  · obtain ⟨less', entered, context, ⟨same, group, entering, missing⟩⟩ := Laws.Compensation.beginHandler_missing failed
    obtain rfl : less' = less := (Nat.succ.inj same).symm
    have found := (nested group).2 holds
    rw [entering] at found
    exact found missing

/-- Beginning the handlers of `started` one after another carries what each begin does, their contexts opening. -/
theorem chain_held {given : Prop} {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (keeps : BeginKept precedes ctx less) (begins : BeginHeld given precedes ctx less) {trigger : OccurrenceName}
    {scope : ScopeOccurrenceId} {s t : State} {started : List (ScopeOccurrenceId × Compensable)}
    (chain : BeginsEach (fun current record => Feature.Compensation.beginHandler ctx trigger scope current record less)
      s started t) (tame : Tame s) (readied : RunsReadied precedes s) (stands : scope ∈ scopeIds s)
    (source : ∃ run ∈ s.slots.compensation.runs, run.trigger = trigger) (free : Free s (started.map (·.2)))
    (filled : ∀ record ∈ started.map (·.2), Filled record) {opening : List ScopeOccurrenceId}
    (carried : Carried given opening s) : Carried given (started.map (·.1) ++ opening) t := by
  induction chain generalizing opening with
  | nil => exact carried
  | cons began _ ih =>
    obtain ⟨freeHead, freeRest, apartRest⟩ := Free.cons free
    have first := keeps _ _ _ _ _ _ tame readied stands source freeHead began
    have head := (begins _ _ _ _ _ tame readied stands source freeHead (filled _ (by simp)) carried).1 _ _ began
    obtain ⟨run, member, named⟩ := source
    refine (ih first.tame (readied.of_runs first.runs) (by
      obtain ⟨entry, inside, same⟩ := List.mem_map.mp stands
      exact List.mem_map.mpr ⟨entry, first.scopesKept entry inside, same⟩) ⟨run, first.kept run member, named⟩
      ⟨freeRest.1, fun other inside held => by
        rcases first.grown other inside with old | new
        · exact freeRest.2 other old held
        · exact apartRest _ new held⟩
      (fun record inside => filled record (List.mem_cons_of_mem _ inside)) head).mono fun x inside => ?_
    simp only [List.map_cons, List.mem_append, List.mem_cons] at inside ⊢
    rcases inside with later | rfl | old
    · exact .inl (.inr later)
    · exact .inl (.inl rfl)
    · exact .inr old

/-- `Compensation.advance` carries what `AdvanceHeld` says, given what the begins and releases it runs do. -/
theorem advance_held {given : Prop} {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (keeps : BeginKept precedes ctx less) (begins : BeginHeld given precedes ctx less)
    (releases : ReleaseHeld given precedes ctx less) : AdvanceHeld given precedes ctx (less + 1) := by
  intro scope trigger opening s tame readied stands free present carried pending
  -- A group's nested run that ended stood in a context some run holds, which the end leaves held.
  have group : ∀ run, FirstOf (Keyed scope trigger) s.slots.compensation.runs run → run.pending = ∅ → run.running = ∅ →
      ∀ ended, ended = run.leave.elim (s.eraseRun { scope, trigger })
        (fun occurrence => (s.eraseRun { scope, trigger }).signal (.cancel occurrence)) →
      opening = [] ∧ Carried given [] ended ∧
        (given → run.onEnd = .group → ∃ owner, ended.slots.compensation.holder? scope = some owner) ∧
        ∀ owner, ended.slots.compensation.holder? scope = some owner →
          (∀ t, Feature.Compensation.release ctx scope owner ended less = .ok t → Carried given [] t) ∧
            (given → ¬ Missing (Feature.Compensation.release ctx scope owner ended less)) := by
    intro run first empty idle ended shape
    have key : run.key = { scope, trigger } := by rw [Laws.State.key_mk, first.1.1, first.1.2]
    have closed : opening = [] := pending.resolve_right fun waits => waits run first.mem first.1 empty
    subst closed
    have erased := carried.erase first.mem idle
    rw [key] at erased
    have quieted : Quieted (s.eraseRun { scope, trigger }) ended := by
      rw [shape]
      cases run.leave with
      | none => exact .inl rfl
      | some occurrence => exact .inr ⟨_, Laws.Step.untriggered_cancel occurrence, rfl⟩
    have kept := erased.same (t := ended) (by rw [quieted.slots])
    refine ⟨rfl, kept, ?_⟩
    have fewer : (runList (s.slots.compensation.runMap.erase { scope, trigger })).Sublist s.slots.compensation.runs := by
      rw [Laws.Compensation.runList_erase_isRun]; exact List.filter_sublist
    have tameErased : Tame (s.eraseRun { scope, trigger }) := by
      rw [eraseRun_stored, Laws.State.removeRun_def]; exact tame_fewer tame fewer
    have runs : ∀ other, other ∈ ended.slots.compensation.runs ↔ other ∈ s.slots.compensation.runs ∧ other.key ≠ { scope, trigger } :=
      fun other => by
        rw [quieted.slots, eraseRun_stored, Laws.State.removeRun_def]
        exact Laws.State.mem_runList_erase
    have retained : ended.slots.compensation.retained = s.slots.compensation.retained := by
      rw [quieted.slots, eraseRun_stored, Laws.State.removeRun_def]; rfl
    have scopes : scopeIds ended = scopeIds s := by
      unfold scopeIds; rw [quieted_scopes quieted, eraseRun_stored]; rfl
    have freeEnded : ∀ owner, ended.slots.compensation.holder? scope = some owner → FreeRuns ended := fun owner found other inside => by
      rcases free.2 with unheld | freeRuns
      · have held := Laws.Compensation.Holds.of_holder? found
        exact absurd (Laws.Compensation.holds_iff_keys.mp held.2) (unheld owner ((runs owner).mp held.1).1)
      · exact (freeRuns other ((runs other).mp inside).1).of_retained fun record member => by
          rw [retained] at member; exact member
    refine ⟨fun holds grouped => ?_, fun owner found => releases _ _ _ (quieted.tame tameErased)
      (fun other inside => readied other ((runs other).mp inside).1) (by rw [scopes]; exact stands) (freeEnded owner found) found kept⟩
    refine Laws.State.held_holder ?_
    rw [Laws.State.held_any kept.indexed, List.any_eq_true]
    rcases carried.held holds run first.mem (by rw [grouped]; rfl) with opened | ⟨owner, inside, running⟩
    · cases opened
    · refine ⟨owner, (runs owner).mpr ⟨inside, fun same => ?_⟩,
        Std.ExtTreeMap.mem_iff_contains.mp (Std.ExtTreeMap.mem_keys.mp (first.1.1 ▸ running))⟩
      rw [run_unique inside first.mem (same.trans key.symm), idle] at running
      simp at running
  refine ⟨fun t ran => ?_, fun holds missing => ?_⟩
  · obtain ⟨less', run, same, ⟨first, shape⟩⟩ := Laws.Compensation.advance_spec ran
    obtain rfl : less' = less := (Nat.succ.inj same).symm
    rcases shape with ⟨empty, idle, dropped, ⟨ended, rfl, endedEq, rest⟩⟩ | progressed
    · obtain ⟨resumedNone, resumedComplete, resumedOccur, ⟨resumedGroup, resumedRaise⟩⟩ := rest
      obtain ⟨rfl, kept, -, releasing⟩ := group run first empty idle ended endedEq
      rcases resumed : run.onEnd with (_ | resume) | _
      · rw [resumedNone resumed]; exact kept
      · have last : Quieted ended t := .inr (Laws.Compensation.resumed_untriggered resumedComplete resumedOccur
        (fun _ _ _ raised => (resumedRaise _ _ _ raised).elim fun _ facts => ⟨_, facts.2⟩) resumed)
        exact kept.same (by rw [last.slots])
      · obtain ⟨owner, found, released⟩ := resumedGroup resumed
        exact (releasing owner found).1 t released
    · obtain ⟨started, begun, _, ⟨perm, _, _, ⟨chain, rfl⟩⟩⟩ := progressed
      rw [Laws.Compensation.marked_eq] at perm
      have listed : ∀ record ∈ started.map (·.2), record ∈ run.pending.values := fun record inside =>
        (List.mem_filter.mp (perm.subset inside)).1
      have startedFree : Free s (started.map (·.2)) := (free.1 run first.mem first.1).of_fewer
        ((Laws.State.Fewer.of_perm perm).trans (Laws.State.Fewer.of_sublist List.filter_sublist))
      have post := chain_formed keeps chain tame readied stands ⟨run, first.mem, first.1.2⟩ startedFree
      have held := chain_held keeps begins chain tame readied stands ⟨run, first.mem, first.1.2⟩ startedFree
        (fun record inside => carried.filled.2 run first.mem record (listed record inside)) carried
      have apart : Laws.Compensation.StartsApart run.running started := by
        refine ⟨post.distinct, fun entry inside => ?_⟩
        cases held : run.running.contains entry.1
        · rfl
        · have issued := tame.running run first.mem entry.1
            (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr held))
          exact absurd issued (post.fresh entry.1 (List.mem_map_of_mem inside)).1
      have holds : ∀ context, (context ∈ run.running.keys ∨ context ∈ started.map (·.1)) →
          context ∈ (Laws.Compensation.withStarted run.running started).keys := by
        intro context
        rw [Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_keys]
        rintro (old | new)
        · obtain ⟨record, found⟩ := getElem?_of_mem old
          exact mem_of_getElem? ((Laws.Compensation.getElem?_withStarted apart context record).mpr (.inl found))
        · obtain ⟨⟨_, record⟩, inside, rfl⟩ := List.mem_map.mp new
          exact mem_of_getElem? ((Laws.Compensation.getElem?_withStarted apart _ record).mpr (.inr inside))
      have signalled : ∀ (marks : List Issue) (signal : Issue → Signal) (u : State), Carried given opening u →
          Carried given opening (marks.foldl (fun current completion => current.signal (signal completion)) u) := by
        intro marks signal
        induction marks with
        | nil => exact fun _ kept => kept
        | cons mark rest ih => exact fun u kept => ih _ (kept.same (by dsimp only; rw [Laws.State.signal_eq]))
      refine signalled _ _ _ ?_
      rw [Laws.Compensation.marked_eq, storeRun_stored]
      have member := post.kept run first.mem
      refine held.put _ _ (fun old inside same context running => ?_) (fun holds grouped => ?_) (fun x inside => ?_) (fun record inside => ?_)
      · obtain rfl : old = run := run_unique inside member (by rw [same, Laws.State.key_mk, Laws.State.key_mk])
        exact holds context (.inl running)
      · rcases held.held holds run member grouped with opened | owned
        · exact .inl opened
        · exact .inr (.inr owned)
      · rcases List.mem_append.mp inside with new | old
        · exact .inr (holds x (.inr new))
        · exact .inl old
      · rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_filter_val, ← Laws.State.Keyed.values_eq] at inside
        exact carried.filled.2 run first.mem record (List.mem_filter.mp inside).1
  · obtain ⟨less', same, absent | ⟨run, first, shape⟩⟩ := Laws.Compensation.advance_missing missing
    · rw [absent] at present; cases present
    obtain rfl : less' = less := (Nat.succ.inj same).symm
    rcases shape with ⟨empty, idle, grouped, ⟨dropped, ended, rfl, ⟨endedEq, rest⟩⟩⟩ | ⟨started, record, later, ⟨begun, perm, chain, failed⟩⟩
    · obtain ⟨_, _, found, releasing⟩ := group run first empty idle ended endedEq
      obtain ⟨owner, holder⟩ := found holds grouped
      rcases rest with none | ⟨other, found, failed⟩
      · rw [none] at holder; cases holder
      · exact (releasing other found).2 holds failed
    · rw [Laws.Compensation.marked_eq] at perm
      have whole : Free s (started.map (·.2) ++ record :: later) := (free.1 run first.mem first.1).of_fewer
        ((Laws.State.Fewer.of_perm perm).trans (Laws.State.Fewer.of_sublist List.filter_sublist))
      have filled : ∀ other ∈ started.map (·.2) ++ record :: later, Filled other := fun other inside =>
        carried.filled.2 run first.mem other (List.mem_filter.mp (perm.subset inside)).1
      have split : childrenCompletions (started.map (·.2) ++ record :: later) =
          childrenCompletions (started.map (·.2)) ++ (childrenCompletions [record] ++ childrenCompletions later) := by
        simp [childrenCompletions]
      obtain ⟨wholeApart, wholeFresh⟩ := whole
      rw [split] at wholeApart wholeFresh
      obtain ⟨firstApart, restApart, away⟩ := List.nodup_append.mp wholeApart
      have startedFree : Free s (started.map (·.2)) :=
        ⟨firstApart, fun other inside held => wholeFresh other inside (List.mem_append_left _ held)⟩
      have source : ∃ other ∈ s.slots.compensation.runs, other.trigger = trigger := ⟨run, first.mem, first.1.2⟩
      have post := chain_formed keeps chain tame readied stands source startedFree
      have held := chain_held keeps begins chain tame readied stands source startedFree
        (fun other inside => filled other (List.mem_append_left _ inside)) carried
      refine (begins _ _ _ _ _ post.tame (readied.of_runs post.runs) ?_ ⟨run, post.kept run first.mem, first.1.2⟩
        ⟨(List.nodup_append.mp restApart).1, fun other inside inRecord => ?_⟩ (filled record (by simp)) held).2 holds failed
      · obtain ⟨entry, inside, same⟩ := List.mem_map.mp stands
        exact List.mem_map.mpr ⟨entry, post.scopesKept entry inside, same⟩
      · rcases post.grown other inside with old | new
        · exact wholeFresh other old (List.mem_append_right _ (List.mem_append_left _ inRecord))
        · exact away _ new _ (List.mem_append_left _ inRecord) rfl

/-- `Compensation.release` carries what `ReleaseHeld` says, given what the advance it runs does. -/
theorem release_held {given : Prop} {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (advances : AdvanceHeld given precedes ctx less) : ReleaseHeld given precedes ctx (less + 1) := by
  intro context owner s tame readied stands free found carried
  have left := carried.left (le := ctx.positionLe) tame context
  have trimmed := left.unhold owner context fun _ run inside _ => left_ungrouped tame context run inside
  have advanced := advances owner.scope owner.trigger [] ((s.leaveScope ctx.positionLe context).unholdRun owner.key context)
    (release_advances tame readied stands free found).1 (release_advances tame readied stands free found).2.1
    (release_advances tame readied stands free found).2.2.1 (release_advances tame readied stands free found).2.2.2
    (by have kept := release_found (ctx := ctx) tame stands found; rwa [Laws.State.key_mk owner] at kept ⊢) trimmed (.inl rfl)
  refine ⟨fun t ran => ?_, fun holds missing => ?_⟩
  · obtain ⟨less', same, ⟨-, rfl⟩ | advancing⟩ := Laws.Compensation.release_spec ran
    · rw [Laws.Compensation.holdEnd_eq]
      exact left.same (by rw [Laws.State.signal_eq])
    · obtain rfl : less' = less := (Nat.succ.inj same).symm
      exact advanced.1 t advancing
  · obtain ⟨less', same, failed⟩ := Laws.Compensation.release_missing missing
    obtain rfl : less' = less := (Nat.succ.inj same).symm
    exact advanced.2 holds failed

/-- What every advance, release and begin carries, at every fuel, and that each finds the runs it goes on with. -/
theorem runs_held {given : Prop} {precedes : Compensable → Compensable → Prop} {ctx : Ctx}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other) :
    ∀ fuel, AdvanceHeld given precedes ctx fuel ∧ ReleaseHeld given precedes ctx fuel ∧ BeginHeld given precedes ctx fuel
  | 0 => by
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ ran => ?_, fun _ missing => ?_⟩,
      fun _ _ _ _ _ _ _ _ _ => ⟨fun _ ran => ?_, fun _ missing => ?_⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ ran => ?_, fun _ missing => ?_⟩⟩
    · obtain ⟨_, _, same, _⟩ := Laws.Compensation.advance_spec ran; exact absurd same (by omega)
    · obtain ⟨_, same, _⟩ := Laws.Compensation.advance_missing missing; exact absurd same (by omega)
    · obtain ⟨_, same, _⟩ := Laws.Compensation.release_spec ran; exact absurd same (by omega)
    · obtain ⟨_, same, _⟩ := Laws.Compensation.release_missing missing; exact absurd same (by omega)
    · obtain ⟨_, _, _, ⟨_, same, _⟩⟩ := Laws.Compensation.beginHandler_spec ran; exact absurd same (by omega)
    · obtain ⟨_, _, _, ⟨same, _⟩⟩ := Laws.Compensation.beginHandler_missing missing; exact absurd same (by omega)
  | less + 1 =>
    have ⟨advances, releases, begins⟩ := runs_held orders less
    ⟨advance_held (runs_form orders less).2.2 begins releases, release_held advances, begin_held advances⟩

/-! ## What each hook carries

Every hook of the lane, from a well-formed state that keeps the lane relation: what it leaves has no empty group, holds
every group's context where its state did (`given`), and the hook then finds every run it goes on with. -/

variable {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {s : State} {given : Prop}

theorem carried_of (before : WellFormed ctx.program s) (formed : Formed precedes s) (held : given → GroupsHeld s) :
    Carried given [] s := ⟨held, formed.filled, before.holders⟩

theorem handlerCompleted_held (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {occurrence : Occurrence}
    (stands : Laws.Step.ScopeStands s occurrence.scope) (held : given → GroupsHeld s) :
    (∀ t, Feature.Compensation.handlerCompleted ctx occurrence s = .ok t → Carried given [] t) ∧
      (given → ¬ Missing (Feature.Compensation.handlerCompleted ctx occurrence s)) := by
  have released := fun owner found => (runs_held (given := given) orders (Feature.Compensation.runBound ctx occurrence.scope)).2.1
    occurrence.scope owner s (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) formed.readied
    (List.mem_map.mpr stands) (freeRuns_of_formed formed) found (carried_of before formed held)
  refine ⟨fun t ran => ?_, fun holds missing => ?_⟩
  · obtain ⟨owner, found, ran⟩ := Laws.Compensation.handlerCompleted_spec ran
    exact (released owner found).1 t ran
  · obtain ⟨owner, found, missing⟩ := Laws.Compensation.handlerCompleted_missing missing
    exact (released owner found).2 holds missing

theorem handlerEnded_held (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {occurrence : Occurrence}
    (stands : Laws.Step.ScopeStands s occurrence.scope) (held : given → GroupsHeld s) :
    ∀ t, Feature.Compensation.handlerEnded ctx occurrence s = .ok t → Carried given [] t := fun t ran => by
  rcases Laws.Compensation.handlerEnded_spec ran with ⟨_, completed⟩ | ⟨_, rfl⟩
  · exact (handlerCompleted_held orders before formed stands held).1 t completed
  · exact carried_of before formed held

/-- The run `Signal.compensationReady` ends holds a context already left (`Compensation.holdEnd`): what the queued work's
`Fits` says of it. Without it the run would let go of a context in which a group's nested run may still run. -/
def EndLeft (s : State) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (ordinal : Nat) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, run.key = { scope, trigger } → joinAt run ordinal = none →
    ∀ context ∈ run.running.keys, context ∉ scopeIds s

theorem ready_held (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {scope : ScopeOccurrenceId} {trigger : OccurrenceName}
    {ordinal : Nat} (stands : Laws.Step.ScopeStands s scope) (held : given → GroupsHeld s)
    (left : given → EndLeft s scope trigger ordinal) :
    (∀ t, Feature.Compensation.ready ctx scope trigger ordinal s = .ok t → Carried given [] t) ∧
      (given → ¬ Missing (Feature.Compensation.ready ctx scope trigger ordinal s)) := by
  have tame := tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children
  have carried := carried_of before formed held
  have ended : ∀ owner, s.slots.compensation.runs.find? (Feature.Compensation.isRun scope trigger) = some owner →
      joinAt owner ordinal = none → ∀ context record, owner.running.toList = [(context, record)] →
      (∀ t, Feature.Compensation.advance ctx scope trigger (Feature.Compensation.unhold context owner s)
          (Feature.Compensation.runBound ctx scope) = .ok t → Carried given [] t) ∧
        (given → ¬ Missing (Feature.Compensation.advance ctx scope trigger (Feature.Compensation.unhold context owner s)
          (Feature.Compensation.runBound ctx scope))) := fun owner found length context record running => by
    have member := List.mem_of_find?_eq_some found
    obtain ⟨rfl, rfl⟩ := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some found)
    have holds : context ∈ owner.running.keys := by
      rw [← Std.ExtTreeMap.map_fst_toList_eq_keys, running]; simp
    have present := unhold_found context member
    have trimmed := carried.unhold owner context fun known run inside _ same =>
      left known owner member (Laws.State.key_mk owner) length context holds (same ▸ before.covered.runsStanding run inside)
    rw [Laws.Compensation.unhold_eq] at present ⊢
    rw [unholdRun_stored, unhold_mapped] at present trimmed ⊢
    rw [Laws.State.key_mk owner] at present
    have starts := fun holders => trimmed_advances (precedes := precedes) (holders := holders) (unhold_trims owner context)
      tame formed.readied (freeRuns_of_formed formed)
    exact (runs_held orders _).1 _ _ [] _ (starts _).1 (starts _).2.1 (List.mem_map.mpr stands)
      (.of_freeRuns (starts _).2.2) present trimmed (.inl rfl)
  have begun : ∀ owner completion record, Laws.Compensation.JoinReady ctx scope trigger ordinal s owner completion record →
      owner ∈ s.slots.compensation.runs ∧ Free s [record] ∧ Filled record := fun owner completion record join => by
    have member := List.mem_of_find?_eq_some join.found
    have recordIn : record ∈ owner.pending.values := Laws.State.Keyed.mem_values_iff.mpr ⟨_, join.pending⟩
    exact ⟨member, (freeRuns_of_formed formed owner member).of_fewer (by
      classical
      exact fewer_of_subset (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) fun other inside => by
        rw [List.mem_singleton.mp inside]; exact recordIn), formed.filled.2 owner member record recordIn⟩
  refine ⟨fun t ran => ?_, fun holds missing => ?_⟩
  · rcases Laws.Compensation.ready_spec ran with ⟨owner, found, length, ⟨context, record, running, advanced⟩⟩ |
      ⟨owner, completion, record, ⟨join, began, context, ⟨beginning, rfl⟩⟩⟩
    · exact (ended owner found length context record running).1 t advanced
    · obtain ⟨member, free, filled⟩ := begun owner completion record join
      have source : ∃ run ∈ s.slots.compensation.runs, run.trigger = owner.trigger := ⟨owner, member, rfl⟩
      have post := (runs_form orders _).2.2 _ _ _ _ _ _ tame formed.readied (List.mem_map.mpr stands) source free beginning
      have opened := ((runs_held (given := given) orders _).2.2 _ _ [] _ _ tame formed.readied (List.mem_map.mpr stands)
        source free filled carried).1 _ _ beginning
      have kept := post.kept owner member
      rw [storeRun_stored]
      refine opened.put _ _ (fun old inside same other running => ?_) (fun holds grouped => ?_) (fun x inside => ?_)
        fun other inside => formed.filled.2 owner member other (subValues (Laws.State.Keyed.Sub.erase _ _) inside)
      · obtain rfl : old = owner := run_unique inside kept (by rw [same, Laws.State.key_mk, Laws.State.key_mk])
        rw [Std.ExtTreeMap.mem_keys] at running ⊢
        exact Std.ExtTreeMap.mem_insert.mpr (.inr running)
      · rcases opened.held holds owner kept grouped with opened | owned
        · exact .inl opened
        · exact .inr (.inr owned)
      · rw [List.mem_singleton.mp inside, Std.ExtTreeMap.mem_keys]
        exact .inr Std.ExtTreeMap.mem_insert_self
  · rcases Laws.Compensation.ready_missing missing with ⟨owner, found, length, ⟨context, record, running, failed⟩⟩ |
      ⟨owner, completion, record, ⟨join, failed⟩⟩
    · exact (ended owner found length context record running).2 holds failed
    · obtain ⟨member, free, filled⟩ := begun owner completion record join
      exact ((runs_held (given := given) orders _).2.2 _ _ [] _ _ tame formed.readied (List.mem_map.mpr stands)
        ⟨owner, member, rfl⟩ free filled carried).2 holds failed

/-- The run `Compensation.compensate` starts with the records `taken`. -/
def compensateRun (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (leave : Option OccurrenceId)
    (resume : Option Resume) (taken : List Compensable) : CompensationRun :=
  { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
    joins := Feature.Compensation.joinsOf ctx taken }

/-- What a compensation's new run starts from, at the state that holds it (`Compensation.compensate`): a `Tame` state
whose runs keep their readied joins, its scope occurrence standing, the run found under its key and free to advance, and
`Carried` kept. -/
theorem compensate_opened (before : WellFormed ctx.program s) (formed : Formed precedes s) {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume}
    (stands : Laws.Step.ScopeStands s scope) (fresh : FreshCall s scope trigger) (carried : Carried given [] s)
    (taken : List Compensable)
    (perm : taken.Perm (s.slots.compensation.retained.values.filter fun record =>
      (Feature.Compensation.coveredScopes ctx.program s scope trigger).contains record.scope && activity.all (· == record.subject))) :
    let opened := s.startRun (compensateRun ctx scope trigger leave resume taken)
    Tame opened ∧ RunsReadied precedes opened ∧ scope ∈ scopeIds opened ∧ AdvanceFree opened scope trigger ∧
      (opened.slots.compensation.runMap[({ scope, trigger } : RunKey)]?).isSome ∧ Carried given [] opened := by
  intro opened
  simp only [opened]
  generalize shape : compensateRun ctx scope trigger leave resume taken = run
  have inScope : run.scope = scope := by rw [← shape]; rfl
  have triggered : run.trigger = trigger := by rw [← shape]; rfl
  have idle : run.running = ∅ := by rw [← shape]; rfl
  have free : endsGroup run.onEnd = false := by rw [← shape]; rfl
  have unreadied : run.readied = ∅ := by rw [← shape]; rfl
  have pending : run.pending = Laws.State.Keyed.ofList (·.completion) taken := by
    rw [← shape]; exact Laws.Compensation.recordsOf_eq taken
  have pendingIn : ∀ record ∈ run.pending.values, record ∈ s.slots.compensation.retained.values := fun record inside => by
    rw [← shape] at inside
    exact (List.mem_filter.mp (perm.subset ((recordsOf_fewer _).subset inside))).1
  subst inScope triggered
  have same := count_opened formed.recordsKeyed.1 perm pending idle fresh
  have below : Laws.State.ScopeIssued s run.scope := by
    obtain ⟨entry, inside, named⟩ := stands
    exact named ▸ before.issued.scopes entry inside
  have opening := tame_opened (run := run) (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children)
    below idle free (by rw [pending]; exact Laws.State.Keyed.keyedOn_ofList taken)
  have present := startRun_found s run
  rw [startRun_opened, Laws.State.key_mk] at present
  rw [startRun_opened]
  refine ⟨opening, readied_opened formed.readied unreadied, List.mem_map.mpr stands,
    .of_freeRuns (freeRuns_of_apart (apart_of_counts (fun n => Nat.le_of_eq (same n)) formed.completions)),
    by rw [present]; rfl, ⟨fun holds other inside grouped => ?_, ⟨fun record inside => ?_, fun other inside => ?_⟩,
      Laws.State.startRun_indexed carried.indexed run _⟩⟩
  · rw [opened_runs_eq] at inside ⊢
    rcases Laws.State.mem_put_or inside with old | rfl
    · rcases carried.held holds other old grouped with opened | ⟨owner, ownerIn, running⟩
      · cases opened
      · exact .inr ⟨owner, Laws.State.mem_put_old ownerIn fun key =>
          fresh owner ownerIn (Laws.State.key_eq_iff.mp key).1 (Laws.State.key_eq_iff.mp key).2, running⟩
    · rw [free] at grouped; cases grouped
  · exact formed.filled.1 record (subValues (without_sub _ _) inside)
  · rw [opened_runs_eq] at inside
    rcases Laws.State.mem_put_or inside with old | rfl
    · exact formed.filled.2 other old
    · exact fun record held => formed.filled.1 record (pendingIn record held)

theorem compensate_held (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume}
    (stands : Laws.Step.ScopeStands s scope) (fresh : FreshCall s scope trigger) (held : given → GroupsHeld s) :
    (∀ t, Feature.Compensation.compensate ctx scope activity trigger leave resume s = .ok t → Carried given [] t) ∧
      (given → ¬ Missing (Feature.Compensation.compensate ctx scope activity trigger leave resume s)) := by
  have carried := carried_of before formed held
  have advanced : ∀ taken : List Compensable,
      taken.Perm (s.slots.compensation.retained.values.filter fun record =>
        (Feature.Compensation.coveredScopes ctx.program s scope trigger).contains record.scope && activity.all (· == record.subject)) →
      (∀ t, Feature.Compensation.advance ctx scope trigger (s.startRun
          { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
            joins := Feature.Compensation.joinsOf ctx taken }) (Feature.Compensation.runBound ctx scope) = .ok t →
          Carried given [] t) ∧
        (given → ¬ Missing (Feature.Compensation.advance ctx scope trigger (s.startRun
          { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
            joins := Feature.Compensation.joinsOf ctx taken }) (Feature.Compensation.runBound ctx scope))) := by
    intro taken perm
    obtain ⟨opening, readied', stands', ⟨free', present, carried'⟩⟩ :=
      compensate_opened (activity := activity) (leave := leave) (resume := resume) before formed stands fresh carried taken
        perm
    exact (runs_held orders _).1 _ _ [] _ opening readied' stands' free' present carried' (.inl rfl)
  refine ⟨fun t ran => ?_, fun holds missing => ?_⟩
  · obtain ⟨taken, perm, ran⟩ := Laws.Compensation.compensate_spec before.retainedIn ran
    exact (advanced taken perm).1 t ran
  · obtain ⟨taken, perm, missing⟩ := Laws.Compensation.compensate_missing before.retainedIn missing
    exact (advanced taken perm).2 holds missing

/-- A completed occurrence's records leave no empty group: they move whole, or one record keeps them, a group only where
it keeps one (`Laws.Compensation.Retains`). -/
theorem completed_filled (before : WellFormed ctx.program s) (formed : Formed precedes s) {occurrence : Occurrence} {t : State}
    (ran : Feature.Compensation.completed ctx occurrence s = .ok t) : RecordsFilled t := by
  rcases Laws.Compensation.completed_spec before.retainedIn ran with ⟨_, rfl⟩ | ⟨handler, target, inner, ⟨_, perm, chosen, retains⟩⟩
  · exact formed.filled
  have innerFilled : ∀ record ∈ inner, Filled record := fun record inside => formed.filled.1 record ((chosen record).1 inside).1
  have adds : ∀ (u : State) (added : List Compensable), u.slots = s.slots → (∀ record ∈ added, Filled record) →
      RecordsFilled (u.retain (inner.map (·.completion)) added) := fun u added slots filled => by
    rw [retain_stored]
    refine ⟨fun record inside => ?_, fun run inside => formed.filled.2 run (by rw [← slots]; exact inside)⟩
    rcases Laws.Compensation.mem_adding inside with old | new
    · exact formed.filled.1 record (by rw [← slots]; exact subValues (without_sub _ _) old)
    · exact filled record new
  rcases retains with ⟨_, rfl⟩ | ⟨record, retained, _, ⟨_, _, _, ⟨children, rfl⟩⟩⟩
  · refine adds s _ rfl fun record inside => ?_
    obtain ⟨old, member, rfl⟩ := List.mem_map.mp inside
    exact innerFilled old member
  · refine adds _ _ (by rw [Laws.State.issuePosition_eq]) fun other inside => ?_
    rw [List.mem_singleton.mp inside]
    refine Laws.Compensation.kept_filled innerFilled ?_ children fun group empty => ?_
    · rw [List.map_flatMap]
      simp only [Laws.Compensation.keptRecords_completions]
      exact (completionsIn_perm perm).nodup_iff.mpr
        (formed.completions.sublist ((completionsIn_sublist List.filter_sublist).trans (List.sublist_append_left _ _)))
    · obtain ⟨_, which, named⟩ := retained
      rw [← named, group, empty] at which
      simp at which

/-- A completion leaves the runs, so every group's context stays held. -/
theorem completed_held (before : WellFormed ctx.program s) {occurrence : Occurrence} {t : State} (held : GroupsHeld s)
    (ran : Feature.Compensation.completed ctx occurrence s = .ok t) : GroupsHeld t := by
  have keeps : ∀ (u : State) (inner : List Issue) (added : List Compensable), u.slots = s.slots →
      GroupsHeld (u.retain inner added) := fun u inner added slots => by
    rw [retain_stored]
    unfold GroupsHeld HeldBut at held ⊢
    simp only [stored, Compensations.runs, slots]
    exact held
  rcases Laws.Compensation.completed_spec before.retainedIn ran with ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩⟩⟩⟩⟩
  · exact held
  · exact keeps s _ _ rfl
  · exact keeps _ _ _ (by rw [Laws.State.issuePosition_eq])

/-! ## No hook finds a run missing

`Compensation.advance` answers `compensation-run-missing` at two places. Its own lookup never does, at any of its four
calls, which need nothing of the groups: the run was just started (`startRun_found`) or stored (`storeRun_found`), or
holds the context let go of (`unhold_found`, `release_found`), from the `Tame` states `runs_form` carries. A group's end
does not where `GroupsHeld` holds, which is `ReadinessFits`' Q4: the theorems below. No theorem gives `ReadinessFits`
at the states a closure reaches: `reaches_readied` takes `ReadinessHooks`, which is false of the registered hooks as
stated (#196 L1b; docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md, PF1), so the group's end stays a check. -/

/-- The run whose end a queued readiness work names holds a context already left: Q1 (`Fits`). -/
theorem queued_endLeft {s : State} (fits : ReadinessFits s) {scope : ScopeOccurrenceId} {trigger : OccurrenceName}
    {ordinal : Nat} (queued : Signal.compensationReady scope trigger ordinal ∈ Laws.State.allSignals s) :
    EndLeft s scope trigger ordinal := fun run member keyed length context running => by
  rcases fits.fits _ (mem_readied queued) run member keyed with ⟨_, joined, -⟩ | ⟨-, -, _, ⟨_, only, left, -⟩⟩
  · rw [length] at joined; cases joined
  · rw [← Std.ExtTreeMap.map_fst_toList_eq_keys, only] at running
    exact List.mem_singleton.mp running ▸ left

/-- The run a readiness unit ends holds a context already left, in the state `Step` hands the hook, with the work taken
off the queue (`Laws.State.Popped`). -/
theorem popped_endLeft {inv : State → Prop} (fitting : ∀ queue, inv queue → ReadinessFits queue) {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {ordinal : Nat}
    (popped : Laws.State.Popped inv (.compensationReady scope trigger ordinal) s) : EndLeft s scope trigger ordinal := by
  obtain ⟨queue, unit, held, ⟨queued, rfl⟩⟩ := popped
  exact queued_endLeft (fitting queue held) (Laws.State.mem_allSignals_of queued)

/-- **No compensation hook finds a run missing** where the lane relation and `ReadinessFits` hold. -/
theorem hooks_find_runs (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) (fits : ReadinessFits s) :
    (∀ occurrence, Laws.Step.ScopeStands s occurrence.scope →
      ¬ Missing (Feature.Compensation.handlerCompleted ctx occurrence s)) ∧
    (∀ scope activity trigger leave resume, Laws.Step.ScopeStands s scope → FreshCall s scope trigger →
      ¬ Missing (Feature.Compensation.compensate ctx scope activity trigger leave resume s)) ∧
    (∀ scope trigger ordinal, Laws.Step.ScopeStands s scope → EndLeft s scope trigger ordinal →
      ¬ Missing (Feature.Compensation.ready ctx scope trigger ordinal s)) :=
  ⟨fun _ stands => (handlerCompleted_held (given := True) orders before formed stands fun _ => fits.held).2 trivial,
    fun _ _ _ _ _ stands fresh => (compensate_held (given := True) orders before formed stands fresh fun _ => fits.held).2 trivial,
    fun _ _ _ stands left =>
      (ready_held (given := True) orders before formed stands (fun _ => fits.held) fun _ => left).2 trivial⟩

end Held

/-! ## Each hook's result -/

/-- A handler's completion keeps the lane relation: it releases the handler's context from the run holding it, which
holds it as running still where the release defers that run's end (DC30), so the run is not ended until
`Signal.compensationReady`. -/
theorem handlerCompleted_formed (hooks : Hooks) {ctx : Ctx}
    {occurrence : Occurrence}
    {s t : State} (before : WellFormed ctx.program s)
    (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (stands : Laws.Step.ScopeStands s occurrence.scope) (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.handlerCompleted ctx occurrence s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  have filled := ((handlerCompleted_held (given := False) (precedes_dependsIn hooks ctx) before formed stands False.elim).1 _ ran).filled
  obtain ⟨_, found, released⟩ := Laws.Compensation.handlerCompleted_spec ran
  have post := (runs_form (precedes_dependsIn hooks ctx) _).2.1 _ _ _ _
    (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) formed.readied (List.mem_map.mpr stands)
    (freeRuns_of_formed formed) found released
  exact formed_of formed post.tame.retained post.tame.keyed (apart_of_counts post.counted formed.completions) post.runs
    (triggers_moved before (.refl s) after post.moves formed.triggers before.covered.runTriggers) post.tame.recordsKeyed post.tame.children
    filled

/-- A readiness unit keeps the lane relation: a join's begins the join alone (`joined_formed`), the run's end is the
advance a release would have run (DC30). -/
theorem ready_formed (hooks : Hooks) {ctx : Ctx}
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {s t : State} (before : WellFormed ctx.program s)
    (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (stands : Laws.Step.ScopeStands s scope) (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  have tame := tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children
  have filled := ((ready_held (given := False) (precedes_dependsIn hooks ctx) before formed stands False.elim False.elim).1 _ ran).filled
  rcases Laws.Compensation.ready_spec ran with ⟨owner, found, ended⟩ | ⟨owner, _, more⟩
  · obtain ⟨_, context, _, ⟨_, advanced⟩⟩ := ended
    obtain ⟨rfl, rfl⟩ := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some found)
    rw [Laws.Compensation.unhold_eq, unholdRun_stored, unhold_mapped] at advanced
    have post := mapped_formed (u := s) ((runs_form (precedes_dependsIn hooks ctx) _).1) tame formed.readied
      (.refl s) (fun _ => Nat.le_refl _) (.refl _) (List.mem_map.mpr stands) (freeRuns_of_formed formed) advanced
    exact formed_of formed post.tame.retained post.tame.keyed (apart_of_counts post.counted formed.completions) post.runs
      (triggers_moved before (.refl s) after post.moves formed.triggers before.covered.runTriggers) post.tame.recordsKeyed post.tame.children
      filled
  · obtain ⟨_, join, begins⟩ := more
    obtain ⟨_, _, begun, rfl⟩ := begins
    have post := (joined_formed (precedes_dependsIn hooks ctx) formed tame (List.mem_map.mpr stands) join
      begun).release
    exact formed_of formed post.tame.retained post.tame.keyed (apart_of_counts post.counted formed.completions) post.runs
      (triggers_moved before (.refl s) after post.moves formed.triggers before.covered.runTriggers) post.tame.recordsKeyed post.tame.children
      filled

theorem handlerEnded_formed (hooks : Hooks) {ctx : Ctx}
    {occurrence : Occurrence}
    {s t : State} (before : WellFormed ctx.program s)
    (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (stands : Laws.Step.ScopeStands s occurrence.scope) (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.handlerEnded ctx occurrence s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  rcases Laws.Compensation.handlerEnded_spec ran with ⟨_, completed⟩ | ⟨_, rfl⟩
  · exact handlerCompleted_formed hooks before formed stands after completed
  · exact formed

theorem dropWithin_formed (hooks : Hooks) {ctx : Ctx} {scope : ScopeOccurrenceId} {s : State}
    (before : WellFormed ctx.program s) (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (after : WellFormed ctx.program (Feature.Compensation.dropWithin ctx scope s)) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) (Feature.Compensation.dropWithin ctx scope s) := by
  have fewer : (runList (s.slots.compensation.runMap.filter fun key _ => !(s.inside scope).contains key.scope)).Sublist
      s.slots.compensation.runs := by
    rw [Laws.State.runList_filter]; simp only [Laws.State.key_scope]; exact List.filter_sublist
  have filled := formed.filled
  let dropped := s.slots.compensation.dropScopes (s.inside scope)
  let reporting := s.reachReported (s.slots.compensation.dropReach (s.inside scope))
  have tame := tame_fewer (holders := dropped.holders) (resumes := dropped.resumes) (triggers := dropped.triggers)
    (reporting := reporting) (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) fewer
  have moves := moves_fewer (holders := dropped.holders) (resumes := dropped.resumes) (triggers := dropped.triggers)
    (reporting := reporting) s fewer
  rw [Laws.Compensation.dropWithin_spec, dropRuns_stored, Laws.State.dropScopes_eq] at after ⊢
  exact formed_of formed tame.retained tame.keyed
    (apart_of_counts (counted_fewer (holders := dropped.holders) (resumes := dropped.resumes) (triggers := dropped.triggers)
      (reporting := reporting) s fewer) formed.completions)
    (fun run inside => .inl (fewer.subset inside)) (triggers_moved before (.refl s) after moves formed.triggers before.covered.runTriggers)
    tame.recordsKeyed tame.children ⟨filled.1, fun run inside => filled.2 run (fewer.subset inside)⟩

/-- Retaining other records in place of `s`'s, the issue table grown by `table`, moves nothing else. -/
theorem moves_retained (s : State) {next : Nat} {issued : TreeMap Issue ClaimSlot compare}
    (table : Laws.State.TableGrows s { s with issueNext := next, issued }) (retained : Records Compensable)
    (marked : Records Unit) {index : RetainedIndex} :
    Moves s (stored { s with issueNext := next, issued }
      { s.slots.compensation with retained, touchedRetained := marked, retainedIn := index }) :=
  ⟨.of_same rfl rfl table, fun _ inside => .inl inside, rfl, rfl, ⟨[], by simp [stored, Laws.State.allSignals], by simp⟩,
    fun _ => Nat.le_refl _, fun run inside => ⟨run, inside, rfl⟩, fun _ inside => .inl inside, table⟩

/-- Taking `inner` out of keyed records and adding `added` under fresh positions leaves the records `old` held but
`inner`, with `added` beside them. -/
theorem retained_perm {old : Records Compensable} (keyed : Laws.State.Keyed.KeyedOn (·.completion) old)
    {inner added : List Compensable} (inside : ∀ record ∈ inner, record ∈ old.values) (distinct : inner.Nodup)
    (addedApart : (added.map (·.completion)).Nodup)
    (fresh : ∀ other ∈ old.values, other ∉ inner → ∀ new ∈ added, other.completion ≠ new.completion) :
    ∃ rest : List Compensable, old.values.Perm (rest ++ inner) ∧
      ((old.without (inner.map (·.completion))).adding (·.completion) id added).values.Perm (rest ++ added) := by
  classical
  have oldApart : old.values.Nodup := by
    rw [Laws.State.Keyed.values_eq]; exact Laws.State.Keyed.nodup_of_map (Laws.State.Keyed.values_nodup keyed)
  have kept := Laws.Compensation.mem_without_keyed keyed inside (keys := inner.map (·.completion)) fun _ => List.mem_map
  have withoutKeyed := (without_sub old (inner.map (·.completion))).keyed keyed
  have mem : ∀ record, record ∈ ((old.without (inner.map (·.completion))).adding (·.completion) id added).values ↔
      (record ∈ old.values ∧ record ∉ inner) ∨ record ∈ added := fun record => by
    rw [mem_adding_free withoutKeyed addedApart fun other member new added' =>
      fresh other ((kept other).1 member).1 ((kept other).1 member).2 new added', kept]
  refine ⟨old.values.filter fun record => decide (record ∉ inner), ?_, ?_⟩
  · refine (List.filter_append_perm (fun record => decide (record ∉ inner)) old.values).symm.trans
      (List.Perm.append_left _ ((List.perm_ext_iff_of_nodup (oldApart.filter _) distinct).mpr fun record => ?_))
    simp only [List.mem_filter, decide_not, Bool.not_not, decide_eq_true_eq]
    exact ⟨fun member => member.2, fun member => ⟨inside record member, member⟩⟩
  · have newApart : ((old.without (inner.map (·.completion))).adding (·.completion) id added).values.Nodup := by
      rw [Laws.State.Keyed.values_eq]
      exact Laws.State.Keyed.nodup_of_map (Laws.State.Keyed.values_nodup (adding_keyed withoutKeyed added))
    refine (List.perm_ext_iff_of_nodup newApart (List.nodup_append.mpr ⟨oldApart.filter _, Laws.State.Keyed.nodup_of_map addedApart,
      fun a member b added' same => ?_⟩)).mpr fun record => ?_
    · rw [List.mem_filter, decide_eq_true_eq] at member
      exact fresh a member.1 member.2 b added' (congrArg (·.completion) same)
    · rw [mem, List.mem_append, List.mem_filter, decide_eq_true_eq]

theorem completed_formed (hooks : Hooks) {ctx : Ctx} {occurrence : Occurrence} {s t : State}
    (before : WellFormed ctx.program s) (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (member : occurrence ∈ s.occurrences) (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.completed ctx occurrence s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  have filled := completed_filled before formed ran
  rcases Laws.Compensation.completed_spec before.retainedIn ran with ⟨_, rfl⟩ | ⟨handler, target, inner, rest⟩
  · exact formed
  obtain ⟨placed, perm, chosen, retains⟩ := rest
  have standing : target ∈ scopeIds s := by
    rcases Laws.Compensation.placement_target placed with rfl | ⟨entry, inside, _, link⟩
    · exact before.owned.occurrenceScopes occurrence member
    · obtain ⟨_, depth⟩ := (before.rooted.2.2 entry inside).depth
      obtain ⟨_, _, up⟩ := depth.parent before inside link
      exact up.present before
  have keyed : Laws.State.Keyed.KeyedOn (·.completion) s.slots.compensation.retained := formed.recordsKeyed.1
  have inside : ∀ record ∈ inner, record ∈ s.slots.compensation.retained.values := fun record held =>
    ((chosen record).1 held).1
  have innerApart : (inner.map (·.completion)).Nodup := by
    refine (perm.map _).nodup_iff.mpr ?_
    rw [Laws.State.Keyed.values_eq]
    exact (Laws.State.Keyed.values_nodup keyed).sublist (List.filter_sublist.map _)
  have heldCount : ∀ n, (completionsIn s.slots.compensation.retained.values).count n ≤
      (completions s.slots.compensation).count n := fun n => by
    rw [count_completions]; exact Nat.le_add_right _ _
  rcases retains with ⟨_, rfl⟩ | ⟨record, _, more⟩
  · obtain ⟨rest, old, new⟩ := retained_perm keyed inside (Laws.State.Keyed.nodup_of_map innerApart)
      (added := inner.map fun record => { record with scope := target }) (by rw [List.map_map]; exact innerApart) fun other member outside added held same => by
        obtain ⟨original, chosen', rfl⟩ := List.mem_map.mp held
        have equal : original = other := keyed.eq_of_key (a := original) (b := other)
          (by rw [← Laws.State.Keyed.values_eq]; exact inside original chosen')
          (by rw [← Laws.State.Keyed.values_eq]; exact member) same.symm
        exact outside (equal ▸ chosen')
    rw [retain_stored] at after filled ⊢
    refine formed_of formed (fun record held => ?_) formed.keyed (apart_of_counts (fun n => ?_) formed.completions)
      (fun _ held => .inl held)
      (triggers_moved before (.refl s) after (moves_retained s (next := s.issueNext) (issued := s.issued) (.refl s) _ _)
        formed.triggers before.covered.runTriggers)
      ⟨adding_keyed ((without_sub _ _).keyed keyed) _, formed.recordsKeyed.2⟩ formed.children filled
    · rcases List.mem_append.mp (new.subset held) with kept | mapped
      · exact formed.retained record (old.symm.subset (List.mem_append_left _ kept))
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mapped
        exact standing
    · have later := count_completionsIn_perm n new
      have earlier := count_completionsIn_perm n old
      simp only [completionsIn_append, List.count_append, completionsIn_rescope] at later earlier
      simp only [stored, count_completions, Compensations.runs]
      omega
  · obtain ⟨_, placedAt, numbered, more⟩ := more
    obtain ⟨_, children, rfl⟩ := more
    have unheld := issuePosition_unheld before
    obtain ⟨rest, old, new⟩ := retained_perm keyed inside (Laws.State.Keyed.nodup_of_map innerApart) (added := [record])
      (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) fun other member _ added held same => by
        rw [List.mem_singleton] at held
        rw [held] at same
        refine unheld ?_
        rw [← numbered, ← same]
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨other, member, by rw [completionsOf_eq]; exact List.mem_cons_self⟩)
    have table : Laws.State.TableGrows s
        { s with issueNext := s.issueNext + 1, issued := s.issued.insert (.fresh s.issuing s.issueNext) .position } :=
      Laws.State.TableGrows.insert before.issuer.next rfl
    have bound : ∀ n, (record.children.values.map (·.completion)).count n ≤ (completionsIn inner).count n := fun n => by
      have fewer := Laws.State.Keyed.count_ofList_le (key := (·.completion)) (inner.flatMap Feature.Compensation.keptRecords) n
      rw [children, Laws.Compensation.childRecords_eq, Laws.State.Keyed.values_eq]
      refine Nat.le_trans fewer (Nat.le_of_eq ?_)
      rw [List.map_flatMap]
      simp only [Laws.Compensation.keptRecords_completions]
      rfl
    have single : ∀ n, (completionsIn [record]).count n =
        (record.children.values.map (·.completion)).count n + [record.completion].count n := fun n => by
      rw [show completionsIn [record] = [record.completion] ++ record.children.values.map (·.completion) by
        simp [completionsIn, completionsOf_eq], List.count_append, Nat.add_comm]
    rw [retain_stored, Laws.State.issuePosition_eq] at after filled ⊢
    rw [Laws.State.issuePosition_eq] at numbered
    dsimp only at after filled numbered ⊢
    refine formed_of formed (fun record' held => ?_) formed.keyed
      (apart_of_fresh (fresh := .fresh s.issuing s.issueNext) (fun n => ?_) formed.completions
        (by rw [Laws.State.issuePosition_eq] at unheld; exact unheld))
      (fun _ held => .inl held)
      (triggers_moved before (.refl s) after (moves_retained s table _ _) formed.triggers before.covered.runTriggers)
      ⟨adding_keyed ((without_sub _ _).keyed keyed) _, formed.recordsKeyed.2⟩ formed.children filled
    · rcases List.mem_append.mp (new.subset held) with kept | same
      · exact formed.retained record' (old.symm.subset (List.mem_append_left _ kept))
      · rw [List.mem_singleton] at same
        rw [same, placedAt]; exact standing
    · have fewer := bound n
      have one := single n
      have later := count_completionsIn_perm n new
      have earlier := count_completionsIn_perm n old
      simp only [completionsIn_append, List.count_append] at later earlier
      rw [numbered] at one
      simp only [stored, count_completions, Compensations.runs]
      omega

/-- Every compensation `Step` performs is a `FreshCall`: its trigger is queued, so no run that is no group's holds it
(`TriggersApart.apart`) and no group's does (`TriggersApart.grouped`). `WellFormed` is not needed. -/
theorem compensationsFresh : CompensationsFresh := by
  intro precedes program queue scope activity trigger leave resume unit _ formed found
  have split : (ungroupedTriggers queue ++ queuedTriggers queue).Nodup := formed.triggers.apart
  have head : trigger ∈ queuedTriggers queue := (queuedTriggers_pop found).mem_iff.mpr (List.mem_cons_self ..)
  intro run inside _ same
  cases grouped : endsGroup run.onEnd
  · exact (List.nodup_append.mp split).2.2 _
      (List.mem_map.mpr ⟨run, List.mem_filter.mpr ⟨inside, by simp [grouped]⟩, rfl⟩) _ head same
  · exact formed.triggers.grouped run inside grouped (by rw [same]; exact head)

theorem compensate_formed (hooks : Hooks) {ctx : Ctx}
    {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume}
    {s t : State}
    (before : WellFormed ctx.program s) (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (stands : Laws.Step.ScopeStands s scope)
    (popped : Laws.State.Popped (fun queue => WellFormed ctx.program queue ∧
      Formed (DependsIn hooks footprintReads footprintWrites ctx.program) queue)
      (.compensate scope activity trigger leave resume) s)
    (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  obtain ⟨queue, unit, ⟨queueFormed, queueRelation⟩, rest₁⟩ := popped
  obtain ⟨found, shape⟩ := rest₁
  have fresh := compensationsFresh _ _ _ _ _ _ _ _ _ queueFormed queueRelation found
  rw [← shape] at fresh
  have filled := ((compensate_held (given := False) (precedes_dependsIn hooks ctx) before formed stands fresh False.elim).1 _ ran).filled
  obtain ⟨taken, perm, advanced⟩ := Laws.Compensation.compensate_spec before.retainedIn ran
  rw [startRun_opened] at advanced
  obtain ⟨less, _, fuel, _⟩ := Laws.Compensation.advance_spec advanced
  rw [fuel] at advanced
  have below : Laws.State.ScopeIssued s scope := by
    obtain ⟨entry, inside, rfl⟩ := stands
    exact before.issued.scopes entry inside
  let run : CompensationRun :=
    { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
      joins := Feature.Compensation.joinsOf ctx taken }
  have pending : run.pending = Laws.State.Keyed.ofList (·.completion) taken := Laws.Compensation.recordsOf_eq taken
  have same := count_opened formed.recordsKeyed.1 perm pending rfl fresh
  have opening := tame_opened (run := run) (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) below rfl
    rfl (by rw [pending]; exact Laws.State.Keyed.keyedOn_ofList taken)
  have post := (runs_form (precedes_dependsIn hooks ctx) (less + 1)).1 _ _ _ _ opening
    (readied_opened formed.readied rfl) (List.mem_map.mpr stands)
    (.of_freeRuns (freeRuns_of_apart (apart_of_counts (fun n => Nat.le_of_eq (same n)) formed.completions))) advanced
  have triggers := triggers_opened (run := run) queueRelation.triggers found shape rfl rfl fresh
  refine formed_of formed post.tame.retained post.tame.keyed
    (apart_of_counts (fun n => Nat.le_trans (post.counted n) (Nat.le_of_eq (same n))) formed.completions)
    (fun run inside => ?_)
    (triggers_moved before (⟨rfl, rfl, rfl, rfl, rfl⟩ : Twin s (opened s run)) after post.moves triggers
      (fun other inside => ?_))
    post.tame.recordsKeyed post.tame.children filled
  rcases post.runs run inside with ⟨held, other⟩ | good
  · rw [opened_runs_eq] at held
    rcases Laws.State.mem_put_or held with old | rfl
    · exact .inl old
    · exact absurd ⟨rfl, rfl⟩ other
  · exact .inr good
  have counted : ∀ key, Counted s key → Counted (opened s run) key := fun key old =>
    Laws.State.Counted.congr (by simp only [opened, stored]) (fun _ _ held => by simp only [opened, stored]; exact held) old
  simp only [opened, stored] at inside
  rcases Laws.State.mem_putRun_or inside with old | same
  · exact counted _ (before.covered.runTriggers other old)
  · rw [same]
    have queued : trigger ∈ queuedTriggers queue := (queuedTriggers_pop found).mem_iff.mpr List.mem_cons_self
    exact counted _ (by rw [shape]; exact queueRelation.triggers.counted _ queued)

/-! ## The registered hooks -/

/-- The compensation hooks keep `WellFormed` with the lane relation beside it, read under `hooks`' Step context, given
that they keep `WellFormed`. -/
theorem compensationKeeps_formed (hooks : Hooks) (wf : Proofs.Step.CompensationKeeps WellFormed) :
    Proofs.Step.CompensationKeeps fun program s =>
      WellFormed program s ∧ Formed (DependsIn hooks footprintReads footprintWrites program) s := by
  exact {
      completed := fun ctx occurrence state after holds member ran => by
        obtain ⟨kept, frame⟩ := wf.completed ctx occurrence state after holds.1 member ran
        exact ⟨⟨kept, completed_formed hooks holds.1 holds.2 member kept ran⟩, frame⟩
      dropWithin := fun ctx scope state holds => by
        obtain ⟨kept, steady⟩ := wf.dropWithin ctx scope state holds.1
        exact ⟨⟨kept, dropWithin_formed hooks holds.1 holds.2 kept⟩, steady⟩
      compensate := fun ctx scope activity trigger leave resume state after holds stands resumable pending exits popped ran => by
        have kept := wf.compensate ctx scope activity trigger leave resume state after holds.1 stands resumable
          (fun element at_ resumed named => by
            obtain ⟨held, heldHolds, waiting⟩ := pending element at_ resumed named
            exact ⟨held, heldHolds.1, waiting⟩) exits
          (by
            obtain ⟨queue, unit, queueHolds, rest⟩ := popped
            exact ⟨queue, unit, queueHolds.1, rest⟩) ran
        exact ⟨kept, compensate_formed hooks holds.1 holds.2 stands popped kept ran⟩
      handlerCompleted := fun ctx occurrence state after holds stands ran => by
        have kept := wf.handlerCompleted ctx occurrence state after holds.1 stands ran
        exact ⟨kept, handlerCompleted_formed hooks holds.1 holds.2 stands kept ran⟩
      ready := fun ctx scope trigger ordinal state after holds stands popped ran => by
        have kept := wf.ready ctx scope trigger ordinal state after holds.1 stands
          (by
            obtain ⟨queue, unit, queueHolds, rest⟩ := popped
            exact ⟨queue, unit, queueHolds.1, rest⟩) ran
        exact ⟨kept, ready_formed hooks holds.1 holds.2 stands kept ran⟩
      handlerEnded := fun ctx occurrence state after holds stands ran => by
        have kept := wf.handlerEnded ctx occurrence state after holds.1 stands ran
        exact ⟨kept, handlerEnded_formed hooks holds.1 holds.2 stands kept ran⟩ }

/-- The registered compensation hooks keep `WellFormed` with the lane relation beside it. -/
theorem registered_compensationKeeps :
    Proofs.Step.CompensationKeeps fun program s =>
      WellFormed program s ∧ Formed (DependsIn Registry.hooks footprintReads footprintWrites program) s :=
  compensationKeeps_formed Registry.hooks
    (Proofs.Step.compensationKeeps_of Proofs.Step.registeredOps_wellFormed.compensation
      Proofs.Step.registeredOps_wellFormed.runs)

/-! ## A trigger's run and the runs a handler's end releases -/

/-- An advance whose first run of its key holds nothing pending or running and is no group's nested run drops the runs of the
key and changes no retained record. -/
theorem advance_ended {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {s t : State} {fuel : Nat}
    (idle : ∀ run, FirstOf (Keyed scope trigger) s.slots.compensation.runs run →
      run.pending = ∅ ∧ run.running = ∅ ∧ endsGroup run.onEnd = false)
    (ran : Feature.Compensation.advance ctx scope trigger s fuel = .ok t) :
    t.slots.compensation.retained = s.slots.compensation.retained ∧
      t.slots.compensation.runs = s.slots.compensation.runs.filter (!Feature.Compensation.isRun scope trigger ·) := by
  obtain ⟨_, run, _, rest⟩ := Laws.Compensation.advance_spec ran
  obtain ⟨first, ended | progressed⟩ := rest
  · obtain ⟨_, _, dropped, rest⟩ := ended
    obtain ⟨ended, droppedEq, endedEq, rest⟩ := rest
    obtain ⟨resumedNone, resumedComplete, resumedOccur, ⟨_, resumedRaise⟩⟩ := rest
    rw [eraseRun_stored, Laws.State.removeRun_def] at droppedEq
    have quieted : Quieted dropped ended := by
      rw [endedEq]
      cases run.leave with
      | none => exact .inl rfl
      | some occurrence => exact .inr ⟨_, Laws.Step.untriggered_cancel occurrence, rfl⟩
    subst droppedEq
    have ungrouped := (idle run first).2.2
    rcases resumed : run.onEnd with (_ | resume) | _
    · rw [resumedNone resumed, quieted.slots]
      exact ⟨rfl, Laws.Compensation.runList_erase_isRun _ _ _⟩
    · have last : Quieted ended t := .inr (Laws.Compensation.resumed_untriggered resumedComplete resumedOccur
        (fun _ _ _ raised => (resumedRaise _ _ _ raised).elim fun _ facts => ⟨_, facts.2⟩) resumed)
      rw [last.slots, quieted.slots]
      exact ⟨rfl, Laws.Compensation.runList_erase_isRun _ _ _⟩
    · rw [resumed] at ungrouped
      cases ungrouped
  · obtain ⟨_, _, _, more⟩ := progressed
    obtain ⟨_, progress, _⟩ := more
    obtain ⟨pending, running, _⟩ := idle run first
    rcases progress with waiting | held
    · exact absurd pending waiting
    · exact absurd running held

/-- What a compensation that is a `FreshCall` from a well-formed state keeping the lane relation does: it takes the
records it selects into a new run, which either, holding nothing, ends at once, changing no retained record and leaving
no run of its key, or advances once, beginning handlers that keep every record retained in an issued scope occurrence
and leave no run but the state's and freshly scoped ones. -/
theorem compensate_shape {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (fresh : FreshCall state scope trigger)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after) :
    ∃ taken : List Compensable, TakesOut (· ∈ Feature.Compensation.coveredScopes ctx.program state scope trigger) activity
        state.slots.compensation
        { state.slots.compensation.putRun
            { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
              joins := Feature.Compensation.joinsOf ctx taken } with
          retained := state.slots.compensation.retained.without (Feature.Compensation.recordsOf taken).keys }
        { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
          joins := Feature.Compensation.joinsOf ctx taken } ∧
      ((taken = [] ∧ after.slots.compensation.retained = state.slots.compensation.retained ∧
          after.slots.compensation.runs =
            (runList (state.slots.compensation.runMap.put
              { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
                joins := Feature.Compensation.joinsOf ctx taken })).filter
              (!Feature.Compensation.isRun scope trigger ·)) ∨
        ∃ (started : List (ScopeOccurrenceId × Compensable)) (begun : State) (next : CompensationRun),
          Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx))
            ({ trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
               joins := Feature.Compensation.joinsOf ctx taken } : CompensationRun) next (started.map (·.2)) ∧
          next.scope = scope ∧ next.trigger = trigger ∧
          BegunFormed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) scope
            (started.map (·.2)) (started.map (·.1))
            (opened state
              { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
                joins := Feature.Compensation.joinsOf ctx taken }) begun ∧
          after = stored begun (begun.slots.compensation.putRun next)
            (begun.reachReported (begun.slots.compensation.putReach next))) := by
  obtain ⟨taken, selected, advanced⟩ := Laws.Compensation.compensate_spec before.retainedIn ran
  let run : CompensationRun :=
    { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
      joins := Feature.Compensation.joinsOf ctx taken }
  have keyed := formed.recordsKeyed.1
  have distinct : (taken.map (·.completion)).Nodup := by
    refine (selected.map _).nodup_iff.mpr ?_
    rw [Laws.State.Keyed.values_eq]
    exact (Laws.State.Keyed.values_nodup keyed).sublist (List.filter_sublist.map _)
  have pending : run.pending = Laws.State.Keyed.ofList (·.completion) taken := Laws.Compensation.recordsOf_eq taken
  have takes := Laws.Compensation.startRun_takesOut (run := run) keyed
    (Laws.Compensation.compensate_selects ctx state scope trigger activity) selected rfl
  rw [startRun_opened] at advanced takes
  have firstNew : ∀ other, FirstOf (Keyed scope trigger) (opened state run).slots.compensation.runs other →
      other = run := fun other first => by
    rw [opened_runs_eq] at first
    rcases Laws.State.mem_put_or first.mem with old | new
    · exact absurd first.1.2 (fresh other old first.1.1)
    · exact new
  refine ⟨taken, takes, ?_⟩
  by_cases none : taken = []
  · subst none
    have ended := advance_ended (fun other first => by rw [firstNew other first]; exact ⟨Laws.Compensation.recordsOf_nil, rfl, rfl⟩)
      advanced
    refine .inl ⟨rfl, ended.1.trans ?_, ended.2.trans (congrArg (List.filter _) (opened_runs_eq ..))⟩
    show state.slots.compensation.retained.without (Feature.Compensation.recordsOf ([] : List Compensable)).keys = _
    rw [Laws.Compensation.recordsOf_nil, Laws.State.Keyed.empty_keys]
    exact Laws.State.without_nil _
  obtain ⟨record, held⟩ := List.exists_mem_of_ne_nil taken none
  have inPending : record ∈ run.pending.values := (Laws.Compensation.mem_recordsOf distinct).mpr held
  have stands : scope ∈ Laws.State.scopeIds state := by
    obtain ⟨retainedIn, covered, _⟩ := (takes.1 record).1 inPending
    rcases Laws.Compensation.visibleScopes_mem (Laws.Compensation.coveredScopes_visible covered) with same | ⟨entry, inside, named⟩
    · rw [← same]; exact formed.retained record retainedIn
    · exact List.mem_map.mpr ⟨entry, inside, named⟩
  have issued : Laws.State.ScopeIssued state scope := by
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
    exact named ▸ before.issued.scopes entry inside
  have tame := tame_opened (run := run) (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) issued rfl
    rfl (by rw [pending]; exact Laws.State.Keyed.keyedOn_ofList taken)
  have same := count_opened keyed selected pending rfl fresh
  have free := freeRuns_of_apart (apart_of_counts (fun n => Nat.le_of_eq (same n)) formed.completions) run mem_opened
  obtain ⟨less, other, _, rest⟩ := Laws.Compensation.advance_spec advanced
  obtain ⟨first, ended | progressed⟩ := rest
  · rw [firstNew other first] at ended
    have emptied : run.pending.values = [] := by rw [ended.1]; exact Laws.State.Keyed.empty_values
    rw [emptied] at inPending
    cases inPending
  obtain ⟨started, begun, law, more⟩ := progressed
  obtain ⟨perm, _, _, more⟩ := more
  obtain ⟨chain, afterEq⟩ := more
  obtain rfl := firstNew other first
  rw [Laws.Compensation.marked_eq, Laws.Compensation.newlyReady_fresh distinct] at law perm afterEq
  simp only [List.foldl_nil] at law perm afterEq
  subst afterEq
  have post := chain_formed (runs_form (precedes_depends ctx) less).2.2 chain tame (readied_opened formed.readied rfl)
    stands ⟨_, mem_opened, rfl⟩
    (free.of_fewer ((Laws.State.Fewer.of_perm perm).trans (Laws.State.Fewer.of_sublist List.filter_sublist)))
  have apart : Laws.Compensation.StartsApart run.running started :=
    ⟨post.distinct, fun _ _ => Std.ExtTreeMap.contains_empty⟩
  rw [storeRun_stored]
  exact .inr ⟨started, begun, _, advances_of (precedes_depends ctx) (law apart), rfl, rfl, post, rfl⟩

/-- A settled run is one advance of itself, starting nothing. -/
theorem advances_settled {precedes : Compensable → Compensable → Prop} {run : CompensationRun}
    (settled : ∀ record, ¬ Ready precedes run record) : Advances precedes run run [] := by
  refine ⟨fun record => ⟨fun inside => (nomatch inside), fun ready => absurd ready (settled record)⟩,
    fun record => ⟨fun pending => ⟨pending, settled record⟩, And.left⟩, fun record => ?_, rfl⟩
  simp

theorem compensate_takesOut {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (fresh : FreshCall state scope trigger)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after) :
    ∃ covered taken kept, taken.trigger = trigger ∧ taken.scope = scope ∧ taken.running = ∅ ∧
      taken.leave = leave ∧ taken.resume = resume ∧
      TakesOut covered activity state.slots.compensation
        { state.slots.compensation.putRun taken with retained := kept } taken ∧
      (∀ record, Laws.State.ScopeIssued state record.scope →
        (record ∈ after.slots.compensation.retained.values ↔ record ∈ kept.values)) ∧
      ((taken.pending = ∅ ∧ ∀ next ∈ after.slots.compensation.runs, next.scope = scope → next.trigger ≠ trigger) ∨
        ∃ next ∈ after.slots.compensation.runs, next.scope = scope ∧ next.trigger = trigger ∧
          ∃ started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) taken next
            started) := by
  obtain ⟨taken, takes, shape⟩ := compensate_shape before formed fresh ran
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, takes, ?_⟩
  rcases shape with ⟨rfl, retained, runs⟩ | ⟨started, begun, next, rest⟩
  · refine ⟨fun record _ => ?_, .inl ⟨Laws.Compensation.recordsOf_nil, fun next inside sameScope sameTrigger => ?_⟩⟩
    · rw [retained, Laws.Compensation.recordsOf_nil, Laws.State.Keyed.empty_keys, Laws.State.without_nil]
    rw [runs, List.mem_filter, Bool.not_eq_true', isRun_false] at inside
    exact inside.2 ⟨sameScope, sameTrigger⟩
  obtain ⟨law, scopeNamed, named, rest⟩ := rest
  obtain ⟨post, rfl⟩ := rest
  exact ⟨fun record below => by rw [stored_putRun_retained]; exact post.retained record below,
    .inr ⟨next, by rw [stored_putRun_runs]; exact Laws.State.mem_put_new _ _, scopeNamed, named, _, law⟩⟩

theorem compensate_inOrder {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (fresh : FreshCall state scope trigger)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after)
    {run next : CompensationRun} (member : run ∈ state.slots.compensation.runs)
    (inside : next ∈ after.slots.compensation.runs) (sameTrigger : next.trigger = run.trigger)
    (sameScope : next.scope = run.scope) :
    ∃ released started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
      released.pending = run.pending ∧ released.trigger = run.trigger := by
  have other : ¬ Keyed scope trigger next := fun keyed =>
    fresh run member (sameScope.symm.trans keyed.1) (sameTrigger.symm.trans keyed.2)
  suffices same : next = run by
    subst same
    exact ⟨next, [], advances_settled (formed.settled next member), rfl, rfl⟩
  have unique : next ∈ state.slots.compensation.runs → next = run := fun inside' =>
    Laws.State.nodup_map_eq formed.keyed inside' member (by rw [sameScope, sameTrigger])
  obtain ⟨taken, _, shape⟩ := compensate_shape before formed fresh ran
  rcases shape with ⟨_, _, runs⟩ | ⟨started, begun, advanced, rest⟩
  · rw [runs, List.mem_filter] at inside
    rcases Laws.State.mem_put_or inside.1 with older | new
    · exact unique older
    · refine absurd ?_ other
      rw [new]
      exact ⟨rfl, rfl⟩
  obtain ⟨_, scopeNamed, named, rest⟩ := rest
  obtain ⟨post, rfl⟩ := rest
  rcases Laws.State.mem_putRun_or inside with kept | new
  · rcases post.plain next kept with older | late
    · rcases Laws.State.mem_put_or (by rwa [opened_runs_eq] at older) with oldest | new
      · exact unique oldest
      · refine absurd ?_ other
        rw [new]
        exact ⟨rfl, rfl⟩
    · have below := runsIssued_of before run member
      rw [← sameScope] at below
      exact absurd below late
  · rw [new] at other
    exact absurd ⟨scopeNamed, named⟩ other

/-- A run a release-like step leaves (`ReleaseFormed`) of a run's key is that run or one advance of it. -/
theorem released_inOrder {ctx : Ctx} {state after : State} (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (post : ReleaseFormed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state after)
    {run next : CompensationRun} (member : run ∈ state.slots.compensation.runs)
    (inside : next ∈ after.slots.compensation.runs) (sameTrigger : next.trigger = run.trigger)
    (sameScope : next.scope = run.scope) :
    ∃ released started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
      released.pending = run.pending ∧ released.trigger = run.trigger := by
  rcases post.steps next inside with late | ⟨source, sourceIn, rest⟩
  · have below := runsIssued_of before run member
    rw [← sameScope] at below
    exact absurd below late
  obtain ⟨sameSource, named, which⟩ := rest
  obtain rfl : source = run :=
    Laws.State.nodup_map_eq formed.keyed sourceIn member (by rw [sameSource, named, sameScope, sameTrigger])
  rcases which with rfl | found
  · exact ⟨next, [], advances_settled (formed.settled next member), rfl, rfl⟩
  · exact found

theorem handlerCompleted_inOrder {ctx : Ctx} {occurrence : Occurrence}
    {state after : State} (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (stands : Laws.Step.ScopeStands state occurrence.scope)
    (ran : Feature.Compensation.handlerCompleted ctx occurrence state = .ok after)
    {run next : CompensationRun} (member : run ∈ state.slots.compensation.runs)
    (inside : next ∈ after.slots.compensation.runs) (sameTrigger : next.trigger = run.trigger)
    (sameScope : next.scope = run.scope) :
    ∃ released started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
      released.pending = run.pending ∧ released.trigger = run.trigger := by
  obtain ⟨_, found, released⟩ := Laws.Compensation.handlerCompleted_spec ran
  have post := (runs_form (precedes_depends ctx) _).2.1 _ _ _ _
    (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) formed.readied
    (List.mem_map.mpr stands) (freeRuns_of_formed formed) found released
  exact released_inOrder before formed post member inside sameTrigger sameScope

theorem ready_inOrder {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {state after : State} (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (stands : Laws.Step.ScopeStands state scope)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal state = .ok after)
    {run next : CompensationRun} (member : run ∈ state.slots.compensation.runs)
    (inside : next ∈ after.slots.compensation.runs) (sameTrigger : next.trigger = run.trigger)
    (sameScope : next.scope = run.scope) :
    ∃ released started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
      released.pending = run.pending ∧ released.trigger = run.trigger := by
  have tame := tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children
  rcases Laws.Compensation.ready_spec ran with ⟨owner, found, ended⟩ | ⟨owner, _, more⟩
  · obtain ⟨_, context, _, ⟨_, advanced⟩⟩ := ended
    obtain ⟨rfl, rfl⟩ := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some found)
    rw [Laws.Compensation.unhold_eq, unholdRun_stored, unhold_mapped] at advanced
    have post := mapped_formed (u := state) ((runs_form (precedes_depends ctx) _).1) tame formed.readied (.refl state)
      (fun _ => Nat.le_refl _) (.refl _) (List.mem_map.mpr stands) (freeRuns_of_formed formed) advanced
    exact released_inOrder before formed post member inside sameTrigger sameScope
  · obtain ⟨_, join, begins⟩ := more
    obtain ⟨_, _, begun, rfl⟩ := begins
    exact released_inOrder before formed (joined_formed (precedes_depends ctx) formed tame (List.mem_map.mpr stands)
      join begun).release member inside sameTrigger sameScope

/-- The lane relation read under `hooks`' Step context is the one read under any context of the program that orders
positions as `Step`'s context does. -/
theorem dependsIn_eq (hooks : Hooks) (ctx : Ctx) :
    DependsIn hooks footprintReads footprintWrites ctx.program =
      Depends ctx.program (footprintReads ctx) (footprintWrites ctx) :=
  funext fun record => funext fun other =>
    propext ((precedes_dependsIn hooks ctx record other).symm.trans (precedes_depends ctx record other))

/-- Under the registered hooks a compensation takes out once (`TakesOutOnce`). -/
theorem registered_takesOutOnce : TakesOutOnce Registry.hooks footprintReads footprintWrites := by
  intro ctx scope activity trigger leave resume state after before formed fresh ran
  rw [Laws.Registry.hooks_compensate] at ran
  exact compensate_takesOut before formed fresh ran

/-- Under the registered hooks handlers start in order (`HandlersInOrder`). -/
theorem registered_handlersInOrder : HandlersInOrder Registry.hooks footprintReads footprintWrites := by
  intro ctx state after run next before formed ran member inside sameTrigger sameScope
  rcases ran with ⟨scope, activity, trigger, rest⟩ | ⟨occurrence, ran⟩ | ⟨scope, trigger, ordinal, ran⟩
  · obtain ⟨leave, resume, fresh, ran⟩ := rest
    rw [Laws.Registry.hooks_compensate] at ran
    exact compensate_inOrder before formed fresh ran member inside sameTrigger sameScope
  · obtain ⟨stands, ran⟩ := ran
    rw [Laws.Registry.hooks_handlerCompleted] at ran
    exact handlerCompleted_inOrder before formed stands ran member inside sameTrigger sameScope
  · obtain ⟨stands, ran⟩ := ran
    rw [Laws.Registry.hooks_compensationReady] at ran
    exact ready_inOrder before formed stands ran member inside sameTrigger sameScope

/-- Every compensation `Step` performs takes out once and starts handlers in order: it is taken off a queue that kept
`WellFormed` and the lane relation (`Laws.State.Popped`, as `CompensationKeeps.compensate` reads it), so it is a
`FreshCall` (`compensationsFresh`) and `registered_takesOutOnce` and `registered_handlersInOrder` apply to it. -/
theorem registered_dequeued {ctx : Ctx}
    {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (holds : WellFormed ctx.program state ∧ Formed (DependsIn Registry.hooks footprintReads footprintWrites ctx.program) state)
    (popped : Laws.State.Popped (fun queue => WellFormed ctx.program queue ∧
      Formed (DependsIn Registry.hooks footprintReads footprintWrites ctx.program) queue)
      (.compensate scope activity trigger leave resume) state)
    (ran : Registry.hooks.compensate ctx scope activity trigger leave resume state = .ok after) :
    FreshCall state scope trigger ∧
      (∃ covered taken kept, taken.trigger = trigger ∧ taken.scope = scope ∧ taken.running = ∅ ∧
        taken.leave = leave ∧ taken.resume = resume ∧
        TakesOut covered activity state.slots.compensation
          { state.slots.compensation.putRun taken with retained := kept } taken ∧
        (∀ record, Laws.State.ScopeIssued state record.scope →
          (record ∈ after.slots.compensation.retained.values ↔ record ∈ kept.values)) ∧
        ((taken.pending = ∅ ∧ ∀ next ∈ after.slots.compensation.runs, next.scope = scope → next.trigger ≠ trigger) ∨
          ∃ next ∈ after.slots.compensation.runs, next.scope = scope ∧ next.trigger = trigger ∧
            ∃ started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) taken next started)) ∧
      ∀ run ∈ state.slots.compensation.runs, ∀ next ∈ after.slots.compensation.runs, next.trigger = run.trigger →
        next.scope = run.scope → ∃ released started,
          Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
          released.pending = run.pending ∧ released.trigger = run.trigger := by
  obtain ⟨queue, unit, ⟨queueFormed, queueRelation⟩, rest₁⟩ := popped
  obtain ⟨found, shape⟩ := rest₁
  have fresh := compensationsFresh _ _ _ _ _ _ _ _ _ queueFormed queueRelation found
  rw [← shape] at fresh
  have formed := dependsIn_eq Registry.hooks ctx ▸ holds.2
  refine ⟨fresh, registered_takesOutOnce ctx scope activity trigger leave resume state after holds.1 formed fresh ran,
    fun run member next inside sameTrigger sameScope => ?_⟩
  exact registered_handlersInOrder ctx state after run next holds.1 formed
    (.inl ⟨scope, activity, trigger, leave, resume, fresh, ran⟩) member inside sameTrigger sameScope

/-! ## The Step context -/

/-- The context `Step.step` hands every hook answers the queries as `Step`'s does (`StepQueries`), so the statements
that read it hold of every hook call `Step` makes. -/
theorem stepQueries_inputCtx (hooks : Hooks) (program : Program) (before : Option State) (input : Input) :
    StepQueries hooks (Laws.Step.inputCtx hooks program before input) :=
  Laws.Step.inputCtx_queries hooks program before input

/-! ## Cancel and failure -/

/-- A hooks record registers a raise (`RaiseRegistered`) when it registers Propagation's arrival and search,
Compensation's failure, Scopes' Event Sub-Process start and Subscriptions' catch, a Cancel caught only by a Cancel trigger
(`Laws.Subscriptions.catches_cancel`), over search hooks of Data's writes, which change only variables, Work's
Error-path writes, which go through them, and Compensation's drop, which changes only the slot. -/
theorem raiseRegistered_of {hooks : Hooks} {propagation : Feature.Propagation.PropagationHooks}
    (arriveThrow : hooks.arriveThrow = Feature.Propagation.arriveThrow)
    (raise : hooks.raise = Feature.Propagation.raise propagation)
    (failed : propagation.handlerFailed = Feature.Compensation.handlerFailed)
    (eventStart : hooks.eventStart = fun payload => (Feature.Scopes.eventStart payload).map
      fun (start, declared) => (start, Feature.Subscriptions.startInterrupts start declared))
    (catches : hooks.catches = Feature.Subscriptions.catches)
    (mapped : propagation.mappedErrorOutputs = Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs)
    (caught : ∀ ctx scope writes state, propagation.writeCaught ctx scope writes state =
      Feature.Data.writeOutputs ctx scope writes { rule := .outward, source := state.scopeSource scope } state)
    (call : propagation.callOutputs = Feature.Work.raisedCallOutputs Feature.Data.writeOutputs)
    (drop : propagation.dropRuns = Feature.Compensation.dropWithin)
    (stand : propagation.standBefore = Feature.Flow.standBefore) : RaiseRegistered hooks propagation where
  arriveThrow := arriveThrow
  raise := raise
  handlerFailed := failed
  eventStart payload start interrupting started := by
    rw [eventStart] at started
    obtain ⟨⟨_, declared⟩, read, same⟩ := Option.map_eq_some_iff.mp started
    cases same
    exact ⟨declared, Laws.Scopes.eventStart_kind read⟩
  cancelCatches _ caught := Laws.Subscriptions.catches_cancel (catches ▸ caught)
  callOutputs ctx root state _ ran := by
    rw [call] at ran
    refine Laws.Work.raisedCallOutputs_keeps (motive := fun t => Laws.State.Steady state t ∧
      Laws.State.allQueuedTokens t = Laws.State.allQueuedTokens state ∧ Laws.State.allSignals t = Laws.State.allSignals state ∧
        t.slots = state.slots) (fun _ _ _ _ _ held _ ran => ?_) ⟨.refl _, rfl, rfl, rfl⟩ ran
    refine Laws.Data.writeOutputs_induction (motive := fun t => Laws.State.Steady state t ∧
      Laws.State.allQueuedTokens t = Laws.State.allQueuedTokens state ∧ Laws.State.allSignals t = Laws.State.allSignals state ∧ t.slots = state.slots) (fun s offered target name value held => ?_)
      (fun s facts held => ⟨held.1.trans (Proofs.Step.recordWrites_steady s facts), by
        rw [Laws.State.recordWrites_eq]; exact held.2⟩)
      (fun s target name held => ⟨held.1.trans (Proofs.Step.holdTransient_steady s target name), by
        rw [Laws.State.holdTransient_eq]; exact held.2⟩) held ran
    have same := Laws.State.setVariableAs_same s offered target name value
    exact ⟨held.1.trans (Proofs.Step.steady_of_same same), same.tokens.trans held.2.1,
      same.signals.trans held.2.2.1, same.slots.trans held.2.2.2⟩
  writeCaught ctx scope writes state _ ran :=
    Laws.Data.writeOutputs_induction (motive := fun t => Laws.State.allSignals t = Laws.State.allSignals state)
      (fun s offered target name value held => (Laws.State.setVariableAs_same s offered target name value).signals.trans held)
      (fun _ _ held => by rw [Laws.State.recordWrites_eq]; exact held)
      (fun _ _ _ held => by rw [Laws.State.holdTransient_eq]; exact held) rfl
      (caught ctx scope writes state ▸ ran)
  mappedErrorOutputs _ _ _ state _ ran := by
    rw [mapped] at ran
    exact Laws.Work.mappedErrorOutputs_keeps (motive := fun t => Laws.State.allSignals t = Laws.State.allSignals state)
      (fun _ _ _ _ _ held wrote => Laws.Data.writeOutputs_induction
        (motive := fun t => Laws.State.allSignals t = Laws.State.allSignals state) (fun s offered target name value same =>
          (Laws.State.setVariableAs_same s offered target name value).signals.trans same)
        (fun _ _ same => by rw [Laws.State.recordWrites_eq]; exact same)
        (fun _ _ _ same => by rw [Laws.State.holdTransient_eq]; exact same) held wrote) rfl ran
  dropRuns ctx scope state := by
    rw [drop, Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq]
    rfl
  standBefore _ _ _ _ _ ran := Laws.Flow.standBefore_allSignals (stand ▸ ran)

/-- The registered hooks register a raise. -/
theorem raiseRegistered : ∃ propagation, RaiseRegistered Registry.hooks propagation :=
  ⟨_, raiseRegistered_of Laws.Registry.hooks_arriveThrow Laws.Registry.hooks_raise (by simp only)
    Laws.Registry.hooks_eventStart Laws.Registry.hooks_catches (by simp only) (fun _ _ _ _ => by simp only)
    (by simp only) (by simp only) (by simp only)⟩

/-- Cancel propagation holds of the registered hooks. -/
theorem registered_cancelCompensatesFirst : CancelCompensatesFirst Registry.hooks :=
  raiseRegistered.elim fun _ registered => cancelCompensatesFirst_of registered

/-- Failure holds of the registered hooks. -/
theorem registered_handlerFailure : HandlerFailure Registry.hooks :=
  raiseRegistered.elim fun _ registered => handlerFailure_of registered

/-! ## The lane relation across inputs -/

/-- `WellFormed` with the lane relation read under the registered hooks' Step context beside it. -/
def RegisteredFormed (program : Program) (s : State) : Prop :=
  WellFormed program s ∧ Formed (DependsIn Registry.hooks footprintReads footprintWrites program) s

/-- From a registered state a readiness unit never finds its readied join blocked (#196 L1): the join's record is the
one pending record of its completion position (`CompletionsApart`), which no record the run holds blocks (`RunsReadied`),
so `Compensation.ready`'s `compensation-join-blocked` check, kept as the executable guard, never fires. -/
theorem readied_join_unblocked {program : Program} {s : State} (holds : RegisteredFormed program s) {ctx : Ctx}
    (same : ctx.program = program)
    {owner : CompensationRun} (member : owner ∈ s.slots.compensation.runs)
    {completion : Issue} {record : Compensable} (readied : completion ∈ owner.readied)
    (found : owner.pending[completion]? = some record) :
    (owner.pending.values ++ owner.running.values).any (Feature.Compensation.precedes ctx record ·) = false := by
  subst same
  obtain ⟨witness, pending, free⟩ := holds.2.readied owner member completion readied
  cases Option.some.inj (found.symm.trans pending)
  exact List.any_eq_false.mpr fun other inside first =>
    free other inside ((precedes_dependsIn Registry.hooks ctx record other).mp first)

/-- From a registered state a readiness unit finds the pending record of a readied join (#196 L1), so
`Compensation.ready`'s `compensation-join-missing` check fires only for a join not readied, which its
`compensation-join-unreadied` check would refuse anyway. -/
theorem readied_join_found {program : Program} {s : State} (holds : RegisteredFormed program s)
    {owner : CompensationRun} (member : owner ∈ s.slots.compensation.runs) {completion : Issue}
    (readied : completion ∈ owner.readied) : ∃ record, owner.pending[completion]? = some record := by
  obtain ⟨witness, pending, -⟩ := holds.2.readied owner member completion readied
  exact ⟨witness, pending⟩

/-- The registered hooks keep `RegisteredFormed`: the other features' records from `WellFormed`'s and the lane's frame
instances (`formed_frameAlongside`, `formed_occursAlongside`, `formed_alongside`), the compensation hooks by what
`compensationKeeps_formed` proves of each. -/
theorem registeredFormed_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites RegisteredFormed :=
  Proofs.Step.registered_contract_of
    (featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps
      (fun program => formed_frameAlongside (DependsIn Registry.hooks footprintReads footprintWrites program) program)
      (fun program => formed_occursAlongside program (DependsIn Registry.hooks footprintReads footprintWrites program)))
    (Proofs.Step.multiInstanceKeeps_of fun program =>
      multiInstanceOps_alongside (formed_alongside (DependsIn Registry.hooks footprintReads footprintWrites program) program)
        (formed_occursAlongside program (DependsIn Registry.hooks footprintReads footprintWrites program)).instances
        (Proofs.Step.registeredOps_wellFormed.multiInstance program))
    registered_compensationKeeps Proofs.State.stateFacts

/-- `Step`'s phases keep `RegisteredFormed`. -/
theorem registeredFormed_phases : Laws.Step.Phases RegisteredFormed := by
  refine phases_alongside Proofs.Step.phases
    (fun program => formed_stepAlongside (DependsIn Registry.hooks footprintReads footprintWrites program) program
      (fun start s log run member record claimedRecord other claimedOther => ?blind))
    fun _ => Formed.reissue
  case blind =>
    unfold DependsIn Depends Laws.Compensation.Precedes Laws.Compensation.CompletedBefore
    simp only [Laws.State.renameCompensable_eq]

/-- Clearing an input's journal, intents, draft and writes keeps `RegisteredFormed`. -/
theorem registeredFormed_reset {program : Program} {s : State} (holds : RegisteredFormed program s)
    (committed : Laws.State.Committed s) :
    RegisteredFormed program { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder } :=
  ⟨Laws.State.reset_wellFormed holds.1 committed, holds.2.same rfl rfl rfl rfl (.refl _)⟩

/-- A start's fresh instance holds no record, run or trigger. -/
theorem formed_initial (precedes : Compensable → Compensable → Prop) (instanceId : String)
    (variables : List (String × Value)) (businessKey : Option String) :
    Formed precedes (State.initial instanceId variables businessKey) := by
  rw [Laws.State.initial_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [ClaimsApart, RetainedPresent, RunsUnfinished, CompletionsApart, RecordsKeyed, RunningChildren, Laws.State.Keyed.KeyedOn,
      completions, completionsIn, Laws.State.Keyed.empty_values,
      RunsSettled, RunsReadied, RunsKeyed, RecordsFilled, heldTriggers, queuedTriggers, Laws.State.allSignals,
      Laws.Step.triggersOf_nil]

/-- A committed input keeps `RegisteredFormed` under the registered hooks. -/
theorem registeredFormed_stepKeeps {program : Program} {input : Input} {before after : State}
    (holds : RegisteredFormed program before) (committed : Laws.State.Committed before) (rested : Laws.Step.Rested Registry.hooks program before)
    (ran : Step.step Registry.hooks program (some before) input = .ok after) :
    RegisteredFormed program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.running_keeps registeredFormed_contract registeredFormed_phases
    (Laws.Step.complete_keeps registeredFormed_contract registeredFormed_phases.toBodyPhases
      (formed_pipelinePhases (fun program => DependsIn Registry.hooks footprintReads footprintWrites program)
        Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing Proofs.Step.registered_keysAux (fun _ _ holds => holds.1) committed rested
    (registeredFormed_reset holds committed) ran

/-- A committed start makes a `RegisteredFormed` state under the registered hooks. -/
theorem registeredFormed_start {program : Program} {input : Input} {after : State}
    (ran : Step.step Registry.hooks program none input = .ok after) :
    RegisteredFormed program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps registeredFormed_contract registeredFormed_phases
    (Laws.Step.complete_keeps registeredFormed_contract registeredFormed_phases.toBodyPhases
      (formed_pipelinePhases (fun program => DependsIn Registry.hooks footprintReads footprintWrites program)
        Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing Proofs.Step.registered_keysAux (fun _ _ holds => holds.1)
    (fun _ _ => registeredFormed_reset)
    (fun instanceId variables businessKey => ⟨Proofs.Step.initial_wellFormed program instanceId variables businessKey,
      formed_initial _ instanceId variables businessKey⟩)
    (fun _ given => by simp at given) ran

/-- **The lane relation holds at every state the closure relation reaches** under the registered hooks, whichever enabled
unit runs at each step (`Concurrency.reaches_carries`, `Pick.free`), as `registeredFormed_stepKeeps` gives it over
`Step.settle`'s order. -/
theorem reaches_registeredFormed {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : RegisteredFormed ctx.program state) (between : Laws.Step.Between state) :
    RegisteredFormed ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries registeredFormed_contract registeredFormed_phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps registeredFormed_contract registeredFormed_phases.toBodyPhases
      (formed_pipelinePhases (fun program => DependsIn Registry.hooks footprintReads footprintWrites program)
        Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-- **A compensation run is created only for a distinct (scope, trigger)** (K5a), under every schedule: at any state the
closure relation reaches from a registered state, the compensation taken off the queue starts its run under a key no
run has (`compensationsFresh`), so the runs grow by exactly one (`FreshCall.startRun_size`). -/
theorem reaches_startRun_size {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : RegisteredFormed ctx.program state) (between : Laws.Step.Between state) {unit : UnitKey}
    {scope : ScopeOccurrenceId} {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId}
    {resume : Option Resume} (found : after.queuedSignals[unit]? = some (.compensate scope activity trigger leave resume))
    {run : CompensationRun} (inScope : run.scope = scope) (triggered : run.trigger = trigger) :
    ({ after with queuedSignals := after.queuedSignals.erase unit }.startRun run).slots.compensation.runMap.size =
      after.slots.compensation.runMap.size + 1 :=
  have reached := (reaches_registeredFormed reach holds between).1
  (compensationsFresh _ _ _ _ _ _ _ _ _ reached.1 reached.2 found).startRun_size inScope triggered

/-- A committed input keeps the lane relation under the registered hooks. -/
theorem registered_commits {program : Program} {before after : State}
    (commits : Commits Registry.hooks footprintReads footprintWrites program before after) :
    RegisteredFormed program after :=
  have ⟨⟨formed, committed, rested⟩, stepped⟩ := commits
  (registeredFormed_stepKeeps ⟨formed, stepped.1⟩ committed rested stepped.2.choose_spec).1

/-- No record a run claimed is retained again under the registered hooks. -/
theorem registered_claimsStayApart : ClaimsStayApart Registry.hooks footprintReads footprintWrites :=
  fun _ _ _ commits => (registered_commits commits).2.claims

/-- Every retained record lies in a present scope occurrence under the registered hooks. -/
theorem registered_retainedInPresentScopes : RetainedInPresentScopes Registry.hooks footprintReads footprintWrites :=
  fun _ _ _ commits => (registered_commits commits).2.retained

/-- No finished run is left after a committed input under the registered hooks. -/
theorem registered_noFinishedRunLeft : NoFinishedRunLeft Registry.hooks footprintReads footprintWrites :=
  fun _ _ _ commits => (registered_commits commits).2.unfinished

/-- A committed start keeps the lane relation under the registered hooks. -/
theorem registered_compensationsFormedAtStart :
    CompensationsFormedAtStart Registry.hooks footprintReads footprintWrites :=
  fun _ _ _ ran => (registeredFormed_start ran).1.2

/-- Every instance a committed population run holds keeps the lane relation under the registered hooks. -/
theorem registered_compensationsFormedInPopulation :
    CompensationsFormedInPopulation Registry.hooks footprintReads footprintWrites := fun _ _ _ ran member inside =>
  (Laws.Population.runStimuli_held
    (good := fun program s => RegisteredFormed program s ∧ Laws.State.Committed s ∧ Laws.Step.Rested Registry.hooks program s)
    ⟨fun _ _ _ _ holds stepped => registeredFormed_stepKeeps holds.1 holds.2.1 holds.2.2 stepped,
      fun _ _ _ ran => registeredFormed_start ran⟩
    ran member inside).1.2

/-! ## The queued readiness work (#196 L1b) -/

/-- **A closure keeps the pair** (`Step.settle`): from the hooks' obligations and the phases of `WellFormed`, by the
walk of `settle_carries`. -/
theorem settle_readied {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : ReadinessHooks hooks hookWrites) (phases : Laws.Step.Phases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog}
    {round : List SlotKey} {state : State}
    {after : State × Step.RunLog} (holds : ReadiedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log round state = .ok after) : ReadiedInv ctx.program after.1 ∧ Laws.Step.Between after.1 :=
  Laws.Step.settle_carries obligations.contract (phases_readied phases).toClosurePhases facts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_readied phases.toBodyPhases)
      (pipelinePhases_readied pipeline) facts)
    framing (fun _ _ held => held.1) fuel work log round state after holds between ran

/-- **The queued readiness work fits its run at every state the closure relation reaches** under the registered hooks,
whichever enabled unit runs, from their obligations (`ReadinessHooks`). -/
theorem reaches_readied (obligations : ReadinessHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : ReadiedInv ctx.program state) (between : Laws.Step.Between state) :
    ReadiedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries obligations.contract (phases_readied Proofs.Step.phases).toClosurePhases
    Proofs.State.stateFacts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_readied Proofs.Step.bodyPhases)
      (pipelinePhases_readied Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-- **A readiness unit any schedule runs finds what its work names** (#196 L1b): at every state the closure relation
reaches from a registered state whose queued readiness work fits, the work a readiness unit takes off the queue names,
in the run of its key that `Compensation.ready` finds, a readied join whose record is pending or the run's end while it
holds one running context (`queued_fits`), so none of `compensation-join-unreadied`, `compensation-join-missing` and
`compensation-end-unheld` fires. -/
theorem reaches_ready_fits (obligations : ReadinessHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (formed : RegisteredFormed ctx.program state) (fits : ReadinessFits state) (between : Laws.Step.Between state)
    {unit : UnitKey} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (found : after.queuedSignals[unit]? = some (.compensationReady scope trigger ordinal)) {owner : CompensationRun}
    (member : owner ∈ after.slots.compensation.runs) (keyed : owner.key = { scope, trigger }) :
    (∃ completion record, joinAt owner ordinal = some completion ∧ owner.readied.contains completion = true ∧
        owner.pending[completion]? = some record) ∨
      (joinAt owner ordinal = none ∧ ∃ context record, owner.running.toList = [(context, record)]) :=
  queued_fits (reaches_registeredFormed reach formed between).1.2 (reaches_readied obligations reach ⟨formed.1, fits⟩ between).1.2
    (Laws.State.mem_allSignals_of found) member keyed

/-! ## The readiness roots (#196 L2, the readiness half) -/

/-- **A closure keeps the readiness roots apart** (`Step.settle`), by the walk of `settle_carries`. -/
theorem settle_rooted {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : RootsHooks hooks hookWrites) (phases : Laws.Step.Phases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog}
    {round : List SlotKey} {state : State}
    {after : State × Step.RunLog} (holds : RootedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log round state = .ok after) : RootedInv ctx.program after.1 ∧ Laws.Step.Between after.1 :=
  Laws.Step.settle_carries obligations.contract (phases_rooted phases).toClosurePhases facts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_rooted phases.toBodyPhases)
      (pipelinePhases_rooted pipeline) facts)
    framing (fun _ _ held => held.1) fuel work log round state after holds between ran

/-- **The readiness roots stay apart at every state the closure relation reaches** under the registered hooks,
whichever enabled unit runs, from their obligations (`RootsHooks`). -/
theorem reaches_rooted (obligations : RootsHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : RootedInv ctx.program state) (between : Laws.Step.Between state) :
    RootedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries obligations.contract (phases_rooted Proofs.Step.phases).toClosurePhases
    Proofs.State.stateFacts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_rooted Proofs.Step.bodyPhases)
      (pipelinePhases_rooted Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-- **A closure keeps each batch to one body's finish** (`Step.settle`), by the walk of `settle_carries`. -/
theorem settle_finished {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : FinishHooks hooks hookWrites) (phases : Laws.Step.Phases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog}
    {round : List SlotKey} {state : State}
    {after : State × Step.RunLog} (holds : FinishedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log round state = .ok after) : FinishedInv ctx.program after.1 ∧ Laws.Step.Between after.1 :=
  Laws.Step.settle_carries obligations.contract (phases_finished phases).toClosurePhases facts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_finished phases.toBodyPhases)
      (pipelinePhases_finished pipeline) facts)
    framing (fun _ _ held => held.1) fuel work log round state after holds between ran

/-- **Each batch finishes at most one body at every state the closure relation reaches** under the registered hooks,
from their obligations (`FinishHooks`). -/
theorem reaches_finished (obligations : FinishHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : FinishedInv ctx.program state) (between : Laws.Step.Between state) :
    FinishedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries obligations.contract (phases_finished Proofs.Step.phases).toClosurePhases
    Proofs.State.stateFacts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_finished Proofs.Step.bodyPhases)
      (pipelinePhases_finished Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-! ## The readied joins' readiness work (#196, the closure end) -/

/-- **A closure keeps every readied join's readiness work placed** (`Step.settle`), by the walk of `settle_carries`. -/
theorem settle_queued {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : ReadiedHooks hooks hookWrites) (phases : Laws.Step.ClosurePhases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog}
    {round : List SlotKey} {state : State}
    {after : State × Step.RunLog} (holds : ReadiedQueuedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log round state = .ok after) :
    ReadiedQueuedInv ctx.program after.1 ∧ Laws.Step.Between after.1 :=
  Laws.Step.settle_carries obligations.contract (closurePhases_queued phases) facts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_queued phases.toBodyPhases)
      (pipelinePhases_queued pipeline) facts)
    framing (fun _ _ held => held.1) fuel work log round state after holds between ran

/-- **A closure that settles drained ran the readiness root of every join still readied** (#196): what `settle_queued`
keeps, read where nothing is queued and the seed issues again (`ReadiedQueued.ran`). -/
theorem settle_readiedRan {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : ReadiedHooks hooks hookWrites) (phases : Laws.Step.ClosurePhases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog}
    {round : List SlotKey} {state : State}
    {after : State × Step.RunLog} (holds : ReadiedQueuedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log round state = .ok after) (drained : after.1.queuedSignals = ∅)
    (unbatched : after.1.batchSignals = []) :
    ∀ run ∈ after.1.slots.compensation.runs, ∀ completion ∈ run.readied, ∀ key,
      Reaches run (run.joins.getD completion 0) key → after.1.transitions.contains key = true :=
  have kept := settle_queued obligations phases pipeline facts framing holds between ran
  kept.1.2.ran (by simp [Laws.State.allSignals, drained, unbatched]) kept.2.seeded

/-- **Every readied join's readiness work stays placed at every state the closure relation reaches** under the
registered hooks, whichever enabled unit runs, from their obligations (`ReadiedHooks`). -/
theorem reaches_queued (obligations : ReadiedHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : ReadiedQueuedInv ctx.program state) (between : Laws.Step.Between state) :
    ReadiedQueuedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries obligations.contract (closurePhases_queued Proofs.Step.phases.toClosurePhases)
    Proofs.State.stateFacts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_queued Proofs.Step.bodyPhases)
      (pipelinePhases_queued Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-- What a conclusion queues its batch from has `Q`: the notices and the write notice keep `inv`, journalling the draft
they leave turns it into `Q`, and each queued release keeps `Q`. -/
theorem concluded_keeps {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv : Program → State → Prop}
    {Q : State → Prop} (contract : Laws.Step.HookContract hooks hookWrites inv) {ctx : Ctx} {fresh writes : List WriteEvent}
    {journal : State → State} {state notified written : State} (holds : inv ctx.program state)
    (told : Laws.Step.Notified hooks ctx state notified)
    (offers : Laws.Step.Offers hooks ctx fresh writes journal notified written)
    (journalled : ∀ t, inv ctx.program t → Q (journal t))
    (queued : ∀ t occurrence, Q t → Q (t.signal (.release occurrence))) : Q written :=
  offers.keeps (fun _ wrote => contract.written _ _ _ _ (Laws.Step.notified_keeps
    (fun _ _ _ kept ran => contract.cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => (contract.processListen _ _ _ _ _ kept ran).1) holds told) wrote) journalled queued

/-- **A conclusion's readiness roots are fresh** (#196 L2, the readiness half): when the queued readiness work fits and
the readiness roots are apart at the state a conclusion starts from, under hooks that keep both, every root the
conclusion computes for a readiness work of its batch is queued nowhere and taken by no other signal of the batch
(`readyRoot_fresh`), so `Step.conclude` fails with `group-key-collision` only over finish roots
(`Laws.Step.conclude_collision`). -/
theorem conclude_readyRoot_fresh {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (readiness : ReadinessHooks hooks hookWrites) (rooted : RootsHooks hooks hookWrites)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {state notified written : State} {groups : List (Option UnitKey)}
    (fits : ReadiedInv ctx.program state) (roots : RootedInv ctx.program state)
    (told : Laws.Step.Notified hooks ctx state notified)
    (offers : Laws.Step.Offers hooks ctx (notified.writes.drop notified.draft.offered) notified.writes
      (Step.journalDraft unit cause element owner) notified written)
    (keyed : written.batchSignals.mapM (fun signal => Step.groupKey? ctx written (Step.signalWork hooks ctx signal)) = .ok groups)
    {index : Nat} {key : UnitKey} (found : groups[index]?.join = some key)
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (queued : written.batchSignals[index]? = some (.compensationReady scope trigger ordinal)) :
    key ∉ written.queuedSignals ∧ ∀ other, groups[other]?.join = some key → other = index :=
  have fitsW : ReadinessFits written := concluded_keeps readiness.contract fits told offers
    (fun _ held => by rw [Laws.Step.journalDraft_eq]; exact held.2.same) fun _ _ held => held.signal _
  have rootsW : ReadyRoots written := concluded_keeps rooted.contract roots told offers
    (fun _ held => by rw [Laws.Step.journalDraft_eq]; exact held.2.same) fun _ _ held => held.signal _
  readyRoot_fresh fitsW rootsW (Laws.Step.groupsRoots_of keyed) found queued

/-- **A conclusion's group roots are fresh** (#196 L2): under the pairs beside `WellFormed` for the queued readiness
work, for the readiness roots and for the bodies a batch finishes at the state a conclusion starts from, and hooks that
keep all three, a readiness root is fresh (`readyRoot_fresh`), a finish root is queued nowhere (`finishRoot_free`), no
finish root is a readiness root, and the batch finishes at most one body (`FinishesOnce`), so `Step.groupsFresh` holds
and `group-key-collision` (`Laws.Step.conclude_collision`) does not fire. -/
theorem conclude_groupsFresh {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (readiness : ReadinessHooks hooks hookWrites) (rooted : RootsHooks hooks hookWrites)
    (finishing : FinishHooks hooks hookWrites)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {state notified written : State} {groups : List (Option UnitKey)}
    (fits : ReadiedInv ctx.program state) (roots : RootedInv ctx.program state) (once : FinishedInv ctx.program state)
    (told : Laws.Step.Notified hooks ctx state notified)
    (offers : Laws.Step.Offers hooks ctx (notified.writes.drop notified.draft.offered) notified.writes
      (Step.journalDraft unit cause element owner) notified written)
    (keyed : written.batchSignals.mapM (fun signal => Step.groupKey? ctx written (Step.signalWork hooks ctx signal)) = .ok groups) :
    Step.groupsFresh written groups = true := by
  have fitsW : ReadinessFits written := concluded_keeps readiness.contract fits told offers
    (fun _ held => by rw [Laws.Step.journalDraft_eq]; exact held.2.same) fun _ _ held => held.signal _
  have rootsW : ReadyRoots written := concluded_keeps rooted.contract roots told offers
    (fun _ held => by rw [Laws.Step.journalDraft_eq]; exact held.2.same) fun _ _ held => held.signal _
  have groupsW := Laws.Step.groupsRoots_of keyed
  have onceW : FinishesOnce ctx.program written := concluded_keeps finishing.contract once told offers
    (fun _ held => by rw [Laws.Step.journalDraft_eq]; exact held.2.same) fun _ _ held => held.signal _
  have finishes : ∀ (i j : Nat) (a b : Signal), written.batchSignals[i]? = some a → written.batchSignals[j]? = some b →
      (Step.finishOf? ctx written (Step.signalWork hooks ctx a)).isSome = true →
      (Step.finishOf? ctx written (Step.signalWork hooks ctx b)).isSome = true → i = j :=
    fun _ _ _ _ first second finishesA finishesB =>
      onceW.index first second (finishing_of finishesA) (finishing_of finishesB)
  have finishedAt : ∀ (index : Nat) (key : UnitKey), groups[index]?.join = some key →
      (∃ scope element ordinal, UnitKey.finishUnit? scope element ordinal = some key) →
      ∃ signal, written.batchSignals[index]? = some signal ∧
        Step.finishKey? ctx written (Step.signalWork hooks ctx signal) = .ok (some key) := by
    intro index key found shaped
    obtain ⟨signal, queued, grouped⟩ := Laws.Step.groupKeys_each
      (holds := fun work key => Step.groupKey? ctx written work = .ok (some key)) (fun _ _ held => held) keyed index key found
    rcases Laws.Step.groupKey_split grouped with finished | ⟨-, readied⟩
    · exact ⟨signal, queued, finished⟩
    · obtain ⟨_, _, _, ready⟩ := Laws.Step.readyKey_rooted readied
      obtain ⟨_, _, _, finish⟩ := shaped
      exact absurd ready (Laws.State.finishUnit_ne_ready finish)
  refine Laws.Step.groupsFresh_of (fun index root found => ?_) (fun i j root first second => ?_)
  · rcases groupsW index root found with ⟨-, shaped⟩ | ⟨_, _, _, readinessAt⟩
    · obtain ⟨_, _, finished⟩ := finishedAt index root found shaped
      exact finishRoot_free finished
    · obtain ⟨queued, -⟩ := readinessAt
      exact Bool.eq_false_iff.mpr fun inside =>
        (readyRoot_fresh fitsW rootsW groupsW found queued).1 (Std.ExtTreeMap.mem_iff_contains.mpr inside)
  · rcases groupsW i root first with ⟨-, shapedI⟩ | ⟨_, _, _, readinessI⟩
    · rcases groupsW j root second with ⟨-, shapedJ⟩ | ⟨_, _, _, readinessJ⟩
      · obtain ⟨a, atI, finishedI⟩ := finishedAt i root first shapedI
        obtain ⟨b, atJ, finishedJ⟩ := finishedAt j root second shapedJ
        exact finishes i j a b atI atJ (Laws.Step.finishKey_finishes finishedI) (Laws.Step.finishKey_finishes finishedJ)
      · obtain ⟨queued, -⟩ := readinessJ
        exact (readyRoot_fresh fitsW rootsW groupsW second queued).2 i first
    · obtain ⟨queued, -⟩ := readinessI
      exact ((readyRoot_fresh fitsW rootsW groupsW first queued).2 j second).symm

section Fitting

/-! ## The queued readiness work fits (#196 L1b)

`ReadinessFits`' Q1 and Q2 across the states inside one compensation hook (`Fitted`): the work of every run that stands
lands, no key and ordinal is queued twice, every queued key's scope occurrence was issued, and every run's joins are
indexed (`Laws.Compensation.JoinsIndexed`), so a join's ordinal names it alone and the run's end, at the joins' size, names
none. `Compensation.advance` queues the readiness of the joins it marks readied, each at its own ordinal and none queued
before, since a queued work of the run named a join already readied; `Compensation.holdEnd` queues the run's end, which no
work of the run named while the context it leaves stood. Q3 holds of the work of a run that stands by the lane
relation's `TriggersApart`, and a hook that `Moves` keeps the work of a run gone keyed apart (`keyed_moved`). The
compensation hooks keep `FittedInv`, the relation with the lane relation beside it (`compensationKeeps_fitted`); the other
features' hooks and `Step`'s phases keeping it is #196's K5b item, which needs a hook contract that says what queued readiness
work a hook may meet, since today's is false of the registered hooks (`ReadinessHooks`).
-/

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ScopeIssued ScopeGrows allSignals)
open Kernel.Laws.Compensation (Keyed FirstOf JoinsIndexed Filled BeginsEach Missing)
open Kernel.Laws.Step (readiness?)

/-! ## A join's ordinal -/

theorem foldl_join_some {ordinal : Nat} {completion : Issue} : ∀ (entries : List (Issue × Nat)) (found : Option Issue),
    entries.foldl (fun found (entry : Issue × Nat) => if entry.2 == ordinal then some entry.1 else found) found =
      some completion → found = some completion ∨ (completion, ordinal) ∈ entries
  | [], _, held => .inl held
  | entry :: rest, found, held => by
    rw [List.foldl_cons] at held
    rcases foldl_join_some rest _ held with first | later
    · split at first
      · rename_i same
        cases first
        exact .inr (List.mem_cons.mpr (.inl (by rw [← beq_iff_eq.mp same])))
      · exact .inl first
    · exact .inr (List.mem_cons_of_mem _ later)

theorem foldl_join_isSome {ordinal : Nat} : ∀ (entries : List (Issue × Nat)) (found : Option Issue),
    (found.isSome ∨ ∃ entry ∈ entries, entry.2 = ordinal) →
      (entries.foldl (fun found (entry : Issue × Nat) => if entry.2 == ordinal then some entry.1 else found) found).isSome
  | [], _, held => by
    rcases held with some | ⟨_, inside, _⟩
    · exact some
    · cases inside
  | entry :: rest, found, held => by
    rw [List.foldl_cons]
    refine foldl_join_isSome rest _ ?_
    rcases held with some | ⟨other, inside, named⟩
    · split <;> simp [some]
    · rcases List.mem_cons.mp inside with rfl | later
      · simp [named]
      · exact .inr ⟨other, later, named⟩

/-- The join the work at `ordinal` names has that ordinal. -/
theorem joinAt_some {run : CompensationRun} {ordinal : Nat} {completion : Issue}
    (found : joinAt run ordinal = some completion) : run.joins[completion]? = some ordinal := by
  unfold joinAt at found
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at found
  rcases foldl_join_some _ none found with absurd | inside
  · cases absurd
  · exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside

/-- Under indexed joins, the work at a join's ordinal names that join. -/
theorem joinAt_of {run : CompensationRun} {ordinal : Nat} {completion : Issue} (indexed : JoinsIndexed run.joins)
    (joined : run.joins[completion]? = some ordinal) : joinAt run ordinal = some completion := by
  have some : (joinAt run ordinal).isSome := by
    unfold joinAt
    rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
    exact foldl_join_isSome _ none (.inr ⟨(completion, ordinal),
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr joined, rfl⟩)
  obtain ⟨other, named⟩ := Option.isSome_iff_exists.mp some
  rw [named, indexed.2 other completion ordinal (joinAt_some named) joined]

/-- Under indexed joins, the work at the joins' size names no join: it is the run's end. -/
theorem joinAt_size {run : CompensationRun} (indexed : JoinsIndexed run.joins) : joinAt run run.joins.size = none := by
  cases found : joinAt run run.joins.size with
  | none => rfl
  | some completion => exact absurd (indexed.1 _ _ (joinAt_some found)) (Nat.lt_irrefl _)

/-! ## What the states inside a hook keep -/

theorem readied_signal (s : State) (signal : Signal) :
    readied (s.signal signal) = readied s ++ (readiness? signal).toList := by
  rw [Laws.State.signal_eq, readied, Laws.State.allSignals_append, List.filterMap_append]
  cases named : readiness? signal <;> simp [readied, named]

/-- The queued readiness work that the states inside one compensation hook keep fitting (`ReadinessFits`' Q1 and Q2),
with the queued keys' scope occurrences issued (Q3's last clause) and the runs' joins indexed. -/
structure Fitted (s : State) : Prop where
  fits : ∀ work ∈ readied s, ∀ run ∈ s.slots.compensation.runs, run.key = work.1 → Fits s run work.2
  apart : (readied s).Nodup
  issued : ∀ work ∈ readied s, ScopeIssued s work.1.scope
  joins : ∀ run ∈ s.slots.compensation.runs, JoinsIndexed run.joins

/-- A run's work lands in a state whose scope occurrences stood before or were issued since. -/
theorem Fits.moved {s t : State} {run : CompensationRun} {ordinal : Nat} (fit : Fits s run ordinal)
    (scopes : ∀ x ∈ scopeIds t, x ∈ scopeIds s ∨ ¬ ScopeIssued s x) (grows : ScopeGrows s t) : Fits t run ordinal := by
  rcases fit with joined | ⟨length, idle, context, ⟨record, running, left, issued⟩⟩
  · exact .inl joined
  · refine .inr ⟨length, idle, context, record, running, fun inside => ?_, grows.issued issued⟩
    rcases scopes context inside with old | fresh
    · exact left old
    · exact fresh issued

/-- `Fitted` carries over to a state queuing the same readiness work, whose scope occurrences stood before or were
issued since, whose issues grew and whose runs it had. -/
theorem Fitted.move {s t : State} (fitted : Fitted s) (same : readied t = readied s)
    (scopes : ∀ x ∈ scopeIds t, x ∈ scopeIds s ∨ ¬ ScopeIssued s x) (grows : ScopeGrows s t)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs) : Fitted t := by
  refine ⟨fun work member run inside keyed => ?_, same ▸ fitted.apart, fun work member => ?_,
    fun run inside => fitted.joins run (runs run inside)⟩
  · rw [same] at member
    exact (fitted.fits work member run (runs run inside) keyed).moved scopes grows
  · rw [same] at member
    exact grows.issued (fitted.issued work member)

/-- Queuing a signal that names no readiness work keeps `Fitted`. -/
theorem Fitted.signal {s : State} (fitted : Fitted s) {signal : Signal} (quiet : readiness? signal = none) :
    Fitted (s.signal signal) := by
  have same : readied (s.signal signal) = readied s := by rw [readied_signal, quiet]; simp
  refine fitted.move same (fun x inside => .inl ?_) ?_ fun run inside => ?_
  · rwa [Laws.State.signal_eq] at inside
  · rw [Laws.State.signal_eq]; exact .of_same rfl rfl (.of_eq rfl)
  · rwa [Laws.State.signal_eq] at inside

/-- `Fitted` carries over to a state `Moves` to, queuing the same readiness work, whose runs are `s`'s or runs of a key no
queued work has, with their joins indexed. -/
theorem Fitted.grown {s t : State} (fitted : Fitted s) (same : readied t = readied s)
    (scopes : ∀ x ∈ scopeIds t, x ∈ scopeIds s ∨ ¬ ScopeIssued s x) (grows : ScopeGrows s t)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨
      (JoinsIndexed run.joins ∧ ∀ work ∈ readied s, run.key ≠ work.1)) : Fitted t := by
  refine ⟨fun work member run inside keyed => ?_, same ▸ fitted.apart, fun work member => ?_, fun run inside => ?_⟩
  · rw [same] at member
    rcases runs run inside with old | ⟨-, apart⟩
    · exact (fitted.fits work member run old keyed).moved scopes grows
    · exact absurd keyed (apart work member)
  · rw [same] at member
    exact grows.issued (fitted.issued work member)
  · rcases runs run inside with old | ⟨indexed, -⟩
    · exact fitted.joins run old
    · exact indexed

/-- A state `Moves` to with the same readiness work queued keeps `Fitted` where every run it adds is indexed and keyed
apart from the queued work. -/
theorem Fitted.added {s t : State} (fitted : Fitted s) (moves : Moves s t) (same : readied t = readied s)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨
      (JoinsIndexed run.joins ∧ ∀ work ∈ readied s, run.key ≠ work.1)) : Fitted t :=
  fitted.grown same (fun x inside => by
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
    rcases moves.scopes entry member with old | fresh
    · exact .inl (List.mem_map.mpr ⟨entry, old, rfl⟩)
    · exact .inr fresh) moves.grows runs

/-- A state `Moves` to with the same readiness work queued and some of the runs keeps `Fitted`. -/
theorem Fitted.moves {s t : State} (fitted : Fitted s) (moves : Moves s t) (same : readied t = readied s)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs) : Fitted t :=
  fitted.added moves same fun run inside => .inl (runs run inside)

/-- A map whose keys but `context` are gone holds `context` alone. -/
theorem toList_single {running : TreeMap ScopeOccurrenceId Compensable compare} {context : ScopeOccurrenceId}
    (held : context ∈ running.keys) (rest : running.erase context = ∅) :
    ∃ record, running.toList = [(context, record)] := by
  obtain ⟨record, found⟩ := getElem?_of_mem (Std.ExtTreeMap.mem_keys.mp held)
  have every : ∀ entry ∈ running.toList, entry = (context, record) := fun ⟨k, v⟩ inside => by
    have at_ := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
    by_cases same : compare context k = .eq
    · obtain rfl := Std.LawfulEqOrd.eq_of_compare same
      rw [found] at at_
      cases at_
      rfl
    · have erased : (running.erase context)[k]? = some v := by
        simp only [Std.ExtTreeMap.getElem?_erase, same, ↓reduceIte]
        exact at_
      rw [rest] at erased
      simp at erased
  refine ⟨record, ?_⟩
  have member : (context, record) ∈ running.toList := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  have apart := Std.ExtTreeMap.distinct_keys_toList (t := running)
  generalize running.toList = entries at every member apart
  match entries, every, member, apart with
  | [], _, inside, _ => cases inside
  | [entry], every, _, _ => rw [every entry List.mem_cons_self]
  | first :: second :: _, every, _, pairwise =>
    have split := (List.pairwise_cons.mp pairwise).1 second List.mem_cons_self
    rw [every first List.mem_cons_self, every second (List.mem_cons_of_mem _ List.mem_cons_self)] at split
    exact absurd (Std.ReflCmp.compare_self (cmp := compare)) split

/-! ## Each operation -/

/-- What a hook's state `t` queues beyond `s`'s readiness work is the work of a run `t` holds. -/
def Grew (s t : State) : Prop :=
  ∀ work ∈ readied t, work ∈ readied s ∨ ∃ run ∈ t.slots.compensation.runs, run.key = work.1

/-- What a hook's state `t` queues beyond `s`'s readiness work is of the run `key` or of a scope occurrence `s` never
issued: what the begin of a handler or of a group, whose nested run ends in no advance that begins it, queues. -/
def Inside (s t : State) (key : Option RunKey) : Prop :=
  ∀ work ∈ readied t, work ∈ readied s ∨ some work.1 = key ∨ ¬ ScopeIssued s work.1.scope

theorem Grew.same {s t : State} (same : readied t = readied s) : Grew s t := fun _ member =>
  .inl (same ▸ member)

theorem Inside.same {s t : State} (same : readied t = readied s) (key : Option RunKey) : Inside s t key :=
  fun _ member => .inl (same ▸ member)

/-- Entering a context in a tame state keeps `Fitted`: it queues nothing and holds the runs. -/
theorem Fitted.entered {s : State} (fitted : Fitted s) (tame : Tame s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value)) :
    Fitted (s.enterScope element parent locals none).1 ∧ readied (s.enterScope element parent locals none).1 = readied s := by
  obtain ⟨-, slots, -, ⟨-, -, signals⟩⟩ := entered_eq s element parent locals
  obtain ⟨unissued, -, grows⟩ := entered_fresh tame element stands locals
  have same : readied (s.enterScope element parent locals none).1 = readied s := by rw [readied, signals]; rfl
  refine ⟨fitted.move same (fun x inside => ?_) grows fun run inside => by rwa [slots] at inside, same⟩
  rcases (entered_scopeIds tame element stands locals x).mp inside with old | rfl
  · exact .inl old
  · exact .inr unissued

/-- Queuing the readiness work at `ordinal` of the key `{ scope, trigger }`, queued nowhere yet, in an issued scope
occurrence, keeps `Fitted` where it lands in every run of that key. -/
theorem Fitted.queue {s : State} (fitted : Fitted s) {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (fresh : (({ scope, trigger } : RunKey), ordinal) ∉ readied s) (issued : ScopeIssued s scope)
    (fit : ∀ run ∈ s.slots.compensation.runs, run.key = { scope, trigger } → Fits s run ordinal) :
    Fitted (s.signal (.compensationReady scope trigger ordinal)) := by
  have queued : readied (s.signal (.compensationReady scope trigger ordinal)) = readied s ++ [(({ scope, trigger } : RunKey), ordinal)] := by
    rw [readied_signal]; rfl
  have scopes : ∀ x ∈ scopeIds (s.signal (.compensationReady scope trigger ordinal)), x ∈ scopeIds s ∨ ¬ ScopeIssued s x :=
    fun x inside => .inl (by rwa [Laws.State.signal_eq] at inside)
  have grows : ScopeGrows s (s.signal (.compensationReady scope trigger ordinal)) := by
    rw [Laws.State.signal_eq]; exact .of_same rfl rfl (.of_eq rfl)
  have runs : (s.signal (.compensationReady scope trigger ordinal)).slots.compensation.runs = s.slots.compensation.runs := by
    rw [Laws.State.signal_eq]
  refine ⟨fun work member run inside keyed => ?_, ?_, fun work member => ?_, fun run inside => fitted.joins run (runs ▸ inside)⟩
  · rw [runs] at inside
    rw [queued] at member
    rcases List.mem_append.mp member with old | new
    · exact (fitted.fits work old run inside keyed).moved scopes grows
    · obtain rfl := List.mem_singleton.mp new
      exact (fit run inside keyed).moved scopes grows
  · rw [queued]
    exact List.nodup_append.mpr ⟨fitted.apart, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun a old b new same => by
      obtain rfl := List.mem_singleton.mp new
      exact fresh (same ▸ old)⟩
  · rw [queued] at member
    rcases List.mem_append.mp member with old | new
    · exact grows.issued (fitted.issued work old)
    · obtain rfl := List.mem_singleton.mp new
      exact grows.issued issued

/-- A run whose queued work names only readied joins keeps it landing with a context taken off it. -/
theorem Fitted.unhold {s : State} (fitted : Fitted s) (owner : CompensationRun) (context : ScopeOccurrenceId)
    (joined : ∀ work ∈ readied s, ∀ run ∈ s.slots.compensation.runs, run.key = owner.key → run.key = work.1 →
      ∃ completion, joinAt run work.2 = some completion ∧ completion ∈ run.readied) :
    Fitted (s.unholdRun owner.key context) := by
  have trims := unhold_trims owner context
  have shape := unhold_mapped s owner context
  rw [unholdRun_stored]
  have same : readied (stored s (s.slots.compensation.unholdContext owner.key context)) = readied s := rfl
  have grows : ScopeGrows s (stored s (s.slots.compensation.unholdContext owner.key context)) := .of_same rfl rfl (.of_eq rfl)
  refine ⟨fun work member run inside keyed => ?_, same ▸ fitted.apart, fun work member => grows.issued (fitted.issued work (same ▸ member)),
    fun run inside => ?_⟩
  · rw [same] at member
    rw [shape, mapped_runs s trims] at inside
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp inside
    have sourceKeyed : source.key = work.1 := by
      rw [← keyed, Laws.State.key_eq_iff]; exact ⟨(trims.sameScope source).symm, (trims.sameTrigger source).symm⟩
    split
    · rename_i isOwner
      have ownerSame : source.key = owner.key := by
        rw [Laws.State.key_eq_iff]; exact (Laws.Compensation.isRun_iff _ _ source).1 isOwner
      obtain ⟨completion, at_, readiedIn⟩ := joined work member source sourceIn ownerSame sourceKeyed
      exact .inl ⟨completion, at_, readiedIn⟩
    · exact (fitted.fits work member source sourceIn sourceKeyed).moved (fun x inside => .inl inside) grows
  · rw [shape, mapped_runs s trims] at inside
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp inside
    split
    · exact fitted.joins source sourceIn
    · exact fitted.joins source sourceIn

/-! ## The fuel induction -/

/-- What `Compensation.advance` keeps at `fuel` of the queued readiness work, and, where its run `waits` with a record
pending, so ends in no advance, that it queues no work but its run's and that of contexts it entered. -/
def AdvanceFits (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ (waits : Prop) scope trigger s t, Tame s → RunsReadied precedes s → scope ∈ scopeIds s → AdvanceFree s scope trigger →
    Carried False [] s → (waits → ∀ run ∈ s.slots.compensation.runs, Keyed scope trigger run → run.pending ≠ ∅) →
    Fitted s → Feature.Compensation.advance ctx scope trigger s fuel = .ok t →
    Fitted t ∧ Grew s t ∧ (waits → Inside s t (some { scope, trigger }))

/-- What `Compensation.release` keeps at `fuel` of the queued readiness work. -/
def ReleaseFits (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ context owner s t, Tame s → RunsReadied precedes s → context ∈ scopeIds s → FreeRuns s →
    s.slots.compensation.holder? context = some owner → Carried False [] s → Fitted s →
    Feature.Compensation.release ctx context owner s fuel = .ok t → Fitted t ∧ Grew s t

/-- What `Compensation.beginHandler` keeps at `fuel` of the queued readiness work, queuing none but in the contexts it
enters. -/
def BeginFits (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ trigger scope s record t context, Tame s → RunsReadied precedes s → scope ∈ scopeIds s →
    (∃ run ∈ s.slots.compensation.runs, run.trigger = trigger) → Free s [record] → Filled record → Carried False [] s →
    Fitted s → Feature.Compensation.beginHandler ctx trigger scope s record fuel = .ok (t, context) →
    Fitted t ∧ Grew s t ∧ Inside s t none

theorem carried_false {opening : List ScopeOccurrenceId} {s : State} (carried : Carried False opening s) :
    Carried False [] s :=
  ⟨False.elim, carried.filled, carried.indexed⟩

/-- `Compensation.beginHandler` keeps what `BeginFits` says, given what the advance of a group's nested run does. -/
theorem begin_fits {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (advances : AdvanceFits precedes ctx less) : BeginFits precedes ctx (less + 1) := by
  intro trigger scope s record t context tame ready stands source free filled carried fitted ran
  obtain ⟨less', entered, began, ⟨facts, same, rfl, begun⟩⟩ := Laws.Compensation.beginHandler_spec ran
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  have written : ∀ {u : State}, Fitted u → Grew s u → Inside s u none →
      Fitted (u.recordWrites facts) ∧ Grew s (u.recordWrites facts) ∧ Inside s (u.recordWrites facts) none := by
    intro u kept grew inside
    have same : readied (u.recordWrites facts) = readied u := by rw [Laws.State.recordWrites_eq]; rfl
    refine ⟨kept.moves (moves_recordWrites u facts) same fun run member => by rwa [Laws.State.recordWrites_eq] at member,
      fun work member => ?_, fun work member => inside work (same ▸ member)⟩
    rcases grew work (same ▸ member) with old | ⟨run, member, keyed⟩
    · exact .inl old
    · exact .inr ⟨run, by rwa [Laws.State.recordWrites_eq], keyed⟩
  rcases begun with ⟨group, entering, advanced⟩ | ⟨handler, element, _, ⟨_, rest⟩⟩
  · obtain ⟨unissued, -, grows⟩ := entered_fresh tame record.subject stands record.snapshot.toList
    obtain ⟨enteredFits, enteredSame⟩ := fitted.entered tame record.subject stands record.snapshot.toList
    obtain ⟨tame', readied', stands', ⟨free', opening', waits, keys⟩⟩ :=
      nested_opened (ctx := ctx) (trigger := trigger) tame ready stands free filled group carried entering
    rw [entering] at unissued grows enteredFits enteredSame
    have distinct : (((Feature.Compensation.begunChildren record context).mergeSort
        (Feature.Compensation.retainedBefore ctx)).map (·.completion)).Nodup :=
      ((List.mergeSort_perm _ _).map _).nodup_iff.mpr
        ((begunChildren_nodup context free.1).sublist (map_completion_sublist _))
    have moves := moves_withRun (run := nestedRun ctx trigger record context) tame record.subject stands
      record.snapshot.toList rfl (let ⟨run, member, named⟩ := source; ⟨run, member, named⟩)
    rw [entering] at moves
    have nestedSame : readied (withRun entered (nestedRun ctx trigger record context)) = readied s := enteredSame
    have nestedFits : Fitted (withRun entered (nestedRun ctx trigger record context)) := by
      refine fitted.added moves nestedSame fun run inside => ?_
      simp only [withRun, stored, Laws.State.putRun_runs] at inside
      rcases Laws.State.mem_put_or inside with old | rfl
      · exact .inl (by
          have kept : entered.slots.compensation.runs = s.slots.compensation.runs := by
            rw [← (entered_eq s record.subject scope record.snapshot.toList).2.1, entering]
          rw [← kept]; exact old)
      · exact .inr ⟨Laws.Compensation.joinsOf_indexed distinct, fun work member keyed => unissued (by
          have issued := fitted.issued work member
          rw [← keyed, Laws.State.key_mk] at issued
          exact issued)⟩
    rw [storeRun_stored] at advanced
    obtain ⟨fits', grew, inside⟩ := advances True context trigger _ began tame' readied' stands' free'
      (carried_false opening') (fun _ => waits) nestedFits advanced
    refine written fits' (fun work member => ?_) fun work member => ?_
    · rcases grew work member with old | made
      · exact .inl (nestedSame ▸ old)
      · exact .inr made
    · rcases inside trivial work member with old | named | fresh
      · exact .inl (nestedSame ▸ old)
      · exact .inr (.inr fun issued => unissued (by
          rw [Option.some.injEq] at named
          rw [named] at issued
          exact issued))
      · exact .inr (.inr fun issued => fresh (moves.grows.issued issued))
  · obtain ⟨_, _, entering, rfl⟩ := rest
    obtain ⟨enteredFits, enteredSame⟩ := fitted.entered tame handler stands record.snapshot.toList
    have issuer := entered_issuer tame.issuer handler scope record.snapshot.toList
    rw [entering] at enteredFits enteredSame issuer
    have retainedSame : readied (entered.retain [] (Feature.Compensation.begunChildren record context)) = readied s := by
      rw [retain_stored]; exact enteredSame
    have retainedFits : Fitted (entered.retain [] (Feature.Compensation.begunChildren record context)) := by
      rw [retain_stored]
      exact enteredFits.move rfl (fun x inside => .inl inside) (.of_same rfl rfl (.of_eq rfl)) fun run inside => inside
    have retainedIssuer : Laws.State.IssuerFresh (entered.retain [] (Feature.Compensation.begunChildren record context)) := by
      rw [retain_stored]; exact issuer.same rfl rfl rfl rfl
    refine written ?_ (Grew.same ?_) (Inside.same ?_ none) <;> split
    · obtain ⟨scopeMap, -, -, ⟨signals, -⟩⟩ := Laws.State.openHandlerJob_kept
        (entered.retain [] (Feature.Compensation.begunChildren record context)) _ _ handler context
      obtain ⟨-, slots⟩ := Laws.State.openHandlerJob_shape
        (entered.retain [] (Feature.Compensation.begunChildren record context)) _ _ handler context
      exact retainedFits.move (by rw [readied, signals]; rfl)
        (fun x inside => .inl (by rwa [scopeIds, Laws.State.scopes_congr scopeMap] at inside))
        (Laws.State.openHandlerJob_grows retainedIssuer _ _ handler context).2 fun run inside => by rwa [slots] at inside
    · exact retainedFits.signal rfl
    · obtain ⟨-, -, -, ⟨signals, -⟩⟩ := Laws.State.openHandlerJob_kept
        (entered.retain [] (Feature.Compensation.begunChildren record context)) _ _ handler context
      rw [readied, signals]; exact retainedSame
    · rw [readied_signal]; exact (List.append_nil _).trans retainedSame
    · obtain ⟨-, -, -, ⟨signals, -⟩⟩ := Laws.State.openHandlerJob_kept
        (entered.retain [] (Feature.Compensation.begunChildren record context)) _ _ handler context
      rw [readied, signals]; exact retainedSame
    · rw [readied_signal]; exact (List.append_nil _).trans retainedSame

/-- `Compensation.release` keeps what `ReleaseFits` says, given what the advance it runs does: no queued work of the run
holding a context that stands is the run's end, so the end `Compensation.holdEnd` queues is new, and taking the context
off the run keeps its works landing at readied joins. -/
theorem release_fits {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (advances : AdvanceFits precedes ctx less) : ReleaseFits precedes ctx (less + 1) := by
  intro context owner s t tame ready stands free found carried fitted ran
  have held := Laws.Compensation.Holds.of_holder? found
  have running : context ∈ owner.running.keys := Laws.Compensation.holds_iff_keys.mp held.2
  have joined : ∀ work ∈ readied s, ∀ run ∈ s.slots.compensation.runs, run.key = owner.key → run.key = work.1 →
      ∃ completion, joinAt run work.2 = some completion ∧ completion ∈ run.readied :=
    fun work member run inside same keyed => by
      obtain rfl := run_unique inside held.1 same
      rcases fitted.fits work member run inside keyed with joined | ⟨-, -, other, ⟨record, only, left, -⟩⟩
      · exact joined
      · rw [← Std.ExtTreeMap.map_fst_toList_eq_keys, only] at running
        have same := List.mem_singleton.mp running
        rw [same] at stands
        exact absurd stands left
  have leftSame : readied (s.leaveScope ctx.positionLe context) = readied s := by
    rw [readied, Laws.State.allSignals_leaveScope]; rfl
  have leftFits : Fitted (s.leaveScope ctx.positionLe context) :=
    fitted.moves (moves_left tame.scopesKeyed context) leftSame fun run inside => (left_runs s context).subset inside
  obtain ⟨less', same, ⟨ends, rfl⟩ | advancing⟩ := Laws.Compensation.release_spec ran
  · obtain ⟨idle, alone⟩ := Laws.Compensation.endsRun_spec ends
    obtain ⟨record, only⟩ := toList_single running alone
    rw [Laws.Compensation.holdEnd_eq]
    have grows := Laws.State.leaveScope_grows (le := ctx.positionLe) tame.scopesKeyed context
    have issued : ScopeIssued s context := by
      obtain ⟨entry, member, rfl⟩ := List.mem_map.mp stands
      exact tame.scopes entry member
    have gone : context ∉ scopeIds (s.leaveScope ctx.positionLe context) := fun inside => by
      rw [scopeIds, (Laws.State.leaveScope_compensation (le := ctx.positionLe) tame.scopesKeyed context).2.1] at inside
      obtain ⟨entry, member, named⟩ := List.mem_map.mp inside
      simp [List.mem_filter, named] at member
    have ownerKey : owner.key = { scope := owner.scope, trigger := owner.trigger } := Laws.State.key_mk owner
    refine ⟨leftFits.queue (fun queued => ?_) (grows.issued (tame.runsIssued owner held.1)) fun run inside keyed => ?_,
      fun work member => ?_⟩
    · rw [leftSame] at queued
      obtain ⟨completion, at_, -⟩ := joined _ queued owner held.1 rfl ownerKey
      rw [joinAt_size (fitted.joins owner held.1)] at at_
      cases at_
    · obtain rfl := run_unique ((left_runs s context).subset inside) held.1 (keyed.trans ownerKey.symm)
      exact .inr ⟨joinAt_size (fitted.joins _ held.1), idle, context, record, only, gone, grows.issued issued⟩
    · rw [readied_signal] at member
      rcases List.mem_append.mp member with old | new
      · exact .inl (leftSame ▸ old)
      · simp only [Laws.Step.readiness?_compensationReady, Option.toList_some, List.mem_singleton] at new
        refine .inr ⟨owner, ?_, by rw [new]; exact ownerKey⟩
        rw [Laws.State.signal_eq]
        exact owner_left tame stands found
  · obtain rfl : less' = less := (Nat.succ.inj same).symm
    have unheld := leftFits.unhold owner context fun work member run inside same keyed =>
      joined work (leftSame ▸ member) run ((left_runs s context).subset inside) same keyed
    obtain ⟨tame', ready', stands', free'⟩ := release_advances tame ready stands free found
    have carried' := (carried.left (le := ctx.positionLe) tame context).unhold owner context False.elim
    obtain ⟨fits', grew, -⟩ := advances False owner.scope owner.trigger _ t tame' ready' stands' free' carried'
      False.elim unheld advancing
    exact ⟨fits', fun work member => (grew work member).imp_left fun old => by
      rw [unholdRun_stored] at old
      rw [← leftSame]
      exact old⟩

/-- Beginning the handlers of `started` one after another keeps `Fitted`, queuing no work but in the contexts entered. -/
theorem chain_fits {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (keeps : BeginKept precedes ctx less) (begins : BeginFits precedes ctx less) (holds : BeginHeld False precedes ctx less)
    {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {s t : State} {started : List (ScopeOccurrenceId × Compensable)}
    (chain : BeginsEach (fun current record => Feature.Compensation.beginHandler ctx trigger scope current record less)
      s started t) (tame : Tame s) (ready : RunsReadied precedes s) (stands : scope ∈ scopeIds s)
    (source : ∃ run ∈ s.slots.compensation.runs, run.trigger = trigger) (free : Free s (started.map (·.2)))
    (filled : ∀ record ∈ started.map (·.2), Filled record) (carried : Carried False [] s) (fitted : Fitted s) :
    Fitted t ∧ Grew s t ∧ Inside s t none := by
  induction chain with
  | nil => exact ⟨fitted, Grew.same rfl, Inside.same rfl none⟩
  | cons began tail ih =>
    rename_i current next final context record later
    obtain ⟨freeHead, freeRest, apartRest⟩ := Free.cons free
    have first := keeps _ _ _ _ _ _ tame ready stands source freeHead began
    have filledHead := filled _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
    have head := begins _ _ _ _ _ _ tame ready stands source freeHead filledHead carried fitted began
    have carriedHead := carried_false ((holds _ _ _ _ _ tame ready stands source freeHead filledHead carried).1 _ _ began)
    obtain ⟨run, member, named⟩ := source
    have standsHead : scope ∈ scopeIds next := by
      obtain ⟨entry, inside, same⟩ := List.mem_map.mp stands
      exact List.mem_map.mpr ⟨entry, first.scopesKept entry inside, same⟩
    have freeTail : Free next (later.map (·.2)) := ⟨freeRest.1, fun other inside held => by
      rcases first.grown other inside with old | new
      · exact freeRest.2 other old held
      · exact apartRest _ new held⟩
    have rest := ih first.tame (ready.of_runs first.runs) standsHead ⟨run, first.kept run member, named⟩ freeTail
      (fun record inside => filled record (List.mem_cons_of_mem _ inside)) carriedHead head.1
    have tailFormed := chain_formed keeps tail first.tame (ready.of_runs first.runs) standsHead
      ⟨run, first.kept run member, named⟩ freeTail
    refine ⟨rest.1, fun work inside => ?_, fun work inside => ?_⟩
    · rcases rest.2.1 work inside with middle | made
      · rcases head.2.1 work middle with old | ⟨other, otherIn, keyed⟩
        · exact .inl old
        · exact .inr ⟨other, tailFormed.kept other otherIn, keyed⟩
      · exact .inr made
    · rcases rest.2.2 work inside with middle | named | fresh
      · exact head.2.2 work middle
      · cases named
      · exact .inr (.inr fun issued => fresh (first.moves.grows.issued issued))

/-- Storing a run under the key of `old` keeps `Fitted` where every queued work landing in `old` lands in it. -/
theorem Fitted.put {u : State} (fitted : Fitted u) {old next : CompensationRun} (member : old ∈ u.slots.compensation.runs)
    (keyed : next.key = old.key) (joins : JoinsIndexed next.joins)
    (fits : ∀ work ∈ readied u, work.1 = old.key → Fits u old work.2 → Fits u next work.2)
    (reporting : List ScopeOccurrenceId) :
    Fitted (stored u (u.slots.compensation.putRun next) reporting) := by
  have same : readied (stored u (u.slots.compensation.putRun next) reporting) = readied u := rfl
  have grows : ScopeGrows u (stored u (u.slots.compensation.putRun next) reporting) := .of_same rfl rfl (.of_eq rfl)
  refine ⟨fun work inside run present runKeyed => ?_, same ▸ fitted.apart,
    fun work inside => grows.issued (fitted.issued work (same ▸ inside)), fun run present => ?_⟩
  · rw [stored_putRun_runs] at present
    rcases Laws.State.mem_put_or present with was | rfl
    · exact (fitted.fits work (same ▸ inside) run was runKeyed).moved (fun x inside => .inl inside) grows
    · exact (fits work (same ▸ inside) (runKeyed.symm.trans keyed)
        (fitted.fits work (same ▸ inside) old member (keyed.symm.trans runKeyed))).moved
        (fun x inside => .inl inside) grows
  · rw [stored_putRun_runs] at present
    rcases Laws.State.mem_put_or present with was | rfl
    · exact fitted.joins run was
    · exact joins

/-- Queuing, one after another, the readiness of the joins `marks` of the run `next`, readied and queued nowhere yet,
each at its own ordinal, keeps `Fitted` and the slots, and queues no other work. -/
theorem Fitted.readies {next : CompensationRun} : ∀ (marks : List Issue) (u : State), Fitted u →
    next ∈ u.slots.compensation.runs → ScopeIssued u next.scope → marks.Nodup →
    (∀ c ∈ marks, c ∈ next.readied ∧ next.joins.contains c = true) →
    (∀ c ∈ marks, (next.key, next.joins.getD c 0) ∉ readied u) →
    Fitted (marks.foldl (fun current c =>
        current.signal (.compensationReady next.scope next.trigger (next.joins.getD c 0))) u) ∧
      (marks.foldl (fun current c =>
        current.signal (.compensationReady next.scope next.trigger (next.joins.getD c 0))) u).slots = u.slots ∧
      ∀ work ∈ readied (marks.foldl (fun current c =>
        current.signal (.compensationReady next.scope next.trigger (next.joins.getD c 0))) u),
        work ∈ readied u ∨ work.1 = next.key
  | [], _, fitted, _, _, _, _, _ => ⟨fitted, rfl, fun _ member => .inl member⟩
  | c :: rest, u, fitted, member, issued, distinct, marked, fresh => by
    rw [List.foldl_cons]
    have indexed := fitted.joins next member
    have ordinal : next.joins[c]? = some (next.joins.getD c 0) :=
      Std.ExtTreeMap.getElem?_eq_some_getD_of_contains (marked c List.mem_cons_self).2
    have key : next.key = { scope := next.scope, trigger := next.trigger } := Laws.State.key_mk next
    have queued := fitted.queue (scope := next.scope) (trigger := next.trigger) (ordinal := next.joins.getD c 0)
      (by rw [← key]; exact fresh c List.mem_cons_self) issued fun run inside keyed => by
        obtain rfl := run_unique inside member (keyed.trans key.symm)
        exact .inl ⟨c, joinAt_of indexed ordinal, (marked c List.mem_cons_self).1⟩
    have slots : (u.signal (.compensationReady next.scope next.trigger (next.joins.getD c 0))).slots = u.slots := by
      rw [Laws.State.signal_eq]
    have grows : ScopeGrows u (u.signal (.compensationReady next.scope next.trigger (next.joins.getD c 0))) := by
      rw [Laws.State.signal_eq]; exact .of_same rfl rfl (.of_eq rfl)
    have readiedEq : readied (u.signal (.compensationReady next.scope next.trigger (next.joins.getD c 0))) =
        readied u ++ [(next.key, next.joins.getD c 0)] := by
      rw [readied_signal, key]; rfl
    obtain ⟨fits, kept, grew⟩ := Fitted.readies rest _ queued (by rw [slots]; exact member) (grows.issued issued)
      (List.nodup_cons.mp distinct).2 (fun c' inside => marked c' (List.mem_cons_of_mem _ inside))
      fun c' inside queued' => by
        rw [readiedEq] at queued'
        rcases List.mem_append.mp queued' with old | new
        · exact fresh c' (List.mem_cons_of_mem _ inside) old
        · have same := (Prod.mk.inj (List.mem_singleton.mp new)).2
          have ordinal' : next.joins[c']? = some (next.joins.getD c' 0) :=
            Std.ExtTreeMap.getElem?_eq_some_getD_of_contains (marked c' (List.mem_cons_of_mem _ inside)).2
          rw [same] at ordinal'
          exact (List.nodup_cons.mp distinct).1 (indexed.2 c' c _ ordinal' ordinal ▸ inside)
    refine ⟨fits, kept.trans slots, fun work inside => ?_⟩
    rcases grew work inside with old | named
    · rw [readiedEq] at old
      rcases List.mem_append.mp old with older | new
      · exact .inl older
      · exact .inr (by rw [List.mem_singleton.mp new])
    · exact .inr named

/-- A run's end keeps `Fitted` from the state without the run, queuing no work before the release of a group's context:
what `advance_fits` and the readiness unit that ends a run share, since the latter's run, holding its context no more,
may leave a queued end of its own unfit until it goes. -/
theorem ended_fits {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (releases : ReleaseFits precedes ctx less) {waits : Prop} {scope : ScopeOccurrenceId} {trigger : OccurrenceName}
    {s t : State} {run : CompensationRun} (tame : Tame s) (ready : RunsReadied precedes s) (stands : scope ∈ scopeIds s)
    (free : AdvanceFree s scope trigger) (carried : Carried False [] s) (stays : ¬ waits)
    (first : FirstOf (Keyed scope trigger) s.slots.compensation.runs run) (idle : run.running = ∅)
    (erasedFits : Fitted (s.eraseRun { scope, trigger }))
    (ended : ∃ dropped ended,
      dropped = s.eraseRun { scope, trigger } ∧
      ended = run.leave.elim dropped (fun occurrence => dropped.signal (.cancel occurrence)) ∧
      (run.onEnd = .resume none → t = ended) ∧
      (∀ occurrence leave, run.onEnd = .resume (some (.complete occurrence leave)) →
        t = ended.signal (.complete occurrence leave (.values []) .outward)) ∧
      (∀ element at_ leave, run.onEnd = .resume (some (.occur element at_ leave)) →
        t = ended.signal (.occur element at_ leave [] .outward [])) ∧
      (run.onEnd = .group →
        ∃ owner, ended.slots.compensation.holder? scope = some owner ∧
          Feature.Compensation.release ctx scope owner ended less = .ok t) ∧
      (∀ code message decided, run.onEnd = .resume (some (.raise code message decided)) →
        ∃ owner, ended.exitOwner? scope = some owner ∧
          t = ended.signal (.raise (.error code message) (State.exitOrigin owner decided)))) :
    Fitted t ∧ Grew s t ∧ (waits → Inside s t (some { scope, trigger })) := by
  have key : run.key = { scope, trigger } := by rw [Laws.State.key_mk, first.1.1, first.1.2]
  obtain ⟨dropped, ended⟩ := ended
  obtain ⟨ended, droppedEq, endedEq, rest⟩ := ended
  obtain ⟨resumedNone, resumedComplete, resumedOccur, ⟨resumedGroup, resumedRaise⟩⟩ := rest
  subst droppedEq
  have erased := carried.erase first.mem idle
  rw [key] at erased
  have fewer : (runList (s.slots.compensation.runMap.erase { scope, trigger })).Sublist s.slots.compensation.runs := by
    rw [Laws.Compensation.runList_erase_isRun]; exact List.filter_sublist
  have erasedSame : readied (s.eraseRun { scope, trigger }) = readied s := by rw [eraseRun_stored]; rfl
  have quieted : Quieted (s.eraseRun { scope, trigger }) ended := by
    rw [endedEq]
    cases run.leave with
    | none => exact .inl rfl
    | some occurrence => exact .inr ⟨_, Laws.Step.untriggered_cancel occurrence, rfl⟩
  have endedFits : Fitted ended ∧ readied ended = readied s := by
    rw [endedEq]
    cases run.leave with
    | none => exact ⟨erasedFits, erasedSame⟩
    | some occurrence =>
      exact ⟨erasedFits.signal rfl, by rw [Option.elim, readied_signal]; exact (List.append_nil _).trans erasedSame⟩
  have quiet : ∀ signal, readiness? signal = none → Fitted (ended.signal signal) ∧ Grew s (ended.signal signal) ∧
      (waits → Inside s (ended.signal signal) (some { scope, trigger })) := fun signal none =>
    ⟨endedFits.1.signal none, Grew.same (by rw [readied_signal, none]; exact (List.append_nil _).trans endedFits.2),
      fun held => (stays held).elim⟩
  rcases resumed : run.onEnd with (_ | resume) | _
  · rw [resumedNone resumed]
    exact ⟨endedFits.1, Grew.same endedFits.2, fun held => (stays held).elim⟩
  · revert resumed
    refine Laws.Compensation.resumeCases (motive := fun resume => run.onEnd = .resume (some resume) → _) ?_ ?_ ?_ resume
    · intro occurrence leave resumed; rw [resumedComplete occurrence leave resumed]; exact quiet _ rfl
    · intro element at_ leave resumed; rw [resumedOccur element at_ leave resumed]; exact quiet _ rfl
    · intro code message decided resumed
      obtain ⟨_, -, raised⟩ := resumedRaise code message decided resumed
      rw [raised]; exact quiet _ rfl
  · obtain ⟨owner, found, released⟩ := resumedGroup resumed
    have tameErased : Tame (s.eraseRun { scope, trigger }) := by
      rw [eraseRun_stored, Laws.State.removeRun_def]; exact tame_fewer tame fewer
    have sub : ∀ other ∈ ended.slots.compensation.runs, other ∈ s.slots.compensation.runs := fun other inside => by
      rw [quieted.slots, eraseRun_stored, Laws.State.removeRun_def] at inside
      exact fewer.subset inside
    have scopes : scopeIds ended = scopeIds s := by
      unfold scopeIds; rw [quieted_scopes quieted, eraseRun_stored]; rfl
    have freeEnded : FreeRuns ended := fun other inside => by
      rcases free.2 with unheld | freeRuns
      · have held := Laws.Compensation.Holds.of_holder? found
        exact absurd (Laws.Compensation.holds_iff_keys.mp held.2) (unheld owner (sub owner held.1))
      · exact (freeRuns other (sub other inside)).of_retained fun record member => by
          rw [quieted.slots, eraseRun_stored, Laws.State.removeRun_def] at member; exact member
    obtain ⟨fits', grew⟩ := releases scope owner ended t (quieted.tame tameErased)
      (fun other inside => ready other (sub other inside)) (by rw [scopes]; exact stands) freeEnded found
      (erased.same (by rw [quieted.slots])) endedFits.1 released
    exact ⟨fits', fun work member => (grew work member).imp_left fun old => endedFits.2 ▸ old,
      fun held => (stays held).elim⟩

/-- `Compensation.advance` keeps what `AdvanceFits` says, given what the begins and releases it runs do: a run that ends
queues nothing before its release; one that goes on queues the readiness of the joins it marks, each at its own ordinal,
which no queued work of the run named, since that work named a join already readied or the run's end. -/
theorem advance_fits {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (keeps : BeginKept precedes ctx less) (holds : BeginHeld False precedes ctx less) (begins : BeginFits precedes ctx less)
    (releases : ReleaseFits precedes ctx less) : AdvanceFits precedes ctx (less + 1) := by
  intro waits scope trigger s t tame ready stands free carried waiting fitted ran
  obtain ⟨less', run, same, ⟨first, shape⟩⟩ := Laws.Compensation.advance_spec ran
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  have key : run.key = { scope, trigger } := by rw [Laws.State.key_mk, first.1.1, first.1.2]
  rcases shape with ⟨empty, idle, ended⟩ | progressed
  · have fewer : (runList (s.slots.compensation.runMap.erase { scope, trigger })).Sublist s.slots.compensation.runs := by
      rw [Laws.Compensation.runList_erase_isRun]; exact List.filter_sublist
    refine ended_fits releases tame ready stands free carried (fun held => waiting held run first.mem first.1 empty) first
      idle ?_ ended
    rw [eraseRun_stored, Laws.State.removeRun_def]
    exact fitted.moves (moves_fewer s fewer) rfl fun other inside => fewer.subset inside
  · obtain ⟨started, begun, _, ⟨perm, _, _, ⟨chain, rfl⟩⟩⟩ := progressed
    have markedReadied : ∀ c, c ∈ run.readied ∨ c ∈ Feature.Compensation.newlyReady ctx run →
        c ∈ (Feature.Compensation.marked ctx run).readied := fun c held => Laws.Compensation.mem_marked_of held
    have markedJoins : (Feature.Compensation.marked ctx run).joins = run.joins := by
      rw [Laws.Compensation.marked_eq]
    have markedPending : (Feature.Compensation.marked ctx run).pending = run.pending := by
      rw [Laws.Compensation.marked_eq]
    have markedRunning : (Feature.Compensation.marked ctx run).running = run.running := by
      rw [Laws.Compensation.marked_eq]
    have markedKey : (Feature.Compensation.marked ctx run).key = run.key := by
      rw [Laws.Compensation.marked_eq, Laws.State.key_mk, Laws.State.key_mk]
    have markedScope : (Feature.Compensation.marked ctx run).scope = scope := by
      rw [Laws.Compensation.marked_eq]; exact first.1.1
    have listed : ∀ record ∈ started.map (·.2), record ∈ run.pending.values := fun record inside => by
      have kept := (List.mem_filter.mp (perm.subset inside)).1
      rwa [markedPending] at kept
    have startedFree : Free s (started.map (·.2)) := (free.1 run first.mem first.1).of_fewer
      ((Laws.State.Fewer.of_perm perm).trans (by rw [markedPending]; exact Laws.State.Fewer.of_sublist List.filter_sublist))
    have source : ∃ other ∈ s.slots.compensation.runs, other.trigger = trigger := ⟨run, first.mem, first.1.2⟩
    have post := chain_formed keeps chain tame ready stands source startedFree
    have chained := chain_fits keeps begins holds chain tame ready stands source startedFree
      (fun record inside => carried.filled.2 run first.mem record (listed record inside)) carried fitted
    have member := post.kept run first.mem
    have indexed := fitted.joins run first.mem
    simp only [Laws.Compensation.joinReady_eq]
    rw [storeRun_stored]
    generalize Feature.Compensation.marked ctx run = marked at *
    let next : CompensationRun := { marked with
        pending := marked.pending.filter fun _ record => !Laws.Compensation.startable ctx marked record
        running := Laws.Compensation.withStarted marked.running started }
    have nextKey : next.key = run.key := by rw [Laws.State.key_mk, ← markedKey, Laws.State.key_mk]
    have nextJoins : next.joins = run.joins := markedJoins
    have storedFits := chained.1.put (next := next) member nextKey (nextJoins ▸ indexed) (fun _ _ _ fit => by
      rcases fit with ⟨completion, at_, readiedIn⟩ | ⟨length, none_, context, ⟨record, only, left, issued⟩⟩
      · exact .inl ⟨completion, by unfold joinAt; rw [nextJoins]; exact at_, markedReadied completion (.inl readiedIn)⟩
      · have nothing : started = [] := by
          rw [markedPending, none_, Laws.State.Keyed.values_eq_nil.mpr rfl] at perm
          exact List.map_eq_nil_iff.mp (List.perm_nil.mp perm)
        subst nothing
        refine .inr ⟨by unfold joinAt; rw [nextJoins]; exact length, ?_, context, record,
          by show marked.running.toList = _; rw [markedRunning]; exact only, left, issued⟩
        show marked.pending.filter _ = ∅
        refine Std.ExtTreeMap.eq_empty_iff_forall_not_mem.mpr fun k inside => ?_
        have was := Std.ExtTreeMap.mem_of_mem_filter inside
        rw [markedPending, none_] at was
        exact Std.ExtTreeMap.not_mem_empty was) (begun.reachReported (begun.slots.compensation.putReach next))
    have storedIssued : ∀ next reporting, ScopeIssued (stored begun (begun.slots.compensation.putRun next) reporting)
        scope := fun next reporting => by
      obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp stands
      exact (ScopeGrows.of_same rfl rfl (.of_eq rfl)).issued (post.moves.grows.issued (tame.scopes entry inside))
    have nextIn : next ∈ (stored begun (begun.slots.compensation.putRun next)
        (begun.reachReported (begun.slots.compensation.putReach next))).slots.compensation.runs := by
      rw [stored_putRun_runs]; exact Laws.State.mem_put_new _ _
    obtain ⟨fits', slots, grew⟩ := Fitted.readies (next := next) _ _ storedFits nextIn
      (markedScope ▸ storedIssued _ _) (Laws.Compensation.newlyReady_nodup (tame.recordsKeyed.2 run first.mem))
      (fun c inside => ⟨markedReadied c (.inr inside), nextJoins ▸ (Laws.Compensation.newlyReady_spec inside).1⟩)
      fun c inside queued => by
        have spec := Laws.Compensation.newlyReady_spec inside
        have ordinal : run.joins[c]? = some (run.joins.getD c 0) :=
          Std.ExtTreeMap.getElem?_eq_some_getD_of_contains spec.1
        rw [nextJoins] at queued
        rcases chained.1.fits _ queued run member nextKey.symm with ⟨other, at_, readiedIn⟩ | ⟨none_, -⟩
        · obtain rfl := indexed.2 other c _ (joinAt_some at_) ordinal
          rw [Std.ExtTreeMap.mem_iff_contains, spec.2] at readiedIn
          cases readiedIn
        · rw [joinAt_of indexed ordinal] at none_
          cases none_
    refine ⟨fits', fun work inside => ?_, fun _ work inside => ?_⟩
    · rcases grew work inside with old | named
      · rcases chained.2.1 work old with older | ⟨other, otherIn, keyed⟩
        · exact .inl older
        · refine .inr ?_
          rw [slots, stored_putRun_runs]
          by_cases same : other.key = next.key
          · exact ⟨next, Laws.State.mem_put_new _ _, same.symm.trans keyed⟩
          · exact ⟨other, Laws.State.mem_put_old otherIn same, keyed⟩
      · exact .inr ⟨next, by rw [slots]; exact nextIn, named.symm⟩
    · rcases grew work inside with old | named
      · rcases chained.2.2 work old with older | none_ | fresh
        · exact .inl older
        · cases none_
        · exact .inr (.inr fresh)
      · refine .inr (.inl ?_)
        rw [named, nextKey, Laws.State.key_mk, first.1.1, first.1.2]

/-- What every advance, release and begin keeps of the queued readiness work, at every fuel. -/
theorem runs_fit {precedes : Compensable → Compensable → Prop} {ctx : Ctx}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other) :
    ∀ fuel, AdvanceFits precedes ctx fuel ∧ ReleaseFits precedes ctx fuel ∧ BeginFits precedes ctx fuel
  | 0 => by
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ ran => ?_, fun _ _ _ _ _ _ _ _ _ _ _ ran => ?_,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ran => ?_⟩
    · obtain ⟨_, _, same, _⟩ := Laws.Compensation.advance_spec ran; exact absurd same (by omega)
    · obtain ⟨_, same, _⟩ := Laws.Compensation.release_spec ran; exact absurd same (by omega)
    · obtain ⟨_, _, _, ⟨_, same, _⟩⟩ := Laws.Compensation.beginHandler_spec ran; exact absurd same (by omega)
  | less + 1 =>
    have ⟨advances, releases, begins⟩ := runs_fit orders less
    ⟨advance_fits (runs_form orders less).2.2 (runs_held (given := False) orders less).2.2 begins releases,
      release_fits advances, begin_fits advances⟩

/-! ## What each compensation hook keeps of `Fitted`

From a well-formed state that keeps the lane relation. A hook queues new readiness work only for a run it leaves, which
Q3 then reads off the lane relation of the state it leaves. -/

section Hooks

variable {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {s : State}

theorem handlerCompleted_fits
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {occurrence : Occurrence}
    (stands : Laws.Step.ScopeStands s occurrence.scope) (fitted : Fitted s) {t : State}
    (ran : Feature.Compensation.handlerCompleted ctx occurrence s = .ok t) : Fitted t ∧ Grew s t := by
  obtain ⟨owner, found, ran⟩ := Laws.Compensation.handlerCompleted_spec ran
  exact (runs_fit orders _).2.1 occurrence.scope owner s t
    (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) formed.readied
    (List.mem_map.mpr stands) (freeRuns_of_formed formed) found (carried_of (given := False) before formed False.elim)
    fitted ran

theorem handlerEnded_fits
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {occurrence : Occurrence}
    (stands : Laws.Step.ScopeStands s occurrence.scope) (fitted : Fitted s) {t : State}
    (ran : Feature.Compensation.handlerEnded ctx occurrence s = .ok t) : Fitted t ∧ Grew s t := by
  rcases Laws.Compensation.handlerEnded_spec ran with ⟨_, completed⟩ | ⟨_, rfl⟩
  · exact handlerCompleted_fits orders before formed stands fitted completed
  · exact ⟨fitted, Grew.same rfl⟩

theorem completed_fits (before : WellFormed ctx.program s) {occurrence : Occurrence} (fitted : Fitted s) {t : State}
    (ran : Feature.Compensation.completed ctx occurrence s = .ok t) : Fitted t ∧ readied t = readied s := by
  rcases Laws.Compensation.completed_spec before.retainedIn ran with
    ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩⟩⟩⟩⟩
  · exact ⟨fitted, rfl⟩
  · rw [retain_stored]
    exact ⟨fitted.moves (moves_retained s (next := s.issueNext) (issued := s.issued) (.refl s) _ _) rfl
      fun _ inside => inside, rfl⟩
  · rw [retain_stored, Laws.State.issuePosition_eq]
    dsimp only
    exact ⟨fitted.moves (moves_retained s (Laws.State.TableGrows.insert before.issuer.next rfl) _ _) rfl
      fun _ inside => inside, rfl⟩

/-- A catcher's drop of the runs it interrupts `Moves` to a state holding some of the runs and the same queued work. -/
theorem dropWithin_moves (s : State) (ctx : Ctx) (scope : ScopeOccurrenceId) :
    Moves s (Feature.Compensation.dropWithin ctx scope s) ∧
      (∀ run ∈ (Feature.Compensation.dropWithin ctx scope s).slots.compensation.runs, run ∈ s.slots.compensation.runs) ∧
      readied (Feature.Compensation.dropWithin ctx scope s) = readied s := by
  have fewer : (runList (s.slots.compensation.runMap.filter fun key _ => !(s.inside scope).contains key.scope)).Sublist
      s.slots.compensation.runs := by
    rw [Laws.State.runList_filter]; simp only [Laws.State.key_scope]; exact List.filter_sublist
  let dropped := s.slots.compensation.dropScopes (s.inside scope)
  rw [Laws.Compensation.dropWithin_spec, dropRuns_stored, Laws.State.dropScopes_eq]
  exact ⟨moves_fewer (holders := dropped.holders) (resumes := dropped.resumes) (triggers := dropped.triggers) s fewer,
    fun _ inside => fewer.subset inside, rfl⟩

theorem dropWithin_fits {scope : ScopeOccurrenceId} (fitted : Fitted s) :
    Fitted (Feature.Compensation.dropWithin ctx scope s) ∧ readied (Feature.Compensation.dropWithin ctx scope s) = readied s := by
  obtain ⟨moves, runs, same⟩ := dropWithin_moves s ctx scope
  exact ⟨fitted.moves moves same runs, same⟩

theorem compensate_fits
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume}
    (stands : Laws.Step.ScopeStands s scope) (fresh : FreshCall s scope trigger) (fitted : Fitted s)
    (apart : ∀ work ∈ readied s, work.1.trigger ≠ trigger) {t : State}
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume s = .ok t) : Fitted t ∧ Grew s t := by
  obtain ⟨taken, perm, ran⟩ := Laws.Compensation.compensate_spec before.retainedIn ran
  obtain ⟨opening, ready', stands', ⟨free', present, carried'⟩⟩ :=
    compensate_opened (activity := activity) (leave := leave) (resume := resume) before formed stands fresh
      (carried_of (given := False) before formed False.elim) taken perm
  have distinct : (taken.map (·.completion)).Nodup := by
    refine (perm.map _).nodup_iff.mpr ?_
    rw [Laws.State.Keyed.values_eq]
    exact (Laws.State.Keyed.values_nodup formed.recordsKeyed.1).sublist (List.filter_sublist.map _)
  have same : readied (s.startRun (compensateRun ctx scope trigger leave resume taken)) = readied s := by
    rw [startRun_opened]; rfl
  have started : Fitted (s.startRun (compensateRun ctx scope trigger leave resume taken)) := by
    refine fitted.grown same (fun x inside => .inl ?_) ?_ fun run inside => ?_
    · rwa [startRun_opened] at inside
    · rw [startRun_opened]; exact .of_same rfl rfl (.of_eq rfl)
    · rw [startRun_opened, opened_runs_eq] at inside
      rcases Laws.State.mem_put_or inside with old | rfl
      · exact .inl old
      · exact .inr ⟨Laws.Compensation.joinsOf_indexed distinct, fun work member keyed =>
          apart work member (by rw [← keyed, Laws.State.key_mk]; rfl)⟩
  obtain ⟨fits, grew, -⟩ := (runs_fit orders _).1 False scope trigger _ t opening ready' stands' free' carried'
    False.elim started ran
  exact ⟨fits, fun work member => (grew work member).imp_left fun old => same ▸ old⟩

/-- A map holding one entry holds none once that entry is erased. -/
theorem erase_single {running : TreeMap ScopeOccurrenceId Compensable compare} {context : ScopeOccurrenceId}
    {record : Compensable} (only : running.toList = [(context, record)]) : running.erase context = ∅ := by
  refine Std.ExtTreeMap.eq_empty_iff_forall_not_mem.mpr fun k inside => ?_
  obtain ⟨apart, held⟩ := Std.ExtTreeMap.mem_erase.mp inside
  rw [← Std.ExtTreeMap.mem_keys, ← Std.ExtTreeMap.map_fst_toList_eq_keys, only] at held
  have same := List.mem_singleton.mp held
  rw [same] at apart
  exact apart Std.ReflCmp.compare_self

theorem ready_fits
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {ordinal : Nat} (stands : Laws.Step.ScopeStands s scope) (fitted : Fitted s)
    (fresh : (({ scope, trigger } : RunKey), ordinal) ∉ readied s)
    (fit : ∀ run ∈ s.slots.compensation.runs, run.key = { scope, trigger } → Fits s run ordinal) {t : State}
    (ran : Feature.Compensation.ready ctx scope trigger ordinal s = .ok t) : Fitted t ∧ Grew s t := by
  have tame := tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children
  have carried := carried_of (given := False) before formed False.elim
  rcases Laws.Compensation.ready_spec ran with ⟨owner, found, length, ⟨context, record, running, advanced⟩⟩ |
      ⟨owner, completion, record, ⟨join, began, context, ⟨beginning, rfl⟩⟩⟩
  · have member := List.mem_of_find?_eq_some found
    obtain ⟨ownerScope, ownerTrigger⟩ := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some found)
    have ownerKey : owner.key = { scope, trigger } := by rw [Laws.State.key_mk, ownerScope, ownerTrigger]
    have idle : owner.pending = ∅ := by
      rcases fit owner member ownerKey with ⟨_, joined, -⟩ | ⟨-, idle, -⟩
      · change joinAt owner ordinal = none at length
        rw [length] at joined; cases joined
      · exact idle
    have trimmed := carried.unhold owner context False.elim
    rw [Laws.Compensation.unhold_eq, unholdRun_stored, unhold_mapped] at advanced
    rw [unholdRun_stored, unhold_mapped] at trimmed
    have trims := unhold_trims owner context
    obtain ⟨tame', ready', free'⟩ := trimmed_advances (precedes := precedes) trims tame formed.readied
      (freeRuns_of_formed formed)
    obtain ⟨less, run, same, ⟨first, shape⟩⟩ := Laws.Compensation.advance_spec advanced
    have runIn := first.mem
    rw [mapped_runs s trims] at runIn
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp runIn
    have sourceKey : source.key = owner.key := by
      obtain ⟨sameScope, sameTrigger⟩ := first.1
      rw [trims.sameScope source] at sameScope
      rw [trims.sameTrigger source] at sameTrigger
      rw [Laws.State.key_eq_iff]
      exact ⟨sameScope.trans ownerScope.symm, sameTrigger.trans ownerTrigger.symm⟩
    have equal := run_unique sourceIn member sourceKey
    subst source
    have isOwner : Feature.Compensation.isRun owner.scope owner.trigger owner = true :=
      (Laws.Compensation.isRun_iff _ _ owner).2 ⟨rfl, rfl⟩
    have emptied : (if Feature.Compensation.isRun owner.scope owner.trigger owner then
        { owner with running := owner.running.erase context } else owner).running = ∅ := by
      simp only [isOwner, ↓reduceIte]; exact erase_single running
    have pendingEmpty : (if Feature.Compensation.isRun owner.scope owner.trigger owner then
        { owner with running := owner.running.erase context } else owner).pending = ∅ := by
      simp only [isOwner, ↓reduceIte]; exact idle
    rcases shape with ⟨-, -, ended⟩ | ⟨_, _, _, ⟨_, busy, _⟩⟩
    · let f : CompensationRun → CompensationRun := fun candidate =>
        if Feature.Compensation.isRun owner.scope owner.trigger candidate then
          { candidate with running := candidate.running.erase context } else candidate
      let holders := (holdersUnmark s.slots.compensation.holders owner.key [context],
        s.slots.compensation.touchedRuns.insert owner.key ())
      have fewer : ∀ other ∈ runList ((mapped s f holders).slots.compensation.runMap.erase { scope, trigger }),
          other ∈ s.slots.compensation.runs := fun other inside => by
        rw [Laws.Compensation.runList_erase_isRun] at inside
        obtain ⟨inside, apart⟩ := List.mem_filter.mp inside
        have listed : other ∈ (mapped s f holders).slots.compensation.runs := inside
        rw [mapped_runs s trims] at listed
        obtain ⟨original, originalIn, rfl⟩ := List.mem_map.mp listed
        split
        · rename_i was
          exfalso
          obtain ⟨sameScope, sameTrigger⟩ := (Laws.Compensation.isRun_iff _ _ original).1 was
          simp only [was, ↓reduceIte] at apart
          have hit : Feature.Compensation.isRun scope trigger
              { original with running := original.running.erase context } = true :=
            (Laws.Compensation.isRun_iff _ _ _).2 ⟨sameScope.trans ownerScope, sameTrigger.trans ownerTrigger⟩
          simp [hit] at apart
        · exact originalIn
      have erasedFits : Fitted ((mapped s f holders).eraseRun { scope, trigger }) := by
        rw [eraseRun_stored, Laws.State.removeRun_def]
        exact fitted.move rfl (fun x inside => .inl inside) (.of_same rfl rfl (.of_eq rfl)) fewer
      obtain ⟨fits, grew, -⟩ := ended_fits (waits := False) (runs_fit orders less).2.1 tame' ready'
        (List.mem_map.mpr stands) (.of_freeRuns free') trimmed id first emptied erasedFits ended
      exact ⟨fits, fun work member => grew work member⟩
    · rcases busy with busy | busy
      · exact absurd pendingEmpty busy
      · exact absurd emptied busy
  · have member := List.mem_of_find?_eq_some join.found
    obtain ⟨ownerScope, ownerTrigger⟩ := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some join.found)
    have ownerKey : owner.key = { scope, trigger } := by rw [Laws.State.key_mk, ownerScope, ownerTrigger]
    have recordIn : record ∈ owner.pending.values := Laws.State.Keyed.mem_values_iff.mpr ⟨_, join.pending⟩
    have free : Free s [record] := (freeRuns_of_formed formed owner member).of_fewer (by
      classical
      exact fewer_of_subset (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) fun other inside => by
        rw [List.mem_singleton.mp inside]; exact recordIn)
    have source : ∃ run ∈ s.slots.compensation.runs, run.trigger = owner.trigger := ⟨owner, member, rfl⟩
    have post := (runs_form orders _).2.2 _ _ _ _ _ _ tame formed.readied (List.mem_map.mpr stands) source free beginning
    obtain ⟨begunFits, grew, inside⟩ := (runs_fit orders _).2.2 _ _ _ _ _ _ tame formed.readied (List.mem_map.mpr stands)
      source free (formed.filled.2 owner member record recordIn) carried fitted beginning
    have kept := post.kept owner member
    have indexed := begunFits.joins owner kept
    have ordinalAt : owner.joins[completion]? = some ordinal := joinAt_some join.joined
    let next : CompensationRun := { owner with
      pending := owner.pending.erase completion
      running := owner.running.insert context record
      readied := owner.readied.erase completion }
    have nextKey : next.key = owner.key := by rw [Laws.State.key_mk, Laws.State.key_mk]
    have stored := begunFits.put (next := next) kept nextKey indexed (fun work queued keyed fit => by
      have old : work ∈ readied s := by
        rcases inside work queued with old | named | unissued
        · exact old
        · cases named
        · refine absurd ?_ unissued
          rw [keyed, ownerKey]
          show ScopeIssued s scope
          obtain ⟨entry, entryIn, named⟩ := stands
          rw [← named]
          exact before.issued.scopes entry entryIn
      have other : work.2 ≠ ordinal := fun same => fresh (by
        have equal : work = (({ scope, trigger } : RunKey), ordinal) := Prod.ext (keyed.trans ownerKey) same
        rw [← equal]; exact old)
      rcases fit with ⟨joined, at_, readiedIn⟩ | ⟨-, idle, -⟩
      · refine .inl ⟨joined, at_, ?_⟩
        have apart : joined ≠ completion := fun same => other (by
          have first := joinAt_some at_
          rw [same, ordinalAt] at first
          exact (Option.some.inj first).symm)
        show joined ∈ owner.readied.erase completion
        exact Std.ExtTreeMap.mem_erase.mpr ⟨fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm, readiedIn⟩
      · have pending := join.pending
        rw [idle] at pending
        simp at pending) (began.reachReported (began.slots.compensation.putReach next))
    rw [storeRun_stored]
    refine ⟨stored, fun work member => ?_⟩
    rcases grew work member with old | ⟨run, runIn, keyed⟩
    · exact .inl old
    · refine .inr ?_
      rw [stored_putRun_runs]
      by_cases same : run.key = next.key
      · exact ⟨next, Laws.State.mem_put_new _ _, same.symm.trans keyed⟩
      · exact ⟨run, Laws.State.mem_put_old runIn same, keyed⟩

end Hooks

/-! ## Q3: the queued work keyed apart

The work of a run that stands is keyed apart by the lane relation (`TriggersApart`), so Q3 is carried only for the work
of a run gone, which a hook that `Moves` keeps apart. -/

/-- The key of a run that stands is apart from every compensation to come. -/
theorem keyed_of_run {program : Program} {precedes : Compensable → Compensable → Prop} {t : State}
    (after : WellFormed program t) (formed : Formed precedes t) {run : CompensationRun}
    (inside : run ∈ t.slots.compensation.runs) : KeyedApart t run.key := by
  have tame := tame_of after formed.retained formed.keyed formed.recordsKeyed formed.children
  rw [Laws.State.key_mk]
  refine ⟨fun queued => ?_, after.covered.runTriggers run inside, fun o present unbegun => ?_, tame.runsIssued run inside⟩
  · cases grouped : endsGroup run.onEnd
    · have free : run.trigger ∈ ungroupedTriggers t :=
        List.mem_map.mpr ⟨run, List.mem_filter.mpr ⟨inside, by simp [grouped]⟩, rfl⟩
      exact (List.nodup_append.mp formed.triggers.apart).2.2 _ free _ queued rfl
    · exact formed.triggers.grouped run inside grouped queued
  · exact formed.triggers.unreserved o present unbegun _ (List.mem_append_left _ (List.mem_map.mpr ⟨run, inside, rfl⟩))

/-- A state that a twin of a well-formed one `Moves` to keeps a key apart. -/
theorem KeyedApart.moved {program : Program} {base s t : State} (before : WellFormed program base) (twin : Twin base s)
    (after : WellFormed program t) (moves : Moves s t) (apart : TriggersApart s) {key : RunKey} (keyed : KeyedApart s key) :
    KeyedApart t key := by
  obtain ⟨unqueued, counted, unreserved, issued⟩ := keyed
  have scopes := twin.scopes_moved moves
  refine ⟨fun queued => unqueued ((queuedTriggers_sublist before twin after moves apart).subset queued),
    counted_moved moves counted, fun o present unbegun => ?_, moves.grows.issued issued⟩
  rcases moves.occurrences o present with was | ⟨-, fresh⟩
  · obtain ⟨entry, entered, named⟩ := List.mem_map.mp (before.owned.occurrenceScopes o (twin.occurrences ▸ was))
    have below : Laws.State.ScopeIssued base o.scope := by rw [← named]; exact before.issued.scopes entry entered
    have same : Laws.State.key t o = Laws.State.key s o := by
      simp [Laws.State.key, instanceOf_moved before after scopes (moves.named.trans twin.named)
        (after.owned.occurrenceScopes o present) below, Laws.State.instanceOf_congr twin.scopeMap twin.named]
    rw [same]
    exact unreserved o was unbegun
  · exact fun keyed => fresh _ counted (by rw [keyed]; rfl)

/-- A hook that `Moves` keeps the queued work keyed apart, where the lane relation holds after it. -/
theorem keyed_moved {program : Program} {precedes : Compensable → Compensable → Prop} {base s t : State}
    (before : WellFormed program base) (twin : Twin base s) (after : WellFormed program t) (moves : Moves s t)
    (apart : TriggersApart s) (formed : Formed precedes t) (grew : Grew s t)
    (keyed : ∀ work ∈ readied s, KeyedApart s work.1) :
    ∀ work ∈ readied t, KeyedApart t work.1 := fun work member => by
  by_cases present : ∃ run ∈ t.slots.compensation.runs, run.key = work.1
  · obtain ⟨run, inside, same⟩ := present
    rw [← same]; exact keyed_of_run after formed inside
  · rcases grew work member with old | present'
    · exact (keyed work old).moved before twin after moves apart
    · exact absurd present' present

section Keyed

variable {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {s t : State}

theorem handlerCompleted_keyed
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {occurrence : Occurrence}
    (stands : Laws.Step.ScopeStands s occurrence.scope) (after : WellFormed ctx.program t) (formedAfter : Formed precedes t)
    (grew : Grew s t) (keyed : ∀ work ∈ readied s, KeyedApart s work.1)
    (ran : Feature.Compensation.handlerCompleted ctx occurrence s = .ok t) : ∀ work ∈ readied t, KeyedApart t work.1 := by
  obtain ⟨_, found, released⟩ := Laws.Compensation.handlerCompleted_spec ran
  have post := (runs_form orders _).2.1 _ _ _ _
    (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) formed.readied (List.mem_map.mpr stands)
    (freeRuns_of_formed formed) found released
  exact keyed_moved before (.refl s) after post.moves formed.triggers formedAfter grew keyed

theorem handlerEnded_keyed
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {occurrence : Occurrence}
    (stands : Laws.Step.ScopeStands s occurrence.scope) (after : WellFormed ctx.program t) (formedAfter : Formed precedes t)
    (grew : Grew s t) (keyed : ∀ work ∈ readied s, KeyedApart s work.1)
    (ran : Feature.Compensation.handlerEnded ctx occurrence s = .ok t) : ∀ work ∈ readied t, KeyedApart t work.1 := by
  rcases Laws.Compensation.handlerEnded_spec ran with ⟨_, completed⟩ | ⟨_, rfl⟩
  · exact handlerCompleted_keyed orders before formed stands after formedAfter grew keyed completed
  · exact keyed

theorem completed_keyed (before : WellFormed ctx.program s) {occurrence : Occurrence}
    (keyed : ∀ work ∈ readied s, KeyedApart s work.1) (after : WellFormed ctx.program t) (apart : TriggersApart s)
    (ran : Feature.Compensation.completed ctx occurrence s = .ok t) : ∀ work ∈ readied t, KeyedApart t work.1 := by
  rcases Laws.Compensation.completed_spec before.retainedIn ran with
    ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩⟩⟩⟩⟩
  · exact keyed
  · rw [retain_stored] at after ⊢
    exact fun work member => (keyed work member).moved before (.refl s) after
      (moves_retained s (next := s.issueNext) (issued := s.issued) (.refl s) _ _) apart
  · rw [retain_stored, Laws.State.issuePosition_eq] at after ⊢
    dsimp only at after ⊢
    exact fun work member => (keyed work member).moved before (.refl s) after
      (moves_retained s (Laws.State.TableGrows.insert before.issuer.next rfl) _ _) apart

theorem dropWithin_keyed {scope : ScopeOccurrenceId} (before : WellFormed ctx.program s) (apart : TriggersApart s)
    (keyed : ∀ work ∈ readied s, KeyedApart s work.1)
    (after : WellFormed ctx.program (Feature.Compensation.dropWithin ctx scope s)) :
    ∀ work ∈ readied (Feature.Compensation.dropWithin ctx scope s),
      KeyedApart (Feature.Compensation.dropWithin ctx scope s) work.1 := fun work member =>
  (keyed work ((dropWithin_moves s ctx scope).2.2 ▸ member)).moved before (.refl s) after (dropWithin_moves s ctx scope).1
    apart

theorem ready_keyed
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {ordinal : Nat} (stands : Laws.Step.ScopeStands s scope) (after : WellFormed ctx.program t)
    (formedAfter : Formed precedes t) (grew : Grew s t) (keyed : ∀ work ∈ readied s, KeyedApart s work.1)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal s = .ok t) : ∀ work ∈ readied t, KeyedApart t work.1 := by
  have tame := tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children
  rcases Laws.Compensation.ready_spec ran with ⟨owner, found, ended⟩ | ⟨owner, _, more⟩
  · obtain ⟨_, context, _, ⟨_, advanced⟩⟩ := ended
    obtain ⟨rfl, rfl⟩ := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some found)
    rw [Laws.Compensation.unhold_eq, unholdRun_stored, unhold_mapped] at advanced
    have post := mapped_formed (u := s) ((runs_form orders _).1) tame formed.readied
      (.refl s) (fun _ => Nat.le_refl _) (.refl _) (List.mem_map.mpr stands) (freeRuns_of_formed formed) advanced
    exact keyed_moved before (.refl s) after post.moves formed.triggers formedAfter grew keyed
  · obtain ⟨_, join, begins⟩ := more
    obtain ⟨_, _, begun, rfl⟩ := begins
    have post := (joined_formed orders formed tame (List.mem_map.mpr stands) join begun).release
    exact keyed_moved before (.refl s) after post.moves formed.triggers formedAfter grew keyed

/-- A compensation's new run takes the trigger popped, which no queued work's key holds (`apart`), so its work stays
keyed apart; the lane relation of the state holding the new run is what `compensate_formed` reads off the queue. -/
theorem compensate_keyed
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume}
    (stands : Laws.Step.ScopeStands s scope) (fresh : FreshCall s scope trigger) (after : WellFormed ctx.program t)
    (formedAfter : Formed precedes t) (keyed : ∀ work ∈ readied s, KeyedApart s work.1)
    (openedApart : ∀ taken, TriggersApart (s.startRun (compensateRun ctx scope trigger leave resume taken)))
    (grew : Grew s t)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume s = .ok t) :
    ∀ work ∈ readied t, KeyedApart t work.1 := by
  obtain ⟨taken, perm, advanced⟩ := Laws.Compensation.compensate_spec before.retainedIn ran
  obtain ⟨opening, ready', stands', ⟨free', -, -⟩⟩ :=
    compensate_opened (activity := activity) (leave := leave) (resume := resume) before formed stands fresh
      (carried_of (given := False) before formed False.elim) taken perm
  have post := (runs_form orders _).1 _ _ _ _ opening ready' stands' free' advanced
  have twin : Twin s (s.startRun (compensateRun ctx scope trigger leave resume taken)) := by
    rw [startRun_opened]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have same : readied (s.startRun (compensateRun ctx scope trigger leave resume taken)) = readied s := by
    rw [startRun_opened]; rfl
  have keyedOpened : ∀ work ∈ readied (s.startRun (compensateRun ctx scope trigger leave resume taken)),
      KeyedApart (s.startRun (compensateRun ctx scope trigger leave resume taken)) work.1 := fun work member => by
    rw [same] at member
    obtain ⟨unqueued, counted, unreserved, issued⟩ := keyed work member
    have named : ∀ x, (s.startRun (compensateRun ctx scope trigger leave resume taken)).instanceOf x = s.instanceOf x :=
      fun x => Laws.State.instanceOf_congr twin.scopeMap twin.named x
    refine ⟨fun queued => unqueued (queuedTriggers_sub (fun x inside => ⟨by rwa [scopeIds, twin.scopes] at inside, named x⟩)
      (fun held inside => by rw [startRun_opened] at inside; exact inside) _ queued), ?_, fun o present unbegun => ?_,
      twin.issued.mpr issued⟩
    · rw [startRun_opened]
      exact Laws.State.Counted.congr (by simp only [opened, stored]) (fun _ _ held => by simp only [opened, stored]; exact held)
        counted
    · rw [twin.occurrences] at present
      simp only [Laws.State.key, named]
      exact unreserved o present unbegun
  exact keyed_moved before twin after post.moves (openedApart taken) formedAfter
    (fun work member => (grew work member).imp_left fun old => same ▸ old) keyedOpened

end Keyed

/-! ## What the compensation hooks keep

The readiness relation carried beside the lane relation: `ReadinessFits` with every run's joins indexed, which Q1 reads
of a run's end and of the joins it readies (#196 L1b). Q3 needs the lane relation of the state a hook leaves, so the
relation carries `Formed`; `ReadiedInv` alone is not kept. -/

/-- Every run indexes its joins (`Laws.Compensation.JoinsIndexed`). -/
def JoinsAll (s : State) : Prop := ∀ run ∈ s.slots.compensation.runs, JoinsIndexed run.joins

/-- `WellFormed` with the lane relation under `hooks`, the queued readiness work fitting and every run's joins indexed. -/
def FittedInv (hooks : Hooks) (program : Program) (s : State) : Prop :=
  (WellFormed program s ∧ Formed (DependsIn hooks footprintReads footprintWrites program) s) ∧ ReadinessFits s ∧ JoinsAll s

theorem Fitted.of_fits {s : State} (fits : ReadinessFits s) (joins : JoinsAll s) : Fitted s :=
  ⟨fits.fits, fits.apart, fun work member => (fits.keyed work member).2.2.2, joins⟩

/-- The readiness work a queue holds is the work taken off it and the work left. -/
theorem popped_readied {queue : State} {unit : UnitKey} {signal : Signal} (found : queue.queuedSignals[unit]? = some signal) :
    (readied queue).Perm ((readiness? signal).toList ++ readied { queue with queuedSignals := queue.queuedSignals.erase unit }) := by
  have perm := (Laws.State.allSignals_pop found).filterMap readiness?
  rw [List.filterMap_cons] at perm
  unfold readied
  cases named : readiness? signal <;> simp only [named] at perm <;> simpa using perm

/-- The pair of `FittedInv`'s first part, of a queue `FittedInv` held. -/
theorem FittedInv.popped {hooks : Hooks} {program : Program} {signal : Signal} {state : State}
    (popped : Laws.State.Popped (FittedInv hooks program) signal state) :
    Laws.State.Popped (fun s => WellFormed program s ∧ Formed (DependsIn hooks footprintReads footprintWrites program) s)
      signal state := by
  obtain ⟨queue, unit, queueHolds, rest⟩ := popped
  exact ⟨queue, unit, queueHolds.1, rest⟩

/-- A compensation keeps `FittedInv`: its new run takes the trigger popped, which the popped queue's Q3 keeps apart
from every queued work's key. -/
theorem compensate_fitted (hooks : Hooks) (wf : Proofs.Step.CompensationKeeps WellFormed) {ctx : Ctx}
    {scope : ScopeOccurrenceId} {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId}
    {resume : Option Resume} {state after : State} (holds : FittedInv hooks ctx.program state)
    (stands : Laws.Step.ScopeStands state scope) (resumable : ∀ next, resume = some next → Laws.State.Resumable state next)
    (pending : ∀ element at_ resumed, resume = some (.occur element at_ resumed) →
      Laws.Step.PendingIn (FittedInv hooks ctx.program) element)
    (exits : Laws.State.ExitsFrom state scope resume)
    (popped : Laws.State.Popped (FittedInv hooks ctx.program) (.compensate scope activity trigger leave resume) state)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after) :
    FittedInv hooks ctx.program after := by
  have formedKeeps := compensationKeeps_formed hooks wf
  have kept := formedKeeps.compensate ctx scope activity trigger leave resume state after holds.1 stands resumable
    (fun element at_ resumed named => by
      obtain ⟨held, heldHolds, waiting⟩ := pending element at_ resumed named
      exact ⟨held, heldHolds.1, waiting⟩) exits (FittedInv.popped popped) ran
  obtain ⟨queue, unit, ⟨⟨queueFormed, queueRelation⟩, queueFits, -⟩, ⟨found, shape⟩⟩ := popped
  have fresh := compensationsFresh _ _ _ _ _ _ _ _ _ queueFormed queueRelation found
  rw [← shape] at fresh
  have orders := precedes_dependsIn hooks ctx
  have queuedIn : trigger ∈ queuedTriggers queue := (queuedTriggers_pop found).mem_iff.mpr List.mem_cons_self
  have apart : ∀ work ∈ readied state, work.1.trigger ≠ trigger := fun work member same => by
    have old : work ∈ readied queue := by
      refine (popped_readied found).mem_iff.mpr ?_
      rw [← shape]; exact member
    exact (queueFits.keyed work old).1 (same ▸ queuedIn)
  obtain ⟨fits, grew⟩ := compensate_fits orders holds.1.1 holds.1.2 stands fresh
    (Fitted.of_fits holds.2.1 holds.2.2) apart ran
  have keyed := compensate_keyed orders holds.1.1 holds.1.2 stands fresh kept.1 kept.2 holds.2.1.keyed
    (fun taken => by
      rw [startRun_opened]
      exact triggers_opened queueRelation.triggers found shape rfl rfl fresh) grew ran
  have held := ((compensate_held (given := True) orders holds.1.1 holds.1.2 stands fresh
    (fun _ => holds.2.1.held)).1 _ ran).held trivial
  exact ⟨kept, ⟨fits.fits, fits.apart, keyed, held⟩, fits.joins⟩

/-- A readiness unit keeps `FittedInv`: the work it takes off fits its run and was queued once (the popped queue's Q1 and
Q2). -/
theorem ready_fitted (hooks : Hooks) (wf : Proofs.Step.CompensationKeeps WellFormed) {ctx : Ctx}
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {state after : State}
    (holds : FittedInv hooks ctx.program state) (stands : Laws.Step.ScopeStands state scope)
    (popped : Laws.State.Popped (FittedInv hooks ctx.program) (.compensationReady scope trigger ordinal) state)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal state = .ok after) : FittedInv hooks ctx.program after := by
  have formedKeeps := compensationKeeps_formed hooks wf
  have kept := formedKeeps.ready ctx scope trigger ordinal state after holds.1 stands (FittedInv.popped popped) ran
  have orders := precedes_dependsIn hooks ctx
  have left := popped_endLeft (fun _ held => held.2.1) popped
  obtain ⟨queue, unit, ⟨-, queueFits, -⟩, ⟨found, shape⟩⟩ := popped
  have split := (popped_readied found).nodup_iff.mp queueFits.apart
  simp only [Laws.Step.readiness?_compensationReady, Option.toList_some, List.singleton_append,
    List.nodup_cons] at split
  have fresh : (({ scope, trigger } : RunKey), ordinal) ∉ readied state := by rw [shape]; exact split.1
  have fit : ∀ run ∈ state.slots.compensation.runs, run.key = { scope, trigger } → Fits state run ordinal :=
    fun run inside keyed => by
      subst shape
      exact queueFits.fits _ (mem_readied (Laws.State.mem_allSignals_of found)) run inside keyed
  obtain ⟨fits, grew⟩ := ready_fits orders holds.1.1 holds.1.2 stands (Fitted.of_fits holds.2.1 holds.2.2) fresh fit ran
  exact ⟨kept, ⟨fits.fits, fits.apart, ready_keyed orders holds.1.1 holds.1.2 stands kept.1 kept.2 grew holds.2.1.keyed ran,
    ((ready_held (given := True) orders holds.1.1 holds.1.2 stands (fun _ => holds.2.1.held) (fun _ => left)).1 _ ran).held
      trivial⟩, fits.joins⟩

theorem compensationKeeps_fitted (hooks : Hooks) (wf : Proofs.Step.CompensationKeeps WellFormed) :
    Proofs.Step.CompensationKeeps (FittedInv hooks) := by
  have formedKeeps := compensationKeeps_formed hooks wf
  exact {
    completed := fun ctx occurrence state after holds member ran => by
      obtain ⟨kept, frame⟩ := formedKeeps.completed ctx occurrence state after holds.1 member ran
      obtain ⟨fits, -⟩ := completed_fits holds.1.1 (Fitted.of_fits holds.2.1 holds.2.2) ran
      exact ⟨⟨kept, ⟨fits.fits, fits.apart,
        completed_keyed holds.1.1 holds.2.1.keyed kept.1 holds.1.2.triggers ran,
        completed_held holds.1.1 holds.2.1.held ran⟩, fits.joins⟩, frame⟩
    dropWithin := fun ctx scope state holds => by
      obtain ⟨kept, steady⟩ := formedKeeps.dropWithin ctx scope state holds.1
      obtain ⟨fits, -⟩ := dropWithin_fits (ctx := ctx) (scope := scope) (Fitted.of_fits holds.2.1 holds.2.2)
      have tame := tame_of holds.1.1 holds.1.2.retained holds.1.2.keyed holds.1.2.recordsKeyed holds.1.2.children
      exact ⟨⟨kept, ⟨fits.fits, fits.apart, dropWithin_keyed holds.1.1 holds.1.2.triggers holds.2.1.keyed kept.1,
        holds.2.1.held.dropWithin (runsHoldChildren_of holds.1.1) (groupsStanding_of holds.1.1) tame.scopesKeyed scope⟩,
        fits.joins⟩, steady⟩
    compensate := fun _ _ _ _ _ _ _ _ holds stands resumable pending exits popped ran =>
      compensate_fitted hooks wf holds stands resumable pending exits popped ran
    handlerCompleted := fun ctx occurrence state after holds stands ran => by
      have kept := formedKeeps.handlerCompleted ctx occurrence state after holds.1 stands ran
      have orders := precedes_dependsIn hooks ctx
      obtain ⟨fits, grew⟩ := handlerCompleted_fits orders holds.1.1 holds.1.2 stands (Fitted.of_fits holds.2.1 holds.2.2) ran
      exact ⟨kept, ⟨fits.fits, fits.apart,
        handlerCompleted_keyed orders holds.1.1 holds.1.2 stands kept.1 kept.2 grew holds.2.1.keyed ran,
        ((handlerCompleted_held (given := True) orders holds.1.1 holds.1.2 stands (fun _ => holds.2.1.held)).1 _ ran).held
          trivial⟩, fits.joins⟩
    ready := fun _ _ _ _ _ _ holds stands popped ran => ready_fitted hooks wf holds stands popped ran
    handlerEnded := fun ctx occurrence state after holds stands ran => by
      have kept := formedKeeps.handlerEnded ctx occurrence state after holds.1 stands ran
      have orders := precedes_dependsIn hooks ctx
      obtain ⟨fits, grew⟩ := handlerEnded_fits orders holds.1.1 holds.1.2 stands (Fitted.of_fits holds.2.1 holds.2.2) ran
      exact ⟨kept, ⟨fits.fits, fits.apart,
        handlerEnded_keyed orders holds.1.1 holds.1.2 stands kept.1 kept.2 grew holds.2.1.keyed ran,
        (handlerEnded_held (given := True) orders holds.1.1 holds.1.2 stands (fun _ => holds.2.1.held) _ ran).held trivial⟩,
        fits.joins⟩ }

end Fitting

end Kernel.Proofs.Compensation
