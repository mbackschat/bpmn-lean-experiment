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
`registered_handlerFailure`). A compensation finds the runs it goes on with (`runs_held`, `hooks_find_runs`). This is
the lane's one module that imports the registry's Laws module, since it composes the registered hooks, and so stays in
every feature's rebuild cone (guard 15). Nothing executable imports this module.
-/

-- guard-exception(10): `runs_held` and its hook lemmas compose `Laws.Compensation` with the hooks of
-- `Proofs.Compensation.Hooks`, which import `Laws.Propagation`; as their own module (2026-12-18) they fell outside
-- Propagation's rebuild cone and gave `Laws.Compensation` a sixth direct importer (guard 15).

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
    obtain ⟨-, slots, -⟩ := entered_eq s record.subject scope record.snapshot.toList
    obtain ⟨unissued, -, -⟩ := entered_fresh tame record.subject stands record.snapshot.toList
    generalize entered : s.enterScope record.subject scope record.snapshot.toList none = pair at *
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
    rw [storeRun_stored]
    refine advances _ _ _ _ opened.1 opened.2.1 opened.2.2.1 opened.2.2.2.1 ?_ opening' (.inr fun run inside keyed => ?_)
    · have found := storeRun_found pair.1 (nestedRun ctx trigger record pair.2)
      rw [storeRun_stored, Laws.State.key_mk] at found
      exact Option.isSome_iff_exists.mpr ⟨_, found⟩
    · simp only [stored, Laws.State.putRun_runs] at inside
      rcases Laws.State.mem_put_or inside with old | rfl
      · exact absurd keyed.1 (keys run old)
      · exact waiting
  refine ⟨fun t context ran => ?_, fun holds failed => ?_⟩
  · obtain ⟨less', entered, began, ⟨facts, same, rfl, begun⟩⟩ := Laws.Compensation.beginHandler_spec ran
    obtain rfl : less' = less := (Nat.succ.inj same).symm
    refine Carried.same (s := began) ?_ (by rw [Laws.State.recordWrites_eq])
    rcases begun with ⟨group, entering, advanced⟩ | ⟨handler, element, _, rest⟩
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
      · exact retained.same (by rw [(Laws.State.openHandlerJob_shape _ _ _ _).2])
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
  have begun : ∀ owner completion record, Laws.Compensation.JoinReady ctx scope trigger s owner completion record →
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

theorem compensate_held (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (before : WellFormed ctx.program s) (formed : Formed precedes s) {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume}
    (stands : Laws.Step.ScopeStands s scope) (fresh : FreshCall s scope trigger) (held : given → GroupsHeld s) :
    (∀ t, Feature.Compensation.compensate ctx scope activity trigger leave resume s = .ok t → Carried given [] t) ∧
      (given → ¬ Missing (Feature.Compensation.compensate ctx scope activity trigger leave resume s)) := by
  have carried := carried_of before formed held
  have advanced : ∀ taken : List Compensable,
      taken.Perm (s.slots.compensation.retained.values.filter fun record =>
        (Feature.Compensation.visibleScopes ctx s scope).contains record.scope && activity.all (· == record.subject)) →
      (∀ t, Feature.Compensation.advance ctx scope trigger (s.startRun
          { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
            joins := Feature.Compensation.joinsOf ctx taken }) (Feature.Compensation.runBound ctx scope) = .ok t →
          Carried given [] t) ∧
        (given → ¬ Missing (Feature.Compensation.advance ctx scope trigger (s.startRun
          { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
            joins := Feature.Compensation.joinsOf ctx taken }) (Feature.Compensation.runBound ctx scope))) := by
    intro taken perm
    generalize shape : (
      { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
        joins := Feature.Compensation.joinsOf ctx taken } : CompensationRun) = run
    have inScope : run.scope = scope := by rw [← shape]
    have triggered : run.trigger = trigger := by rw [← shape]
    have idle : run.running = ∅ := by rw [← shape]
    have free : endsGroup run.onEnd = false := by rw [← shape]; rfl
    have unreadied : run.readied = ∅ := by rw [← shape]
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
    refine (runs_held orders _).1 _ _ [] _ opening (readied_opened formed.readied unreadied) (List.mem_map.mpr stands)
      (.of_freeRuns (freeRuns_of_apart (apart_of_counts (fun n => Nat.le_of_eq (same n)) formed.completions)))
      (by rw [present]; rfl) ⟨fun holds other inside grouped => ?_, ⟨fun record inside => ?_, fun other inside => ?_⟩,
        Laws.State.startRun_indexed carried.indexed run _⟩ (.inl rfl)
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
does not where `GroupsHeld` holds, which is `ReadinessFits`' Q4: the theorems below. `ReadinessFits` holds at every state
a closure reaches once the hooks discharge `ReadinessHooks` (#196 L1b, K5b), so until then the group's end stays a check
that rests on that obligation, and nothing else. -/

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
      compensate := fun ctx scope activity trigger leave resume state after holds stands resumable pending popped ran => by
        have kept := wf.compensate ctx scope activity trigger leave resume state after holds.1 stands resumable
          (fun element at_ resumed named => by
            obtain ⟨held, heldHolds, waiting⟩ := pending element at_ resumed named
            exact ⟨held, heldHolds.1, waiting⟩)
          (by
            obtain ⟨queue, unit, queueHolds, rest⟩ := popped
            exact ⟨queue, unit, queueHolds.1, rest⟩) ran
        exact ⟨kept, compensate_formed hooks holds.1 holds.2 stands popped kept ran⟩
      handlerCompleted := fun ctx occurrence state after holds stands ran => by
        have kept := wf.handlerCompleted ctx occurrence state after holds.1 stands ran
        exact ⟨kept, handlerCompleted_formed hooks holds.1 holds.2 stands kept ran⟩
      ready := fun ctx scope trigger ordinal state after holds stands ran => by
        have kept := wf.ready ctx scope trigger ordinal state after holds.1 stands ran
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
    ∃ taken : List Compensable, TakesOut (· ∈ Feature.Compensation.visibleScopes ctx state scope) activity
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
    (Laws.Compensation.compensate_selects ctx state scope activity) selected rfl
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
    rcases Laws.Compensation.visibleScopes_mem covered with same | ⟨entry, inside, named⟩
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
    (call : ∀ ctx root state, propagation.callOutputs ctx root state = do
      let (scope, writes, source) ← Feature.Work.Call.raisedOutputs ctx root state
      Feature.Data.writeOutputs ctx scope writes { rule := .outward, source } state)
    (drop : propagation.dropRuns = Feature.Compensation.dropWithin) : RaiseRegistered hooks propagation where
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
    obtain ⟨⟨_, _, _⟩, _, ran⟩ := Laws.Step.bind_ok ran
    refine Laws.Data.writeOutputs_induction (motive := fun t => Laws.State.Steady state t ∧
      Laws.State.allQueuedTokens t = Laws.State.allQueuedTokens state ∧ Laws.State.allSignals t = Laws.State.allSignals state ∧ t.slots = state.slots) (fun s target name value held => ?_)
      (fun s facts held => ⟨held.1.trans (Proofs.Step.recordWrites_steady s facts), by
        rw [Laws.State.recordWrites_eq]; exact held.2⟩)
      (fun s target name held => ⟨held.1.trans (Proofs.Step.holdTransient_steady s target name), by
        rw [Laws.State.holdTransient_eq]; exact held.2⟩) ⟨.refl _, rfl, rfl, rfl⟩ ran
    have same := Laws.State.setVariable_same s target name value
    exact ⟨held.1.trans (Proofs.Step.steady_of_same same), same.tokens.trans held.2.1,
      same.signals.trans held.2.2.1, same.slots.trans held.2.2.2⟩
  writeCaught ctx scope writes state _ ran :=
    Laws.Data.writeOutputs_induction (motive := fun t => Laws.State.allSignals t = Laws.State.allSignals state)
      (fun s target name value held => (Laws.State.setVariable_same s target name value).signals.trans held)
      (fun _ _ held => by rw [Laws.State.recordWrites_eq]; exact held)
      (fun _ _ _ held => by rw [Laws.State.holdTransient_eq]; exact held) rfl
      (caught ctx scope writes state ▸ ran)
  mappedErrorOutputs _ _ _ state _ ran := by
    rw [mapped] at ran
    exact Laws.Work.mappedErrorOutputs_keeps (motive := fun t => Laws.State.allSignals t = Laws.State.allSignals state)
      (fun _ _ _ _ _ held wrote => Laws.Data.writeOutputs_induction
        (motive := fun t => Laws.State.allSignals t = Laws.State.allSignals state) (fun s target name value same =>
          (Laws.State.setVariable_same s target name value).signals.trans same)
        (fun _ _ same => by rw [Laws.State.recordWrites_eq]; exact same)
        (fun _ _ _ same => by rw [Laws.State.holdTransient_eq]; exact same) held wrote) rfl ran
  dropRuns ctx scope state := by
    rw [drop, Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq]
    rfl

/-- The registered hooks register a raise. -/
theorem raiseRegistered : ∃ propagation, RaiseRegistered Registry.hooks propagation :=
  ⟨_, raiseRegistered_of Laws.Registry.hooks_arriveThrow Laws.Registry.hooks_raise (by simp only)
    Laws.Registry.hooks_eventStart Laws.Registry.hooks_catches (by simp only) (fun _ _ _ _ => by simp only)
    (fun _ _ _ => by simp only) (by simp only)⟩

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

/-- **A conclusion's readiness roots are fresh** (#196 L2, the readiness half): when the queued readiness work fits and
the readiness roots are apart at the state a conclusion journalled, under hooks that keep both, every root the
conclusion computes for a readiness work of its batch is queued nowhere and taken by no other signal of the batch
(`readyRoot_fresh`), so `Step.conclude` fails with `group-key-collision` only over finish roots
(`Laws.Step.conclude_collision`). -/
theorem conclude_readyRoot_fresh {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (readiness : ReadinessHooks hooks hookWrites) (rooted : RootsHooks hooks hookWrites)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {state notified written : State} {groups : List (Option UnitKey)}
    (fits : ReadiedInv ctx.program (Step.journalDraft unit cause element owner state))
    (roots : RootedInv ctx.program (Step.journalDraft unit cause element owner state))
    (folded : state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state)
      (Step.journalDraft unit cause element owner state) = .ok notified)
    (wrote : hooks.written ctx (state.writes.drop state.draft.offered) notified = .ok written)
    (keyed : written.batchSignals.mapM (fun signal => Step.groupKey? ctx written (Step.signalWork hooks ctx signal)) = .ok groups)
    {index : Nat} {key : UnitKey} (found : groups[index]?.join = some key)
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (queued : written.batchSignals[index]? = some (.compensationReady scope trigger ordinal)) :
    key ∉ written.queuedSignals ∧ ∀ other, groups[other]?.join = some key → other = index :=
  have keep := fun {inv : Program → State → Prop} (contract : Laws.Step.HookContract hooks hookWrites inv)
      (holds : inv ctx.program (Step.journalDraft unit cause element owner state)) =>
    contract.written _ _ _ _ (Laws.Step.foldlM_keeps (fun _ _ _ kept ran => contract.cancelled _ _ _ _ kept ran) _ _ _
      holds folded) wrote
  readyRoot_fresh (keep readiness.contract fits).2 (keep rooted.contract roots).2 (Laws.Step.groupsRoots_of keyed) found
    queued

/-- **A conclusion's group roots are fresh** (#196 L2): under the pairs beside `WellFormed` for the queued readiness
work, for the readiness roots and for the bodies a batch finishes at the state a conclusion journalled, and hooks that
keep all three, a readiness root is fresh (`readyRoot_fresh`), a finish root is queued nowhere (`finishRoot_free`), no
finish root is a readiness root, and the batch finishes at most one body (`FinishesOnce`), so `Step.groupsFresh` holds
and `group-key-collision` (`Laws.Step.conclude_collision`) does not fire. -/
theorem conclude_groupsFresh {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (readiness : ReadinessHooks hooks hookWrites) (rooted : RootsHooks hooks hookWrites)
    (finishing : FinishHooks hooks hookWrites)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {state notified written : State} {groups : List (Option UnitKey)}
    (fits : ReadiedInv ctx.program (Step.journalDraft unit cause element owner state))
    (roots : RootedInv ctx.program (Step.journalDraft unit cause element owner state))
    (once : FinishedInv ctx.program (Step.journalDraft unit cause element owner state))
    (folded : state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state)
      (Step.journalDraft unit cause element owner state) = .ok notified)
    (wrote : hooks.written ctx (state.writes.drop state.draft.offered) notified = .ok written)
    (keyed : written.batchSignals.mapM (fun signal => Step.groupKey? ctx written (Step.signalWork hooks ctx signal)) = .ok groups) :
    Step.groupsFresh written groups = true := by
  have keep := fun {inv : Program → State → Prop} (contract : Laws.Step.HookContract hooks hookWrites inv)
      (holds : inv ctx.program (Step.journalDraft unit cause element owner state)) =>
    contract.written _ _ _ _ (Laws.Step.foldlM_keeps (fun _ _ _ kept ran => contract.cancelled _ _ _ _ kept ran) _ _ _
      holds folded) wrote
  have fitsW := (keep readiness.contract fits).2
  have rootsW := (keep rooted.contract roots).2
  have groupsW := Laws.Step.groupsRoots_of keyed
  have onceW := (keep finishing.contract once).2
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

end Kernel.Proofs.Compensation
