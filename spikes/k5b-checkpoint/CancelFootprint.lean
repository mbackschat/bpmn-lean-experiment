import Lean
import Kernel.Proofs.Concurrency
import Kernel.Proofs.Concurrency.Removal
import Kernel.Laws.Listeners
import Kernel.Laws.Data
import Kernel.Laws.Registry
import Kernel.Laws.Subscriptions
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Release
import Kernel.Run

/-! # Spike (K5b final checkpoint, measurement 1): a co-offered remover's footprint, the queued `cancel`

Q9 is #393's class: no removal takes a target another pending batch queued. The cancel catch it measured is forced on
admitted programs. This file measures a remover admission does admit beside a concurrent sibling: the queued
`Signal.cancel` an interrupting boundary's firing queues (`Boundary.fire`), on the admitted witness `w1`, where a Signal
End fans out to an interrupting boundary on a Sub-Process and one on a root User Task in parallel branches, so the two
firings' batches `[cancel SP, complete BSP]` and `[cancel T, complete BT]` are offered together once the throw's batch
drains, and either cancellation runs while the other batch is pending.

Part 1 is general, over every state and every run of the unit: the remover's whole run (`Step.runEnabled` of
`.cancel id`: the gate, `State.cancelOccurrence`, the conclusion's listeners, process end, write notice, releases and
queueing) keeps standing exactly what stood outside the scope occurrences `id` owns (`cancelUnit_stands`), removes no
occurrence it did not hold (`cancelUnit_mono`), and keeps every occurrence other than `id`, the reservations of the items
attached to it and those inside its scope occurrences (`cancelUnit_keeps`). A queued signal whose staleness reads nothing
(every kind but a begin and an `occur`) keeps its gate where its targets keep standing (`gone_kept`).

Part 2 applies it on `w1` at the reachable pair. Part 3 is the negative control. -/

namespace K5bCP

open Kernel Kernel.Step Kernel.Laws Kernel.Laws.Step Kernel.Laws.State

/-! ## Part 1: the footprint, general -/

/-- What the footprint reads: the scope and occurrence maps. -/
def Maps (before after : State) : Prop :=
  after.scopeMap = before.scopeMap ∧ after.occurrenceMap = before.occurrenceMap

theorem Maps.refl (s : State) : Maps s s := ⟨rfl, rfl⟩

theorem Maps.trans {a b c : State} (one : Maps a b) (two : Maps b c) : Maps a c :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

theorem mapFrames : Laws.Listeners.Frames Maps where
  refl := Maps.refl
  trans := Maps.trans
  occurrences same _ member := occurrences_of_map same.2.symm member

/-- A listener's variable operations, applied by the registered Data writer, keep the maps. -/
theorem applyOps_maps {α : Type} {held : α → String → Option Value → Option α} {ctx : Ctx}
    {start : ScopeOccurrenceId} {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource}
    {operations : List VariableOp} {carried : α} {state : State} {result : α × State}
    (ran : Feature.Data.applyOps held ctx start own source operations carried state = .ok result) :
    Maps state result.2 :=
  Laws.Data.applyOps_induction (Maps state)
    (fun s _ _ _ _ kept _ wrote => Laws.Data.writeOutputs_induction (Maps state)
      (fun t offered target name value same => by
        rcases setVariableAs_cases t offered target name value with eq | eq <;> rw [eq] <;> exact same)
      (fun t facts same => by rw [recordWrites_eq]; exact same)
      (fun t target name same => by rw [holdTransient_eq]; exact same) kept wrote)
    (fun s name owner kept => by
      unfold Feature.Data.removeAt
      split
      · split <;> exact kept
      · exact kept)
    (Maps.refl _) ran

theorem registered_cancelled_maps {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Registry.hooks.cancelled ctx occurrence state = .ok after) : Maps state after := by
  rw [Laws.Registry.hooks_cancelled] at ran
  exact (Laws.Listeners.cancelledEnds_keeps (inv := fun _ => True) mapFrames
    (fun _ _ _ _ _ _ _ _ _ wrote => by
      rw [Laws.Registry.listenersHooks_apply] at wrote
      exact ⟨trivial, applyOps_maps wrote⟩)
    (fun _ chain _ => by rw [rewriteFrames_eq]; exact ⟨trivial, rfl, rfl⟩) trivial ran).2

theorem registered_processListen_maps {ctx : Ctx} {event : ListenerEvent} {state after : State}
    (ran : Registry.hooks.processListen ctx event State.root state = .ok after) : Maps state after := by
  rw [Laws.Registry.hooks_processListen] at ran
  exact (Laws.Listeners.processListen_keeps (inv := fun _ => True) mapFrames
    (fun _ _ _ _ _ _ _ _ wrote => by
      rw [Laws.Registry.listenersHooks_apply] at wrote
      exact ⟨trivial, applyOps_maps wrote⟩) trivial ran).2

theorem cancelled_fold_maps {ctx : Ctx} :
    ∀ (list : List Occurrence) (state after : State),
      list.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) state = .ok after → Maps state after
  | [], state, after, ran => by cases ran; exact Maps.refl _
  | occurrence :: rest, state, after, ran => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨middle, first, ran⟩ := bind_ok ran
    exact (registered_cancelled_maps first).trans (cancelled_fold_maps rest middle after ran)

theorem maps_evaluate {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {start s after : State} {fires : Bool}
    (kept : Maps start s) (ran : Feature.Subscriptions.evaluateItem ctx item trigger s = .ok (after, fires)) :
    Maps start after := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | exact kept | (rw [rekindItem_eq]; exact kept)

theorem maps_fireAll {start s : State} (kept : Maps start s) (write : Option WriteEvent) :
    ∀ items : List OpenItem, Maps start (Feature.Subscriptions.fireAll write items s) := by
  intro items
  unfold Feature.Subscriptions.fireAll
  induction items generalizing s with
  | nil => exact kept
  | cons item rest next =>
    refine next ?_
    show Maps start (s.signal _)
    rw [signal_eq]; exact kept

/-- The registered write notice (`Subscriptions.offerWrites`) keeps the maps. -/
theorem registered_written_maps {ctx : Ctx} {writes : List WriteEvent} {state after : State}
    (ran : Registry.hooks.written ctx writes state = .ok after) : Maps state after := by
  rw [Laws.Registry.hooks_written] at ran
  unfold Feature.Subscriptions.offerWrites at ran
  obtain ⟨⟨offered, _⟩, folded, ran⟩ := Laws.ok_bind ran
  cases ran
  unfold Feature.Subscriptions.offerBeside at folded
  refine Laws.foldlM_holds (holds := fun pair => Maps state pair.1) _ ?_ _ (after, _) (Maps.refl _) folded
  intro ⟨current, earlier⟩ write next _ kept stepped
  obtain ⟨⟨evaluated, fired⟩, inner, stepped⟩ := Laws.ok_bind stepped
  obtain ⟨⟨firings, dropped⟩, resolved, stepped⟩ := Laws.ok_bind stepped
  cases stepped
  have evaluatedKept := Laws.foldlM_holds (holds := fun pair => Maps state pair.1) _ ?step _ _ kept inner
  · refine maps_fireAll ?_ _ _
    rw [recordDropped_eq]
    exact evaluatedKept
  case step =>
    intro ⟨current, fired⟩ ⟨item, trigger⟩ next _ kept stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := Laws.ok_bind stepped
    cases stepped
    exact maps_evaluate kept evaluation

/-- **The conclusion of a micro-step under the registered hooks keeps the maps**: listeners, process end, the write
notice, the releases and the queueing change neither. -/
theorem registered_conclude_maps {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state after : State}
    (ran : conclude Registry.hooks ctx unit cause element owner state = .ok after) : Maps state after := by
  obtain ⟨folded, written, grouped, notified, ⟨offered, wrote, released⟩, _, made⟩ := conclude_ok ran
  obtain ⟨cancelled, fold, ended⟩ := notified.parts
  have one := cancelled_fold_maps _ _ _ fold
  have two : Maps cancelled folded := by
    rcases processEnd_ok ended with rfl | ⟨_, heard⟩
    · exact Maps.refl _
    · exact registered_processListen_maps heard
  have three := registered_written_maps wrote
  have shape := released.trans (queueReleases_eq _ _ _)
  subst made
  refine one.trans (two.trans ?_)
  refine ⟨?_, ?_⟩
  · simp only [queueBatch_grouped_eq]; rw [shape]; exact three.1
  · simp only [queueBatch_grouped_eq]; rw [shape]; exact three.2

/-! ### The State operation: `State.cancelOccurrence` -/

/-- `atOrBelow` in the `stands` form: `τ` is `σ` or lies below it. -/
theorem atOrBelow_def' (σ τ : ScopeOccurrenceId) : State.atOrBelow σ τ = (τ == σ || State.below σ.segments τ.segments) := by
  unfold State.atOrBelow; rfl

/-- **Leaving `σ` keeps standing exactly what stood outside `σ` and its interior.** -/
theorem stands_leaveScope (le : Issue → Issue → Bool) (u : State) (σ τ : ScopeOccurrenceId) :
    (u.leaveScope le σ).stands τ = (u.stands τ && !State.atOrBelow σ τ) := by
  obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) u σ []
  rw [(Laws.State.leaveScope_eq (le := le) u σ).1, atOrBelow_def']
  simp only [State.stands, State.scopeOf?]
  rw [made]
  by_cases same : τ = σ
  · subst same; simp
  · have ne : (τ == σ) = false := by simpa using same
    have ne' : ¬ compare σ τ = .eq := fun h => same (Std.LawfulEqOrd.eq_of_compare h).symm
    rw [Std.ExtTreeMap.getElem?_erase, if_neg ne']
    simp only [Std.ExtTreeMap.getElem?_filter', ne, Bool.false_or]
    cases h : u.scopeMap[τ]? with
    | none => simp
    | some entry =>
      cases b : State.below σ.segments τ.segments <;> simp [Option.filter]

theorem getElem?_foldl_erase {m : Std.ExtTreeMap OccurrenceId Occurrence compare} (l : List OccurrenceId)
    (k : OccurrenceId) : (l.foldl (·.erase ·) m)[k]? = if k ∈ l then none else m[k]? := by
  induction l generalizing m with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.ExtTreeMap.getElem?_erase, List.mem_cons]
    by_cases inRest : k ∈ rest
    · simp [inRest]
    · by_cases same : a = k
      · subst same; simp
      · have ne : ¬ compare a k = .eq := fun h => same (Std.LawfulEqOrd.eq_of_compare h)
        simp [inRest, ne, Ne.symm same]

theorem keyedOn_foldl' (l : List OccurrenceId) {m : Std.ExtTreeMap OccurrenceId Occurrence compare}
    (keyed : OccurrencesKeyed m) : OccurrencesKeyed (l.foldl (·.erase ·) m) := by
  induction l generalizing m with
  | nil => exact keyed
  | cons a rest ih => exact ih (Keyed.keyedOn_erase keyed a)

/-- An occurrence a map holds under its own key, read through `occurrence?`. -/
theorem occurrence?_iff (s : State) (k : OccurrenceId) (o : Occurrence) :
    s.occurrence? k = some o ↔ s.occurrenceMap[k]? = some o ∧ o.id = k := by
  rw [occurrence?_def]
  cases h : s.occurrenceMap[k]? with
  | none => simp
  | some v =>
    simp only [Option.filter, Option.some.injEq]
    constructor
    · intro e; split at e
      · rename_i named; cases e; exact ⟨rfl, by simpa using named⟩
      · cases e
    · rintro ⟨rfl, named⟩; simp [named]

/-- The reservations a cancellation of `id` withdraws with the items attached to it (`State.disarm`), read where it
reads them. -/
def detached (t : State) (id : OccurrenceId) : List OccurrenceId :=
  ((t.closeOwnItems id).attachedItems id).map (·.id.occurrence)

theorem withdrawOccurrence_fields (t : State) (id : OccurrenceId) :
    (t.withdrawOccurrence id).scopeMap = t.scopeMap ∧ (t.withdrawOccurrence id).owners = t.owners ∧
      ∃ removed : List OccurrenceId, (∀ k ∈ removed, k ∈ detached t id) ∧
        (t.withdrawOccurrence id).occurrenceMap = removed.foldl (·.erase ·) t.occurrenceMap := by
  rw [withdrawOccurrence_def]
  have inner : ∀ (l : List ScopeOccurrence) (u : State),
      (l.foldl (fun t entry => t.withdrawInside entry.id) u).scopeMap = u.scopeMap ∧
      (l.foldl (fun t entry => t.withdrawInside entry.id) u).owners = u.owners ∧
      (l.foldl (fun t entry => t.withdrawInside entry.id) u).occurrenceMap = u.occurrenceMap := by
    intro l
    induction l with
    | nil => intro u; exact ⟨rfl, rfl, rfl⟩
    | cons e rest ih =>
      intro u
      obtain ⟨a, b, c⟩ := ih (u.withdrawInside e.id)
      simp only [List.foldl_cons]
      rw [a, b, c, withdrawInside_eq]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a, b, c⟩ := inner (t.ownedBy id) ((t.closeOwnItems id).disarm id)
  have co : (t.closeOwnItems id).scopeMap = t.scopeMap ∧ (t.closeOwnItems id).owners = t.owners ∧
      (t.closeOwnItems id).occurrenceMap = t.occurrenceMap := by rw [closeOwnItems_def]; exact ⟨rfl, rfl, rfl⟩
  rw [a, b, c, disarm_def]
  refine ⟨co.1, co.2.1, _, fun k member => ?_, by simp only; rw [co.2.2]⟩
  obtain ⟨item, inside, named⟩ := List.mem_filterMap.mp member
  refine List.mem_map.mpr ⟨item, inside, ?_⟩
  cases h : (((t.closeOwnItems id).occurrenceMap[item.id.occurrence]?).filter (!·.begun)) <;> simp_all

/-- **Leaving `σ` keeps every occurrence outside `σ` and its interior**, in a keyed occurrence map. -/
theorem occurrence_leaveScope (le : Issue → Issue → Bool) {u : State} (keyed : OccurrencesKeyed u.occurrenceMap)
    (σ : ScopeOccurrenceId) {k : OccurrenceId} {o : Occurrence} (found : u.occurrence? k = some o)
    (outside : State.atOrBelow σ o.scope = false) : (u.leaveScope le σ).occurrence? k = some o := by
  obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) u σ []
  rw [occurrence?_iff] at found ⊢
  rw [(Laws.State.leaveScope_eq (le := le) u σ).1]
  simp only
  rw [made]
  simp only [Std.ExtTreeMap.getElem?_filter', found.1, Option.filter]
  refine ⟨?_, found.2⟩
  have notCleared : (u.clearedOccurrences le σ []).any (·.id == k) = false := by
    rw [Bool.eq_false_iff]
    intro any
    obtain ⟨c, member, named⟩ := List.any_eq_true.mp any
    rw [clearedOccurrences_def] at member
    obtain ⟨current, inTree, member⟩ := List.mem_flatMap.mp member
    rw [List.mem_mergeSort, List.mem_filter] at member
    obtain ⟨atCurrent, picked⟩ := member
    obtain ⟨key, atKey⟩ := Range.mem_rangeValues atCurrent
    have own := keyed key c atKey
    have same : c.id = k := by simpa using named
    rw [← own, same, found.1] at atKey
    cases atKey
    simp only [Bool.and_eq_true, beq_iff_eq] at picked
    have := subtree_atOrBelow (List.mem_reverse.mp inTree)
    rw [← picked.1, outside] at this
    cases this
  simp [notCleared]

/-- Leaving a scope occurrence removes occurrences only. -/
theorem occurrence_leaveScope_mono (le : Issue → Issue → Bool) (u : State) (σ : ScopeOccurrenceId) {k : OccurrenceId}
    {o : Occurrence} (found : (u.leaveScope le σ).occurrence? k = some o) : u.occurrence? k = some o := by
  obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) u σ []
  rw [occurrence?_iff] at found ⊢
  rw [(Laws.State.leaveScope_eq (le := le) u σ).1] at found
  simp only at found
  rw [made] at found
  simp only [Std.ExtTreeMap.getElem?_filter'] at found
  refine ⟨?_, found.2⟩
  cases h : u.occurrenceMap[k]? with
  | none => rw [h] at found; simp at found
  | some v =>
    rw [h] at found
    simp only [Option.filter] at found
    split at found <;> simp_all

/-- Leaving the owned scope occurrences one after the other. -/
theorem fold_leave (le : Issue → Issue → Bool) :
    ∀ (L : List ScopeOccurrence) (u : State),
      (∀ τ, (L.foldl (fun t entry => t.leaveScope le entry.id) u).stands τ =
        (u.stands τ && !L.any fun e => State.atOrBelow e.id τ)) ∧
      (∀ k o, (L.foldl (fun t entry => t.leaveScope le entry.id) u).occurrence? k = some o → u.occurrence? k = some o) ∧
      (OccurrencesKeyed u.occurrenceMap → ∀ k o, u.occurrence? k = some o →
        (∀ e ∈ L, State.atOrBelow e.id o.scope = false) →
        (L.foldl (fun t entry => t.leaveScope le entry.id) u).occurrence? k = some o)
  | [], u => ⟨fun τ => by simp, fun _ _ h => h, fun _ _ _ h _ => h⟩
  | e :: rest, u => by
    obtain ⟨st, mono, keep⟩ := fold_leave le rest (u.leaveScope le e.id)
    refine ⟨fun τ => ?_, fun k o h => occurrence_leaveScope_mono le u e.id (mono k o h), fun keyed k o found outside => ?_⟩
    · simp only [List.foldl_cons, List.any_cons]
      rw [st τ, stands_leaveScope]
      cases u.stands τ <;> cases State.atOrBelow e.id τ <;> simp
    · simp only [List.foldl_cons]
      exact keep (leaveScope_occurrencesKeyed keyed e.id) k o
        (occurrence_leaveScope le keyed e.id found (outside e (List.mem_cons_self ..)))
        fun e' member => outside e' (List.mem_cons_of_mem _ member)

/-- **The cancellation's State footprint**: of a standing occurrence `id`, it keeps standing exactly what stood
outside the scope occurrences `id` owns, removes no occurrence it did not hold, and keeps, in a keyed occurrence map,
every occurrence other than `id`, the reservations of the items attached to it (`detached`) and those inside its scope
occurrences. -/
theorem cancelOccurrence_footprint (le : Issue → Issue → Bool) (t : State) (id : OccurrenceId) {occ : Occurrence}
    (present : t.occurrence? id = some occ) :
    (∀ τ, (t.cancelOccurrence le id).stands τ = (t.stands τ && !(t.ownedBy id).any fun e => State.atOrBelow e.id τ)) ∧
    (∀ k o, (t.cancelOccurrence le id).occurrence? k = some o → t.occurrence? k = some o) ∧
    (OccurrencesKeyed t.occurrenceMap → ∀ k o, t.occurrence? k = some o → k ≠ id → k ∉ detached t id →
      (∀ e ∈ t.ownedBy id, State.atOrBelow e.id o.scope = false) → (t.cancelOccurrence le id).occurrence? k = some o) := by
  obtain ⟨_, _, eq⟩ := cancelOccurrence_some (le := le) present
  obtain ⟨scopes, owners, removed, within, occs⟩ := withdrawOccurrence_fields t id
  have owned : (t.withdrawOccurrence id).ownedBy id = t.ownedBy id := by rw [ownedBy_def, ownedBy_def, scopes, owners]
  have sorted := fold_leave le (((t.withdrawOccurrence id).ownedBy id).mergeSort fun a b => le a.position b.position)
    (State.withoutRecord (t.withdrawOccurrence id) id)
  rw [← removeOccurrence_def] at sorted
  obtain ⟨st, mono, keep⟩ := sorted
  have anyEq : ∀ τ, ((((t.withdrawOccurrence id).ownedBy id).mergeSort fun a b => le a.position b.position).any
      fun e => State.atOrBelow e.id τ) = (t.ownedBy id).any fun e => State.atOrBelow e.id τ := by
    intro τ; rw [owned, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    simp only [List.mem_mergeSort]
  have recordStands : ∀ τ, (State.withoutRecord (t.withdrawOccurrence id) id).stands τ = t.stands τ := by
    intro τ; rw [withoutRecord_eq]; simp only [State.stands, State.scopeOf?, scopes]
  have recordOcc : ∀ k, (State.withoutRecord (t.withdrawOccurrence id) id).occurrenceMap[k]? =
      if k = id then none else (if k ∈ removed then none else t.occurrenceMap[k]?) := by
    intro k; rw [withoutRecord_eq]; simp only; rw [Std.ExtTreeMap.getElem?_erase, occs, getElem?_foldl_erase]
    by_cases same : k = id
    · subst same; simp
    · have ne : ¬ compare id k = .eq := fun h => same (Std.LawfulEqOrd.eq_of_compare h).symm
      simp [ne, same]
  rw [eq]
  refine ⟨fun τ => ?_, fun k o found => ?_, fun keyed k o found ne notDetached outside => ?_⟩
  · show (((t.withdrawOccurrence id).removeOccurrence le id).stands τ) = _
    rw [st τ, recordStands, anyEq]
  · have h := mono k o found
    rw [occurrence?_iff] at h ⊢
    rw [recordOcc] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · exact h
  · show ((t.withdrawOccurrence id).removeOccurrence le id).occurrence? k = some o
    have keyedR : OccurrencesKeyed (State.withoutRecord (t.withdrawOccurrence id) id).occurrenceMap := by
      rw [withoutRecord_eq]; simp only
      exact Keyed.keyedOn_erase (by rw [occs]; exact keyedOn_foldl' removed keyed) id
    refine keep keyedR k o ?_ fun e member => outside e (by rw [← owned]; exact List.mem_mergeSort.mp member)
    rw [occurrence?_iff] at found ⊢
    rw [recordOcc, if_neg ne, if_neg fun inside => notDetached (within k inside)]
    exact found

/-! ### The unit: the whole run of a queued `cancel` -/

/-- A cancellation keeps the queue and the running batch (gate 2c's `cancelFrame`, restated here). -/
theorem cancelOccurrence_batch (le : Issue → Issue → Bool) (s : State) (id : OccurrenceId) :
    (s.cancelOccurrence le id).batchSignals = s.batchSignals := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]
  | some occurrence =>
    obtain ⟨_, _, eq⟩ := cancelOccurrence_some (le := le) found
    rw [eq]
    show ((s.withdrawOccurrence id).removeOccurrence le id).batchSignals = _
    have withdrawn : (s.withdrawOccurrence id).batchSignals = s.batchSignals := by
      have kept := withdrawAll_kept (s.ownedBy id) ((s.closeOwnItems id).disarm id)
      rw [withdrawOccurrence_def, kept.batchSignals, disarm_def, closeOwnItems_def]
    rw [removeOccurrence_def, ← withdrawn]
    generalize ((s.withdrawOccurrence id).ownedBy id).mergeSort _ = scopes
    have base : (State.withoutRecord (s.withdrawOccurrence id) id).batchSignals = (s.withdrawOccurrence id).batchSignals := rfl
    generalize State.withoutRecord (s.withdrawOccurrence id) id = t at base
    induction scopes generalizing t with
    | nil => exact base
    | cons entry rest ih => exact ih _ ((leaveScope_signals t entry.id).trans base)

/-- **The remover's footprint, over its whole run**: a committed `cancel` unit (`Step.runEnabled`, its gate,
`State.cancelOccurrence`, absorption and the conclusion under the registered hooks) keeps standing exactly what stood
outside the scope occurrences `id` owns, removes occurrences only, and keeps, in a keyed occurrence map, every
occurrence other than `id`, its attached reservations (`detached`) and those inside its scope occurrences. General over
every state, key, batch and context. -/
theorem cancelUnit_footprint {ctx : Ctx} {key batch key' : UnitKey} {id : OccurrenceId} {s after : State}
    (ran : runEnabled Registry.hooks ctx (.signal key (.cancel id) batch) s = .ok (key', after)) :
    (∀ τ, after.stands τ = (s.stands τ && !(s.ownedBy id).any fun e => State.atOrBelow e.id τ)) ∧
    (∀ k o, after.occurrence? k = some o → s.occurrence? k = some o) ∧
    (OccurrencesKeyed s.occurrenceMap → ∀ k o, s.occurrence? k = some o → k ≠ id → k ∉ detached s id →
      (∀ e ∈ s.ownedBy id, State.atOrBelow e.id o.scope = false) → after.occurrence? k = some o) := by
  obtain ⟨_, stepped⟩ := runEnabled_signal ran
  obtain ⟨-, -, next, absorbed, body, absorbs, concluded⟩ := microStep_ok stepped
  rw [dispatchSignal_eq] at body
  obtain ⟨-, present, run⟩ := perform_ok body
  simp only [signalWork] at run present
  cases run
  -- the unit's start differs from `s` only in the queue and the issuer
  generalize hT : ({ ({ s with queuedSignals := s.queuedSignals.erase key } : State) with issuing := key, issueNext := 0 } : State) = t at present absorbs
  have tOcc : t.occurrence? = s.occurrence? := by subst hT; rfl
  have tStands : t.stands = s.stands := by subst hT; rfl
  have tOwned : t.ownedBy = s.ownedBy := by subst hT; rfl
  have tMap : t.occurrenceMap = s.occurrenceMap := by subst hT; rfl
  have tDetached : detached t id = detached s id := by
    subst hT; simp only [detached, closeOwnItems_def, State.attachedItems]
  obtain ⟨occ, found⟩ : ∃ occ, t.occurrence? id = some occ := by
    unfold gone at present
    simp only [List.any_cons, List.any_nil, Bool.or_false] at present
    cases h : t.occurrence? id with
    | none => simp [h] at present
    | some occ => exact ⟨occ, rfl⟩
  rw [absorb_quiet (by rw [cancelOccurrence_batch]; subst hT; simp)] at absorbs
  cases absorbs
  have maps := registered_conclude_maps concluded
  have afterStands : ∀ τ, after.stands τ = (t.cancelOccurrence ctx.positionLe id).stands τ := fun τ => by
    simp only [State.stands, scopeOf?_congr maps.1]
  have afterOcc : ∀ k, after.occurrence? k = (t.cancelOccurrence ctx.positionLe id).occurrence? k := fun k => by
    rw [occurrence?_def, occurrence?_def, maps.2]
  obtain ⟨st, mono, keep⟩ := cancelOccurrence_footprint ctx.positionLe t id found
  refine ⟨fun τ => ?_, fun k o h => ?_, fun keyed k o h ne notDetached outside => ?_⟩
  · rw [afterStands, st, tStands, tOwned]
  · rw [afterOcc] at h; rw [← tOcc]; exact mono k o h
  · rw [afterOcc]
    exact keep (by rw [tMap]; exact keyed) k o (by rw [tOcc]; exact h) ne (by rw [tDetached]; exact notDetached)
      (by rw [tOwned]; exact outside)

/-! ### The gate of the producers a cancellation meets -/

/-- **A queued signal's gate reads only whether the targets it requires stand and the occurrences it acts on are
held**, for every kind whose staleness reads nothing (all but a begin and an `occur`): where those keep across a run,
so does the gate. The analogue of Q9's `write_gate_kept` for `cancel`, `complete`, `remove`, `compensate` and the rest. -/
theorem gone_kept {a b : State} {work : SignalWork}
    (requires : ∀ τ ∈ work.requires, b.stands τ = a.stands τ)
    (acts : ∀ k ∈ work.acts, (b.occurrence? k).isNone = (a.occurrence? k).isNone) : gone b work = gone a work := by
  unfold gone
  have r : work.requires.any (fun scope => !b.stands scope) = work.requires.any (fun scope => !a.stands scope) :=
    by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact ⟨fun ⟨τ, m, h⟩ => ⟨τ, m, by rw [← requires τ m]; exact h⟩, fun ⟨τ, m, h⟩ => ⟨τ, m, by rw [requires τ m]; exact h⟩⟩
  have o : work.acts.any (fun id => (b.occurrence? id).isNone) = work.acts.any (fun id => (a.occurrence? id).isNone) :=
    by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact ⟨fun ⟨k, m, h⟩ => ⟨k, m, by rw [← acts k m]; exact h⟩, fun ⟨k, m, h⟩ => ⟨k, m, by rw [acts k m]; exact h⟩⟩
  rw [r, o]

theorem stale_quiet {s : State} {work : SignalWork} (scopes : work.scopes = []) (occurrences : work.occurrences = []) :
    stale s work = false := by
  unfold stale; rw [scopes, occurrences]; rfl

/-- The co-offered producers' gates across the remover: a queued `cancel` or `complete` of an occurrence the remover keeps
reads the same gate after it. -/
theorem acts_gate_kept {a b : State} {k : OccurrenceId} {o : Occurrence} (held : a.occurrence? k = some o)
    (kept : b.occurrence? k = some o) (hooks : Hooks) (ctx : Ctx) :
    (gone b (signalWork hooks ctx (.cancel k)) = gone a (signalWork hooks ctx (.cancel k))) ∧
    ∀ leave outputs rule, gone b (signalWork hooks ctx (.complete k leave outputs rule)) =
      gone a (signalWork hooks ctx (.complete k leave outputs rule)) := by
  have same : (b.occurrence? k).isNone = (a.occurrence? k).isNone := by rw [held, kept]
  refine ⟨gone_kept (by simp [signalWork]) (fun k' m => by simp [signalWork] at m; subst m; exact same),
    fun leave outputs rule => gone_kept (by simp [signalWork]) (fun k' m => by simp [signalWork] at m; subst m; exact same)⟩

/-- A signal unit the closure relation fires (`Proofs.Concurrency.fire`) runs the signal queued under its key, as
`Step.runEnabled` runs it, its reports dropped. -/
theorem fire_signal_runs {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {key : UnitKey} {s after : State}
    {keys : List UnitKey} (ran : Proofs.Concurrency.fire hooks ctx d (.signal key) s = some (.ok (keys, after))) :
    ∃ sig batch key' after', s.queuedSignals[key]? = some sig ∧
      runEnabled hooks ctx (.signal key sig batch) s = .ok (key', after') ∧ after = { after' with reporting := [] } := by
  unfold Proofs.Concurrency.fire at ran
  simp only at ran
  obtain ⟨found, hfind, hrun⟩ := Option.map_eq_some_iff.mp ran
  have member := List.mem_of_find?_eq_some hfind
  have named := List.find?_some hfind
  cases found with
  | signal unit sig batch =>
    simp only [Proofs.Concurrency.ClosureUnit.names, beq_iff_eq] at named
    subst named
    cases h : runEnabled hooks ctx (.signal key sig batch) s with
    | error e => rw [h] at hrun; cases hrun
    | ok pair =>
      rw [h] at hrun
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun
      refine ⟨sig, batch, pair.1, pair.2, ?_, h, hrun.2.symm⟩
      rcases List.mem_append.mp member with listed | root
      · exact mem_enabledUnits listed
      · unfold Proofs.Concurrency.rootFirst at root
        split at root
        · rename_i u sig' first
          split at root
          · simp only [List.mem_singleton, Enabled.signal.injEq] at root
            obtain ⟨rfl, rfl, -⟩ := root
            exact firstBreadth_mem first
          · cases root
        · cases root
  | token => simp [Proofs.Concurrency.ClosureUnit.names] at named
  | idle => simp [Proofs.Concurrency.ClosureUnit.names] at named

/-- The footprint of a fired `cancel` unit, read at the closure relation's step. -/
theorem fire_cancel_footprint {ctx : Ctx} {d : Option UnitKey} {key : UnitKey} {id : OccurrenceId} {s after : State}
    {keys : List UnitKey} (queued : s.queuedSignals[key]? = some (.cancel id))
    (ran : Proofs.Concurrency.fire Registry.hooks ctx d (.signal key) s = some (.ok (keys, after))) :
    (∀ τ, after.stands τ = (s.stands τ && !(s.ownedBy id).any fun e => State.atOrBelow e.id τ)) ∧
    (∀ k o, after.occurrence? k = some o → s.occurrence? k = some o) ∧
    (OccurrencesKeyed s.occurrenceMap → ∀ k o, s.occurrence? k = some o → k ≠ id → k ∉ detached s id →
      (∀ e ∈ s.ownedBy id, State.atOrBelow e.id o.scope = false) → after.occurrence? k = some o) := by
  obtain ⟨sig, batch, key', after', at_, run, rfl⟩ := fire_signal_runs ran
  rw [queued] at at_; cases at_
  obtain ⟨st, mono, keep⟩ := cancelUnit_footprint run
  exact ⟨fun τ => st τ, fun k o h => mono k o h, fun keyed k o h ne nd out => keep keyed k o h ne nd out⟩

/-! ## Part 2: the admitted witness `w1`

The start forks at `F` into the Sub-Process `SP` (`SPS → UA`, a User Task that waits), the User Task `T`, and the User
Task `UC` before the Signal End `SE`. `SP` and `T` each carry an interrupting Signal boundary, `BSP` and `BT`. Completing
`UC` moves its token into `SE`, whose throw queues `[fire BSP, fire BT, complete SE]` (`Feature.Propagation.throwSignal`);
the two firings queue `[cancel SP, complete BSP]` and `[cancel T, complete BT]` (`Boundary.fire`); once the throw's batch
drains both cancellations are offered (`Step.enabledUnits`, no batch left to drain). The remover is `cancel SP`; the
pending batch it runs beside is `[cancel T, complete BT]`. -/

def programText : String := include_str "fixtures/w1.program.json"
def scenarioText : String := include_str "fixtures/w1.scenario.json"

theorem get_ok {ε α : Type} {e : Except ε α} (h : e.toOption.isSome = true) : e = .ok (e.toOption.get h) := by
  cases e with
  | error _ => simp [Except.toOption] at h
  | ok a => rfl

def after? (o : Option (Except Failure (List UnitKey × State))) : Option State :=
  match o with
  | some (.ok (_, s)) => some s
  | _ => none

theorem fire_of_after {o : Option (Except Failure (List UnitKey × State))} {s : State} (ran : after? o = some s) :
    ∃ keys, o = some (.ok (keys, s)) := by
  unfold after? at ran
  split at ran
  · cases ran; exact ⟨_, rfl⟩
  · cases ran

def runningB (s : State) : Bool := match s.status with | .running => true | _ => false

theorem running_of {s : State} (b : runningB s = true) : s.status = .running := by
  unfold runningB at b; split at b <;> simp_all

def parse (programText scenarioText : String) : Except String (Program × List Input) := do
  let program ← Codec.programFromJson (← Codec.parseStrict programText)
  let stimuli ← Run.stimuliFromJson (← Codec.parseStrict scenarioText)
  pure (program, stimuli.map (·.2.1))

theorem parsedOk : (parse programText scenarioText).toOption.isSome = true := by native_decide
def P : Program := ((parse programText scenarioText).toOption.get parsedOk).1
def stimulus? : Option (Input × CommandInput) :=
  match ((parse programText scenarioText).toOption.get parsedOk).2 with
  | [first, .command data] => some (first, data)
  | _ => none
theorem stimulusOk : stimulus?.isSome = true := by native_decide
def i0 : Input := (stimulus?.get stimulusOk).1
def data : CommandInput := (stimulus?.get stimulusOk).2
abbrev i1 : Input := .command data

theorem bOk : (Step.step Registry.hooks P none i0).toOption.isSome = true := by native_decide
/-- The committed state the start leaves: `UA`, `T` and `UC` wait. -/
def B : State := (Step.step Registry.hooks P none i0).toOption.get bOk

abbrev ctx : Ctx := Laws.Step.inputCtx Registry.hooks P (some B) i1

def clockE : Except Failure State :=
  advanceClock (inputHead i1).2.1 { B with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := B.nextOrder }
theorem clockOk : clockE.toOption.isSome = true := by native_decide
def C : State := clockE.toOption.get clockOk

def startE : Except Failure State :=
  microStep Registry.hooks ctx (UnitKey.ofRoot .input) (.input (inputHead i1).1) none State.root (command Registry.hooks ctx data) C
theorem startOk : startE.toOption.isSome = true := by native_decide
/-- The closure's start: completing `UC` queued its token into `SE`. -/
def start : State := startE.toOption.get startOk

def k0 : UnitKey := (UnitKey.ofRoot .input).tokenUnit 0
def kF1 : UnitKey := k0.signalUnit 0
def kF2 : UnitKey := k0.signalUnit 1
def kSE : UnitKey := k0.signalUnit 2
/-- **The remover**: the cancellation `fire BSP` queued. -/
def kx : UnitKey := kF1.signalUnit 0
/-- The pending batch beside it: `fire BT`'s `[cancel T, complete BT]`. -/
def ky : UnitKey := kF2.signalUnit 0
def ky' : UnitKey := kF2.signalUnit 1

theorem ran1 : (after? (Proofs.Concurrency.fire Registry.hooks ctx none (.token k0) start)).isSome = true := by native_decide
def a1 : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx none (.token k0) start)).get ran1
theorem ran2 : (after? (Proofs.Concurrency.fire Registry.hooks ctx none (.signal kF1) a1)).isSome = true := by native_decide
def a2 : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx none (.signal kF1) a1)).get ran2
abbrev d2 : Option UnitKey := (Proofs.Concurrency.ClosureUnit.signal kF1).draining
theorem ran3 : (after? (Proofs.Concurrency.fire Registry.hooks ctx d2 (.signal kF2) a2)).isSome = true := by native_decide
def a3 : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx d2 (.signal kF2) a2)).get ran3
abbrev d3 : Option UnitKey := (Proofs.Concurrency.ClosureUnit.signal kF2).draining
theorem ran4 : (after? (Proofs.Concurrency.fire Registry.hooks ctx d3 (.signal kSE) a3)).isSome = true := by native_decide
/-- **The state the remover runs on**: the throw's batch drained, both firings' batches pending. -/
def a : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx d3 (.signal kSE) a3)).get ran4
abbrev dA : Option UnitKey := (Proofs.Concurrency.ClosureUnit.signal kSE).draining
theorem ran5 : (after? (Proofs.Concurrency.fire Registry.hooks ctx dA (.signal kx) a)).isSome = true := by native_decide
/-- The state after the remover. -/
def b : State := (after? (Proofs.Concurrency.fire Registry.hooks ctx dA (.signal kx) a)).get ran5

/-! ### Admission and reachability -/

theorem admitted : AdmissionRegistry.admit ctx.program = none := by native_decide
theorem scheduled : ctx.program.options.branchSchedule = .orderInvariant := by
  have h : (match ctx.program.options.branchSchedule with | .orderInvariant => true | _ => false) = true := by native_decide
  split at h <;> simp_all

theorem fire1 : ∃ keys, Proofs.Concurrency.fire Registry.hooks ctx none (.token k0) start = some (.ok (keys, a1)) :=
  fire_of_after (Option.some_get ran1).symm
theorem fire2 : ∃ keys, Proofs.Concurrency.fire Registry.hooks ctx none (.signal kF1) a1 = some (.ok (keys, a2)) :=
  fire_of_after (Option.some_get ran2).symm
theorem fire3 : ∃ keys, Proofs.Concurrency.fire Registry.hooks ctx d2 (.signal kF2) a2 = some (.ok (keys, a3)) :=
  fire_of_after (Option.some_get ran3).symm
theorem fire4 : ∃ keys, Proofs.Concurrency.fire Registry.hooks ctx d3 (.signal kSE) a3 = some (.ok (keys, a)) :=
  fire_of_after (Option.some_get ran4).symm
theorem fire5 : ∃ keys, Proofs.Concurrency.fire Registry.hooks ctx dA (.signal kx) a = some (.ok (keys, b)) :=
  fire_of_after (Option.some_get ran5).symm

/-- **`a` and `b` are reached by the closure relation from the closure's start.** -/
theorem reach_b (log : RunLog) : ∃ d log', Proofs.Concurrency.Reaches Registry.hooks ctx none log start d log' b := by
  obtain ⟨_, f1⟩ := fire1; obtain ⟨_, f2⟩ := fire2; obtain ⟨_, f3⟩ := fire3; obtain ⟨_, f4⟩ := fire4
  obtain ⟨_, f5⟩ := fire5
  exact ⟨_, _, .step (running_of (by native_decide)) f1 (.step (running_of (by native_decide)) f2
    (.step (running_of (by native_decide)) f3 (.step (running_of (by native_decide)) f4
    (.step (running_of (by native_decide)) f5 (.refl _ _ _)))))⟩

/-! ### What the remover meets: co-offered, beside a pending batch -/

def isCancel : Signal → Option OccurrenceId | .cancel o => some o | _ => none
def isComplete : Signal → Option OccurrenceId | .complete o .. => some o | _ => none
theorem idOk : (a.queuedSignals[kx]?.bind isCancel).isSome = true := by native_decide
/-- `SP`'s occurrence, the remover's target. -/
def idSP : OccurrenceId := (a.queuedSignals[kx]?.bind isCancel).get idOk
theorem idTOk : (a.queuedSignals[ky]?.bind isCancel).isSome = true := by native_decide
/-- `T`'s occurrence, the target of the pending batch's cancellation. -/
def idT : OccurrenceId := (a.queuedSignals[ky]?.bind isCancel).get idTOk
theorem idBTOk : (a.queuedSignals[ky']?.bind isComplete).isSome = true := by native_decide
/-- `BT`'s occurrence, the target of the pending batch's completion. -/
def idBT : OccurrenceId := (a.queuedSignals[ky']?.bind isComplete).get idBTOk

theorem cancel_get : ∀ (x : Option Signal) (h : (x.bind isCancel).isSome = true), x = some (.cancel ((x.bind isCancel).get h))
  | none, h => by simp at h
  | some sig, h => by cases sig <;> simp [Option.bind, isCancel] at h ⊢

theorem queued_x : a.queuedSignals[kx]? = some (.cancel idSP) := cancel_get _ idOk

/-- **Co-offered**: with the throw's batch drained, the remover and the pending batch's head are both enabled. -/
theorem co_offered : (Proofs.Concurrency.fire Registry.hooks ctx dA (.signal kx) a).isSome = true ∧
    (after? (Proofs.Concurrency.fire Registry.hooks ctx dA (.signal ky) a)).isSome = true := by native_decide

/-- **Cross-batch**: the pending signals lie in another batch than the remover's, and stay queued at `b`. -/
theorem other_batch : Step.batchOf ky ≠ Step.batchOf kx ∧ Step.batchOf ky' = Step.batchOf ky := by
  refine ⟨fun h => ?_, ?_⟩
  · have : (Step.batchOf ky == Step.batchOf kx) = false := by native_decide
    simp [h] at this
  · have : (Step.batchOf ky' == Step.batchOf ky) = true := by native_decide
    simpa using this
theorem pending_b : (b.queuedSignals[ky]?.bind isCancel) = some idT ∧ (b.queuedSignals[ky']?.bind isComplete) = some idBT := by
  native_decide

/-! ### The footprint applied at the reachable pair `a → b`, the exclusion read off the state -/

def keyedB (s : State) : Bool := s.occurrenceMap.toList.all fun (k, o) => o.id == k

theorem keyed_of {s : State} (h : keyedB s = true) : OccurrencesKeyed s.occurrenceMap := by
  intro k o at_
  have member : (k, o) ∈ s.occurrenceMap.toList := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr at_
  have := List.all_eq_true.mp h _ member
  simpa using this

theorem keyed_a : OccurrencesKeyed a.occurrenceMap := keyed_of (by native_decide)

theorem occT : (a.occurrence? idT).isSome = true := by native_decide
theorem occBT : (a.occurrence? idBT).isSome = true := by native_decide

/-- The exclusion for an occurrence the pending batch acts on: neither the remover's target nor a reservation attached
to it, and outside every scope occurrence it owns. -/
def OutsideOcc (s : State) (id k : OccurrenceId) : Prop :=
  k ≠ id ∧ k ∉ detached s id ∧ ∀ o, s.occurrence? k = some o → ∀ e ∈ s.ownedBy id, State.atOrBelow e.id o.scope = false

def outsideB (s : State) (id k : OccurrenceId) : Bool :=
  k != id && !(detached s id).contains k &&
    (s.occurrence? k).all fun o => (s.ownedBy id).all fun e => !State.atOrBelow e.id o.scope

theorem outside_of {s : State} {id k : OccurrenceId} (h : outsideB s id k = true) : OutsideOcc s id k := by
  simp only [outsideB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨ne, nd⟩, all⟩ := h
  refine ⟨ne, nd, fun o found e member => ?_⟩
  rw [found] at all
  simp only [Option.all_some, List.all_eq_true, Bool.not_eq_true'] at all
  exact all e member

theorem outside_T : OutsideOcc a idSP idT := outside_of (by native_decide)
theorem outside_BT : OutsideOcc a idSP idBT := outside_of (by native_decide)

theorem kept_of_footprint {k : OccurrenceId} (out : OutsideOcc a idSP k) {o : Occurrence} (held : a.occurrence? k = some o) :
    b.occurrence? k = some o := by
  obtain ⟨_, f5⟩ := fire5
  exact (fire_cancel_footprint queued_x f5).2.2 keyed_a k o held out.1 out.2.1 (out.2.2 o held)

/-- **The square's gate half at the reachable pair**: the pending batch's cancellation of `T` and completion of `BT`
read the same gate after the remover as before it, both open. -/
theorem gate_T : gone b (signalWork Registry.hooks ctx (.cancel idT)) = gone a (signalWork Registry.hooks ctx (.cancel idT)) := by
  obtain ⟨o, held⟩ := Option.isSome_iff_exists.mp occT
  exact (acts_gate_kept held (kept_of_footprint outside_T held) Registry.hooks ctx).1
theorem gate_BT (leave : Leave) (outputs : Outputs) (rule : WriteRule) :
    gone b (signalWork Registry.hooks ctx (.complete idBT leave outputs rule)) =
      gone a (signalWork Registry.hooks ctx (.complete idBT leave outputs rule)) := by
  obtain ⟨o, held⟩ := Option.isSome_iff_exists.mp occBT
  exact (acts_gate_kept held (kept_of_footprint outside_BT held) Registry.hooks ctx).2 leave outputs rule
theorem gate_open : gone a (signalWork Registry.hooks ctx (.cancel idT)) = none := by native_decide

/-- The remover's `stands` footprint at the pair, general in the target: every scope occurrence outside `SP`'s keeps
standing. -/
theorem stands_pair (τ : ScopeOccurrenceId) :
    b.stands τ = (a.stands τ && !(a.ownedBy idSP).any fun e => State.atOrBelow e.id τ) := by
  obtain ⟨_, f5⟩ := fire5
  exact (fire_cancel_footprint queued_x f5).1 τ

/-! ## Part 3: the exclusion derived from `Apart'`

The two cancellations are the run-time units of the two resumptions one Signal throw makes together, `BSP`'s and `BT`'s
firings (`Laws.Flow.SignalPair.resumed`). A cancellation's effect removes its target occurrence's element and every
place inside a scope occurrence the target owns, and places the target (its acts-gated work lies there). Each is sound
against its resumption's account under the run-time region reading (`Proofs.Concurrency.Removal.RunRemoves`); admission's `Apart`, through
`Proofs.Concurrency.Bridge.apart'_of_concurrent`, gives `Apart'` of the two effects, and its `withdraws` clause gives the exclusion the
footprint needs. -/

def cancelEffect (s : State) (id : OccurrenceId) : Proofs.Concurrency.Bridge.Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads _ := False
  writes _ := False
  removes removed := removed = fun place => (∃ o, s.occurrence? id = some o ∧ place.element = o.element) ∨
    (s.scopeMap.contains place.scope = true ∧ ∃ e ∈ s.ownedBy id, State.atOrBelow e.id place.scope = true)
  places place := ∃ o, s.occurrence? id = some o ∧ place = ⟨o.scope, o.element⟩

/-- `Outside` for an acts-gated producer, read off `Apart'`: the analogue of `outside_of_apart'` for a removal of the
scope occurrences an occurrence owns. -/
theorem outside_of_apart'_cancel {s : State} {id k : OccurrenceId} {o : Occurrence} (apart : Proofs.Concurrency.Bridge.Apart' (cancelEffect s id) (cancelEffect s k))
    (held : s.occurrence? k = some o) (present : s.scopeMap.contains o.scope = true) :
    ∀ e ∈ s.ownedBy id, State.atOrBelow e.id o.scope = false := by
  intro e member
  cases below : State.atOrBelow e.id o.scope with
  | false => rfl
  | true =>
    exact absurd ⟨rfl, ⟨o, held, rfl⟩, .inr ⟨present, e, member, below⟩⟩ (apart.withdraws _ ⟨o.scope, o.element⟩).1

/-! ### The IL side: the elements, the throw, the two resumptions -/

def eid (v : String) : ElementId := ⟨v⟩
theorem seOk : (ctx.program.element? (eid "SE")).isSome = true := by native_decide
def eSE : Element := (ctx.program.element? (eid "SE")).get seOk
theorem bspOk : (ctx.program.boundary? (eid "BSP")).isSome = true := by native_decide
theorem btOk : (ctx.program.boundary? (eid "BT")).isSome = true := by native_decide
def hostX : Element := ((ctx.program.boundary? (eid "BSP")).get bspOk).1
def bX : Boundary := ((ctx.program.boundary? (eid "BSP")).get bspOk).2
def hostY : Element := ((ctx.program.boundary? (eid "BT")).get btOk).1
def bY : Boundary := ((ctx.program.boundary? (eid "BT")).get btOk).2

theorem foundX : ctx.program.boundary? bX.id = some (hostX, bX) := by
  have : bX.id = eid "BSP" := by native_decide
  rw [this]; exact (Option.some_get bspOk).symm
theorem foundY : ctx.program.boundary? bY.id = some (hostY, bY) := by
  have : bY.id = eid "BT" := by native_decide
  rw [this]; exact (Option.some_get btOk).symm

theorem boundary?_attached {program : Program} {id : ElementId} {host : Element} {boundary : Boundary}
    (found : program.boundary? id = some (host, boundary)) :
    host ∈ program.elements ∧ ∃ envelope, host.envelope? = some envelope ∧ boundary ∈ envelope.boundaries := by
  unfold Program.boundary? at found
  obtain ⟨element, member, hit⟩ := List.exists_of_findSome?_eq_some found
  cases e : element.envelope? with
  | none => rw [e] at hit; cases hit
  | some envelope =>
    rw [e] at hit
    simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hit
    obtain ⟨b, inside, rfl, rfl⟩ := hit
    exact ⟨member, envelope, e, List.mem_of_find?_eq_some inside⟩

def accX : Laws.Flow.Account :=
  Laws.Flow.signalPath ctx.program eSE (.fires bX) (Laws.Flow.Around ctx.program (.fires bY)) none
def accY : Laws.Flow.Account :=
  Laws.Flow.signalPath ctx.program eSE (.fires bY) (Laws.Flow.Around ctx.program (.fires bX)) none

def thrown? (element : Element) : Option Throw := element.event?.bind fun (_, payload) => payload.throw?

theorem thrown_of {element : Element} {thrown : Throw} (h : thrown? element = some thrown) : Laws.Flow.Thrown element thrown := by
  unfold thrown? at h
  cases e : element.event? with
  | none => rw [e] at h; cases h
  | some pair => rw [e] at h; exact ⟨pair.1, pair.2, e, h⟩

theorem throwOk : (thrown? eSE).isSome = true := by native_decide
def thrownSE : Throw := (thrown? eSE).get throwOk
theorem signalOk : (throwView thrownSE).signal.isSome = true := by native_decide
def signalSE : SignalTrigger := (throwView thrownSE).signal.get signalOk

theorem signalThrow : Laws.Flow.SignalThrow eSE :=
  ⟨thrownSE, thrown_of (Option.some_get throwOk).symm, signalOk⟩

theorem hears {b : Boundary} (caughtOk : (triggerView b.subscription.trigger).signal.isSome = true)
    (same : ((triggerView b.subscription.trigger).signal.get caughtOk).signalRef = signalSE.signalRef) :
    Laws.Flow.Hears ctx.program signalSE b.subscription :=
  ⟨_, (Option.some_get caughtOk).symm, fun _ => same.symm⟩

theorem caught {b : Boundary} {host : Element} (found : ctx.program.boundary? b.id = some (host, b))
    (caughtOk : (triggerView b.subscription.trigger).signal.isSome = true)
    (same : ((triggerView b.subscription.trigger).signal.get caughtOk).signalRef = signalSE.signalRef) :
    Laws.Flow.SignalCaught ctx.program eSE (.fires b) := by
  obtain ⟨member, envelope, env, inside⟩ := boundary?_attached found
  exact ⟨thrownSE, signalSE, thrown_of (Option.some_get throwOk).symm, (Option.some_get signalOk).symm,
    host, member, .attached env inside (hears caughtOk same)⟩

/-- A parentless element lies within no other. -/
theorem within_parented {program : Program} {inner outer : ElementId} (within : Laws.Flow.Within program inner outer) :
    ∃ element, program.element? inner = some element ∧ element.header.parent.isSome = true := by
  induction within with
  | parent found parent => exact ⟨_, found, by simp [parent]⟩
  | trans _ _ first _ => exact first

def forks (element : Element) : Bool :=
  element.gateway?.any fun (_, payload) => (match payload.kind with | .parallel => true | _ => false) && 2 ≤ payload.outgoing.length

/-- A host at the process level whose level forks is no solitary anchor, so no resumption on it is closed. -/
theorem not_closed {b : Boundary} {host : Element} (found : ctx.program.boundary? b.id = some (host, b))
    (topAt : (ctx.program.element? host.header.id).all (·.header.parent.isNone) = true) (forked : ((ctx.program.siblings host.header).find? forks).isSome = true) :
    ¬ Laws.Flow.ClosedAt ctx.program eSE (.fires b) := by
  rintro ⟨-, held, ⟨record, anchor⟩, ⟨top', isTop, -, notConcurrent, -⟩, -⟩
  rw [found] at anchor
  cases anchor
  have same : top' = host := by
    rcases isTop with ⟨-, rfl⟩ | ⟨⟨within, -⟩, -⟩
    · rfl
    · obtain ⟨element, at_, parented⟩ := within_parented within
      rw [at_] at topAt
      simp only [Option.all_some] at topAt
      cases e : element.header.parent <;> simp_all
  subst same
  obtain ⟨fork, hit⟩ := Option.isSome_iff_exists.mp forked
  have member := List.mem_of_find?_eq_some hit
  have test := List.find?_some hit
  apply notConcurrent
  refine .inr (.inr ⟨fork, member, .inr (.inl ?_)⟩)
  unfold forks at test
  cases g : fork.gateway? with
  | none => rw [g] at test; cases test
  | some pair =>
    rw [g] at test
    obtain ⟨header, payload⟩ := pair
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at test
    obtain ⟨kind, many⟩ := test
    refine ⟨header, payload, rfl, ?_, many⟩
    cases k : payload.kind <;> rw [k] at kind <;> first | exact .inl rfl | cases kind

/-- Admission's `ScopesHeaded` for the witness: every Scope's header is its own. -/
theorem headed : Laws.Admission.Flow.ScopesHeaded ctx.program := by
  intro element _ header payload isScope
  cases element <;> simp [Element.scope?] at isScope
  obtain ⟨rfl, rfl⟩ := isScope
  rfl

/-- Admission's order-invariance premise for the witness. -/
theorem apart : Laws.Flow.Apart ctx.program :=
  Laws.AdmissionRegistry.apart_of_admit admitted (Laws.AdmissionRegistry.grounded_of_admit admitted headed) scheduled

def noJoin (program : Program) : Bool :=
  program.elements.all fun element => element.gateway?.all fun (_, payload) =>
    !(match payload.kind with | .parallel => true | _ => false) || payload.incoming.length < 2

/-- No Parallel join in the witness, so no block closes and the two resumptions are parted by none. -/
theorem not_closes {anchor : Element} {outs : List FlowId} {entry : Bool} {firsts : List ElementId} {join : ElementId}
    {regions : List (List ElementId)} (none_ : noJoin ctx.program = true) :
    ¬ Laws.Flow.Closes ctx.program anchor outs entry firsts join regions := by
  rintro ⟨depth, at_⟩
  cases depth with
  | zero => exact at_
  | succ d =>
    obtain ⟨j, header, payload, member, -, g, kind, incoming, two, -⟩ := at_
    have := List.all_eq_true.mp none_ j member
    rw [g] at this
    simp only [Option.all_some, kind, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    omega

theorem parted : Laws.Flow.Parted ctx.program (.fires bX) (.fires bY) none := by
  have none_ : noJoin ctx.program = true := by native_decide
  rintro join ⟨regions, closes, -⟩
  rcases closes with ⟨source, ⟨_, -, -, c⟩ | ⟨-, _, _, -, -, c⟩⟩ | ⟨_, -, c⟩
  · exact not_closes none_ c
  · exact not_closes none_ c
  · exact not_closes none_ c

theorem distinct : (Laws.Flow.Visit.fires bX) ≠ .fires bY := by
  intro h
  have ids : bX.id = bY.id := congrArg (fun v => match v with | Laws.Flow.Visit.fires b => b.id | _ => bX.id) h
  have : bX.id ≠ bY.id := by native_decide
  exact this ids

theorem caughtX : (triggerView bX.subscription.trigger).signal.isSome = true := by native_decide
theorem caughtY : (triggerView bY.subscription.trigger).signal.isSome = true := by native_decide

theorem wakeX : Laws.Flow.SignalWake ctx.program eSE (.fires bX) :=
  ⟨caught foundX caughtX (by native_decide), not_closed foundX (by native_decide) (by native_decide)⟩
theorem wakeY : Laws.Flow.SignalWake ctx.program eSE (.fires bY) :=
  ⟨caught foundY caughtY (by native_decide), not_closed foundY (by native_decide) (by native_decide)⟩

/-- **The two resumptions are a `Concurrent` pair**: one Signal throw of `SE` resumes both interrupting boundaries,
anchored in distinct branches of `F`, which no join closes. -/
theorem concurrent : Laws.Flow.Concurrent ctx.program .signalled accX accY :=
  .signalled (Laws.IL.element?_mem (Option.some_get seOk).symm) signalThrow (.resumed wakeX wakeY distinct parted)

/-! ### The run-time side: each cancellation sound against its resumption, the pair's exposure -/

def regionOf (host : Element) : Laws.Flow.Region := { source := host.header.id, root := some host.header.id, inclusive := true }

def soundCheck (s : State) (id : OccurrenceId) (host : Element) : Bool :=
  (s.occurrence? id).all (fun o => o.element == host.header.id) &&
    (s.ownedBy id).all fun e => e.element == some host.header.id &&
      s.scopeMap.toList.all fun (τ, _) => !State.atOrBelow e.id τ || τ == e.id

/-- **A cancellation stays within the account of the interrupting resumption that queued it**: it removes its host's
occurrence, which the inclusive region holds, and what lies inside the scope occurrences the host owns, each anchored
at one of them. The one fact of the state it reads (`soundCheck`): the target is the host's occurrence, what it owns is
an occurrence of the host, and no other standing scope occurrence lies inside one of those. -/
theorem cancel_sound {s : State} {id : OccurrenceId} {b : Boundary} {host thrower : Element} {other : ElementId → Prop}
    (found : ctx.program.boundary? b.id = some (host, b)) (interrupting : b.interrupting = true)
    (hostOk : (ctx.program.element? host.header.id).isSome = true) (check : soundCheck s id host = true) :
    Proofs.Concurrency.Bridge.Sound ctx.program (Proofs.Concurrency.Removal.RunRemoves ctx.program s)
      (Laws.Flow.signalPath ctx.program thrower (.fires b) other none) (cancelEffect s id) where
  reads _ h := h.elim
  writes _ h := h.elim
  opens _ h := h.elim
  uses _ h := h.elim
  ends _ h := h.elim
  withdraws removed removes := by
    refine ⟨regionOf host, ⟨.fires b, [], .start rfl, interrupting, host, _, found, rfl⟩, ?_⟩
    refine .inr fun place r => ?_
    subst removes
    simp only [soundCheck, Bool.and_eq_true, List.all_eq_true] at check
    obtain ⟨target, owned⟩ := check
    rcases r with ⟨o, at_, el⟩ | ⟨present, e, member, below⟩
    · rw [at_] at target
      simp only [Option.all_some, beq_iff_eq] at target
      exact .inl ⟨rfl, by simp [regionOf, el, target]⟩
    · obtain ⟨elementEq, inner⟩ := owned e member
      simp only [beq_iff_eq] at elementEq
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at present
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp present
      have := inner _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)
      simp only [below, Bool.not_true, Bool.false_or, beq_iff_eq] at this
      refine .inr ⟨e, (Laws.State.mem_ownedBy member).1, .root rfl elementEq (Option.some_get hostOk).symm (fun h => by cases h),
        this ▸ .refl _, fun _ => rfl⟩

def exposedCheck (s : State) (id k : OccurrenceId) : Bool :=
  (s.occurrence? k).all fun o => (s.occurrence? id).all (fun o' => o.element != o'.element) &&
    (s.ownedBy id).all fun e => !State.atOrBelow e.id o.scope

/-- The pair's exposure, discharged as Q4's `exposed5` is: the removal reaches no place the other cancellation acts
at, read off the state (`exposedCheck`). -/
theorem cancel_exposed {s : State} {id k : OccurrenceId} {own other : Laws.Flow.Account} (check : exposedCheck s id k = true) :
    Proofs.Concurrency.Bridge.ExposedApart ctx.program (Proofs.Concurrency.Removal.RunRemoves ctx.program s) own other (cancelEffect s id) (cancelEffect s k) := by
  intro region removed place _ removes _ placed r
  subst removes
  obtain ⟨o, held, rfl⟩ := placed
  exfalso
  simp only [exposedCheck, held, Option.all_some, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at check
  obtain ⟨other', owned⟩ := check
  rcases r with ⟨o', at_, el⟩ | ⟨-, e, member, below⟩
  · rw [at_] at other'
    simp only [Option.all_some, bne_iff_ne, ne_eq] at other'
    exact other' el
  · rw [owned e member] at below; cases below

theorem soundX : Proofs.Concurrency.Bridge.Sound ctx.program (Proofs.Concurrency.Removal.RunRemoves ctx.program a) accX (cancelEffect a idSP) :=
  cancel_sound foundX (by native_decide) (by native_decide) (by native_decide)
theorem soundY : Proofs.Concurrency.Bridge.Sound ctx.program (Proofs.Concurrency.Removal.RunRemoves ctx.program a) accY (cancelEffect a idT) :=
  cancel_sound foundY (by native_decide) (by native_decide) (by native_decide)

/-- **`Apart'` of the remover and the co-offered producer**: admission's `Apart` through the `Concurrent` pair. -/
theorem apart'_pair : Proofs.Concurrency.Bridge.Apart' (cancelEffect a idSP) (cancelEffect a idT) :=
  Proofs.Concurrency.Bridge.apart'_of_concurrent apart concurrent soundX soundY
    (cancel_exposed (by native_decide)) (cancel_exposed (by native_decide))

/-- **The producer's exclusion, derived**: `T`'s occurrence lies outside every scope occurrence `SP`'s owns. -/
theorem outside_T_apart (o : Occurrence) (held : a.occurrence? idT = some o) :
    ∀ e ∈ a.ownedBy idSP, State.atOrBelow e.id o.scope = false :=
  outside_of_apart'_cancel apart'_pair held (by
    have : ((a.occurrence? idT).all fun o => a.scopeMap.contains o.scope) = true := by native_decide
    rw [held] at this; simpa using this)

/-- **The square's gate half for the co-offered producer, through `Apart'`**: its gate reads the same after the
remover as before. The identity and reservation exclusions (`k ≠ id`, `k ∉ detached`) are read off the state. -/
theorem gate_T_apart :
    gone b (signalWork Registry.hooks ctx (.cancel idT)) = gone a (signalWork Registry.hooks ctx (.cancel idT)) := by
  obtain ⟨o, held⟩ := Option.isSome_iff_exists.mp occT
  have ne : idT ≠ idSP := by
    have : (idT != idSP) = true := by native_decide
    simpa using this
  have nd : idT ∉ detached a idSP := by
    have : (detached a idSP).contains idT = false := by native_decide
    simpa using this
  obtain ⟨_, f5⟩ := fire5
  have kept := (fire_cancel_footprint queued_x f5).2.2 keyed_a idT o held ne nd (outside_T_apart o held)
  exact (acts_gate_kept held kept Registry.hooks ctx).1

/-! ## Part 4: negative controls

An act on `UA`'s occurrence, inside `SP`, queued under another batch: its gate is open before the remover and closed
after it, its occurrence fails the footprint's exclusion, and no `Apart'` holds between the remover and it. -/

theorem uaOk : ((a.occurrences.find? fun o => o.element == eid "UA").map (·.id)).isSome = true := by native_decide
def idUA : OccurrenceId := ((a.occurrences.find? fun o => o.element == eid "UA").map (·.id)).get uaOk

/-- **The injected inside act's gate flips**: open at `a`, `queued-work-occurrence-gone` at `b`. -/
theorem control_gate_flips :
    gone a (signalWork Registry.hooks ctx (.cancel idUA)) = none ∧
      gone b (signalWork Registry.hooks ctx (.cancel idUA)) = some "queued-work-occurrence-gone" := by
  native_decide

/-- The injected act fails the exclusion: its occurrence lies inside a scope occurrence `SP`'s owns. -/
theorem control_inside : ∃ o, a.occurrence? idUA = some o ∧ ∃ e ∈ a.ownedBy idSP, State.atOrBelow e.id o.scope = true := by
  have : ((a.occurrence? idUA).any fun o => (a.ownedBy idSP).any fun e => State.atOrBelow e.id o.scope) = true := by native_decide
  cases h : a.occurrence? idUA with
  | none => rw [h] at this; cases this
  | some o =>
    rw [h] at this
    simp only [Option.any_some, List.any_eq_true] at this
    exact ⟨o, rfl, this⟩

/-- **No `Apart'` admits the inside act**: `Apart'` with it is false, so the derivation cannot reach it. -/
theorem control_no_apart' : ¬ Proofs.Concurrency.Bridge.Apart' (cancelEffect a idSP) (cancelEffect a idUA) := by
  intro apart'
  obtain ⟨o, held, e, member, below⟩ := control_inside
  have present : a.scopeMap.contains o.scope = true := by
    have : ((a.occurrence? idUA).all fun o => a.scopeMap.contains o.scope) = true := by native_decide
    rw [held] at this; simpa using this
  rw [outside_of_apart'_cancel apart' held present e member] at below
  cases below

end K5bCP

#print axioms K5bCP.cancelUnit_footprint
#print axioms K5bCP.fire_cancel_footprint
#print axioms K5bCP.acts_gate_kept
#print axioms K5bCP.reach_b
#print axioms K5bCP.gate_T
#print axioms K5bCP.gate_BT
#print axioms K5bCP.concurrent
#print axioms K5bCP.cancel_sound
#print axioms K5bCP.apart'_pair
#print axioms K5bCP.outside_of_apart'_cancel
#print axioms K5bCP.gate_T_apart
#print axioms K5bCP.control_gate_flips
#print axioms K5bCP.control_no_apart'
