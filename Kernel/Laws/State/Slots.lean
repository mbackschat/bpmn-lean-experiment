module

public import Kernel.State.Slots
import all Kernel.State.Slots
public import Kernel.Laws.State.RangeScopes
public import Kernel.Laws.State.ParkedOrder

/-! # Laws of the kernel state: the feature slots

What `Kernel.State.Slots`' operations do, read from their bodies; this is the one module that sees them. Nothing
executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-! ## The slots' readers and the compensation runs' upkeep as equations -/

theorem suspended?_complete (occurrence : OccurrenceId) (leave : Leave) :
    (Resume.complete occurrence leave).suspended? = some { element := occurrence.element, scope := occurrence.scope, leave } := by
  unfold Resume.suspended?; rfl

theorem suspended?_occur (element : ElementId) (scope : ScopeOccurrenceId) (leave : Leave) :
    (Resume.occur element scope leave).suspended? = some { element, scope, leave } := by
  unfold Resume.suspended?; rfl

theorem suspendedReach_def (waiting : Suspended) : waiting.reach = match waiting.leave with
    | .outgoing => [(waiting.scope, .element waiting.element)]
    | .flows selected => selected.map fun sequenceFlow => (waiting.scope, .flow sequenceFlow)
    | .raised => [] := by
  unfold Suspended.reach; cases waiting.leave <;> rfl

theorem runRecordReach_def (record : RunRecord) :
    record.reach = (record.resume.bind Resume.suspended?).toList.flatMap Suspended.reach := by
  unfold RunRecord.reach; rfl

theorem putRun_def (compensation : Compensations) (run : CompensationRun) : compensation.putRun run =
    let replaced := (compensation.runMap[run.key]?).toList.flatMap (·.contexts)
    { compensation with
        runMap := compensation.runMap.put run
        holders := holdersMark (holdersUnmark compensation.holders run.key replaced) run.key run.running.keys
        resumes := reachUnmark (reachMark compensation.resumes run.toRecord.reach)
          ((compensation.runMap[run.key]?).toList.flatMap RunRecord.reach)
        triggers := countUnmark (countMark compensation.triggers [run.trigger.processInstanceId])
          ((compensation.runMap[run.key]?).toList.map fun _ => run.trigger.processInstanceId)
        touchedRuns := compensation.touchedRuns.insert run.key () } := by
  unfold Compensations.putRun; rfl

theorem removeRun_def (compensation : Compensations) (key : RunKey) : compensation.removeRun key =
    { compensation with
        runMap := compensation.runMap.erase key
        holders := holdersUnmark compensation.holders key ((compensation.runMap[key]?).toList.flatMap (·.contexts))
        resumes := reachUnmark compensation.resumes ((compensation.runMap[key]?).toList.flatMap RunRecord.reach)
        triggers := countUnmark compensation.triggers
          ((compensation.runMap[key]?).toList.map fun _ => key.trigger.processInstanceId) } := by
  unfold Compensations.removeRun; rfl

theorem moveRuns_def (found moved : List CompensationRun) (compensation : Compensations) :
    compensation.moveRuns found moved =
      moved.foldl Compensations.putRun (found.foldl (fun kept run => kept.removeRun run.key) compensation) := by
  unfold Compensations.moveRuns; rfl

theorem unholdContext_def (compensation : Compensations) (key : RunKey) (context : ScopeOccurrenceId) :
    compensation.unholdContext key context = { compensation with
      runMap := compensation.runMap.modify key fun record => { record with running := record.running.erase context }
      holders := holdersUnmark compensation.holders key [context]
      touchedRuns := compensation.touchedRuns.insert key () } := by
  unfold Compensations.unholdContext; rfl

theorem putReach_def (compensation : Compensations) (run : CompensationRun) : compensation.putReach run =
    (run.toRecord.reach ++ (compensation.runMap[run.key]?).toList.flatMap RunRecord.reach).map (·.1) := by
  unfold Compensations.putReach; rfl

theorem removeReach_def (compensation : Compensations) (key : RunKey) :
    compensation.removeReach key = ((compensation.runMap[key]?).toList.flatMap RunRecord.reach).map (·.1) := by
  unfold Compensations.removeReach; rfl

theorem dropReach_def (compensation : Compensations) (inside : List ScopeOccurrenceId) : compensation.dropReach inside =
    inside.flatMap fun scope =>
      ((rangeValues compensation.runMap (RunKey.scopeAnchor scope) (·.scope == scope)).flatMap RunRecord.reach).map (·.1) := by
  unfold Compensations.dropReach; rfl

theorem parkedReach_def (waiting : Parked) : waiting.reach = [(waiting.occurrence.scope, .parked waiting.flow)] := by
  unfold Parked.reach; rfl

theorem leastBy_def (le : Issue → Issue → Bool) (entries : List Parked) : Parked.leastBy le entries =
    entries.foldl (init := none) fun found waiting =>
      match found with
      | some best => if le best.occurrence.ordinal waiting.occurrence.ordinal then found else some waiting
      | none => some waiting := by
  unfold Parked.leastBy; rfl

theorem parkedList_def (parked : ParkedMap) :
    parkedList parked = parked.toList.map fun (occurrence, flow) => { occurrence, flow } := by
  unfold parkedList; rfl

theorem parkedReport_def (reports : ParkedReports) (issuer : UnitKey) (arrivals : List Parked) :
    parkedReport reports issuer arrivals =
      if arrivals.isEmpty then reports else reports.insert issuer (arrivals ++ reports.getD issuer []) := by
  unfold parkedReport; rfl

theorem heldReach_def (held : Held) : held.reach = [(held.scope, .element held.occurrence.element)] := by
  unfold Held.reach; rfl

/-- `Variables.ofBindings` inserts the bindings in order, so a name bound twice keeps the value bound last. -/
theorem ofBindings_eq (bindings : List (String × Value)) :
    Variables.ofBindings bindings = bindings.foldl (fun set binding => set.insert binding.1 binding.2) ∅ := by
  simp only [Variables.ofBindings]

/-- `Variables.ofBindings` binds a name no later binding repeats to that binding's value (#147). -/
theorem ofBindings_getElem?_last (earlier : List (String × Value)) {binding : String × Value}
    {later : List (String × Value)} (last : ∀ other ∈ later, other.1 ≠ binding.1) :
    (Variables.ofBindings (earlier ++ binding :: later))[binding.1]? = some binding.2 := by
  rw [ofBindings_eq, List.foldl_append, List.foldl_cons]
  suffices kept : ∀ (m : Variables), (later.foldl (fun set b => set.insert b.1 b.2) m)[binding.1]? = m[binding.1]? by
    rw [kept, Std.ExtTreeMap.getElem?_insert_self]
  intro m
  induction later generalizing m with
  | nil => rfl
  | cons other rest ih =>
    rw [List.foldl_cons, ih (fun o h => last o (List.mem_cons_of_mem _ h)) _, Std.ExtTreeMap.getElem?_insert,
      ite_eq_right (fun e => absurd (Std.LawfulEqCmp.eq_of_compare e) (last other List.mem_cons_self))]

/-- Cutting the entries keyed in each scope occurrence of `inside` as its key range, the arrivals parked or the
occurrences held there, is the filter by the scope occurrence their keys lead with, whatever the map. -/
theorem keyed_eraseScopes {ν : Type} (inside : List ScopeOccurrenceId) : ∀ m : TreeMap OccurrenceId ν compare,
    inside.foldl (fun parked scope => eraseRange parked (OccurrenceId.anchor scope) (·.scope == scope)) m =
      m.filter fun occurrence _ => !inside.contains occurrence.scope := by
  induction inside with
  | nil => intro m; exact (Std.ExtTreeMap.filter_eq_self_iff.mpr fun _ _ => rfl).symm
  | cons scope rest ih =>
    intro m
    rw [List.foldl_cons, ih, Range.eraseRange_eq_filter _ (occurrenceAt_interval scope)]
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases m[k]? with
    | none => rfl
    | some flow => by_cases here : k.scope = scope <;> by_cases later : k.scope ∈ rest <;> simp [Option.filter, here, later]

/-- The run keys of one scope occurrence are one interval with its anchor. -/
theorem runAt_interval (scope : ScopeOccurrenceId) : Range.Interval (RunKey.scopeAnchor scope) (·.scope == scope) := by
  intro a b c ha hc hab hbc
  have pa : a.scope = scope := by rcases ha with rfl | named <;> simp_all [RunKey.scopeAnchor]
  have pc : c.scope = scope := by rcases hc with rfl | named <;> simp_all [RunKey.scopeAnchor]
  have hab : compare a.scope b.scope ≠ .gt := RangeScopes.then_ne_gt hab
  have hbc : compare b.scope c.scope ≠ .gt := RangeScopes.then_ne_gt hbc
  rw [pa] at hab
  rw [pc] at hbc
  exact .inr (by simp [← RangeScopes.eq_of_le_le hab hbc])

/-- Removing runs one key at a time erases their keys from the run map. -/
theorem removeKeys_runMap (keys : List RunKey) : ∀ compensation : Compensations,
    (keys.foldl Compensations.removeRun compensation).runMap = keys.foldl (·.erase ·) compensation.runMap := by
  induction keys with
  | nil => exact fun _ => rfl
  | cons key rest ih => exact fun compensation => ih (compensation.removeRun key)

/-- What each `removeRun` keeps, removing runs one key at a time keeps. -/
theorem removeRuns_induct (P : Compensations → Prop) (Q : RunKey → Prop) (keys : List RunKey) (within : ∀ key ∈ keys, Q key)
    (step : ∀ compensation key, Q key → P compensation → P (compensation.removeRun key)) :
    ∀ compensation, P compensation → P (keys.foldl Compensations.removeRun compensation) := by
  induction keys with
  | nil => exact fun _ held => held
  | cons key rest ih =>
    exact fun compensation held =>
      ih (fun other member => within other (.tail _ member)) _ (step compensation key (within key (.head _)) held)

/-- What each `removeRun` of a run in a scope occurrence of `inside` keeps, `Compensations.dropScopes` keeps. -/
theorem dropScopes_within (P : Compensations → Prop) (inside : List ScopeOccurrenceId)
    (step : ∀ compensation key, key.scope ∈ inside → P compensation → P (compensation.removeRun key)) :
    ∀ compensation, P compensation → P (compensation.dropScopes inside) := by
  induction inside with
  | nil => exact fun _ held => held
  | cons scope rest ih =>
    intro compensation held
    refine ih (fun c key member => step c key (.tail _ member)) _
      (removeRuns_induct P (·.scope = scope) _ (fun key member => ?_) (fun c key same => step c key (same ▸ .head _))
        compensation held)
    rw [Range.rangeKeys_eq_filter _ (runAt_interval scope), List.mem_filter] at member
    exact beq_iff_eq.mp member.2

/-- What each `removeRun` keeps, `Compensations.dropScopes` keeps. -/
theorem dropScopes_induct (P : Compensations → Prop)
    (step : ∀ compensation key, P compensation → P (compensation.removeRun key))
    (inside : List ScopeOccurrenceId) : ∀ compensation, P compensation → P (compensation.dropScopes inside) :=
  dropScopes_within P inside fun compensation key _ => step compensation key

/-- Removing the runs of one scope occurrence, read as its key range, leaves the others. -/
theorem removeScope_getElem? (compensation : Compensations) (scope : ScopeOccurrenceId) (key : RunKey) :
    ((rangeKeys compensation.runMap (RunKey.scopeAnchor scope) (·.scope == scope)).foldl Compensations.removeRun
      compensation).runMap[key]? = if key.scope == scope then none else compensation.runMap[key]? := by
  rw [removeKeys_runMap, Range.foldl_erase_getElem?, Range.rangeKeys_eq_filter _ (runAt_interval scope)]
  simp only [List.mem_filter, Range.mem_keys]
  cases key.scope == scope <;> cases compensation.runMap[key]? <;> simp

theorem dropScopes_getElem? (inside : List ScopeOccurrenceId) : ∀ (compensation : Compensations) (key : RunKey),
    (compensation.dropScopes inside).runMap[key]? =
      if inside.contains key.scope then none else compensation.runMap[key]? := by
  induction inside with
  | nil => intro compensation key; simp [Compensations.dropScopes]
  | cons scope rest ih =>
    intro compensation key
    refine (ih ((rangeKeys compensation.runMap (RunKey.scopeAnchor scope) (·.scope == scope)).foldl
      Compensations.removeRun compensation) key).trans ?_
    rw [removeScope_getElem?]
    rw [List.contains_cons]
    cases later : rest.contains key.scope <;> cases same : key.scope == scope <;> rfl

@[simp] theorem dropScopes_runMap (compensation : Compensations) (inside : List ScopeOccurrenceId) :
    (compensation.dropScopes inside).runMap = compensation.runMap.filter fun key _ => !inside.contains key.scope := by
  refine Std.ExtTreeMap.ext_getElem? fun key => ?_
  rw [dropScopes_getElem?, Std.ExtTreeMap.getElem?_filter']
  cases inside.contains key.scope <;> cases compensation.runMap[key]? <;> simp [Option.filter_some]

@[simp] theorem dropScopes_retained (compensation : Compensations) (inside : List ScopeOccurrenceId) :
    (compensation.dropScopes inside).retained = compensation.retained :=
  dropScopes_induct (·.retained = compensation.retained) (fun _ _ same => same) inside compensation rfl

@[simp] theorem dropScopes_touchedRuns (compensation : Compensations) (inside : List ScopeOccurrenceId) :
    (compensation.dropScopes inside).touchedRuns = compensation.touchedRuns :=
  dropScopes_induct (·.touchedRuns = compensation.touchedRuns) (fun _ _ same => same) inside compensation rfl

@[simp] theorem dropScopes_retainedIn (compensation : Compensations) (inside : List ScopeOccurrenceId) :
    (compensation.dropScopes inside).retainedIn = compensation.retainedIn :=
  dropScopes_induct (·.retainedIn = compensation.retainedIn) (fun _ _ same => same) inside compensation rfl

@[simp] theorem dropScopes_touchedRetained (compensation : Compensations) (inside : List ScopeOccurrenceId) :
    (compensation.dropScopes inside).touchedRetained = compensation.touchedRetained :=
  dropScopes_induct (·.touchedRetained = compensation.touchedRetained) (fun _ _ same => same) inside compensation rfl

/-- `Compensations.dropScopes` filters the runs by the scope occurrences of `inside` and keeps the retained records and
the marks; its indexes are coherent where the compensation's are (`dropScopes_indexed`, `dropScopes_resumes`,
`dropScopes_triggers`). -/
theorem dropScopes_eq (compensation : Compensations) (inside : List ScopeOccurrenceId) :
    compensation.dropScopes inside = { compensation with
      runMap := compensation.runMap.filter fun key _ => !inside.contains key.scope
      holders := (compensation.dropScopes inside).holders
      resumes := (compensation.dropScopes inside).resumes
      triggers := (compensation.dropScopes inside).triggers } := by
  have retained := dropScopes_retained compensation inside
  have runs := dropScopes_runMap compensation inside
  have marks := dropScopes_touchedRuns compensation inside
  have marked := dropScopes_touchedRetained compensation inside
  have indexed := dropScopes_retainedIn compensation inside
  generalize compensation.dropScopes inside = dropped at retained runs marks marked indexed ⊢
  cases dropped
  cases compensation
  simp only at retained runs marks marked indexed
  subst retained runs marks marked indexed
  rfl

/-- Runs each keyed by the occurrence `owner` names for its body's scope occurrence: what reading a scope occurrence's
run by its owner needs (`clearRun_eq`, `instanceRunning_eq`), which `RenameCovered.bodies` gives for the owners the
scope occurrences record (`WellFormed.bodiesOwned`). -/
def BodiesOwned (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap) : Prop :=
  ∀ (k : OccurrenceId) (v : MultiInstanceRecord), runs[k]? = some v → owner v.scope = some k

/-- Runs owned as `owner` says stay owned when some are erased. -/
theorem BodiesOwned.filter {owner : ScopeOccurrenceId → Option OccurrenceId} {runs : MultiInstanceMap}
    (owned : BodiesOwned owner runs) (p : OccurrenceId → MultiInstanceRecord → Bool) :
    BodiesOwned owner (runs.filter p) := fun k v found => by
  rw [Std.ExtTreeMap.getElem?_filter'] at found; exact owned k v (Option.filter_eq_some_iff.mp found).1

/-- **Clearing one scope occurrence's run by its owner is filtering the runs**, for owned runs: every run whose body
scope occurrence is `scope` is keyed by `scope`'s owner, so it is that one run. -/
theorem clearRun_eq {owner : ScopeOccurrenceId → Option OccurrenceId} {runs : MultiInstanceMap}
    (owned : BodiesOwned owner runs) (scope : ScopeOccurrenceId) :
    clearRun owner runs scope = runs.filter fun _ record => !(record.scope == scope) := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  rw [Std.ExtTreeMap.getElem?_filter']
  unfold clearRun
  cases found : runs[k]? with
  | none => split <;> (try split) <;> simp [Std.ExtTreeMap.getElem?_erase, found]
  | some v =>
    by_cases same : v.scope = scope
    · have up := owned k v found
      rw [same] at up
      simp only [up, found, Option.any_some, same, BEq.rfl, ↓reduceIte, Std.ExtTreeMap.getElem?_erase_self,
        Option.filter_some, Bool.not_true, Bool.false_eq_true]
    · have apart : (v.scope == scope) = false := beq_eq_false_iff_ne.mpr same
      simp only [Option.filter_some, apart, Bool.not_false, ↓reduceIte]
      split
      · exact found
      · rename_i body _
        split
        · rename_i erased
          have other : body ≠ k := by rintro rfl; rw [found] at erased; simp [apart] at erased
          rw [Std.ExtTreeMap.getElem?_erase]
          have : ¬ compare body k = .eq := fun h => other (Std.LawfulEqCmp.eq_of_compare h)
          simp [this, found]
        · exact found

/-- `clearRuns` is the filter of the runs by the scope occurrences cleared, for owned runs (`clearRun_eq`). -/
theorem clearRuns_eq {owner : ScopeOccurrenceId → Option OccurrenceId} :
    ∀ (inside : List ScopeOccurrenceId) {runs : MultiInstanceMap}, BodiesOwned owner runs →
    clearRuns owner runs inside = runs.filter fun _ record => !inside.contains record.scope
  | [], runs, _ => by
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    rw [Std.ExtTreeMap.getElem?_filter']
    show runs[k]? = _
    cases runs[k]? <;> rfl
  | scope :: rest, runs, owned => by
    rw [show clearRuns owner runs (scope :: rest) = clearRuns owner (clearRun owner runs scope) rest from rfl,
      clearRun_eq owned scope, clearRuns_eq rest (owned.filter _)]
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases runs[k]? with
    | none => rfl
    | some v =>
      simp only [Option.filter, List.contains_cons, Bool.not_or]
      rcases Bool.eq_false_or_eq_true (v.scope == scope) with same | same <;>
        rcases Bool.eq_false_or_eq_true (rest.contains v.scope) with later | later <;>
        simp only [same, later, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte]

/-- `clearRuns` only erases: a run it keeps is one of the runs it was given, whatever their owners. -/
theorem clearRuns_sub {owner : ScopeOccurrenceId → Option OccurrenceId} :
    ∀ (inside : List ScopeOccurrenceId) {runs : MultiInstanceMap} {k : OccurrenceId}
    {v : MultiInstanceRecord}, (clearRuns owner runs inside)[k]? = some v → runs[k]? = some v
  | [], _, _, _, found => found
  | scope :: rest, runs, k, v, found => by
    have kept := clearRuns_sub rest (runs := clearRun owner runs scope) found
    unfold clearRun at kept
    split at kept
    · exact kept
    · split at kept
      · rw [Std.ExtTreeMap.getElem?_erase] at kept
        split at kept
        · cases kept
        · exact kept
      · exact kept

/-! ## The retained-record index's definitions, for `Kernel.Laws.State.Retained`, which may not open them (guard 5) -/

theorem retainedMark_def (index : RetainedIndex) (key : Issue) (record : Compensable) :
    retainedMark index key record = index.insert record.scope ((index.getD record.scope ∅).insert key ()) := by
  unfold retainedMark; rfl

theorem retainedUnmark_def (index : RetainedIndex) (key : Issue) (record : Compensable) :
    retainedUnmark index key record = (let rest := (index.getD record.scope ∅).erase key
      if rest.isEmpty then index.erase record.scope else index.insert record.scope rest) := by
  unfold retainedUnmark; rfl

theorem retainedReindex_def (index : RetainedIndex) (before after : Records Compensable) (keys : List Issue) :
    retainedReindex index before after keys =
      (let unmarked := keys.foldl (fun index key => (before[key]?).elim index (retainedUnmark index key)) index
      keys.foldl (fun index key => (after[key]?).elim index (retainedMark index key)) unmarked) := by
  unfold retainedReindex; rfl

theorem retainedOf_def (records : Records Compensable) :
    retainedOf records = records.foldl (fun index key record => retainedMark index key record) ∅ := by
  unfold retainedOf; rfl

theorem retainedWithin_def (compensation : Compensations) (scopes : List ScopeOccurrenceId) :
    compensation.retainedWithin scopes =
      (let keys := scopes.foldl (fun keys scope => (compensation.retainedIn.getD scope ∅).foldl
          (fun keys key _ => keys.insert key ()) keys) (∅ : TreeMap Issue Unit compare)
      keys.keys.filterMap fun key => (compensation.retained[key]?).filter (scopes.contains ·.scope)) := by
  unfold Compensations.retainedWithin; rfl

/-- `dropRetainedIn` as the structure it builds, for a law that reads its other fields. -/
theorem dropRetainedIn_eq (compensation : Compensations) (scopes : List ScopeOccurrenceId) :
    compensation.dropRetainedIn scopes = { compensation with
      retained := (scopes.flatMap fun scope => (compensation.retainedIn.getD scope ∅).keys).foldl (·.erase ·)
        compensation.retained
      retainedIn := retainedReindex compensation.retainedIn compensation.retained
        ((scopes.flatMap fun scope => (compensation.retainedIn.getD scope ∅).keys).foldl (·.erase ·) compensation.retained)
        (scopes.flatMap fun scope => (compensation.retainedIn.getD scope ∅).keys) } := by
  unfold Compensations.dropRetainedIn; rfl

/-- `FeatureSlots.clear` filters each slot by the scope occurrences it removes, the Multi-Instance runs by key range
(`clearRuns`, read as the filter it replaces by `clearRuns_eq`): what `Kernel.Laws.State.Removal` reads of
the slots when it clears a scope occurrence. -/
theorem featureSlotsClear_eq (slots : FeatureSlots) (owner : ScopeOccurrenceId → Option OccurrenceId)
    (inside nested : List ScopeOccurrenceId) :
    slots.clear owner inside nested = {
      parkedMap := slots.parkedMap.filter fun occurrence _ => !inside.contains occurrence.scope
      parkedIndex := slots.parkedIndex.filter fun place _ => !inside.contains place.scope
      parkedBy := slots.parkedBy
      heldMap := slots.heldMap.filter fun occurrence _ => !inside.contains occurrence.scope
      multiInstanceMap := clearRuns owner slots.multiInstanceMap inside
      touchedBodies := slots.touchedBodies
      compensation := {
        retained := (slots.compensation.dropRetainedIn nested).retained
        runMap := slots.compensation.runMap.filter fun key _ => !inside.contains key.scope
        holders := (slots.compensation.dropScopes inside).holders
        resumes := (slots.compensation.dropScopes inside).resumes
        triggers := (slots.compensation.dropScopes inside).triggers
        touchedRuns := slots.compensation.touchedRuns, touchedRetained := slots.compensation.touchedRetained
        retainedIn := (slots.compensation.dropRetainedIn nested).retainedIn }
      instances := slots.instances.filter fun root _ => !nested.contains root } := by
  simp only [FeatureSlots.clear, keyed_eraseScopes, index_eraseScopes, Range.foldl_erase_eq_filter]
  rw [dropRetainedIn_eq, dropRetainedIn_eq, dropScopes_eq]

/-- Held occurrences whose scope occurrence is the one their key leads with (`RenameCovered.held`): what reading the
held family by key range needs (`heldFilter_eq`, `heldWithin_eq`). -/
def HeldKeyed (m : HeldMap) : Prop :=
  ∀ (k : OccurrenceId) (v : ScopeOccurrenceId), m[k]? = some v → v = k.scope

/-- Filtering keyed held occurrences by the scope occurrence their key leads with is filtering them by their own. -/
theorem heldFilter_eq {m : HeldMap} (keyed : HeldKeyed m) (p : ScopeOccurrenceId → Bool) :
    m.filter (fun occurrence _ => p occurrence.scope) = m.filter fun _ scope => p scope := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  simp only [Std.ExtTreeMap.getElem?_filter']
  cases found : m[k]? with
  | none => rfl
  | some v => rw [keyed k v found]; rfl

/-- The suspended occurrences the slots hold, which an Inclusive join's waiting rule counts (`Feature.Flow.positions`,
CIB-INT-0016): each held occurrence, which leaves by its outgoing flows once its InputSet is available, and each
compensation run's resume (`Resume.suspended?`). The positions the reach indexes count stand for them
(`Laws.Flow.Reach.suspended_mem_positions`). -/
def suspendedOf (slots : FeatureSlots) : List Suspended :=
  slots.held.map (fun held => { element := held.occurrence.element, scope := held.scope, leave := .outgoing }) ++
    slots.compensation.runs.filterMap (·.resume.bind Resume.suspended?)

/-- A held occurrence is suspended, leaving by its outgoing flows. -/
theorem held_suspended {slots : FeatureSlots} {held : Held} (mem : held ∈ slots.held) :
    { element := held.occurrence.element, scope := held.scope, leave := .outgoing : Suspended } ∈ suspendedOf slots :=
  List.mem_append_left _ (List.mem_map.mpr ⟨held, mem, rfl⟩)

/-- A compensation run that completes an existing occurrence once its handlers end, as a waiting Compensation throw's
does, holds that occurrence suspended. -/
theorem resume_suspended {slots : FeatureSlots} {run : CompensationRun} {occurrence : OccurrenceId} {leave : Leave}
    (mem : run ∈ slots.compensation.runs) (resume : run.resume = some (.complete occurrence leave)) :
    { element := occurrence.element, scope := occurrence.scope, leave : Suspended } ∈ suspendedOf slots :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨run, mem, by simp [resume, Resume.suspended?]⟩)

/-- An arrival reported under some unit is among the reported ones. -/
theorem mem_parkedReported {reports : ParkedReports} {unit : UnitKey} {w : Parked} (inside : w ∈ reports.getD unit []) :
    w ∈ parkedReported reports := by
  unfold parkedReported
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  cases found : reports[unit]? with
  | none => rw [Std.ExtTreeMap.getD_eq_getD_getElem?, found] at inside; cases inside
  | some arrivals =>
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, found] at inside
    have entry : (unit, arrivals) ∈ reports.toList := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    suffices ∀ (entries : List (UnitKey × List Parked)) (all : List Parked), (∃ e ∈ entries, w ∈ e.2) ∨ w ∈ all →
        w ∈ entries.foldl (fun all e => e.2 ++ all) all from
      this _ [] (.inl ⟨_, entry, inside⟩)
    intro entries
    induction entries with
    | nil =>
      intro all held
      rcases held with ⟨_, none, _⟩ | held
      · cases none
      · exact held
    | cons e rest ih =>
      intro all held
      rw [List.foldl_cons]
      refine ih _ ?_
      rcases held with ⟨e', member, here⟩ | held
      · rcases List.mem_cons.mp member with rfl | later
        · exact .inr (List.mem_append_left _ here)
        · exact .inl ⟨e', later, here⟩
      · exact .inr (List.mem_append_right _ held)

/-- A least read over candidates keeps one of them: the arrival it started from or one it read. -/
theorem pickStep_mem {le : Issue → Issue → Bool} :
    ∀ (rest : List Parked) (start : Option Parked) {least : Parked}, rest.foldl (Parked.pickStep le) start = some least →
      start = some least ∨ least ∈ rest
  | [], _, _, found => .inl found
  | waiting :: rest, start, least, found => by
    rcases pickStep_mem rest _ found with picked | later
    · cases start with
      | none => exact .inr (by cases picked; exact List.mem_cons_self ..)
      | some best =>
        simp only [Parked.pickStep, Parked.earlier, Option.some.injEq] at picked
        split at picked <;> (try split at picked) <;> (try split at picked) <;> subst picked <;> simp
    · exact .inr (List.mem_cons_of_mem _ later)

/-- `Parked.leastBy` picks one of the arrivals, under any order. -/
theorem leastBy_mem {le : Issue → Issue → Bool} {entries : List Parked} {least : Parked}
    (found : Parked.leastBy le entries = some least) : least ∈ entries := by
  unfold Parked.leastBy at found
  suffices ∀ (acc : Option Parked), (∀ best, acc = some best → best ∈ entries) → ∀ rest : List Parked, rest ⊆ entries →
      rest.foldl (fun found waiting => match found with
        | some best => if le best.occurrence.ordinal waiting.occurrence.ordinal then found else some waiting
        | none => some waiting) acc = some least → least ∈ entries from
    this none (by simp) entries (List.Subset.refl _) found
  intro acc kept rest
  induction rest generalizing acc with
  | nil => intro _ ended; exact kept _ ended
  | cons head tail ih =>
    intro sub ran
    have headIn : head ∈ entries := sub List.mem_cons_self
    refine ih _ ?_ (fun x member => sub (List.mem_cons_of_mem _ member)) ran
    intro best picked
    cases acc with
    | none => simp only [Option.some.injEq] at picked; exact picked ▸ headIn
    | some prior =>
      simp only at picked
      split at picked
      · exact kept _ picked
      · simp only [Option.some.injEq] at picked; exact picked ▸ headIn

/-! ## The compensation run map -/

theorem runs_eq (compensation : Compensations) : compensation.runs = runList compensation.runMap := rfl

@[simp] theorem toRecord_toRun (record : RunRecord) (key : RunKey) : (record.toRun key).toRecord = record := by
  simp only [RunRecord.toRun, CompensationRun.toRecord]

@[simp] theorem toRun_toRecord (run : CompensationRun) : run.toRecord.toRun run.key = run := by
  simp only [RunRecord.toRun, CompensationRun.toRecord, CompensationRun.key]

/-- A record's run, field by field. -/
theorem toRun_eq (record : RunRecord) (key : RunKey) : record.toRun key =
    { trigger := key.trigger, scope := key.scope, pending := record.pending, running := record.running
      leave := record.leave, onEnd := record.onEnd, joins := record.joins, readied := record.readied } := by
  simp only [RunRecord.toRun]

@[simp] theorem key_toRun (record : RunRecord) (key : RunKey) : (record.toRun key).key = key := by
  simp only [RunRecord.toRun, CompensationRun.key]

@[simp] theorem scope_toRun (record : RunRecord) (key : RunKey) : (record.toRun key).scope = key.scope := by
  simp only [RunRecord.toRun]

@[simp] theorem trigger_toRun (record : RunRecord) (key : RunKey) : (record.toRun key).trigger = key.trigger := by
  simp only [RunRecord.toRun]

@[simp] theorem key_scope (run : CompensationRun) : run.key.scope = run.scope := by
  simp only [CompensationRun.key]

@[simp] theorem key_trigger (run : CompensationRun) : run.key.trigger = run.trigger := by
  simp only [CompensationRun.key]

theorem key_mk (run : CompensationRun) : run.key = { scope := run.scope, trigger := run.trigger } := by
  simp only [CompensationRun.key]

/-- A run that ends as `waiting` asks resumes so: what `onEnd` says read as what `resume` reads. -/
theorem resume_of_onEnd {run : CompensationRun} {waiting : Option Resume} (ended : run.onEnd = .resume waiting) :
    run.resume = waiting := congrArg RunEnd.resume? ended

/-- A run with no resume anchors its readiness roots at the occurrence it leaves (DC30). -/
theorem anchor_unresumed {run : CompensationRun} (unresumed : run.onEnd = .resume none) : run.anchor? = run.leave := by
  simp only [CompensationRun.anchor?, unresumed]

theorem toRecord_mk (run : CompensationRun) : run.toRecord =
    { pending := run.pending, running := run.running, leave := run.leave, onEnd := run.onEnd, joins := run.joins
      readied := run.readied } := by
  simp only [CompensationRun.toRecord]

theorem key_eq_iff {run other : CompensationRun} : run.key = other.key ↔ run.scope = other.scope ∧ run.trigger = other.trigger := by
  simp only [CompensationRun.key, RunKey.mk.injEq]

/-- The list view of a literal's map. -/
@[simp] theorem runs_mk (retained : Records Compensable) (runMap : RunMap) (holders : Holders) (resumes : ReachIndex)
    (triggers : TreeMap InstanceName Nat compare) (touchedRuns : TreeMap RunKey Unit compare)
    (touchedRetained : Records Unit) (retainedIn : RetainedIndex) :
    ({ retained, runMap, holders, resumes, triggers, touchedRuns, touchedRetained, retainedIn } : Compensations).runs =
      runList runMap := rfl

theorem mem_runList {m : RunMap} {run : CompensationRun} : run ∈ runList m ↔ m[run.key]? = some run.toRecord := by
  simp only [runList, List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, inside, rfl⟩
    simpa using Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  · intro found
    exact ⟨(run.key, run.toRecord), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, toRun_toRecord run⟩

/-- One run per key: the list view's keys are the map's distinct keys. -/
theorem runList_eq (m : RunMap) : runList m = m.toList.map fun entry => entry.2.toRun entry.1 := by
  unfold runList; rfl

/-- The run list holds one run per entry of the run map. -/
theorem length_runList (m : RunMap) : (runList m).length = m.size := by
  rw [runList_eq, List.length_map, Std.ExtTreeMap.length_toList]

theorem runList_nodup (m : RunMap) : ((runList m).map (·.key)).Nodup := by
  have keys : (runList m).map (·.key) = m.toList.map (·.1) := by
    simp only [runList, List.map_map]
    exact List.map_congr_left fun entry _ => key_toRun entry.2 entry.1
  rw [keys, List.Nodup, List.pairwise_map]
  exact Std.ExtTreeMap.distinct_keys_toList.imp fun ne eq => ne (by rw [eq]; exact Std.ReflCmp.compare_self)

/-- So no two runs of the list view share a scope occurrence and a trigger (`isRun`'s key). -/
theorem runList_keyed (m : RunMap) : ((runList m).map fun run => (run.scope, run.trigger)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact (List.pairwise_map.mp (runList_nodup m)).imp fun apart same => apart (key_eq_iff.mpr (Prod.mk.inj same))

theorem runList_nodup' (m : RunMap) : (runList m).Nodup :=
  (List.pairwise_map.mp (runList_nodup m)).imp fun apart same => apart (congrArg CompensationRun.key same)

@[simp] theorem runList_empty : runList (∅ : RunMap) = [] := by simp [runList]

/-- A filter of the map filters the list view, in key order. -/
theorem runList_filter (m : RunMap) (f : RunKey → RunRecord → Bool) :
    runList (m.filter f) = (runList m).filter fun run => f run.key run.toRecord := by
  simp only [runList, Std.ExtTreeMap.toList_filter, List.filter_map]
  congr 1

/-- A map over the records filters nothing and keeps the keys: the list view maps each run. -/
theorem runList_map (m : RunMap) (f : RunKey → RunRecord → RunRecord) :
    runList (m.map f) = (runList m).map fun run => (f run.key run.toRecord).toRun run.key := by
  simp only [runList, Std.ExtTreeMap.toList_map, List.map_map]
  exact List.map_congr_left fun entry _ => by simp

/-- Erasing a key filters the list view. -/
theorem runList_erase (m : RunMap) (k : RunKey) : runList (m.erase k) = (runList m).filter (·.key != k) := by
  have : m.erase k = m.filter fun key _ => key != k := by
    ext key value
    rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
    by_cases same : k = key
    · subst same; simp
    · have : compare k key ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
      simp [this, Ne.symm same]
  rw [this, runList_filter]

/-- Putting a run puts it in place of the one under its key. -/
theorem mem_runList_put {m : RunMap} {next run : CompensationRun} :
    run ∈ runList (m.put next) ↔ run = next ∨ (run ∈ runList m ∧ run.key ≠ next.key) := by
  rw [RunMap.put, mem_runList, mem_runList, Std.ExtTreeMap.getElem?_insert]
  constructor
  · intro found
    split at found
    · rename_i same
      have key := Std.LawfulEqCmp.eq_of_compare same
      have record := Option.some.inj found
      rw [← toRun_toRecord run, ← toRun_toRecord next, ← key, record]
      exact .inl rfl
    · rename_i apart
      exact .inr ⟨found, fun eq => apart (by rw [eq]; exact Std.ReflCmp.compare_self)⟩
  · rintro (rfl | ⟨found, apart⟩)
    · simp
    · rw [ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm]; exact found

/-- The list view of one run's map is that run. -/
@[simp] theorem mem_runList_single {next run : CompensationRun} :
    run ∈ runList ((∅ : RunMap).put next) ↔ run = next := by
  rw [mem_runList_put]
  simp

/-- A run of the map a run was put into is one of the map or that run. -/
theorem mem_put_or {m : RunMap} {next run : CompensationRun} (member : run ∈ runList (m.put next)) :
    run ∈ runList m ∨ run = next :=
  (mem_runList_put.mp member).elim .inr fun old => .inl old.1

theorem mem_put_old {m : RunMap} {next run : CompensationRun} (inside : run ∈ runList m) (apart : run.key ≠ next.key) :
    run ∈ runList (m.put next) :=
  mem_runList_put.mpr (.inr ⟨inside, apart⟩)

theorem mem_put_new (m : RunMap) (next : CompensationRun) : next ∈ runList (m.put next) :=
  mem_runList_put.mpr (.inl rfl)

/-- Runs of two scope occurrences have two keys. -/
theorem key_ne_of_scope {run other : CompensationRun} (apart : run.scope ≠ other.scope) : run.key ≠ other.key :=
  fun same => apart (key_eq_iff.mp same).1

theorem mem_runList_erase {m : RunMap} {k : RunKey} {run : CompensationRun} :
    run ∈ runList (m.erase k) ↔ run ∈ runList m ∧ run.key ≠ k := by
  rw [runList_erase, List.mem_filter, bne_iff_ne]

/-- A filter of the map by the runs' scope occurrences filters the list view. -/
theorem mem_filter_scope {m : RunMap} {p : ScopeOccurrenceId → Bool} {run : CompensationRun} :
    run ∈ runList (m.filter fun key _ => p key.scope) ↔ run ∈ runList m ∧ p run.scope = true := by
  rw [runList_filter, List.mem_filter, key_scope]

/-- Taking a context off what the run under `k` runs maps the list view in place. -/
theorem runList_unhold (m : RunMap) (k : RunKey) (context : ScopeOccurrenceId) :
    runList (m.map fun key record =>
      if key == k then { record with running := record.running.erase context } else record) =
      (runList m).map fun run =>
        if run.key == k then { run with running := run.running.erase context } else run := by
  rw [runList_map]
  refine List.map_congr_left fun run _ => ?_
  split
  · cases run; rfl
  · exact toRun_toRecord run

/-- Up to order, putting a run drops the one under its key and adds it. -/
theorem runList_put_perm (m : RunMap) (next : CompensationRun) :
    (runList (m.put next)).Perm ((runList m).filter (·.key != next.key) ++ [next]) := by
  refine (List.perm_ext_iff_of_nodup (runList_nodup' _) ?_).mpr fun run => ?_
  · refine List.nodup_append.mpr ⟨(runList_nodup' m).filter _, (by simp), fun a inside b new same => ?_⟩
    rw [List.mem_singleton.mp new] at same
    subst same
    simp at inside
  · rw [mem_runList_put, List.mem_append, List.mem_filter, List.mem_singleton]
    constructor
    · rintro (rfl | ⟨inside, apart⟩)
      · exact .inr rfl
      · exact .inl ⟨inside, by simpa using apart⟩
    · rintro (⟨inside, apart⟩ | rfl)
      · exact .inr ⟨inside, by simpa using apart⟩
      · exact .inl rfl

/-- Putting a run the map holds changes nothing. -/
theorem put_mem {m : RunMap} {run : CompensationRun} (member : run ∈ runList m) : m.put run = m := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  rw [RunMap.put, Std.ExtTreeMap.getElem?_insert]
  split
  · rename_i same
    rw [← Std.LawfulEqCmp.eq_of_compare same]
    exact (mem_runList.mp member).symm
  · rfl

/-- Putting a run under a key no run holds adds it, up to order. -/
theorem runList_put_fresh {m : RunMap} {next : CompensationRun} (fresh : ∀ other ∈ runList m, other.key ≠ next.key) :
    (runList (m.put next)).Perm (runList m ++ [next]) := by
  refine (runList_put_perm m next).trans (.of_eq ?_)
  rw [List.filter_eq_self.mpr fun other inside => bne_iff_ne.mpr (fresh other inside)]

/-- The list view of a map of one run. -/
@[simp] theorem runList_single (run : CompensationRun) : runList ((∅ : RunMap).put run) = [run] :=
  List.perm_singleton.mp ((runList_put_perm _ run).trans (by simp))

theorem leastBy_nil (le : Issue → Issue → Bool) : Parked.leastBy le [] = none := by
  simp only [Parked.leastBy, List.foldl_nil]

/-- `leastBy` finds the arrival every other comes strictly after. -/
theorem leastBy_eq_of_strict {le : Issue → Issue → Bool} {L : List Parked} {m : Parked} (member : m ∈ L)
    (least : ∀ y ∈ L, le m.occurrence.ordinal y.occurrence.ordinal = true)
    (strict : ∀ y ∈ L, y ≠ m → le y.occurrence.ordinal m.occurrence.ordinal = false) : Parked.leastBy le L = some m := by
  unfold Parked.leastBy
  suffices walk : ∀ (rest : List Parked) (acc : Option Parked), (∀ y ∈ rest, y ∈ L) →
      (acc = some m ∨ (m ∈ rest ∧ ∀ b, acc = some b → b ∈ L)) →
      rest.foldl (fun found waiting => match found with
        | some best => if le best.occurrence.ordinal waiting.occurrence.ordinal then found else some waiting
        | none => some waiting) acc = some m from
    walk L none (fun _ h => h) (.inr ⟨member, fun _ h => by cases h⟩)
  intro rest
  induction rest with
  | nil =>
    rintro acc _ (rfl | ⟨absent, _⟩)
    · rfl
    · cases absent
  | cons w rest ih =>
    intro acc within state
    have wL := within w (List.mem_cons_self ..)
    have restL : ∀ y ∈ rest, y ∈ L := fun y h => within y (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons]
    apply ih _ restL
    rcases state with rfl | ⟨inside, held⟩
    · simp [least w wL]
    · cases acc with
      | none =>
        by_cases wm : w = m
        · exact .inl (by rw [wm])
        · exact .inr ⟨(List.mem_cons.mp inside).resolve_left (Ne.symm wm), fun b h => by cases h; exact wL⟩
      | some b =>
        have bL := held b rfl
        by_cases wm : w = m
        · subst wm
          by_cases bm : b = w
          · subst bm; simp [least b bL]
          · simp [strict b bL bm]
        · have mRest := (List.mem_cons.mp inside).resolve_left (Ne.symm wm)
          refine .inr ⟨mRest, fun c h => ?_⟩
          simp only at h
          split at h <;> (cases h; first | exact bL | exact wL)

/-! ## The held map -/

theorem held_eq (slots : FeatureSlots) : slots.held = heldList slots.heldMap := rfl

theorem mem_heldList {m : HeldMap} {h : Held} : h ∈ heldList m ↔ m[h.occurrence]? = some h.scope := by
  simp only [heldList, List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, inside, rfl⟩; exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  · intro found; exact ⟨(h.occurrence, h.scope), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

/-- The held occurrences are the map's entries in key order. -/
theorem heldList_toList (m : HeldMap) : heldList m = m.toList.map fun e => { occurrence := e.1, scope := e.2 } := by
  unfold heldList; rfl

/-- The held occurrences' scope occurrences are the map's values. -/
theorem heldList_scopes (m : HeldMap) : (heldList m).map (·.scope) = m.toList.map (·.2) := by
  simp only [heldList, List.map_map]
  rfl

theorem heldList_reach (m : HeldMap) :
    (heldList m).flatMap Held.reach = m.toList.flatMap fun p => Held.reach { occurrence := p.1, scope := p.2 } := by
  simp only [heldList, List.flatMap_map]

theorem RunMap.put_eq (runs : RunMap) (run : CompensationRun) : runs.put run = runs.insert run.key run.toRecord := by
  rw [RunMap.put]

theorem heldList_empty : heldList (∅ : HeldMap) = [] := by simp [heldList]

/-- A filter by the scope occurrence filters the list view, in key order. -/
theorem heldList_filter (m : HeldMap) (p : ScopeOccurrenceId → Bool) :
    heldList (m.filter fun _ scope => p scope) = (heldList m).filter fun h => p h.scope := by
  simp only [heldList, Std.ExtTreeMap.toList_filter, List.filter_map]; rfl

theorem mem_heldList_filter {m : HeldMap} {p : ScopeOccurrenceId → Bool} {h : Held} :
    h ∈ heldList (m.filter fun _ scope => p scope) ↔ h ∈ heldList m ∧ p h.scope = true := by
  rw [heldList_filter, List.mem_filter]

/-- Holding an occurrence puts its entry in place of the one under its key. -/
theorem mem_heldList_insert {m : HeldMap} {k : OccurrenceId} {scope : ScopeOccurrenceId} {h : Held} :
    h ∈ heldList (m.insert k scope) ↔ h = { occurrence := k, scope } ∨ (h ∈ heldList m ∧ h.occurrence ≠ k) := by
  rw [mem_heldList, mem_heldList, Std.ExtTreeMap.getElem?_insert]
  constructor
  · intro found
    split at found
    · rename_i same
      obtain ⟨occurrence, scope'⟩ := h
      cases Std.LawfulEqCmp.eq_of_compare same
      cases Option.some.inj found
      exact .inl rfl
    · rename_i apart
      exact .inr ⟨found, fun eq => apart (by rw [eq]; exact Std.ReflCmp.compare_self)⟩
  · rintro (rfl | ⟨found, apart⟩)
    · simp
    · rw [ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm]; exact found

/-! ## The Multi-Instance map -/

theorem multiInstances_eq (slots : FeatureSlots) : slots.multiInstances = multiInstanceList slots.multiInstanceMap := rfl

@[simp] theorem record_run (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.toRun occurrence).toRecord = record := by
  simp only [MultiInstanceRecord.toRun, MultiInstanceRun.toRecord]

@[simp] theorem run_record (run : MultiInstanceRun) : run.toRecord.toRun run.occurrence = run := by
  simp only [MultiInstanceRecord.toRun, MultiInstanceRun.toRecord]

@[simp] theorem toRecord_iterations (run : MultiInstanceRun) : run.toRecord.iterations = run.iterations := by
  simp only [MultiInstanceRun.toRecord]

theorem record_instances (run : MultiInstanceRun) : run.toRecord.instances = run.instances := by
  simp only [MultiInstanceRecord.instances, MultiInstanceRun.instances, toRecord_iterations]

/-! ## A Multi-Instance run's operations

The bodies `Kernel.State.Slots` hides (guard 5), stated once for the laws and proofs that read them: the running-scope
index's writers and reader, the list view and the two owner primitives. -/

theorem activeAdd_def (index : ActiveIndex) (scope : ScopeOccurrenceId) (item : Nat) :
    activeAdd index scope item = index.insert scope ((index.getD scope ∅).insert item ()) := by
  unfold activeAdd; rfl

theorem activeDrop_def (index : ActiveIndex) (scope : ScopeOccurrenceId) (item : Nat) :
    activeDrop index scope item =
      let rest := (index.getD scope ∅).erase item
      if rest.isEmpty then index.erase scope else index.insert scope rest := by
  unfold activeDrop; rfl

theorem activeMerge_def (index : ActiveIndex) (scope : ScopeOccurrenceId) (items : TreeMap Nat Unit compare) :
    activeMerge index scope items = index.insert scope (index.getD scope ∅ ∪ items) := by
  unfold activeMerge; rfl

theorem activeIndex_def (run : MultiInstanceRun) (scope : ScopeOccurrenceId) :
    run.activeIndex scope = (run.active.getD scope ∅).minKey? := by
  unfold MultiInstanceRun.activeIndex; rfl

theorem instances_def (run : MultiInstanceRun) :
    run.instances = (List.range run.iterations.size).map fun index => run.iterations[index]?.getD .waiting := by
  unfold MultiInstanceRun.instances; rfl

theorem recordInstances_def (record : MultiInstanceRecord) :
    record.instances = (List.range record.iterations.size).map fun index => record.iterations[index]?.getD .waiting := by
  unfold MultiInstanceRecord.instances; rfl

/-- The list view reads the instances alone: two runs with the same instances list the same. -/
theorem instances_congr {run other : MultiInstanceRun} (same : run.iterations = other.iterations) :
    run.instances = other.instances := by
  rw [instances_def, instances_def, same]

theorem waitingFor_def (count : Nat) :
    Iteration.waitingFor count = (List.range count).foldl (fun iterations index => iterations.insert index .waiting) ∅ := by
  unfold Iteration.waitingFor; rfl

theorem beginAt_def (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) :
    run.beginAt index scope =
      { run with iterations := run.iterations.insert index (.active scope), begun := run.begun + 1,
                 active := activeAdd run.active scope index } := by
  unfold MultiInstanceRun.beginAt; rfl

theorem beginAt_begun (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) :
    (run.beginAt index scope).begun = run.begun + 1 := by
  rw [beginAt_def]

theorem fill_def (run : MultiInstanceRun) (index : Nat) (output : Option Value) :
    run.fill index output =
      { run with iterations := run.iterations.insert index (.completed output), completed := run.completed + 1,
                 active := match run.iterations[index]? with
                   | some (.active scope) => activeDrop run.active scope index
                   | some .waiting | some (.completed _) | none => run.active
                 awaiting := run.awaiting.erase index } := by
  unfold MultiInstanceRun.fill; rfl

theorem instanceRunning_def (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap)
    (scope : ScopeOccurrenceId) :
    instanceRunning owner runs scope = match scope.parent?.bind owner with
      | none => false
      | some body => (runs[body]?).any (·.active.contains scope) := by
  unfold instanceRunning; rfl

/-- A record's run, field by field. -/
theorem run_eq (record : MultiInstanceRecord) (occurrence : OccurrenceId) : record.toRun occurrence =
    { scope := record.scope, element := record.element, occurrence, members := record.members, strings := record.strings
      iterations := record.iterations, begun := record.begun, completed := record.completed, active := record.active
      results := record.results, awaiting := record.awaiting } := by
  simp only [MultiInstanceRecord.toRun]

/-- The parked list view of a literal's map. -/
@[simp] theorem parked_mk (parkedMap : ParkedMap) (parkedIndex : ParkedIndex) (parkedBy : ParkedReports) (heldMap : HeldMap)
    (multiInstanceMap : MultiInstanceMap) (touchedBodies : TreeMap OccurrenceId Unit compare) (compensation : Compensations)
    (instances : TreeMap ScopeOccurrenceId InstanceData compare) :
    ({ parkedMap, parkedIndex, parkedBy, heldMap, multiInstanceMap, touchedBodies, compensation, instances } : FeatureSlots).parked =
      parkedList parkedMap := rfl

/-- The list view of a literal's map. -/
@[simp] theorem multiInstances_mk (parkedMap : ParkedMap) (parkedIndex : ParkedIndex) (parkedBy : ParkedReports)
    (heldMap : HeldMap) (multiInstanceMap : MultiInstanceMap) (touchedBodies : TreeMap OccurrenceId Unit compare)
    (compensation : Compensations) (instances : TreeMap ScopeOccurrenceId InstanceData compare) :
    ({ parkedMap, parkedIndex, parkedBy, heldMap, multiInstanceMap, touchedBodies, compensation, instances } : FeatureSlots).multiInstances =
      multiInstanceList multiInstanceMap := rfl

@[simp] theorem run_occurrence (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.toRun occurrence).occurrence = occurrence := by
  simp only [MultiInstanceRecord.toRun]

@[simp] theorem toRun_iterations (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.toRun occurrence).iterations = record.iterations := by
  simp only [MultiInstanceRecord.toRun]

@[simp] theorem toRun_active (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.toRun occurrence).active = record.active := by
  simp only [MultiInstanceRecord.toRun]

@[simp] theorem toRun_awaiting (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.toRun occurrence).awaiting = record.awaiting := by
  simp only [MultiInstanceRecord.toRun]

theorem mem_multiInstanceList {m : MultiInstanceMap} {run : MultiInstanceRun} :
    run ∈ multiInstanceList m ↔ m[run.occurrence]? = some run.toRecord := by
  simp only [multiInstanceList, List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, inside, rfl⟩; exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  · intro found; exact ⟨(run.occurrence, run.toRecord), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

/-- One run per body occurrence: the list view's body occurrences are the map's distinct keys. -/
theorem multiInstanceList_nodup (m : MultiInstanceMap) : ((multiInstanceList m).map (·.occurrence)).Nodup := by
  have keys : (multiInstanceList m).map (·.occurrence) = m.toList.map (·.1) := by
    simp only [multiInstanceList, List.map_map]; rfl
  rw [keys, List.Nodup, List.pairwise_map]
  exact Std.ExtTreeMap.distinct_keys_toList.imp fun ne eq => ne (by rw [eq]; exact Std.ReflCmp.compare_self)

@[simp] theorem multiInstanceList_empty : multiInstanceList (∅ : MultiInstanceMap) = [] := by simp [multiInstanceList]

/-- A filter of the map filters the list view, in key order: what clearing reads. -/
theorem multiInstanceList_filter_map (m : MultiInstanceMap) (f : OccurrenceId → MultiInstanceRecord → Bool) :
    multiInstanceList (m.filter f) = (multiInstanceList m).filter fun run => f run.occurrence run.toRecord := by
  simp only [multiInstanceList, Std.ExtTreeMap.toList_filter, List.filter_map]; rfl

@[simp] theorem record_scope (run : MultiInstanceRun) : run.toRecord.scope = run.scope := by
  simp only [MultiInstanceRun.toRecord]

@[simp] theorem record_awaiting (run : MultiInstanceRun) : run.toRecord.awaiting = run.awaiting := by
  simp only [MultiInstanceRun.toRecord]

/-- Setting a run puts it in place of the one under its body occurrence's key. -/
theorem mem_multiInstanceList_insert {m : MultiInstanceMap} {next run : MultiInstanceRun} :
    run ∈ multiInstanceList (m.insert next.occurrence next.toRecord) ↔
      run = next ∨ (run ∈ multiInstanceList m ∧ run.occurrence ≠ next.occurrence) := by
  rw [mem_multiInstanceList, mem_multiInstanceList, Std.ExtTreeMap.getElem?_insert]
  constructor
  · intro found
    split at found
    · rename_i same
      have key := Std.LawfulEqCmp.eq_of_compare same
      have record := Option.some.inj found
      rw [← run_record run, ← run_record next, ← key, record]
      exact .inl rfl
    · rename_i apart
      exact .inr ⟨found, fun eq => apart (by rw [eq]; exact Std.ReflCmp.compare_self)⟩
  · rintro (rfl | ⟨found, apart⟩)
    · simp
    · rw [ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm]; exact found

/-- The list view of one run's map is that run. -/
@[simp] theorem mem_multiInstanceList_single {next run : MultiInstanceRun} :
    run ∈ multiInstanceList ((∅ : MultiInstanceMap).insert next.occurrence next.toRecord) ↔ run = next := by
  rw [mem_multiInstanceList_insert]
  simp

/-- The scope occurrences the join and held waits keep alive (`State.busyScopes`). -/
theorem keptAlive_eq (slots : FeatureSlots) :
    slots.keptAlive = (parkedList slots.parkedMap).map (·.occurrence.scope) ++ (heldList slots.heldMap).map (·.scope) := by
  unfold FeatureSlots.keptAlive; rfl

/-! ## Keyed compensation records (`Records`, DC13) -/

/-- What a filter of a map finds under a key, the map holds there. -/
theorem getElem?_of_filter {κ α : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {records : TreeMap κ α compare}
    {p : κ → α → Bool} {k : κ} {value : α} (found : (records.filter p)[k]? = some value) : records[k]? = some value := by
  rw [Std.ExtTreeMap.getElem?_filter] at found
  cases inside : records[k]? with
  | none => simp [inside] at found
  | some held =>
    simp [inside] at found
    rw [found.1]

theorem without_getElem? {α : Type} (records : Records α) (taken : List Issue) (k : Issue) :
    (records.without taken)[k]? = if k ∈ taken then none else records[k]? := by
  unfold Records.without
  induction taken generalizing records with
  | nil => simp
  | cons head rest ih =>
    rw [List.foldl_cons, ih, Std.ExtTreeMap.getElem?_erase]
    by_cases same : head = k
    · subst same; simp
    · have apart : compare head k ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
      simp [apart, Ne.symm same]

theorem without_contains {α : Type} (records : Records α) (taken : List Issue) (k : Issue) :
    (records.without taken).contains k = (decide (k ∉ taken) && records.contains k) := by
  rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, without_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?]
  by_cases member : k ∈ taken <;> simp [member]

theorem adding_getElem?_of_absent {α β : Type} (records : Records α) (key : β → Issue) (value : β → α) (added : List β)
    {k : Issue} (absent : ∀ entry ∈ added, key entry ≠ k) : (records.adding key value added)[k]? = records[k]? := by
  unfold Records.adding
  induction added generalizing records with
  | nil => rfl
  | cons head rest ih =>
    rw [List.foldl_cons, ih _ fun entry member => absent entry (List.mem_cons_of_mem _ member),
      Std.ExtTreeMap.getElem?_insert]
    have apart : compare (key head) k ≠ .eq := fun eq => absent head (by simp) (Std.LawfulEqCmp.eq_of_compare eq)
    simp [apart]

theorem adding_contains_of_mem {α β : Type} (records : Records α) (key : β → Issue) (value : β → α) {added : List β}
    {entry : β} (member : entry ∈ added) : (records.adding key value added).contains (key entry) = true := by
  unfold Records.adding
  induction added generalizing records with
  | nil => cases member
  | cons head rest ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with rfl | later
    · have kept : ∀ (m : Records α) (more : List β), m.contains (key entry) = true →
          (more.foldl (fun records entry => records.insert (key entry) (value entry)) m).contains (key entry) = true := by
        intro m more held
        induction more generalizing m with
        | nil => exact held
        | cons next others step => exact step _ (by rw [Std.ExtTreeMap.contains_insert]; simp [held])
      exact kept _ _ (by simp)
    · exact ih _ later

/-! ## The running-context index (`Holders`, DC21, DC29) -/

theorem contexts_eq (record : RunRecord) : record.contexts = record.running.keys := by
  unfold RunRecord.contexts; rfl

/-- The trigger index counts the process instances the runs' triggers name (DC21, DC29): each name's count is how many
runs throw in it, zero when absent, so the commit's liveness read (`Step.instanceLive`) takes the index for the runs. -/
def TriggersCounted (compensation : Compensations) : Prop :=
  ∀ name, compensation.triggers.getD name 0 = (compensation.runMap.keys.map (·.trigger.processInstanceId)).count name

/-- The running-context index holds, under each context, exactly the keys of the runs whose `running` holds it: the
coherence law of `Compensations.holders` (DC29), so a reader may take the index for a search of the runs (`holder?_find`,
`held_any`). Every compensation primitive keeps it (`putRun_indexed` and its siblings), so no feature proves it. -/
def HoldersIndexed (compensation : Compensations) : Prop :=
  ∀ context key, key ∈ compensation.holders.getD context ∅ ↔
    ∃ record, compensation.runMap[key]? = some record ∧ context ∈ record.running.keys

theorem mem_holdersMark (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId)
    (context : ScopeOccurrenceId) (other : RunKey) :
    other ∈ (holdersMark holders key contexts).getD context ∅ ↔
      other ∈ holders.getD context ∅ ∨ (other = key ∧ context ∈ contexts) := by
  unfold holdersMark
  induction contexts generalizing holders with
  | nil => simp
  | cons head rest ih =>
    rw [List.foldl_cons, ih, Std.ExtTreeMap.getD_insert]
    by_cases same : head = context
    · subst same
      simp only [Std.ReflCmp.compare_self, ite_true, Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq,
        List.mem_cons, true_or, and_true]
      constructor
      · rintro ((rfl | inside) | ⟨rfl, _⟩) <;> simp_all
      · rintro (inside | rfl) <;> simp_all
    · have apart : compare head context ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
      simp only [apart, ite_false, List.mem_cons, Ne.symm same, false_or]

theorem mem_holdersUnmark (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId)
    (context : ScopeOccurrenceId) (other : RunKey) :
    other ∈ (holdersUnmark holders key contexts).getD context ∅ ↔
      other ∈ holders.getD context ∅ ∧ ¬ (other = key ∧ context ∈ contexts) := by
  unfold holdersUnmark
  induction contexts generalizing holders with
  | nil => simp
  | cons head rest ih =>
    rw [List.foldl_cons, ih]
    have step : other ∈ (if ((holders.getD head ∅).erase key).isEmpty then holders.erase head
        else holders.insert head ((holders.getD head ∅).erase key)).getD context ∅ ↔
        other ∈ holders.getD context ∅ ∧ ¬ (other = key ∧ context = head) := by
      by_cases same : head = context
      · subst same
        have erased : other ∈ (holders.getD head ∅).erase key ↔ other ∈ holders.getD head ∅ ∧ ¬ other = key := by
          rw [Std.ExtTreeMap.mem_erase]
          exact ⟨fun ⟨apart, inside⟩ => ⟨inside, fun eq => apart (by rw [eq]; exact Std.ReflCmp.compare_self)⟩,
            fun ⟨inside, apart⟩ => ⟨fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq).symm, inside⟩⟩
        simp only [and_true]
        split
        · rename_i empty
          rw [Std.ExtTreeMap.getD_erase]
          simp only [Std.ReflCmp.compare_self, ↓reduceIte]
          rw [← erased, Std.ExtTreeMap.isEmpty_iff.mp empty]
        · rw [Std.ExtTreeMap.getD_insert]
          simp only [Std.ReflCmp.compare_self, ↓reduceIte]
          exact erased
      · have apart : compare head context ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
        have notHead : ¬ (other = key ∧ context = head) := fun ⟨_, eq⟩ => same eq.symm
        split
        · rw [Std.ExtTreeMap.getD_erase]; simp only [apart, ↓reduceIte]; exact ⟨fun inside => ⟨inside, notHead⟩, (·.1)⟩
        · rw [Std.ExtTreeMap.getD_insert]; simp only [apart, ↓reduceIte]; exact ⟨fun inside => ⟨inside, notHead⟩, (·.1)⟩
    rw [step, List.mem_cons]
    constructor
    · rintro ⟨⟨inside, notHead⟩, notRest⟩
      exact ⟨inside, fun ⟨eq, member⟩ => member.elim (fun h => notHead ⟨eq, h⟩) fun h => notRest ⟨eq, h⟩⟩
    · rintro ⟨inside, notAny⟩
      exact ⟨⟨inside, fun ⟨eq, h⟩ => notAny ⟨eq, .inl h⟩⟩, fun ⟨eq, h⟩ => notAny ⟨eq, .inr h⟩⟩

@[simp] theorem putRun_runMap (compensation : Compensations) (run : CompensationRun) :
    (compensation.putRun run).runMap = compensation.runMap.put run := by
  unfold Compensations.putRun; rfl

@[simp] theorem putRun_retained (compensation : Compensations) (run : CompensationRun) :
    (compensation.putRun run).retained = compensation.retained := by
  unfold Compensations.putRun; rfl

@[simp] theorem putRun_retainedIn (compensation : Compensations) (run : CompensationRun) :
    (compensation.putRun run).retainedIn = compensation.retainedIn := by
  unfold Compensations.putRun; rfl

@[simp] theorem putRun_touchedRuns (compensation : Compensations) (run : CompensationRun) :
    (compensation.putRun run).touchedRuns = compensation.touchedRuns.insert run.key () := by
  unfold Compensations.putRun; rfl

@[simp] theorem putRun_touchedRetained (compensation : Compensations) (run : CompensationRun) :
    (compensation.putRun run).touchedRetained = compensation.touchedRetained := by
  unfold Compensations.putRun; rfl

@[simp] theorem unholdContext_touchedRuns (compensation : Compensations) (key : RunKey) (context : ScopeOccurrenceId) :
    (compensation.unholdContext key context).touchedRuns = compensation.touchedRuns.insert key () := by
  unfold Compensations.unholdContext; rfl

@[simp] theorem unholdContext_touchedRetained (compensation : Compensations) (key : RunKey) (context : ScopeOccurrenceId) :
    (compensation.unholdContext key context).touchedRetained = compensation.touchedRetained := by
  unfold Compensations.unholdContext; rfl

theorem putRun_runs (compensation : Compensations) (run : CompensationRun) :
    (compensation.putRun run).runs = runList (compensation.runMap.put run) := by
  rw [runs_eq, putRun_runMap]

/-- `mem_put_or` read through `putRun`, for any compensations whose run map is the one `putRun` writes (`map`). -/
theorem mem_putRun_or {c d : Compensations} {next run : CompensationRun} (member : run ∈ d.runs)
    (map : d.runMap = (c.putRun next).runMap := by exact rfl) : run ∈ runList c.runMap ∨ run = next :=
  mem_put_or (by rw [runs_eq, map, putRun_runMap] at member; exact member)

/-- `mem_put_old` read through `putRun`. -/
theorem mem_putRun_old {c : Compensations} {next run : CompensationRun} (inside : run ∈ runList c.runMap)
    (apart : run.key ≠ next.key) : run ∈ (c.putRun next).runs := by
  rw [putRun_runs]; exact mem_put_old inside apart

@[simp] theorem resumes_unholdContext (compensation : Compensations) (key : RunKey) (context : ScopeOccurrenceId) :
    (compensation.unholdContext key context).resumes = compensation.resumes := by
  unfold Compensations.unholdContext; rfl

@[simp] theorem removeRun_runMap (compensation : Compensations) (key : RunKey) :
    (compensation.removeRun key).runMap = compensation.runMap.erase key := by
  unfold Compensations.removeRun; rfl

@[simp] theorem removeRun_retained (compensation : Compensations) (key : RunKey) :
    (compensation.removeRun key).retained = compensation.retained := by
  unfold Compensations.removeRun; rfl

@[simp] theorem removeRun_retainedIn (compensation : Compensations) (key : RunKey) :
    (compensation.removeRun key).retainedIn = compensation.retainedIn := by
  unfold Compensations.removeRun; rfl

@[simp] theorem removeRun_touchedRuns (compensation : Compensations) (key : RunKey) :
    (compensation.removeRun key).touchedRuns = compensation.touchedRuns := by
  unfold Compensations.removeRun; rfl

@[simp] theorem removeRun_touchedRetained (compensation : Compensations) (key : RunKey) :
    (compensation.removeRun key).touchedRetained = compensation.touchedRetained := by
  unfold Compensations.removeRun; rfl

/-- Taking a context off one run's record by its key is the map over every record that trims that one alone. -/
@[simp] theorem unholdContext_runMap (compensation : Compensations) (key : RunKey) (context : ScopeOccurrenceId) :
    (compensation.unholdContext key context).runMap = compensation.runMap.map fun other record =>
      if other == key then { record with running := record.running.erase context } else record := by
  unfold Compensations.unholdContext
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [Std.ExtTreeMap.getElem?_modify, Std.ExtTreeMap.getElem?_map]
  by_cases same : key = k
  · subst same; simp
  · have apart : compare key k ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
    simp only [apart, ↓reduceIte]
    cases compensation.runMap[k]? <;> simp [Ne.symm same]

@[simp] theorem unholdContext_retained (compensation : Compensations) (key : RunKey) (context : ScopeOccurrenceId) :
    (compensation.unholdContext key context).retained = compensation.retained := by
  unfold Compensations.unholdContext; rfl

@[simp] theorem unholdContext_retainedIn (compensation : Compensations) (key : RunKey) (context : ScopeOccurrenceId) :
    (compensation.unholdContext key context).retainedIn = compensation.retainedIn := by
  unfold Compensations.unholdContext; rfl

/-- Replacing the retained records keeps the index: it summarizes the runs alone. -/
theorem retained_indexed {compensation : Compensations} (indexed : HoldersIndexed compensation)
    (retained : Records Compensable) :
    HoldersIndexed { compensation with retained } :=
  indexed

theorem putRun_indexed {compensation : Compensations} (indexed : HoldersIndexed compensation) (run : CompensationRun) :
    HoldersIndexed (compensation.putRun run) := by
  intro context key
  unfold Compensations.putRun
  simp only [mem_holdersMark, mem_holdersUnmark, indexed context key, RunMap.put, Std.ExtTreeMap.getElem?_insert]
  by_cases same : run.key = key
  · subst same
    simp only [Std.ReflCmp.compare_self, ite_true, Option.some.injEq, exists_eq_left', List.mem_flatMap,
      Option.mem_toList, contexts_eq, true_and]
    constructor
    · rintro (⟨⟨record, found, member⟩, notOld⟩ | member)
      · exact absurd ⟨record, found, member⟩ notOld
      · simpa [toRecord_mk] using member
    · intro member; exact .inr (by simpa [toRecord_mk] using member)
  · have apart : compare run.key key ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
    simp only [apart, ite_false, Ne.symm same, false_and, not_false_eq_true, and_true, or_false]

theorem startRun_indexed {compensation : Compensations} (indexed : HoldersIndexed compensation) (run : CompensationRun)
    (kept : Records Compensable) {marked : Records Unit} {index : RetainedIndex} :
    HoldersIndexed { compensation.putRun run with retained := kept, touchedRetained := marked, retainedIn := index } :=
  putRun_indexed indexed run

theorem removeRun_indexed {compensation : Compensations} (indexed : HoldersIndexed compensation) (key : RunKey) :
    HoldersIndexed (compensation.removeRun key) := by
  intro context other
  unfold Compensations.removeRun
  simp only [mem_holdersUnmark, indexed context other, Std.ExtTreeMap.getElem?_erase]
  by_cases same : key = other
  · subst same
    simp only [Std.ReflCmp.compare_self, ite_true, List.mem_flatMap, Option.mem_toList, contexts_eq, true_and]
    constructor
    · rintro ⟨⟨record, found, member⟩, notOld⟩; exact absurd ⟨record, found, member⟩ notOld
    · rintro ⟨_, found, _⟩; cases found
  · have apart : compare key other ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
    simp only [apart, ite_false, Ne.symm same, false_and, not_false_eq_true, and_true]

theorem unholdContext_indexed {compensation : Compensations} (indexed : HoldersIndexed compensation) (key : RunKey)
    (context : ScopeOccurrenceId) : HoldersIndexed (compensation.unholdContext key context) := by
  intro held other
  rw [unholdContext_runMap]
  unfold Compensations.unholdContext
  simp only [mem_holdersUnmark, indexed held other, Std.ExtTreeMap.getElem?_map, List.mem_singleton]
  cases original : compensation.runMap[other]? with
  | none => simp
  | some source =>
    by_cases same : other = key
    · subst same
      simp only [Option.map_some, Option.some.injEq, exists_eq_left', beq_self_eq_true, ite_true,
        Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_erase, true_and]
      constructor
      · rintro ⟨member, notOne⟩
        exact ⟨fun eq => notOne (Std.LawfulEqCmp.eq_of_compare eq).symm, member⟩
      · rintro ⟨apart, member⟩
        exact ⟨member, fun eq => apart (by rw [eq]; exact Std.ReflCmp.compare_self)⟩
    · simp [same]

theorem dropScopes_indexed {compensation : Compensations} (indexed : HoldersIndexed compensation)
    (inside : List ScopeOccurrenceId) : HoldersIndexed (compensation.dropScopes inside) :=
  dropScopes_induct HoldersIndexed (fun _ key held => removeRun_indexed held key) inside compensation indexed

/-! ## The readers of the running-context index -/

/-- The run `holder?` finds is a run of the list view, holding the context: whatever the index holds. -/
theorem holder?_holds {compensation : Compensations} {context : ScopeOccurrenceId} {owner : CompensationRun}
    (found : compensation.holder? context = some owner) :
    owner ∈ compensation.runs ∧ owner.running.contains context = true := by
  unfold Compensations.holder? at found
  obtain ⟨key, -, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨record, stored, found⟩ := Option.bind_eq_some_iff.mp found
  split at found
  · rename_i holds
    cases found
    refine ⟨mem_runList.mpr (by simpa using stored), ?_⟩
    simpa [toRun_eq] using holds
  · cases found

/-- The record a context restores is read off the run `holder?` finds, whatever the index holds. -/
theorem restoredIn?_holder (compensation : Compensations) (context : ScopeOccurrenceId) :
    compensation.restoredIn? context = (compensation.holder? context).bind fun run => run.running[context]? := by
  unfold Compensations.restoredIn?; rfl

/-- A held context is held by the run `holder?` finds (`holder?_holds`). -/
theorem held_holder {compensation : Compensations} {context : ScopeOccurrenceId} (held : compensation.held context = true) :
    ∃ owner, compensation.holder? context = some owner := by
  unfold Compensations.held at held; exact Option.isSome_iff_exists.mp held

/-- Under the coherence law, the index's least key under a context is the first run of the list view holding it: the
read `Compensations.holder?` makes is declared as `runs.find?` over the content (DC29). -/
theorem holder?_find {compensation : Compensations} (indexed : HoldersIndexed compensation) (context : ScopeOccurrenceId) :
    compensation.holder? context = compensation.runs.find? (·.running.contains context) := by
  have holds : ∀ key, key ∈ compensation.holders.getD context ∅ ↔
      ∃ run ∈ compensation.runs, run.key = key ∧ run.running.contains context = true := by
    intro key
    rw [indexed context key]
    constructor
    · rintro ⟨record, found, member⟩
      refine ⟨record.toRun key, mem_runList.mpr (by simpa using found), by simp, ?_⟩
      simpa only [toRun_eq] using Std.ExtTreeMap.mem_iff_contains.mp (Std.ExtTreeMap.mem_keys.mp member)
    · rintro ⟨run, member, rfl, any⟩
      refine ⟨run.toRecord, mem_runList.mp member, ?_⟩
      simpa only [toRecord_mk] using Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr any)
  cases found : compensation.runs.find? (·.running.contains context) with
  | none =>
    have empty : (compensation.holders.getD context ∅).minKey? = none := by
      rw [Std.ExtTreeMap.minKey?_eq_none_iff, Std.ExtTreeMap.eq_empty_iff_forall_not_mem]
      intro key inside
      obtain ⟨run, member, -, any⟩ := (holds key).mp inside
      exact absurd any (List.find?_eq_none.mp found run member)
    unfold Compensations.holder?
    rw [empty]; rfl
  | some first =>
    obtain ⟨firstAny, before, after, shape⟩ := List.find?_eq_some_iff_append.mp found
    obtain ⟨split, earlier⟩ := shape
    have firstIn : first ∈ compensation.runs := by rw [split]; simp
    have least : (compensation.holders.getD context ∅).minKey? = some first.key := by
      rw [Std.ExtTreeMap.minKey?_eq_some_iff_mem_and_forall]
      refine ⟨(holds first.key).mpr ⟨first, firstIn, rfl, firstAny⟩, fun key inside => ?_⟩
      obtain ⟨run, member, rfl, any⟩ := (holds key).mp inside
      rw [split, List.mem_append, List.mem_cons] at member
      rcases member with old | rfl | later
      · have blocked := earlier run old
        rw [any] at blocked
        simp at blocked
      · simp [Std.ReflCmp.compare_self]
      · have ordered := List.pairwise_map.mp (runList_ordered compensation.runMap)
        rw [← runs_eq, split] at ordered
        have lt := (List.pairwise_append.mp ordered).2.1 |> List.pairwise_cons.mp |>.1 run later
        simp [lt]
    unfold Compensations.holder?
    rw [least]
    simp only [Option.bind_some]
    rw [mem_runList.mp firstIn]
    have holdsFirst : first.toRecord.running.contains context = true := by simpa [toRecord_mk] using firstAny
    simp [Std.ExtTreeMap.mem_iff_contains.mpr holdsFirst]
  where
    runList_ordered (m : RunMap) : ((runList m).map (·.key)).Pairwise (fun a b => compare a b = .lt) := by
      have keys : (runList m).map (·.key) = m.toList.map (·.1) := by
        simp only [runList, List.map_map]
        exact List.map_congr_left fun entry _ => key_toRun entry.2 entry.1
      rw [keys, List.pairwise_map]
      exact Std.ExtTreeMap.ordered_keys_toList

/-- Under the coherence law, a context is held exactly when some run of the list view holds it (DC29). -/
theorem held_any {compensation : Compensations} (indexed : HoldersIndexed compensation) (context : ScopeOccurrenceId) :
    compensation.held context = compensation.runs.any (·.running.contains context) := by
  unfold Compensations.held
  rw [holder?_find indexed]
  cases found : compensation.runs.find? (·.running.contains context) with
  | none => exact (List.any_eq_false.mpr fun run member => List.find?_eq_none.mp found run member).symm
  | some run => exact (List.any_eq_true.mpr ⟨run, List.mem_of_find?_eq_some found, List.find?_some found⟩).symm

/-- Under the coherence law, the record a context restores is the one the first run holding it runs there. -/
theorem restoredIn?_eq {compensation : Compensations} (indexed : HoldersIndexed compensation) (context : ScopeOccurrenceId) :
    compensation.restoredIn? context =
      (compensation.runs.find? (·.running.contains context)).bind fun run => run.running[context]? := by
  unfold Compensations.restoredIn?
  rw [holder?_find indexed]

theorem without_nil {α : Type} (records : Records α) : records.without [] = records := by
  unfold Records.without; rfl

/-- What records added under their keys hold under a key, the records held there before or one of the added ones
does. -/
theorem adding_getElem?_cases {α β : Type} {records : Records α} {key : β → Issue} {value : β → α} {added : List β}
    {k : Issue} {found : α} (held : (records.adding key value added)[k]? = some found) :
    records[k]? = some found ∨ ∃ entry ∈ added, key entry = k ∧ value entry = found := by
  unfold Records.adding at held
  induction added generalizing records with
  | nil => exact .inl held
  | cons head rest ih =>
    rcases ih held with inserted | later
    · rw [Std.ExtTreeMap.getElem?_insert] at inserted
      split at inserted
      · cases inserted
        exact .inr ⟨head, List.mem_cons_self, Std.LawfulEqOrd.eq_of_compare ‹_›, rfl⟩
      · exact .inl inserted
    · obtain ⟨entry, inside, named⟩ := later
      exact .inr ⟨entry, List.mem_cons_of_mem _ inside, named⟩

end Kernel.Laws.State
