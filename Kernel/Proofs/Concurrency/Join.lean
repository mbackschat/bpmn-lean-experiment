module

public import Kernel.Laws.Flow
public import Kernel.Laws.Step.ScopeEntry
public import Kernel.Laws.State.Fields

/-! # Proofs: two join arrivals commute (T57, DC16)

T57's join diamond on the real `Step.microStep` and the real `Feature.Flow.join`: under `orderInvariant` two units,
each beginning a fresh occurrence of one join on its own incoming flow and running the join, only park (DC16), so
either order reaches exactly equal states, each unit's reach reports emptied once it ran, as `Step.settle` runs them
(`Laws.Step.scope_entries_commute`). Whatever the slot's offer unit then fires reads one state, so it consumes and
continues alike in either order. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- The micro-step of `unit` that moves a token on `flow` into the join `join` in `scope`: it begins a fresh occurrence
there and runs Flow's join on it, as `Step.moveToken` journals a flow token's arrival. -/
def arrival (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (join : ElementId) (scope : ScopeOccurrenceId) (flow : FlowId)
    (role : ActivationRole) (sourceType : String) (incoming : List FlowId) (ready : State → Bool)
    (flows : State → Except Failure (List FlowId)) (state : State) : Outcome :=
  microStep hooks ctx unit (.arrive flow) (some join) scope (fun t =>
    let begun := t.beginOccurrence { element := join, scope, incoming := some flow } role sourceType
    Feature.Flow.join ctx begun.2 incoming begun.1 ready flows) state

/-- The state `arrival` leaves: the begun occurrence parked on its flow, the transition journalled (`journalDraft`), the
empty batch queued (`State.queueBatch`), the issuer reset. -/
def arrived (unit : UnitKey) (join : ElementId) (scope : ScopeOccurrenceId) (flow : FlowId) (role : ActivationRole)
    (sourceType : String) (s : State) : State :=
  let begun := ({ s with issuing := unit, issueNext := 0 } : State).beginOccurrence
    { element := join, scope, incoming := some flow } role sourceType
  { (journalDraft unit (.arrive flow) (some join) scope (begun.1.park { occurrence := begun.2.id, flow })).queueBatch unit with
    issuing := .ofRoot .seed, issueNext := 0 }

/-- An arrival of a unit that has not run, on its flow's target, at a join of more than one incoming flow whose fresh
key holds no parked arrival, from a state with no running batch, nothing cancelled and no write logged, under hooks
whose notification of no writes changes nothing, commits `arrived`. -/
theorem arrival_ok {hooks : Hooks} {ctx : Ctx} (quiet : ∀ t, hooks.written ctx [] t = .ok t)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) {unit : UnitKey} {join : ElementId}
    {scope : ScopeOccurrenceId} {flow : FlowId} (role : ActivationRole) (sourceType : String) {incoming : List FlowId}
    (ready : State → Bool) (flows : State → Except Failure (List FlowId)) {s : State}
    (unbatched : Unbatched s) (clean : s.draft.cancelled = []) (unwritten : s.writes = [])
    (fresh : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed) (several : 1 < incoming.length)
    (onTarget : ctx.program.target? flow = some join)
    (unoffered : s.slots.parkedMap.contains ⟨scope, join, .fresh unit 0⟩ = false) (running : s.status = .running) :
    arrival hooks ctx unit join scope flow role sourceType incoming ready flows s =
      .ok (arrived unit join scope flow role sourceType s) := by
  obtain ⟨signals, tokens, intents⟩ := unbatched
  let begun := ({ s with issuing := unit, issueNext := 0 } : State).beginOccurrence
    { element := join, scope, incoming := some flow } role sourceType
  have ran : Feature.Flow.join ctx begun.2 incoming begun.1 ready flows = .ok (begun.1.park { occurrence := begun.2.id, flow }) := by
    simp only [begun, beginOccurrence_eq]
    exact Laws.Flow.join_parks invariant rfl several unoffered onTarget
  refine microStep_of fresh unseeded ran (absorb_quiet (by simp [begun, park_eq, beginOccurrence_eq, signals]))
    ((conclude_quiet (fun t => by simpa [begun, park_eq, beginOccurrence_eq, unwritten] using quiet t)
      (by simp [begun, park_eq, beginOccurrence_eq, clean])
      (by simp [begun, park_eq, beginOccurrence_eq, signals]) (by simp [begun, park_eq, beginOccurrence_eq, unwritten])
      (by simp [begun, park_eq, beginOccurrence_eq, running])).trans ?_)
  simp [arrived, begun, journalDraft_eq]

theorem arrived_unbatched (unit : UnitKey) (join : ElementId) (scope : ScopeOccurrenceId) (flow : FlowId)
    (role : ActivationRole) (sourceType : String) (s : State) : Unbatched (arrived unit join scope flow role sourceType s) :=
  queueBatch_unbatched _ unit

theorem arrived_cancelled (unit : UnitKey) (join : ElementId) (scope : ScopeOccurrenceId) (flow : FlowId)
    (role : ActivationRole) (sourceType : String) (s : State) :
    (arrived unit join scope flow role sourceType s).draft.cancelled = [] := by
  simp only [arrived, queueBatch_grouped_eq, journalDraft_eq]

theorem arrived_writes (unit : UnitKey) (join : ElementId) (scope : ScopeOccurrenceId) (flow : FlowId)
    (role : ActivationRole) (sourceType : String) (s : State) :
    (arrived unit join scope flow role sourceType s).writes = [] := by
  simp only [arrived, queueBatch_grouped_eq, journalDraft_eq]

theorem arrived_contains {unit other : UnitKey} (join : ElementId) (scope : ScopeOccurrenceId) (flow : FlowId)
    (role : ActivationRole) (sourceType : String) (s : State) (apart : unit ≠ other) :
    (arrived unit join scope flow role sourceType s).transitions.contains other = s.transitions.contains other := by
  simp only [arrived, queueBatch_grouped_eq, journalDraft_eq, park_eq, beginOccurrence_eq]
  rw [Std.ExtTreeMap.contains_insert]
  cases same : compare unit other
  · simp
  · exact absurd (Std.LawfulEqCmp.eq_of_compare same) apart
  · simp

/-- What `arrived` parks: its begun occurrence, on its flow. -/
theorem arrived_parked (unit : UnitKey) (join : ElementId) (scope : ScopeOccurrenceId) (flow : FlowId)
    (role : ActivationRole) (sourceType : String) (s : State) :
    (arrived unit join scope flow role sourceType s).slots.parkedMap = s.slots.parkedMap.insert ⟨scope, join, .fresh unit 0⟩ flow := by
  simp [arrived, queueBatch_grouped_eq, journalDraft_eq, park_eq, beginOccurrence_eq]

/-- Two units' parking reports commute. -/
theorem parkedReport_comm (reports : ParkedReports) {u v : UnitKey} (apart : u ≠ v) (x y : List Parked) :
    parkedReport (parkedReport reports u x) v y = parkedReport (parkedReport reports v y) u x := by
  have uv : compare u v ≠ .eq := fun same => apart (Std.LawfulEqCmp.eq_of_compare same)
  have vu : compare v u ≠ .eq := fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm
  simp only [parkedReport_def]
  by_cases hx : x.isEmpty <;> by_cases hy : y.isEmpty <;>
    simp only [hx, hy, ite_true, ite_false, Bool.false_eq_true, Std.ExtTreeMap.getD_insert, uv, vu]
  exact Keyed.insert_comm_ne _ _ _ apart

theorem several_of_mem {l : List FlowId} {a b : FlowId} (inA : a ∈ l) (inB : b ∈ l) (apart : a ≠ b) : 1 < l.length := by
  match l, inA, inB with
  | [], inA, _ => simp at inA
  | [x], inA, inB => simp only [List.mem_singleton] at inA inB; exact absurd (inA.trans inB.symm) apart
  | _ :: _ :: _, _, _ => simp

/-- No standing scope occurrence of a well-formed state names an absent occurrence as its owner (`Owned.scopeOwners`),
so beginning a fresh occurrence keeps every parent key (`parentKeyIn_insert`). -/
theorem ownerless {program : Program} {s : State} (formed : WellFormed program s) {id : OccurrenceId}
    (absent : s.occurrenceMap[id]? = none) : ∀ entry ∈ scopeList s.scopeMap, entry.occurrence ≠ some id := by
  intro entry member named
  obtain ⟨occurrence, inside, same, -⟩ := formed.owned.scopeOwners entry member id named
  have found := occurrence?_of_mem formed.distinct.occurrencesKeyed inside
  rw [same] at found
  simp [occurrence?_def, absent] at found

/-- **Two join arrivals commute (T57).** Under `orderInvariant`, two units, each moving a token on its own incoming
flow into one join in one scope occurrence, run in either order through the real micro-step and the real join, each
one's reach reports emptied once it ran (`Step.settle`), to exactly equal states: each arrival only parks (DC16), and
everything it writes is keyed by its own unit's issues. -/
theorem join_arrivals_commute {hooks : Hooks} {ctx : Ctx} (quiet : ∀ t, hooks.written ctx [] t = .ok t)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) {u v : UnitKey} (distinct : u ≠ v)
    (seedU : u ≠ .ofRoot .seed) (seedV : v ≠ .ofRoot .seed) {join : ElementId} {scope : ScopeOccurrenceId} {a b : FlowId}
    (apart : a ≠ b) (role : ActivationRole) (sourceType : String) {incoming : List FlowId} (inA : a ∈ incoming)
    (inB : b ∈ incoming) (targetA : ctx.program.target? a = some join) (targetB : ctx.program.target? b = some join)
    (ready : State → Bool) (flows : State → Except Failure (List FlowId)) {s : State} (unbatched : Unbatched s)
    (clean : s.draft = {}) (unwritten : s.writes = []) (newU : s.transitions.contains u = false)
    (newV : s.transitions.contains v = false)
    (unofferedU : s.slots.parkedMap.contains ⟨scope, join, .fresh u 0⟩ = false)
    (unofferedV : s.slots.parkedMap.contains ⟨scope, join, .fresh v 0⟩ = false)
    (freshU : s.occurrenceMap[(⟨scope, join, .fresh u 0⟩ : OccurrenceId)]? = none)
    (freshV : s.occurrenceMap[(⟨scope, join, .fresh v 0⟩ : OccurrenceId)]? = none)
    (formed : WellFormed ctx.program s) (running : s.status = .running) :
    (arrival hooks ctx u join scope a role sourceType incoming ready flows s).bind (fun t =>
        (arrival hooks ctx v join scope b role sourceType incoming ready flows { t with reporting := [] }).map
          ({ · with reporting := [] })) =
      (arrival hooks ctx v join scope b role sourceType incoming ready flows s).bind (fun t =>
        (arrival hooks ctx u join scope a role sourceType incoming ready flows { t with reporting := [] }).map
          ({ · with reporting := [] })) := by
  have ownersU := ownerless formed freshU
  have ownersV := ownerless formed freshV
  have cancelled : s.draft.cancelled = [] := by simp [clean]
  have several := several_of_mem inA inB apart
  have keys : (⟨scope, join, .fresh u 0⟩ : OccurrenceId) ≠ ⟨scope, join, .fresh v 0⟩ :=
    fun same => distinct (Issue.fresh.inj (congrArg OccurrenceId.ordinal same)).1
  have parkedV : ({ arrived u join scope a role sourceType s with reporting := [] } : State).slots.parkedMap.contains
      ⟨scope, join, .fresh v 0⟩ = false := by
    rw [arrived_parked, Std.ExtTreeMap.contains_insert]; simp [unofferedV, keys]
  have parkedU : ({ arrived v join scope b role sourceType s with reporting := [] } : State).slots.parkedMap.contains
      ⟨scope, join, .fresh u 0⟩ = false := by
    rw [arrived_parked, Std.ExtTreeMap.contains_insert]; simp [unofferedU, Ne.symm keys]
  rw [arrival_ok quiet invariant role sourceType ready flows unbatched cancelled unwritten newU seedU several targetA
      unofferedU running,
    arrival_ok quiet invariant role sourceType ready flows unbatched cancelled unwritten newV seedV several targetB
      unofferedV running]
  simp only [Except.bind]
  rw [arrival_ok (s := { arrived u join scope a role sourceType s with reporting := [] }) quiet invariant role sourceType
      ready flows (arrived_unbatched ..) (arrived_cancelled ..) (arrived_writes ..)
      ((arrived_contains join scope a role sourceType s distinct).trans newV) seedV several targetB parkedV
      (by simp [arrived, journalDraft_eq, queueBatch_grouped_eq, park_eq, beginOccurrence_eq, running]),
    arrival_ok (s := { arrived v join scope b role sourceType s with reporting := [] }) quiet invariant role sourceType
      ready flows (arrived_unbatched ..) (arrived_cancelled ..) (arrived_writes ..)
      ((arrived_contains join scope b role sourceType s (Ne.symm distinct)).trans newU) seedU several targetA parkedU
      (by simp [arrived, journalDraft_eq, queueBatch_grouped_eq, park_eq, beginOccurrence_eq, running])]
  simp only [Except.map]
  obtain ⟨signals, tokens, intents⟩ := unbatched
  have apart₁ : compare (⟨scope, join, .fresh u 0⟩ : OccurrenceId) ⟨scope, join, .fresh v 0⟩ ≠ .eq :=
    fun same => keys (Std.LawfulEqCmp.eq_of_compare same)
  have apart₂ : compare (⟨scope, join, .fresh v 0⟩ : OccurrenceId) ⟨scope, join, .fresh u 0⟩ ≠ .eq :=
    fun same => keys (Std.LawfulEqCmp.eq_of_compare same).symm
  have noneU : s.slots.parkedMap[(⟨scope, join, .fresh u 0⟩ : OccurrenceId)]? = none := by
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at unofferedU
    cases found : s.slots.parkedMap[(⟨scope, join, .fresh u 0⟩ : OccurrenceId)]? with
    | none => rfl
    | some _ => rw [found] at unofferedU; cases unofferedU
  have noneV : s.slots.parkedMap[(⟨scope, join, .fresh v 0⟩ : OccurrenceId)]? = none := by
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at unofferedV
    cases found : s.slots.parkedMap[(⟨scope, join, .fresh v 0⟩ : OccurrenceId)]? with
    | none => rfl
    | some _ => rw [found] at unofferedV; cases unofferedV
  have inst : ∀ t : State, t.scopeMap = s.scopeMap → t.instanceId = s.instanceId → t.instanceOf scope = s.instanceOf scope :=
    fun t scopes named => instanceOf_congr scopes named scope
  have issues : ∀ i j, Issue.fresh u i ≠ Issue.fresh v j := fun _ _ same => distinct (Issue.fresh.inj same).1
  congr 1
  simp only [arrived, journalDraft_eq, beginOccurrence_eq, park_eq, queueBatch_grouped_eq, clean, signals, tokens, intents,
    List.zipIdx_nil, List.foldl_nil, List.isEmpty_nil, ite_true, busyPut_def, idlePut_def, keyOf_eq,
    Std.ExtTreeMap.getElem?_insert, apart₁, apart₂, ite_false, noneU, noneV, freshU, freshV, Option.toList_none,
    List.flatMap_nil, List.filterMap_nil, List.map_nil, busyUnmark_nil, idleReport_nil, reachUnmark_nil,
    Option.elim_none, inst, key, occurrence_busy_def, parkedReach_def, ite_true, refsErase_none, parentKey_in,
    parentKeyIn_insert ownersU, parentKeyIn_insert ownersV]
  have places : Parked.placeAt 0 ⟨⟨scope, join, .fresh u 0⟩, a⟩ ≠ Parked.placeAt 0 ⟨⟨scope, join, .fresh v 0⟩, b⟩ :=
    fun same => keys (by simpa only [ofArrival_occurrence] using congrArg ParkedPlace.occurrence same)
  congr 1
  case e_occurrenceMap => exact Keyed.insert_comm_ne _ _ _ keys
  case e_refs => exact Keyed.insert_comm_ne _ _ _ fun same => issues _ _ (congrArg OccurrenceKey.activation same)
  case e_issued => exact Keyed.insert_pairs_comm _ _ _ _ _ (issues 0 0) (issues 0 _) (issues _ 0) (issues _ _)
  case e_transitions => exact Keyed.insert_comm_ne _ _ _ distinct
  case e_reachIn => exact reachMark_swap ..
  case e_slots =>
    congr 1
    · exact Keyed.insert_comm_ne _ _ _ keys
    · exact Keyed.insert_comm_ne _ _ _ places
    · exact parkedReport_comm _ distinct _ _
  case e_offerRounds =>
    exact offerCounted_comm distinct newU newV rfl rfl rfl rfl rfl (offerCounted_congr rfl rfl) rfl
      (offerCounted_congr rfl rfl)

/-- **Both orders fire alike.** After the two arrivals of `join_arrivals_commute`, in either order, the join slot's
offer reads one state: it picks the same arrival, the firing consumes the same set and continues the same occurrence,
and the closure's round (`Step.readyJoins`) holds the same joins. -/
theorem join_arrivals_fire_alike {hooks : Hooks} {ctx : Ctx} (quiet : ∀ t, hooks.written ctx [] t = .ok t)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) {u v : UnitKey} (distinct : u ≠ v)
    (seedU : u ≠ .ofRoot .seed) (seedV : v ≠ .ofRoot .seed) {join : ElementId} {scope : ScopeOccurrenceId} {a b : FlowId}
    (apart : a ≠ b) (role : ActivationRole) (sourceType : String) {incoming : List FlowId} (inA : a ∈ incoming)
    (inB : b ∈ incoming) (targetA : ctx.program.target? a = some join) (targetB : ctx.program.target? b = some join)
    (ready : State → Bool) (flows : State → Except Failure (List FlowId)) {s : State} (unbatched : Unbatched s)
    (clean : s.draft = {}) (unwritten : s.writes = []) (newU : s.transitions.contains u = false)
    (newV : s.transitions.contains v = false)
    (unofferedU : s.slots.parkedMap.contains ⟨scope, join, .fresh u 0⟩ = false)
    (unofferedV : s.slots.parkedMap.contains ⟨scope, join, .fresh v 0⟩ = false)
    (freshU : s.occurrenceMap[(⟨scope, join, .fresh u 0⟩ : OccurrenceId)]? = none)
    (freshV : s.occurrenceMap[(⟨scope, join, .fresh v 0⟩ : OccurrenceId)]? = none)
    (formed : WellFormed ctx.program s) (running : s.status = .running) :
    let ab := (arrival hooks ctx u join scope a role sourceType incoming ready flows s).bind (fun t =>
        (arrival hooks ctx v join scope b role sourceType incoming ready flows { t with reporting := [] }).map
          ({ · with reporting := [] }))
    let ba := (arrival hooks ctx v join scope b role sourceType incoming ready flows s).bind (fun t =>
        (arrival hooks ctx u join scope a role sourceType incoming ready flows { t with reporting := [] }).map
          ({ · with reporting := [] }))
    let fires (t : State) := (slotPick ctx t ⟨scope, join⟩).map fun offered =>
      (Feature.Flow.consumed ctx t incoming scope,
        Feature.Flow.continuing ctx offered.occurrence (Feature.Flow.consumed ctx t incoming scope))
    ab.map fires = ba.map fires ∧ ab.bind (readyJoins hooks ctx) = ba.bind (readyJoins hooks ctx) := by
  intro ab ba fires
  have same : ab = ba := join_arrivals_commute quiet invariant distinct seedU seedV apart role sourceType inA inB targetA
    targetB ready flows unbatched clean unwritten newU newV unofferedU unofferedV freshU freshV formed running
  exact ⟨congrArg (·.map fires) same, congrArg (·.bind (readyJoins hooks ctx)) same⟩

/-- The content form (T68): the two orders' content projections (`Laws.State.strip`) agree, read off the whole-state
equation. -/
theorem join_arrivals_commute_strip {hooks : Hooks} {ctx : Ctx} (quiet : ∀ t, hooks.written ctx [] t = .ok t)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) {u v : UnitKey} (distinct : u ≠ v)
    (seedU : u ≠ .ofRoot .seed) (seedV : v ≠ .ofRoot .seed) {join : ElementId} {scope : ScopeOccurrenceId} {a b : FlowId}
    (apart : a ≠ b) (role : ActivationRole) (sourceType : String) {incoming : List FlowId} (inA : a ∈ incoming)
    (inB : b ∈ incoming) (targetA : ctx.program.target? a = some join) (targetB : ctx.program.target? b = some join)
    (ready : State → Bool) (flows : State → Except Failure (List FlowId)) {s : State} (unbatched : Unbatched s)
    (clean : s.draft = {}) (unwritten : s.writes = []) (newU : s.transitions.contains u = false)
    (newV : s.transitions.contains v = false)
    (unofferedU : s.slots.parkedMap.contains ⟨scope, join, .fresh u 0⟩ = false)
    (unofferedV : s.slots.parkedMap.contains ⟨scope, join, .fresh v 0⟩ = false)
    (freshU : s.occurrenceMap[(⟨scope, join, .fresh u 0⟩ : OccurrenceId)]? = none)
    (freshV : s.occurrenceMap[(⟨scope, join, .fresh v 0⟩ : OccurrenceId)]? = none)
    (formed : WellFormed ctx.program s) (running : s.status = .running) :
    ((arrival hooks ctx u join scope a role sourceType incoming ready flows s).bind (fun t =>
        (arrival hooks ctx v join scope b role sourceType incoming ready flows { t with reporting := [] }).map
          ({ · with reporting := [] }))).map strip =
      ((arrival hooks ctx v join scope b role sourceType incoming ready flows s).bind (fun t =>
        (arrival hooks ctx u join scope a role sourceType incoming ready flows { t with reporting := [] }).map
          ({ · with reporting := [] }))).map strip := by
  rw [join_arrivals_commute quiet invariant distinct seedU seedV apart role sourceType inA inB targetA targetB ready flows
    unbatched clean unwritten newU newV unofferedU unofferedV freshU freshV formed running]

end Kernel.Proofs.Concurrency
