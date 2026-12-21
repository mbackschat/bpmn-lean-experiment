module

public import Kernel.Laws.Step.ScopeEntry
public import Kernel.Laws.State.Fields

/-! # Proofs: a token unit and a signal unit commute (T56)

T56's closure diamond on the real `Step.microStep`: one unit moves a token into a waiting Activity (a fresh
`State.beginOccurrence`, then `State.openItem`), another writes a variable, queues two signals and emits a token
(`State.setVariable`, `State.signal`, `State.emit`). Run in either order, each unit's reach reports emptied once it ran,
as `Step.settle` runs them (`Laws.Step.scope_entries_commute`), they reach exactly equal states under any branch
schedule: every identity the token unit issues is its own (DC12), the signal unit's batch is queued under its own keys
(DC4), and its signals take no group root (DC30). The units are taken as run, not popped from the queues: what the
closure takes off before a micro-step (`Laws.Step.ClosureStep`) is outside this law. Nothing executable imports this
module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-! ## The token unit -/

/-- The micro-step of `unit` that moves a token on `flow` into a waiting Activity: it begins a fresh occurrence of the
request's element and opens its item (`State.openItem`, what `Feature.Work.openWork` opens for an Activity with no
boundary). -/
def tokenStep (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (flow : FlowId) (request : BeginRequest) (role : ActivationRole)
    (sourceType : String) (kind : OpenKind) (state : State) : Outcome :=
  microStep hooks ctx unit (.arrive flow) (some request.element) request.scope (fun t =>
    let begun := t.beginOccurrence request role sourceType
    .ok (begun.1.openItem kind begun.2)) state

/-- The state `tokenStep` leaves: the begun occurrence and its open item, the transition journalled (`journalDraft`),
the empty batch queued (`State.queueBatch`), the issuer reset. -/
def tokenRan (unit : UnitKey) (flow : FlowId) (request : BeginRequest) (role : ActivationRole) (sourceType : String)
    (kind : OpenKind) (s : State) : State :=
  let begun := ({ s with issuing := unit, issueNext := 0 } : State).beginOccurrence request role sourceType
  { (journalDraft unit (.arrive flow) (some request.element) request.scope (begun.1.openItem kind begun.2)).queueBatch unit with
    issuing := .ofRoot .seed, issueNext := 0 }

/-- A fresh token unit that has not run, from a state with no running batch and nothing cancelled, under hooks whose
write notification changes nothing, commits `tokenRan`. -/
theorem tokenStep_ok {hooks : Hooks} {ctx : Ctx} (quiet : ∀ writes t, hooks.written ctx writes t = .ok t) {unit : UnitKey}
    (flow : FlowId) {request : BeginRequest} (unreserved : request.reserved = none) (role : ActivationRole)
    (sourceType : String) (kind : OpenKind) {s : State} (unbatched : Unbatched s) (clean : s.draft.cancelled = [])
    (unwritten : s.writes = []) (fresh : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (running : s.status = .running) :
    tokenStep hooks ctx unit flow request role sourceType kind s = .ok (tokenRan unit flow request role sourceType kind s) := by
  obtain ⟨signals, tokens, intents⟩ := unbatched
  refine microStep_of fresh unseeded rfl
    (absorb_quiet (by simp [beginOccurrence_eq unreserved, openItem_eq, putItem_eq, signals]))
    ((conclude_quiet (quiet _) (by simp [beginOccurrence_eq unreserved, openItem_eq, putItem_eq, clean])
      (by simp [beginOccurrence_eq unreserved, openItem_eq, putItem_eq, signals])
      (by simp [beginOccurrence_eq unreserved, openItem_eq, putItem_eq, unwritten])
      (by simp [beginOccurrence_eq unreserved, openItem_eq, putItem_eq, running])).trans ?_)
  simp [tokenRan, journalDraft_eq]

/-! ## The signal unit -/

/-- The micro-step of `unit` that writes a variable (`State.setVariable`, the only write `Feature.Data`'s
`writeOutputs` applies), queues two signals (`State.signal`) and emits a token on `flow` (`State.emit`, as
`Feature.Flow` leaves an occurrence). -/
def signalStep (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (target : ScopeOccurrenceId) (name : String) (value : Value)
    (x y : Signal) (flow : FlowId) (scope : ScopeOccurrenceId) (state : State) : Outcome :=
  microStep hooks ctx unit (.signal "write") none State.root
    (fun t => .ok ((((t.setVariable target name value).signal x).signal y).emit [flow] scope none)) state

/-- The state `signalStep` leaves: the write, the transition journalled, the two signals and the token queued under
`unit` (`State.queueBatch`), the issuer reset. -/
def signalRan (unit : UnitKey) (target : ScopeOccurrenceId) (name : String) (value : Value) (x y : Signal) (flow : FlowId)
    (scope : ScopeOccurrenceId) (s : State) : State :=
  { (journalDraft unit (.signal "write") none State.root
      (((((({ s with issuing := unit, issueNext := 0 } : State).setVariable target name value).signal x).signal y).emit
        [flow] scope none))).queueBatch unit with issuing := .ofRoot .seed, issueNext := 0 }

/-- A signal unit that has not run, whose signals take no group root, from a state with no running batch and nothing
cancelled, under hooks whose write notification changes nothing, commits `signalRan`: two signals leave nothing to
absorb (`absorb_unsole`). -/
theorem signalStep_ok {hooks : Hooks} {ctx : Ctx} (quiet : ∀ writes t, hooks.written ctx writes t = .ok t) {unit : UnitKey}
    (target : ScopeOccurrenceId) (name : String) (value : Value) {x y : Signal}
    (ungroupedX : ∀ t, groupKey? ctx t (signalWork hooks ctx x) = .ok none)
    (ungroupedY : ∀ t, groupKey? ctx t (signalWork hooks ctx y) = .ok none)
    (ordered : ∀ t, writeAheadOfEnd t [signalWork hooks ctx x, signalWork hooks ctx y] = false) (flow : FlowId) (scope : ScopeOccurrenceId)
    {s : State} (unbatched : Unbatched s) (clean : s.draft.cancelled = []) (unheld : s.slots.heldMap = ∅)
    (fresh : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed) (running : s.status = .running) :
    signalStep hooks ctx unit target name value x y flow scope s = .ok (signalRan unit target name value x y flow scope s) := by
  obtain ⟨signals, tokens, intents⟩ := unbatched
  refine microStep_of fresh unseeded rfl
    (absorb_unsole (by simp [setVariable_eq, signal_eq, emit_eq, signals]))
    ((conclude_ungrouped quiet (by simp [setVariable_eq, signal_eq, emit_eq, clean])
      (by simp [setVariable_eq, signal_eq, emit_eq, running])
      (by simpa [setVariable_eq, signal_eq, emit_eq, signals] using ordered _)
      (by rw [queueReleases_eq, releases_unheld (by simp [journalDraft_eq, setVariable_eq, signal_eq, emit_eq, unheld])]
          simp)
      (by
        intro signal member
        simp only [emit_eq, signal_eq, setVariable_eq, signals, List.nil_append, List.cons_append, List.mem_cons,
          List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact ungroupedX _
        · exact ungroupedY _)).trans ?_)
  rfl

theorem tokenRan_unbatched (unit : UnitKey) (flow : FlowId) (request : BeginRequest) (role : ActivationRole)
    (sourceType : String) (kind : OpenKind) (s : State) : Unbatched (tokenRan unit flow request role sourceType kind s) :=
  queueBatch_unbatched _ unit

theorem tokenRan_cancelled (unit : UnitKey) (flow : FlowId) (request : BeginRequest) (role : ActivationRole)
    (sourceType : String) (kind : OpenKind) (s : State) :
    (tokenRan unit flow request role sourceType kind s).draft.cancelled = [] := by
  simp only [tokenRan, queueBatch_grouped_eq, journalDraft_eq]

theorem tokenRan_contains {unit other : UnitKey} (flow : FlowId) {request : BeginRequest} (unreserved : request.reserved = none)
    (role : ActivationRole) (sourceType : String) (kind : OpenKind) (s : State) (apart : unit ≠ other) :
    (tokenRan unit flow request role sourceType kind s).transitions.contains other = s.transitions.contains other := by
  simp only [tokenRan, queueBatch_grouped_eq, journalDraft_eq, openItem_eq, putItem_eq, beginOccurrence_eq unreserved]
  rw [Std.ExtTreeMap.contains_insert]
  cases same : compare unit other
  · simp
  · exact absurd (Std.LawfulEqCmp.eq_of_compare same) apart
  · simp

theorem signalRan_unbatched (unit : UnitKey) (target : ScopeOccurrenceId) (name : String) (value : Value) (x y : Signal)
    (flow : FlowId) (scope : ScopeOccurrenceId) (s : State) : Unbatched (signalRan unit target name value x y flow scope s) :=
  queueBatch_unbatched _ unit

theorem signalRan_cancelled (unit : UnitKey) (target : ScopeOccurrenceId) (name : String) (value : Value) (x y : Signal)
    (flow : FlowId) (scope : ScopeOccurrenceId) (s : State) :
    (signalRan unit target name value x y flow scope s).draft.cancelled = [] := by
  simp only [signalRan, queueBatch_grouped_eq, journalDraft_eq]

theorem signalRan_contains {unit other : UnitKey} (target : ScopeOccurrenceId) (name : String) (value : Value)
    (x y : Signal) (flow : FlowId) (scope : ScopeOccurrenceId) (s : State) (apart : unit ≠ other) :
    (signalRan unit target name value x y flow scope s).transitions.contains other = s.transitions.contains other := by
  simp only [signalRan, queueBatch_grouped_eq, journalDraft_eq, emit_eq, signal_eq, setVariable_eq]
  rw [Std.ExtTreeMap.contains_insert]
  cases same : compare unit other
  · simp
  · exact absurd (Std.LawfulEqCmp.eq_of_compare same) apart
  · simp

/-- **A token unit and a signal unit commute (T56).** Under any branch schedule, two distinct units, neither the seed,
one moving a token into a waiting Activity and the other writing, signalling twice and emitting, run in either order
through the real micro-step, each one's reach reports emptied once it ran (`Step.settle`), to exactly equal states.
Premises beyond a state between micro-steps: the token unit's occurrence and item keys are fresh, the signal unit's
token key is not yet queued, and its signals take no group root and queue no change ahead of what they end
(`Step.writeAheadOfEnd`). -/
theorem closure_units_commute {hooks : Hooks} {ctx : Ctx} (quiet : ∀ writes t, hooks.written ctx writes t = .ok t)
    {u v : UnitKey} (distinct : u ≠ v) (seedU : u ≠ .ofRoot .seed) (seedV : v ≠ .ofRoot .seed) (flow : FlowId)
    {request : BeginRequest} (unreserved : request.reserved = none) (role : ActivationRole) (sourceType : String)
    (kind : OpenKind) (target : ScopeOccurrenceId) (name : String) (value : Value) {x y : Signal}
    (ungroupedX : ∀ t, groupKey? ctx t (signalWork hooks ctx x) = .ok none)
    (ungroupedY : ∀ t, groupKey? ctx t (signalWork hooks ctx y) = .ok none)
    (ordered : ∀ t, writeAheadOfEnd t [signalWork hooks ctx x, signalWork hooks ctx y] = false) (flow' : FlowId) (scope : ScopeOccurrenceId)
    {s : State} (unbatched : Unbatched s) (clean : s.draft = {}) (unwritten : s.writes = [])
    (unheld : s.slots.heldMap = ∅) (newU : s.transitions.contains u = false)
    (newV : s.transitions.contains v = false)
    (freshOccurrence : s.occurrenceMap[(⟨request.scope, request.element, .fresh u 0⟩ : OccurrenceId)]? = none)
    (freshItem : s.openItems[(⟨⟨request.scope, request.element, .fresh u 0⟩, .wait, .fresh u 3⟩ : ItemKey)]? = none)
    (unqueued : s.queuedTokens[v.tokenUnit 0]? = none) (running : s.status = .running) :
    (tokenStep hooks ctx u flow request role sourceType kind s).bind (fun t =>
        (signalStep hooks ctx v target name value x y flow' scope { t with reporting := [] }).map
          ({ · with reporting := [] })) =
      (signalStep hooks ctx v target name value x y flow' scope s).bind (fun t =>
        (tokenStep hooks ctx u flow request role sourceType kind { t with reporting := [] }).map
          ({ · with reporting := [] })) := by
  have cancelled : s.draft.cancelled = [] := by simp [clean]
  rw [tokenStep_ok quiet flow unreserved role sourceType kind unbatched cancelled unwritten newU seedU running,
    signalStep_ok quiet target name value ungroupedX ungroupedY ordered flow' scope unbatched cancelled unheld newV seedV running]
  simp only [Except.bind]
  rw [signalStep_ok (s := { tokenRan u flow request role sourceType kind s with reporting := [] }) quiet target name value
      ungroupedX ungroupedY ordered flow' scope (tokenRan_unbatched ..) (tokenRan_cancelled ..)
      (by simp [tokenRan, journalDraft_eq, beginOccurrence_eq unreserved, openItem_eq, putItem_eq, queueBatch_grouped_eq,
        unheld])
      ((tokenRan_contains flow unreserved role sourceType kind s distinct).trans newV) seedV
      (by simp [tokenRan, journalDraft_eq, beginOccurrence_eq unreserved, openItem_eq, putItem_eq, queueBatch_grouped_eq,
        running]),
    tokenStep_ok (s := { signalRan v target name value x y flow' scope s with reporting := [] }) quiet flow unreserved role
      sourceType kind (signalRan_unbatched ..) (signalRan_cancelled ..)
      (by simp [signalRan, journalDraft_eq, queueBatch_grouped_eq])
      ((signalRan_contains target name value x y flow' scope s (Ne.symm distinct)).trans newU) seedU
      (by simp [signalRan, journalDraft_eq, queueBatch_grouped_eq, setVariable_eq, signal_eq, emit_eq, running])]
  simp only [Except.map]
  obtain ⟨signals, tokens, intents⟩ := unbatched
  have inst : ∀ t : State, t.scopeMap = s.scopeMap → t.instanceId = s.instanceId →
      t.instanceOf request.scope = s.instanceOf request.scope :=
    fun t scopes named => instanceOf_congr scopes named request.scope
  have suspended : ∀ t : State, t.scopeMap = s.scopeMap → t.slots.instances = s.slots.instances →
      t.definitionSuspended = s.definitionSuspended :=
    fun t scopes instances => definitionSuspended_congr scopes instances
  congr 1
  simp only [tokenRan, signalRan, journalDraft_eq, beginOccurrence_eq unreserved, openItem_eq, putItem_eq, emit_eq,
    signal_eq, setVariable_eq, queueBatch_grouped_eq, clean, signals, tokens, intents, List.nil_append, List.cons_append,
    List.zipIdx_nil, List.foldl_nil, List.isEmpty_nil, ite_true, busyPut_def, idlePut_def, keyOf_eq,
    freshOccurrence, freshItem, Option.toList_none,
    List.flatMap_nil, List.filterMap_nil, List.map_nil, busyUnmark_nil, idleReport_nil, reachUnmark_nil,
    inst, suspended, key, occurrence_busy_def, refsErase_none, parentKey_in]
  congr 1
  case e_transitions => exact Keyed.insert_comm_ne _ _ _ distinct
  case e_offerRounds =>
    exact offerCounted_comm distinct newU newV rfl rfl rfl rfl rfl (offerCounted_congr rfl rfl) rfl
      (offerCounted_congr rfl rfl)
  case e_busyCount =>
    simp only [List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil,
      unqueued, Option.map_none, busyUnmark_nil]
    rw [busyMark_swap (busyMark s.busyCount [request.scope]), busyMark_swap s.busyCount [request.scope]]
  case e_reachIn =>
    simp only [List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      unqueued, Option.toList_none, List.append_nil, reachUnmark_nil]
    exact reachMark_swap ..

/-- The content form (T68): the two orders' content projections (`Laws.State.strip`) agree, read off the whole-state
equation. -/
theorem closure_units_commute_strip {hooks : Hooks} {ctx : Ctx} (quiet : ∀ writes t, hooks.written ctx writes t = .ok t)
    {u v : UnitKey} (distinct : u ≠ v) (seedU : u ≠ .ofRoot .seed) (seedV : v ≠ .ofRoot .seed) (flow : FlowId)
    {request : BeginRequest} (unreserved : request.reserved = none) (role : ActivationRole) (sourceType : String)
    (kind : OpenKind) (target : ScopeOccurrenceId) (name : String) (value : Value) {x y : Signal}
    (ungroupedX : ∀ t, groupKey? ctx t (signalWork hooks ctx x) = .ok none)
    (ungroupedY : ∀ t, groupKey? ctx t (signalWork hooks ctx y) = .ok none)
    (ordered : ∀ t, writeAheadOfEnd t [signalWork hooks ctx x, signalWork hooks ctx y] = false) (flow' : FlowId) (scope : ScopeOccurrenceId)
    {s : State} (unbatched : Unbatched s) (clean : s.draft = {}) (unwritten : s.writes = [])
    (unheld : s.slots.heldMap = ∅) (newU : s.transitions.contains u = false)
    (newV : s.transitions.contains v = false)
    (freshOccurrence : s.occurrenceMap[(⟨request.scope, request.element, .fresh u 0⟩ : OccurrenceId)]? = none)
    (freshItem : s.openItems[(⟨⟨request.scope, request.element, .fresh u 0⟩, .wait, .fresh u 3⟩ : ItemKey)]? = none)
    (unqueued : s.queuedTokens[v.tokenUnit 0]? = none) (running : s.status = .running) :
    ((tokenStep hooks ctx u flow request role sourceType kind s).bind (fun t =>
        (signalStep hooks ctx v target name value x y flow' scope { t with reporting := [] }).map
          ({ · with reporting := [] }))).map strip =
      ((signalStep hooks ctx v target name value x y flow' scope s).bind (fun t =>
        (tokenStep hooks ctx u flow request role sourceType kind { t with reporting := [] }).map
          ({ · with reporting := [] }))).map strip := by
  rw [closure_units_commute quiet distinct seedU seedV flow unreserved role sourceType kind target name value ungroupedX
    ungroupedY ordered flow' scope unbatched clean unwritten unheld newU newV freshOccurrence freshItem unqueued running]

end Kernel.Proofs.Concurrency
