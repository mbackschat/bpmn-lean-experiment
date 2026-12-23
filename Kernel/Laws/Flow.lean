module

public import Kernel.Hooks
public import Kernel.Feature.Flow
public import Kernel.Laws.State
public import Kernel.Laws.Flow.Rules
public import Kernel.Laws.Flow.Sources
public import Kernel.Laws.Flow.Reach
public import Kernel.Laws.State.Reached
import Kernel.Laws.Except
import Kernel.Laws.Hooks
import Kernel.Laws.State.Chain
import Kernel.Laws.State.Summarized
import Kernel.Laws.State.ParkedIndex
import all Kernel.Feature.Flow

/-! # Laws of flow: Flow's hooks against the rules

What `Kernel.Feature.Flow`'s hooks do, stated by the rules of `Kernel.Laws.Flow.Rules` (which flows a split takes,
when a join may fire, what a firing consumes, the reach as a path relation) and Flow's share of the state invariant;
`Kernel.Laws.Flow.Reach`, which it re-exports, holds the reach search's own laws. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Flow

open Kernel

/-! ## Flow's hooks against the laws

What `Kernel.Feature.Flow`'s hooks do, stated by the rules, for `Kernel.Proofs` to compose with `Step`. -/

/-- Whether a candidate's condition holds in `context`: its Sequence Flow is unconditioned, or its condition evaluates
to `true`. A missing flow, a failing or a non-Boolean evaluation holds for no candidate, since it rolls the command back
before any flow is taken. -/
def candidateHolds (ctx : Ctx) (context : EvalContext) (candidate : FlowId) : Bool :=
  match ctx.program.flow? candidate with
  | none => false
  | some flow =>
    match flow.condition with
    | none => true
    | some condition =>
      match ctx.evaluate context condition with
      | .value result =>
        match result with
        | .bool value => value
        | .null _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
        | .opaque _ => false
      | _ => false

/-- A condition `Kernel.Feature.Flow` reads without failing has the value `candidateHolds` gives it. -/
private theorem condition_holds {ctx : Ctx} {context : EvalContext} {candidate : FlowId} {value : Bool}
    (ran : Feature.Flow.condition ctx context candidate = .ok value) : candidateHolds ctx context candidate = value := by
  unfold Feature.Flow.condition at ran
  unfold candidateHolds
  split at ran
  · simp at ran
  · rename_i flow found
    simp only [found]
    split at ran
    · rename_i none_
      simp only [none_]
      simpa using ran
    · rename_i condition some_
      simp only [some_]
      split at ran
      · rename_i result evaluated
        simp only [evaluated]
        cases result <;> simp_all
      all_goals (rename_i evaluated; simp_all)

private theorem firstTrue_spec {ctx : Ctx} {context : EvalContext} :
    ∀ {candidates : List FlowId} {chosen : Option FlowId},
      Feature.Flow.firstTrue ctx context candidates = .ok chosen →
      (∀ flow, chosen = some flow → ∃ earlier later, candidates = earlier ++ flow :: later ∧
        (∀ other ∈ earlier, candidateHolds ctx context other = false) ∧ candidateHolds ctx context flow = true) ∧
      (chosen = none → ∀ other ∈ candidates, candidateHolds ctx context other = false)
  | [], chosen, ran => by
    simp only [Feature.Flow.firstTrue] at ran
    cases ran
    exact ⟨fun _ found => by simp at found, fun _ _ member => by simp at member⟩
  | candidate :: rest, chosen, ran => by
    simp only [Feature.Flow.firstTrue] at ran
    cases holds : Feature.Flow.condition ctx context candidate with
    | error failure => simp [holds, bind, Except.bind] at ran
    | ok value =>
      simp only [holds, bind, Except.bind] at ran
      cases value with
      | true =>
        simp only [ite_true] at ran
        cases ran
        refine ⟨fun flow found => ?_, fun absent => by simp at absent⟩
        cases found
        exact ⟨[], rest, by simp, by simp, condition_holds holds⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at ran
        have false_ : candidateHolds ctx context candidate = false := condition_holds holds
        obtain ⟨found, absent⟩ := firstTrue_spec ran
        refine ⟨fun flow chosen_ => ?_, fun none_ other member => ?_⟩
        · obtain ⟨earlier, later, split_, ⟨before, here⟩⟩ := found flow chosen_
          refine ⟨candidate :: earlier, later, by simp [split_], ?_, here⟩
          intro other member
          rcases List.mem_cons.mp member with same | inner
          · subst same; exact false_
          · exact before other inner
        · rcases List.mem_cons.mp member with same | inner
          · subst same; exact false_
          · exact absent none_ other inner

/-- An Exclusive Gateway asks its begin to open nothing. -/
theorem opensArms_exclusive {ctx : Ctx} {header : Header} {payload : GatewayPayload} {occurrence : Occurrence}
    {candidates : List FlowId} {default : Option FlowId} (kind : payload.kind = .exclusive candidates default) :
    Feature.Flow.opensArms ctx header payload occurrence = false := by
  simp only [Feature.Flow.opensArms, Feature.Flow.gatewayRun, kind, Option.isNone_some]

/-- `Hooks.arriveGateway` of Flow on an Exclusive Gateway enqueues the completion of the gateway's occurrence on the
flows `ExclusiveTakes` allows, its conditions read in the state it arrived in; the conditions evaluated are exactly
those up to the first true one. -/
theorem arriveGateway_exclusive {ctx : Ctx} {header : Header} {payload : GatewayPayload} {occurrence : Occurrence}
    {state after : State} {candidates : List FlowId} {default : Option FlowId}
    (kind : payload.kind = .exclusive candidates default)
    (ran : Feature.Flow.arriveGateway ctx header payload occurrence state = .ok after) :
    ∃ taken evaluated, after = state.signal (.complete occurrence.id (.flows taken) (.values []) .outward) ∧
      ExclusiveTakes candidates default (candidateHolds ctx (state.evalContext ctx.program occurrence.scope)) evaluated
        (some taken) := by
  simp only [Feature.Flow.arriveGateway, Feature.Flow.gatewayRun, kind, Option.getD_some] at ran
  simp only [Feature.Flow.exclusive] at ran
  cases first : Feature.Flow.firstTrue ctx (state.evalContext ctx.program occurrence.scope) candidates with
  | error failure => simp [first, bind, Except.bind] at ran
  | ok chosen =>
    simp only [first, bind, Except.bind] at ran
    obtain ⟨found, absent⟩ := firstTrue_spec first
    cases chosen with
    | some flow =>
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, Except.ok.injEq] at ran
      subst ran
      obtain ⟨earlier, later, split_, ⟨before, here⟩⟩ := found flow (by simp)
      exact ⟨[flow], earlier ++ [flow], by simp [Feature.Flow.signalComplete],
        .inl ⟨earlier, flow, later, split_, before, here, by simp, by simp⟩⟩
    | none =>
      cases default with
      | none => simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at ran
      | some fallback =>
        simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, Except.ok.injEq] at ran
        subst ran
        exact ⟨[fallback], candidates, by simp [Feature.Flow.signalComplete],
          .inr ⟨absent (by simp), by simp, fallback, by simp, by simp⟩⟩

/-! ## The state invariant under Flow's hooks

Flow's share of the proof wave's state-invariant lane (P2), stated over `FlowOps`, generic in `inv`, so the proof reads
of `Laws.State` only that queuing a signal moves nothing but the queue; `Kernel.Proofs.Step` fills `FlowOps` for
`Laws.State.WellFormed`. `Hooks.outflow` queues flow tokens in the completing occurrence's scope occurrence, and a Link
queues its own begun occurrence's completion. -/

/-- What an outflow needs of the state operations it applies, for an invariant `inv` over `program`, with the flows
an outflow queues read off states that kept `src`, which the completion the outflow continues ran on kept (`inv` by
default; `Laws.Step.complete_ends` reads them under a weaker one). -/
structure OutflowOps (program : Program) (inv : State → Prop) (src : State → Prop := inv) : Prop where
  /-- Flow tokens queued in the scope occurrence, which stands, of an occurrence that continues by its flows and that
  they continue from (`LeavesFrom`). -/
  emit : ∀ state occurrence flows source, inv state → (∃ entry ∈ state.scopes, entry.id = occurrence.scope) →
    occurrence.continuation = .flow → LeavesFrom src program state occurrence (.flows flows) →
    inv (state.emit flows occurrence.scope source)
  /-- The completion of a begun occurrence that stands, by flows offered where it lies. -/
  complete : ∀ state occurrence leave writes rule, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → LeaveOffered inv program state occurrence.id leave →
    inv (state.signal (.complete occurrence.id leave writes rule))
  /-- An `after` job, placed as `FlowOps.openBefore` places its own, whose anchor persists `source`, one the commit numbers (`State.sourceTabled`,
  R-18's A1); the flow it names is one `Feature.Subscriptions.fireJob` checks (D3). -/
  openAfter : ∀ state element scope flow source dueMs priority, inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
    (∃ child ∈ state.childrenOf program scope, ∃ host, program.element? child.header.id = some host ∧
      host.declares element = true) →
    source.all state.sourceTabled = true →
    inv (state.openSubscription (.job { phase := .after flow, dueMs, priority }) element scope .job source).1
  /-- A `finish` job, placed as `openAfter` is, of an element or boundary that no flow leaves. -/
  openFinish : ∀ state element scope dueMs priority, inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
    (∃ child ∈ state.childrenOf program scope, ∃ host, program.element? child.header.id = some host ∧
      host.declares element = true) →
    (program.outgoing? element).any (·.isEmpty) = true →
    inv (state.openSubscription (.job { phase := .finish, dueMs, priority }) element scope .job).1

/-- What Flow's hooks need: an outflow's operations, and the job an arrival stands. An outflow opens no `before` job, so
an invariant that restricts which elements may hold one fills `OutflowOps` and proves `standBefore_opens`' premise. -/
structure FlowOps (program : Program) (inv : State → Prop) (src : State → Prop := inv) : Prop extends OutflowOps program inv src where
  /-- An asynchronous continuation's `before` job opened in a scope occurrence that stands, for an element the scope
  occurrence declares or a boundary of one (`Element.declares`, of the element found under the child's identity), on
  its job counter (`Feature.Flow.openJob`), where its flow, if any, ends. One field per phase, each over that
  phase's payload (opener reshape P, owner 2026-12-11), so its filler proves that phase's arm of `JobPhase.Stands` alone.
  Each holds of any `priority`, which the job's creation evaluates (`Hooks.jobPriority`, R-43). -/
  openBefore : ∀ state element scope incoming dueMs priority, inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
    (∃ child ∈ state.childrenOf program scope, ∃ host, program.element? child.header.id = some host ∧
      host.declares element = true) →
    (∀ flow, incoming = some flow → program.target? flow = some element) →
    inv (state.openSubscription (.job { phase := .before incoming, dueMs, priority }) element scope .job).1

private theorem holding_mem {ctx : Ctx} {context : EvalContext} :
    ∀ (candidates found : List FlowId), Feature.Flow.holding ctx context candidates = .ok found →
      ∀ chosen ∈ found, chosen ∈ candidates
  | [], found, ran => by
    simp only [Feature.Flow.holding, Except.ok.injEq] at ran
    subst ran
    exact fun _ member => nomatch member
  | candidate :: rest, found, ran => by
    simp only [Feature.Flow.holding, bind, Except.bind] at ran
    cases holds : Feature.Flow.condition ctx context candidate with
    | error failure => simp [holds] at ran
    | ok held =>
    cases inner : Feature.Flow.holding ctx context rest with
    | error failure => simp [holds, inner] at ran
    | ok others =>
    simp only [holds, inner, Except.ok.injEq] at ran
    subst ran
    intro chosen member
    cases held <;> simp only [Bool.false_eq_true, ite_true, ite_false] at member
    · exact List.mem_cons_of_mem _ (holding_mem rest others inner chosen member)
    · rcases List.mem_cons.mp member with same | later
      · exact same ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (holding_mem rest others inner chosen later)

/-- The flows an inclusive choice takes are among its candidates, its default and its outgoing flows. -/
theorem inclusiveChoice_mem {ctx : Ctx} {context : EvalContext} {candidates : List FlowId} {default : Option FlowId}
    {outgoing : List FlowId} {noFlow : String} {flows : List FlowId}
    (chosen : Feature.Flow.inclusiveChoice ctx context candidates default outgoing noFlow = .ok flows) :
    ∀ flow ∈ flows, flow ∈ candidates ∨ default = some flow ∨ flow ∈ outgoing := by
  unfold Feature.Flow.inclusiveChoice at chosen
  by_cases empty : candidates.isEmpty = true
  · simp only [empty, ite_true, pure, Except.pure, Except.ok.injEq] at chosen
    subst chosen
    exact fun _ member => .inr (.inr member)
  simp only [empty, Bool.false_eq_true, ite_false, bind, Except.bind] at chosen
  split at chosen
  · cases chosen
  rename_i taken filtered
  have among : ∀ flow ∈ taken, flow ∈ candidates := holding_mem candidates taken filtered
  split at chosen
  · cases chosen
    exact fun _ member => .inr (.inl (by simpa [eq_comm] using member))
  · cases chosen
  · cases chosen
    exact fun flow member => .inl (among flow member)

/-- The flows an element's own selection takes are among its outgoing flows and its default. -/
theorem ownFlows_lists {ctx : Ctx} {element : Element} {context : EvalContext} {flows : List FlowId}
    (chosen : Feature.Flow.ownFlows ctx element context = .ok flows) :
    ∀ flow ∈ flows, flow ∈ element.outgoing ∨ element.envelope?.bind (·.defaultFlow) = some flow := by
  intro flow member
  rcases inclusiveChoice_mem chosen flow member with candidate | fallback | listed
  · exact .inl (List.mem_filter.mp candidate).1
  · exact .inr fallback
  · exact .inl listed

theorem mem_taking {α : Type} {last : Bool} {items : List α} {item : α} :
    item ∈ Feature.Flow.taking last items ↔ item ∈ items := by
  unfold Feature.Flow.taking
  split <;> simp

theorem mem_queued {ctx : Ctx} {last : Bool} {flows : List FlowId} {flow : FlowId} :
    flow ∈ Feature.Flow.queued ctx last flows ↔ flow ∈ flows := by
  unfold Feature.Flow.queued
  split
  · exact Iff.rfl
  · exact mem_taking

/-- Opening a job keeps the scope occurrences and the instance entries. -/
theorem openSubscription_scopes (state : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) (released : Option FlowSource := none) :
    (state.openSubscription kind element scope site released).1.scopes = state.scopes ∧
      (state.openSubscription kind element scope site released).1.slots.instances = state.slots.instances := by
  have reserves := Laws.State.reserve_reserves state element scope site.role .flow released
  rw [Laws.State.openSubscription_eq state kind element scope site released, Laws.State.putItem_eq]
  exact ⟨reserves.scopes, by rw [reserves.slots]⟩

/-- A job that releases no flow persists no source. -/
theorem jobSource_unflowed {source : Option FlowSource} {phase : JobPhase} (unflowed : phase.view.flow = none) :
    Feature.Flow.jobSource source phase = none := by
  unfold Feature.Flow.jobSource; rw [unflowed]; rfl

/-- Opening jobs one after another in a scope occurrence that stands keeps `inv`, the scope occurrences and the
instance entries, when each job's phase field keeps it (`opens`) for a source the commit numbers. -/
private theorem openJobs_keeps {inv src : State → Prop} {ctx : Ctx} (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    ∀ (jobs : List (ElementId × JobPhase)), (∀ job ∈ jobs, ∀ state dueMs priority, inv state →
      (∃ entry ∈ state.scopes, entry.id = scope) →
      (∃ child ∈ state.childrenOf ctx.program scope, ∃ host, ctx.program.element? child.header.id = some host ∧
        host.declares job.1 = true) →
      (Feature.Flow.jobSource source job.2).all state.sourceTabled = true →
      inv (state.openSubscription (.job { phase := job.2, dueMs, priority }) job.1 scope .job (Feature.Flow.jobSource source job.2)).1) →
      ∀ (state after : State), inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
      jobs.foldlM (Feature.Flow.openJob ctx scope source) state = .ok after →
      inv after ∧ after.scopes = state.scopes ∧ after.slots.instances = state.slots.instances
  | [], _, _, _, holds, _, ran => by cases ran; exact ⟨holds, rfl, rfl⟩
  | job :: rest, opens, state, after, holds, stands, ran => by
    simp only [List.foldlM_cons, bind, Except.bind] at ran
    split at ran
    · cases ran
    rename_i opened next
    unfold Feature.Flow.openJob at next
    split at next
    · rename_i checked
      simp only [bind, Except.bind] at next
      split at next
      · cases next
      rename_i numbered
      split at next
      · cases next
      rename_i priority _
      cases next
      have numbered : (Feature.Flow.jobSource source job.2).all state.sourceTabled = true := by
        simpa only [Bool.not_eq_true', Bool.not_eq_false] using numbered
      obtain ⟨child, member, named⟩ := List.any_eq_true.mp checked
      obtain ⟨host, found, named⟩ := (Option.any_eq_true _ _).mp named
      have kept := openSubscription_scopes state (.job { phase := job.2, dueMs := state.logicalTimeMs, priority }) job.1 scope .job
        (Feature.Flow.jobSource source job.2)
      have opened := opens job List.mem_cons_self state state.logicalTimeMs priority holds stands
        ⟨child, member, host, found, named⟩ numbered
      have rest := openJobs_keeps (src := src) scope source rest (fun job inside => opens job (List.mem_cons_of_mem _ inside)) _
        after opened (kept.1 ▸ stands) ran
      exact ⟨rest.1, rest.2.1.trans kept.1, rest.2.2.trans kept.2⟩
    · cases next

/-- `Feature.Flow.leaveBy` keeps `inv` from a scope occurrence that stands, continuing from where its occurrence came
from: the jobs it opens keep the scope occurrences and instance entries a continuation's source reads. -/
theorem leaveBy_keeps {inv src : State → Prop} {ctx : Ctx} (ops : OutflowOps ctx.program inv src)
    {occurrence : Occurrence} {flows : List FlowId} {state after : State} (holds : inv state)
    (stands : ∃ entry ∈ state.scopes, entry.id = occurrence.scope) (flowing : occurrence.continuation = .flow)
    (continues : LeavesFrom src ctx.program state occurrence (.flows flows))
    (ran : Feature.Flow.leaveBy ctx occurrence flows state = .ok after) : inv after := by
  unfold Feature.Flow.leaveBy at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  rename_i last _
  split at ran
  · refine (openJobs_keeps (src := src) occurrence.scope _ _ ?_ state after holds stands ran).1
    intro job inside
    obtain ⟨phase, chosen, rfl⟩ := List.mem_map.mp inside
    split at chosen
    · rename_i finishes
      obtain rfl := List.mem_singleton.mp chosen
      intro state dueMs priority holds stands declared _
      rw [jobSource_unflowed Laws.State.view_flow_finish]
      exact ops.openFinish state _ _ dueMs priority holds stands declared (Bool.and_eq_true_iff.mp finishes).2
    · obtain ⟨flow, _, rfl⟩ := List.mem_map.mp (mem_taking.mp chosen)
      intro state dueMs priority holds stands declared numbered
      exact ops.openAfter state _ _ flow _ dueMs priority holds stands declared numbered
  · cases ran
    exact ops.emit _ _ _ _ holds stands flowing (continues.flows fun _ member => mem_queued.mp member)

/-- **A token names the occurrence that left by it** (R-18): `Feature.Flow.leaveBy` queues its tokens, where it leaves
by none of its jobs, under `leaveSource`, which is an element occurrence's or a Multi-Instance body's own activation
and role and nothing else (`leaveSource_some`). -/
theorem leaveBy_source {ctx : Ctx} {occurrence : Occurrence} {flows : List FlowId} {state after : State}
    (byFlows : Feature.Flow.leavesByJobs ctx occurrence = false)
    (ran : Feature.Flow.leaveBy ctx occurrence flows state = .ok after) :
    ∃ queued, after = state.emit queued occurrence.scope (Feature.Flow.leaveSource occurrence) := by
  unfold Feature.Flow.leaveBy at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  split at ran
  · rename_i jobs; rw [byFlows] at jobs; cases jobs
  · cases ran; exact ⟨_, rfl⟩

/-- `Feature.Flow.leaveSource` names an element occurrence's or a Multi-Instance body's own activation and role, and
any other occurrence's persisted source (`Occurrence.released`), an `asyncAfter` job's anchor's. -/
theorem leaveSource_some {occurrence : Occurrence} {source : FlowSource}
    (named : Feature.Flow.leaveSource occurrence = some source) :
    (occurrence.role.isElement || occurrence.role.isBody) = true ∧ source.activation = occurrence.activation ∧
      source.role = occurrence.role ∨
    (occurrence.role.isElement || occurrence.role.isBody) = false ∧ occurrence.released = some source := by
  unfold Feature.Flow.leaveSource at named
  split at named
  · rename_i left; cases named; exact .inl ⟨left, rfl, rfl⟩
  · rename_i other; exact .inr ⟨by simpa using other, named⟩

/-- `Feature.Flow.standBefore` keeps `inv` where the one job it opens does: `element`'s own, under its own flow, in a
scope occurrence that stands and declares it. -/
theorem standBefore_opens {inv : State → Prop} {ctx : Ctx} {element : ElementId} {incoming : Option FlowId}
    {scope : ScopeOccurrenceId} {state after : State}
    (opens : ∀ state dueMs priority, inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
      (∃ child ∈ state.childrenOf ctx.program scope, ∃ host, ctx.program.element? child.header.id = some host ∧
        host.declares element = true) →
      inv (state.openSubscription (.job { phase := .before incoming, dueMs, priority }) element scope .job).1)
    (holds : inv state) (stands : ∃ entry ∈ state.scopes, entry.id = scope)
    (ran : Feature.Flow.standBefore ctx element incoming scope state = .ok after) : inv after := by
  unfold Feature.Flow.standBefore at ran
  refine (openJobs_keeps (src := inv) scope none [(element, .before incoming)] ?_ state after holds stands
    (by simpa [List.foldlM] using ran)).1
  intro job inside
  obtain rfl := List.mem_singleton.mp inside
  intro state dueMs priority holds stands declared _
  rw [jobSource_unflowed Laws.State.view_flow_before]
  exact opens state dueMs priority holds stands declared

/-- `Feature.Flow.standBefore` keeps `inv`: the `before` job a token's arrival opens in a scope occurrence that stands,
by a flow that ends at the element (`FlowOps.openBefore`). -/
theorem standBefore_keeps {inv src : State → Prop} {ctx : Ctx} (ops : FlowOps ctx.program inv src)
    {element : ElementId} {incoming : Option FlowId} {scope : ScopeOccurrenceId} {state after : State} (holds : inv state)
    (stands : ∃ entry ∈ state.scopes, entry.id = scope) (ends : ∀ flow, incoming = some flow → ctx.program.target? flow = some element)
    (ran : Feature.Flow.standBefore ctx element incoming scope state = .ok after) : inv after :=
  standBefore_opens (fun state dueMs priority holds stands declared =>
    ops.openBefore state _ _ incoming dueMs priority holds stands declared ends) holds stands ran

/-- `Feature.Flow.standBefore` queues no signal: its job opens on the item table alone. -/
theorem standBefore_allSignals {ctx : Ctx} {element : ElementId} {incoming : Option FlowId} {scope : ScopeOccurrenceId}
    {state after : State} (ran : Feature.Flow.standBefore ctx element incoming scope state = .ok after) :
    Laws.State.allSignals after = Laws.State.allSignals state := by
  unfold Feature.Flow.standBefore Feature.Flow.openJob at ran
  simp only [jobSource_unflowed Laws.State.view_flow_before, Option.all_none, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at ran
  split at ran
  · simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · cases ran
      have same := Laws.State.reserve_signals state element scope ItemSite.job.role
      rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq]
      simp only [Laws.State.allSignals, same.1, same.2]
  · cases ran

/-- `Feature.Flow.standBefore` keeps the scope occurrences and every variable: its job opens a subscription only. -/
theorem standBefore_stores {ctx : Ctx} {element : ElementId} {incoming : Option FlowId} {scope : ScopeOccurrenceId}
    {state after : State} (ran : Feature.Flow.standBefore ctx element incoming scope state = .ok after) :
    after.scopeMap = state.scopeMap ∧ after.variables = state.variables := by
  unfold Feature.Flow.standBefore Feature.Flow.openJob at ran
  simp only [jobSource_unflowed Laws.State.view_flow_before, Option.all_none, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at ran
  split at ran
  · simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · cases ran
      exact Laws.State.openSubscription_stores state _ element scope .job
  · cases ran

/-- A root that holds no element and calls no instance declares the root process's own elements. -/
theorem childrenOf_root {s : State} {program : Program}
    (bare : ∀ entry ∈ s.scopes, entry.id = State.root → entry.element = none ∧ entry.calledInstance = none) :
    s.childrenOf program State.root = program.children none := by
  rw [Laws.State.childrenOf_eq]
  cases found : s.scopeOf? State.root with
  | none => rfl
  | some entry =>
    obtain ⟨inside, named⟩ := Laws.State.scopeOf?_some found
    obtain ⟨element, called⟩ := bare entry inside named
    simp only [Option.bind_some, element, called]

/-- A job no flow opens fails semantically only as `job-unplaced`, where none of its scope occurrence's children
declares its element (`Element.declares`): otherwise it fails only as its priority's evaluation does
(`Hooks.jobPriority`, R-43), which rolls back or is unsupported, never a semantic failure. -/
theorem standBefore_unplaced {ctx : Ctx} {element : ElementId} {scope : ScopeOccurrenceId} {state : State}
    {cause : SemanticCause} {code : String}
    (gone : Feature.Flow.standBefore ctx element none scope state = .error (.semanticFailure cause code)) :
    code = "job-unplaced" ∧ ((state.childrenOf ctx.program scope).any fun child =>
      (ctx.program.element? child.header.id).any (·.declares element)) = false := by
  unfold Feature.Flow.standBefore Feature.Flow.openJob at gone
  split at gone
  · simp only [bind, Except.bind, jobSource_unflowed Laws.State.view_flow_before, Option.all_none, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at gone
    cases evaluated : jobPriority ctx (state.evalContext ctx.program scope) (ctx.program.jobPrioritySource element false) with
    | error e => rw [evaluated] at gone; cases gone; exact (Laws.Hooks.jobPriority_unfailing evaluated rfl).elim
    | ok v => rw [evaluated] at gone; cases gone
  · rename_i unplaced
    cases gone
    exact ⟨rfl, by simpa only [Bool.not_eq_true] using unplaced⟩

/-- A job no flow opens where its scope occurrence's children declare its element never fails semantically. -/
theorem standBefore_placed {ctx : Ctx} {element : ElementId} {scope : ScopeOccurrenceId} {state : State}
    (declared : ((state.childrenOf ctx.program scope).any fun child =>
      (ctx.program.element? child.header.id).any (·.declares element)) = true)
    {cause : SemanticCause} {code : String} :
    Feature.Flow.standBefore ctx element none scope state ≠ .error (.semanticFailure cause code) :=
  fun gone => by simp [(standBefore_unplaced gone).2] at declared

/-- A job no flow opens at an element the root process declares is placed at the instance's root, so `job-unplaced` is
unreachable for a root start's (`Proofs.Step.registered_startPlaced`). -/
theorem standBefore_root {ctx : Ctx} {element : ElementId} {state : State}
    (declared : ((ctx.program.children none).any fun child =>
      (ctx.program.element? child.header.id).any (·.declares element)) = true)
    (bare : ∀ entry ∈ state.scopes, entry.id = State.root → entry.element = none ∧ entry.calledInstance = none)
    {cause : SemanticCause} {code : String} :
    Feature.Flow.standBefore ctx element none State.root state ≠ .error (.semanticFailure cause code) :=
  standBefore_placed (by rw [childrenOf_root bare]; exact declared)

/-- A scope occurrence entered for `parent`, calling no instance, declares `parent`'s children. -/
theorem childrenOf_entered {s : State} {program : Program} {entry : ScopeOccurrence} {parent : ElementId}
    (keyed : Laws.State.ScopesKeyed s.scopeMap) (inside : entry ∈ s.scopes) (element : entry.element = some parent)
    (called : entry.calledInstance = none) : s.childrenOf program entry.id = program.children (some parent) := by
  rw [Laws.State.childrenOf_eq, Laws.State.scopeOf?_of_mem keyed inside]
  simp only [Option.bind_some, element, called]

/-- The job a Scope's start stands in the scope occurrence the Scope's begin entered (`Step.scopeBehave`,
`Program.standingScopeStart?`) is placed there: that scope occurrence, entered for the Scope and calling no
instance, declares the start (`Laws.Step.standingScopeStart?_declared`), so `job-unplaced` is unreachable for it
(`Proofs.Step.registered_scopeStartPlaced`). -/
theorem standBefore_entered {ctx : Ctx} {start parent : ElementId} {state : State} {entry : ScopeOccurrence}
    (keyed : Laws.State.ScopesKeyed state.scopeMap) (inside : entry ∈ state.scopes) (element : entry.element = some parent)
    (called : entry.calledInstance = none)
    (declared : ((ctx.program.children (some parent)).any fun child =>
      (ctx.program.element? child.header.id).any (·.declares start)) = true)
    {cause : SemanticCause} {code : String} :
    Feature.Flow.standBefore ctx start none entry.id state ≠ .error (.semanticFailure cause code) :=
  standBefore_placed (childrenOf_entered keyed inside element called ▸ declared)

/-- `Hooks.outflow` keeps `inv` from a scope occurrence that stands, continuing from where its occurrence came from. -/
theorem outflow_keeps {inv src : State → Prop} {ctx : Ctx} (ops : OutflowOps ctx.program inv src)
    {occurrence : Occurrence} {leave : Leave} {state after : State} (holds : inv state)
    (stands : ∃ entry ∈ state.scopes, entry.id = occurrence.scope) (flowing : occurrence.continuation = .flow)
    (continues : LeavesFrom src ctx.program state occurrence leave)
    (ran : Feature.Flow.outflow ctx occurrence leave state = .ok after) : inv after := by
  unfold Feature.Flow.outflow at ran
  split at ran
  · split at ran
    · cases ran
    exact leaveBy_keeps ops holds stands flowing continues ran
  · rename_i _
    split at ran
    · rename_i element found
      split at ran
      · simp at ran
      cases selected : Feature.Flow.ownFlows ctx element (state.evalContext ctx.program occurrence.scope) with
      | error failure => simp [selected, bind, Except.bind] at ran
      | ok flows =>
        simp only [selected, bind, Except.bind] at ran
        refine leaveBy_keeps ops holds stands flowing (continues.listed fun flow member => .inl ⟨element, found, ?_⟩) ran
        rcases ownFlows_lists selected flow member with listed | fallback
        · exact .inl listed
        · exact .inr (.inl fallback)
    · cases ran
  · cases ran

/-- `Hooks.select` keeps a completion's leave or picks flows its occurrence's element lists. -/
theorem select_lists {ctx : Ctx} {occurrence : Occurrence} {leave chosen : Leave} {state : State}
    (picked : Feature.Flow.select ctx occurrence leave state = .ok chosen) :
    chosen = leave ∨ ∃ flows, chosen = .flows flows ∧ ∀ flow ∈ flows, Lists ctx.program occurrence.element flow := by
  unfold Feature.Flow.select at picked
  split at picked
  · cases picked; exact .inl rfl
  · cases picked; exact .inl rfl
  · cases picked; exact .inl rfl
  · split at picked
    · cases picked
    · rename_i element found
      cases selected : Feature.Flow.ownFlows ctx element (state.evalContext ctx.program
          (state.ownScope occurrence.id occurrence.scope)) with
      | error failure => simp [selected, bind, Except.bind] at picked
      | ok flows =>
        simp only [selected, bind, Except.bind, Except.ok.injEq] at picked
        refine .inr ⟨flows, picked.symm, fun flow member => .inl ⟨element, found, ?_⟩⟩
        rcases ownFlows_lists selected flow member with listed | fallback
        · exact .inl listed
        · exact .inr (.inl fallback)

/-- `Feature.Flow.select` evaluates the conditions in the first scope occurrence the occurrence owns that is no called
root, in scope key order, or in the scope it lies in: the owner index (`State.ownedBy`) reads what a search of the scope
occurrences would, wherever it indexes them. -/
theorem select_eq {ctx : Ctx} {occurrence : Occurrence} {leave : Leave} {state : State}
    (indexed : Laws.State.OwnersIndexed state) : Feature.Flow.select ctx occurrence leave state =
      match ctx.program.options.conditionOrder, leave with
      | .afterOutputs, _ => .ok leave
      | .beforeOutputs, .flows _ => .ok leave
      | .beforeOutputs, .raised => .ok leave
      | .beforeOutputs, .outgoing =>
        match ctx.program.element? occurrence.element with
        | none => .error (.semanticFailure .invariant "outflow-without-element")
        | some element => (do
          let inside := ((state.scopes.find? fun entry => entry.occurrence == some occurrence.id &&
            entry.calledInstance.isNone).map (·.id)).getD occurrence.scope
          .ok (.flows (← Feature.Flow.ownFlows ctx element (state.evalContext ctx.program inside)))) := by
  unfold Feature.Flow.select
  simp only [Laws.State.ownScope_eq, Laws.State.ownedBy_find? indexed]
  rfl

/-- `Hooks.arriveLink` keeps `inv`: a Link completes its own begun occurrence, a throwing one by the flows of the
catching Link on its level. -/
theorem arriveLink_keeps {inv : State → Prop} {ctx : Ctx} (ops : FlowOps ctx.program inv) {header : Header}
    {payload : EventPayload} {occurrence : Occurrence} {state after : State} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (named : ∃ element, ctx.program.element? occurrence.element = some element ∧ element.header = header)
    (ran : Feature.Flow.arriveLink ctx header payload occurrence state = .ok after) :
    inv after := by
  unfold Feature.Flow.arriveLink Feature.Flow.signalComplete at ran
  split at ran
  · split at ran
    · rename_i _ caught target catches
      cases ran
      refine ops.complete _ _ _ _ _ holds member begun fun _ same flow inside => ?_
      cases same
      obtain ⟨element, found, headed⟩ := named
      obtain ⟨link, sibling, event⟩ := linkCatches_siblings (catches ▸ List.mem_singleton_self _)
      exact ⟨state, holds, fun _ h _ => h, fun _ h => h, fun _ _ h => h, .inl ⟨occurrence, member, rfl, occurrence, member, rfl,
        .inr (.inl ⟨element, found, link, headed ▸ sibling, _, _, event, inside⟩)⟩⟩
    · cases ran
    · cases ran
  · cases ran
    exact ops.complete _ _ _ _ _ holds member begun fun _ same => by cases same


/-! ### Joins

A join completes occurrences it parked earlier, which may since have left the state; `JoinOps` names what such an
occurrence keeps as `settled`, which `Kernel.Proofs.Step` fills with `Laws.State.Settled`. -/

/-- What Flow's gateway arrival needs of the state operations it applies, for an invariant `inv` over `program` and
what an occurrence a join may complete keeps, `settled`. -/
structure JoinOps (program : Program) (inv : State → Prop) (settled : State → OccurrenceId → Prop) : Prop where
  /-- A begun occurrence that stands parked at a join in its own scope occurrence, on the flow it arrived by. -/
  park : ∀ state waiting, inv state → (∃ occurrence ∈ state.occurrences, occurrence.id = waiting.occurrence ∧
    occurrence.begun = true ∧ occurrence.scope = waiting.occurrence.scope ∧ occurrence.incoming = some waiting.flow) →
      Laws.State.ParkedAt program waiting → inv (state.park waiting)
  /-- Some join waits taken off. -/
  unpark : ∀ state (consumed : List Parked), inv state → inv (state.unpark consumed)
  parked : ∀ state waiting, inv state → waiting ∈ state.slots.parked → settled state waiting.occurrence
  begun : ∀ state occurrence, inv state → occurrence ∈ state.occurrences → occurrence.begun = true →
    settled state occurrence.id
  /-- Parking an arrival keeps what has settled. -/
  reparked : ∀ state waiting id, settled state id → settled (state.park waiting) id
  /-- Taking join waits off keeps what has settled. -/
  unparked : ∀ state consumed id, settled state id → settled (state.unpark consumed) id
  complete : ∀ state id leave writes rule, inv state → settled state id → LeaveOffered inv program state id leave →
    inv (state.signal (.complete id leave writes rule))
  /-- Queuing a completion keeps what has settled. -/
  completed : ∀ state id other leave writes rule, settled state id →
    settled (state.signal (.complete other leave writes rule)) id
  /-- An occurrence that stands is keyed in its scope occurrence (DC26), so a join parks it there (DC14). -/
  keyed : ∀ state occurrence, inv state → occurrence ∈ state.occurrences → occurrence.id.scope = occurrence.scope
  /-- An occurrence that stands is keyed under its element, so a join parks it at the gateway its hook ran. -/
  elementKeyed : ∀ state occurrence, inv state → occurrence ∈ state.occurrences → occurrence.id.element = occurrence.element

/-- A completion by no flow is offered everywhere. -/
theorem leaveOffered_none {inv : State → Prop} {program : Program} {state : State} {id : OccurrenceId} :
    LeaveOffered inv program state id (.flows []) :=
  fun _ same _ inside => by cases same; cases inside

/-- Completing occurrences by no flow queues their completions and moves nothing else. -/
theorem completeAll_eq (ids : List OccurrenceId) (state : State) :
    ids.foldl (Feature.Flow.signalComplete · · (.flows [])) state =
      { state with batchSignals := state.batchSignals ++ ids.map fun id => .complete id (.flows []) (.values []) .outward } := by
  induction ids generalizing state with
  | nil => simp
  | cons id rest grows =>
    rw [List.foldl_cons, grows]
    simp [Feature.Flow.signalComplete, Laws.State.signal_eq]

/-- Completing occurrences that have settled, by no flow, keeps `inv` and what has settled. -/
theorem completeAll_keeps {program : Program} {inv : State → Prop} {settled : State → OccurrenceId → Prop}
    (ops : JoinOps program inv settled) : ∀ (ids : List OccurrenceId) (state : State), inv state → (∀ id ∈ ids, settled state id) →
      inv (ids.foldl (Feature.Flow.signalComplete · · (.flows [])) state) ∧
        ∀ id, settled state id → settled (ids.foldl (Feature.Flow.signalComplete · · (.flows [])) state) id
  | [], _, holds, _ => ⟨holds, fun _ kept => kept⟩
  | id :: rest, state, holds, all => by
    simp only [List.foldl_cons]
    have next : inv (Feature.Flow.signalComplete state id (.flows [])) :=
      ops.complete state id _ (.values []) .outward holds (all id (List.mem_cons_self ..)) leaveOffered_none
    obtain ⟨kept, carried⟩ := completeAll_keeps ops rest _ next fun other member =>
      ops.completed state other id _ (.values []) .outward (all other (List.mem_cons_of_mem _ member))
    exact ⟨kept, fun other held => carried other (ops.completed state other id _ (.values []) .outward held)⟩

/-- **`filled` is the scan it replaces**: under `ReachCounted`, the reach index's parked keys are the parked arrivals'. -/
theorem filled_eq {state : State} (counted : Laws.State.ReachCounted state) (incoming : List FlowId) (scope : ScopeOccurrenceId) :
    Feature.Flow.filled state incoming scope =
      incoming.filter fun flow => state.slots.parked.any fun w => w.flow == flow && w.occurrence.scope == scope := by
  unfold Feature.Flow.filled
  refine List.filter_congr fun flow _ => Bool.eq_iff_iff.mpr ?_
  rw [Laws.State.parkedReach_iff counted, List.any_eq_true]
  simp

/-- The join waits a firing consumes are parked in its scope occurrence, under either schedule. -/
theorem consumed_scope {ctx : Ctx} {state : State} {incoming : List FlowId} {scope : ScopeOccurrenceId} {waiting : Parked}
    (member : waiting ∈ Feature.Flow.consumed ctx state incoming scope) :
    waiting ∈ state.slots.parked ∧ waiting.occurrence.scope = scope := by
  unfold Feature.Flow.consumed at member
  obtain ⟨flow, _, found⟩ := List.mem_filterMap.mp member
  cases target : ctx.program.target? flow with
  | none => rw [target] at found; cases found
  | some element =>
    rw [target, Option.bind_some] at found
    split at found
    · exact Laws.State.leastParked_mem found
    · cases committed : state.committedParked scope element flow with
      | some w =>
        rw [committed, Option.some_or] at found
        cases found
        exact Laws.State.committedParked_mem committed
      | none =>
        rw [committed, Option.none_or] at found
        exact Laws.State.freshParked_mem found

/-- A firing join continues with the offered occurrence or with one it consumes, under either schedule. -/
theorem continuing_cases (ctx : Ctx) (occurrence : OccurrenceId) (consumed : List Parked) :
    Feature.Flow.continuing ctx occurrence consumed = occurrence ∨
      ∃ waiting ∈ consumed, Feature.Flow.continuing ctx occurrence consumed = waiting.occurrence := by
  unfold Feature.Flow.continuing
  split
  · split
    · exact .inl rfl
    · cases last : consumed.getLast? with
      | none => exact .inl rfl
      | some waiting => exact .inr ⟨waiting, List.mem_of_getLast? last, rfl⟩
  · cases greatest : Parked.leastBy (fun a b => ctx.positionLe b a) consumed with
    | none => exact .inl rfl
    | some waiting => exact .inr ⟨waiting, Laws.State.leastBy_mem greatest, rfl⟩

/-- Where the gateway an arrival runs lists a flow, the flow is offered in the arriving occurrence's scope occurrence of
any state holding the occurrence and its join waits. -/
theorem gateway_offered {program : Program} {state held : State} {occurrence : Occurrence} {element : Element}
    (gateway : program.element? occurrence.element = some element ∨
      ∃ waiting ∈ state.slots.parked, waiting.occurrence = occurrence.id ∧
        (program.target? waiting.flow).bind program.element? = some element)
    (present : occurrence ∈ held.occurrences) (waits : ∀ waiting ∈ state.slots.parked, waiting ∈ held.slots.parked)
    {flow : FlowId} (listed : Listed element flow) : Offered program held occurrence.scope flow := by
  refine ⟨occurrence, present, rfl, ?_⟩
  rcases gateway with found | ⟨waiting, parked, named, target⟩
  · exact .inl (.inl ⟨element, found, listed⟩)
  · exact .inr (.inr ⟨waiting, waits waiting parked, named, element, target, listed⟩)

/-- A join keeps `inv` for a begun occurrence that stands: it parks it, and a firing completes occurrences parked,
the one that leaves by flows the gateway `element` lists, whose incoming flows are the join's `incoming`. -/
theorem join_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx}
    (ops : JoinOps ctx.program inv settled) {occurrence : Occurrence} {incoming : List FlowId} {state after : State}
    {ready : State → Bool} {flows : State → Except Failure (List FlowId)} {element : Element} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (gateway : ctx.program.element? occurrence.element = some element ∨ ∃ waiting ∈ state.slots.parked,
      waiting.occurrence = occurrence.id ∧ (ctx.program.target? waiting.flow).bind ctx.program.element? = some element)
    (joined : ∃ header payload, element.gateway? = some (header, payload) ∧ payload.incoming = incoming)
    (listed : ∀ current selected, flows current = .ok selected → ∀ flow ∈ selected, Listed element flow)
    (ran : Feature.Flow.join ctx occurrence incoming state ready flows = .ok after) :
    inv after := by
  unfold Feature.Flow.join at ran
  have own := ops.begun _ _ holds member begun
  cases arrived : occurrence.incoming with
  | none => simp [arrived] at ran
  | some flow =>
  simp only [arrived, bind, Except.bind] at ran
  by_cases short : incoming.length ≤ 1
  · rw [ite_eq_left short] at ran
    split at ran
    · cases ran
    · rename_i selected taken
      cases ran
      exact ops.complete _ _ _ _ _ holds own fun _ same flow inside => by
        cases same
        exact ⟨state, holds, fun _ h _ => h, fun _ h => h, fun _ _ h => h, .inl ⟨occurrence, member, rfl,
          gateway_offered gateway member (fun _ waiting => waiting) (listed _ _ taken flow inside)⟩⟩
  rw [ite_eq_right short] at ran
  split at ran
  · cases ran
  rename_i onTarget
  -- The parked state: the occurrence was parked already, or is parked now.
  generalize parkedState : (if state.slots.parkedMap.contains occurrence.id = true then state
    else state.park { occurrence := occurrence.id, flow }) = parked at ran
  have parkedHolds : inv parked ∧ settled parked occurrence.id ∧ parked.occurrences = state.occurrences ∧
      ∀ waiting ∈ state.slots.parked, waiting ∈ parked.slots.parked := by
    rw [← parkedState]
    split
    · exact ⟨holds, own, rfl, fun _ waiting => waiting⟩
    · rename_i fresh
      have target : ctx.program.target? flow = some occurrence.id.element := by simpa [fresh] using onTarget
      -- The arrival parks at the gateway its hook ran: no arrival of it is parked yet, so `gateway` names the
      -- occurrence's own element, which its key names.
      have found : ctx.program.element? occurrence.id.element = some element := by
        rcases gateway with found | ⟨waiting, parked, named, _⟩
        · rw [ops.elementKeyed _ _ holds member]; exact found
        · exact absurd (Laws.State.parkedMap_contains.mpr ⟨waiting, parked, named⟩) fresh
      obtain ⟨header, payload, isGateway, rfl⟩ := joined
      refine ⟨ops.park _ _ holds ⟨occurrence, member, rfl, begun, (ops.keyed _ _ holds member).symm, arrived⟩
          ⟨target, element, header, payload, found, isGateway, by omega⟩,
        ops.reparked _ _ _ own, by rw [Laws.State.park_eq], fun _ waiting => ?_⟩
      rw [Laws.State.park_eq]
      exact (Laws.State.mem_parkedList_insert_fresh (Bool.eq_false_iff.mpr fresh)).mpr (.inr waiting)
  obtain ⟨parkedInv, parkedOwn, parkedOccurrences, parkedWaits⟩ := parkedHolds
  have present : occurrence ∈ parked.occurrences := parkedOccurrences ▸ member
  split at ran
  · cases ran
    exact parkedInv
  generalize consumedList : Feature.Flow.consumed ctx parked incoming occurrence.scope = consumed at ran
  have taken : ∀ waiting ∈ consumed, settled parked waiting.occurrence ∧ waiting ∈ parked.slots.parked ∧
      waiting.occurrence.scope = occurrence.scope := fun waiting inside => by
    rw [← consumedList] at inside
    obtain ⟨parkedHere, inScope⟩ := consumed_scope inside
    exact ⟨ops.parked _ _ parkedInv parkedHere, parkedHere, inScope⟩
  have unparkedHolds := ops.unpark parked consumed parkedInv
  have carry : ∀ id, settled parked id → settled (parked.unpark consumed) id :=
    fun id kept => ops.unparked _ _ _ kept
  split at ran
  · cases ran
  rename_i selected chosen
  cases ran
  generalize firingIs : Feature.Flow.continuing ctx occurrence.id consumed = firing
  obtain ⟨kept, carried⟩ := completeAll_keeps ops ((consumed.map (·.occurrence)).filter (· != firing))
    (parked.unpark consumed) unparkedHolds fun id inside => by
      obtain ⟨waiting, held, rfl⟩ := List.mem_map.mp (List.mem_filter.mp inside).1
      exact carry _ (taken waiting held).1
  have offered : ∀ flow ∈ selected, Offered ctx.program parked occurrence.scope flow :=
    fun flow inside => gateway_offered gateway present parkedWaits (listed _ _ chosen flow inside)
  simp only [Laws.State.unpark_eq] at carry kept carried ⊢
  rw [completeAll_eq] at kept carried ⊢
  rcases continuing_cases ctx occurrence.id consumed with own | ⟨waiting, consumedHere, named⟩
  · rw [own] at firingIs
    subst firingIs
    exact ops.complete _ _ _ _ _ kept (carried _ (carry _ parkedOwn)) fun _ equal flow inside => by
      cases equal
      exact ⟨parked, parkedInv, fun _ h _ => h, fun _ h => h, fun _ _ h => h, .inl ⟨occurrence, present, rfl, offered flow inside⟩⟩
  · rw [named] at firingIs
    subst firingIs
    obtain ⟨settledHere, parkedHere, inScope⟩ := taken waiting consumedHere
    refine ops.complete _ _ _ _ _ kept (carried _ (carry _ settledHere)) fun _ equal flow inside => ?_
    cases equal
    exact ⟨parked, parkedInv, fun _ h _ => h, fun _ h => h, fun _ _ h => h, .inr ⟨waiting, parkedHere, rfl, inScope ▸ offered flow inside⟩⟩

/-- The flows an inclusive split takes its outgoing flows, its candidates and its default list. -/
theorem inclusiveFlows_mem {ctx : Ctx} {candidates : List FlowId} {default : Option FlowId} {outgoing : List FlowId}
    {scope : ScopeOccurrenceId} {state : State} {flows : List FlowId}
    (chosen : Feature.Flow.inclusiveFlows ctx candidates default outgoing scope state = .ok flows) :
    ∀ flow ∈ flows, flow ∈ candidates ∨ default = some flow ∨ flow ∈ outgoing :=
  inclusiveChoice_mem chosen

/-- `Hooks.arriveGateway` keeps `inv` for a begun occurrence that stands, of the gateway it runs. -/
theorem arriveGateway_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx}
    (ops : JoinOps ctx.program inv settled) {header : Header} {payload : GatewayPayload} {occurrence : Occurrence}
    {state after : State} (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (named : GatewayOf ctx.program state occurrence header payload)
    (ran : Feature.Flow.arriveGateway ctx header payload occurrence state = .ok after) :
    inv after := by
  obtain ⟨element, isGateway, gateway⟩ := id named
  have listing : ∀ flow, (flow ∈ payload.outgoing ∨ ∃ candidates default, (payload.kind = .exclusive candidates default ∨
      payload.kind = .inclusive candidates default) ∧ (flow ∈ candidates ∨ default = some flow)) → Listed element flow :=
    fun flow listed => .inr (.inr ⟨header, payload, isGateway, listed⟩)
  unfold Feature.Flow.arriveGateway Feature.Flow.gatewayRun at ran
  split at ran <;> simp only [Option.getD_some, Option.getD_none] at ran
  · rename_i candidates default kind
    unfold Feature.Flow.exclusive at ran
    cases first : Feature.Flow.firstTrue ctx (state.evalContext ctx.program occurrence.scope) candidates with
    | error failure => simp [first, bind, Except.bind] at ran
    | ok chosen =>
      simp only [first, bind, Except.bind] at ran
      have takes : ∀ flow, (chosen <|> default) = some flow → flow ∈ candidates ∨ default = some flow := by
        intro flow picked
        cases chosen with
        | some found =>
          simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at picked
          subst picked
          obtain ⟨earlier, later, split_, _⟩ := (firstTrue_spec first).1 _ rfl
          exact .inl (split_ ▸ List.mem_append_right _ (List.mem_cons_self ..))
        | none =>
          simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at picked
          exact .inr picked
      split at ran
      · rename_i flow picked
        cases ran
        refine ops.complete _ _ _ _ _ holds (ops.begun _ _ holds member begun) fun _ same taken inside => ?_
        cases same
        rw [List.mem_singleton.mp inside]
        exact ⟨state, holds, fun _ h _ => h, fun _ h => h, fun _ _ h => h, .inl ⟨occurrence, member, rfl,
          gateway_offered gateway member (fun _ waiting => waiting)
          (listing _ (.inr ⟨candidates, default, .inl kind, takes flow picked⟩))⟩⟩
      · cases ran
  · exact join_keeps ops holds member begun gateway ⟨header, payload, isGateway, rfl⟩ (fun _ _ taken flow inside => by
      cases taken
      exact listing flow (.inl inside)) ran
  · rename_i candidates default kind
    exact join_keeps ops holds member begun gateway ⟨header, payload, isGateway, rfl⟩ (fun _ _ taken flow inside => by
      rcases inclusiveFlows_mem taken flow inside with candidate | fallback | outgoing
      · exact listing flow (.inr ⟨candidates, default, .inr kind, .inl candidate⟩)
      · exact listing flow (.inr ⟨candidates, default, .inr kind, .inr fallback⟩)
      · exact listing flow (.inl outgoing)) ran
  · cases ran
    exact holds

/-! ## A parked join's refusal (DC21)

A join offered an arrival already parked refuses, leaving the state as it is, exactly when its readiness is false
(`join_refused`). The Parallel join's readiness reads only the reach entry of the scope occurrence, and the Inclusive
join's the reach and resumes entries there and the program (`Feature.Flow.positions`, `Feature.Flow.reaches`), so a
refusal carries to every state that agrees there (`parallel_refused_congr`, `inclusive_refused_congr`), which lets a
closure skip a refused join slot until a writer reports its scope occurrence (`Step.readyIndexed`). -/

theorem signalComplete_length (state : State) (id : OccurrenceId) (leave : Leave) :
    (Feature.Flow.signalComplete state id leave).batchSignals.length = state.batchSignals.length + 1 := by
  simp [Feature.Flow.signalComplete, Laws.State.signal_eq]

theorem foldl_signalComplete_length (ids : List OccurrenceId) (leave : Leave) :
    ∀ state : State, state.batchSignals.length ≤
      (ids.foldl (fun s id => Feature.Flow.signalComplete s id leave) state).batchSignals.length := by
  induction ids with
  | nil => intro state; exact Nat.le_refl _
  | cons id rest ih =>
    intro state
    have := ih (Feature.Flow.signalComplete state id leave)
    rw [signalComplete_length] at this
    simp only [List.foldl_cons]
    omega

/-- **An arrival only parks (DC16).** Under `orderInvariant` a join arrival no offer runs, on its flow's target and
with more than one incoming flow, parks and fires nothing, whatever the join's readiness and flows. -/
theorem join_parks {ctx : Ctx} {occurrence : Occurrence} {incoming : List FlowId} {state : State} {flow : FlowId}
    {ready : State → Bool} {flows : State → Except Failure (List FlowId)}
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (arrived : occurrence.incoming = some flow)
    (several : 1 < incoming.length) (unoffered : state.slots.parkedMap.contains occurrence.id = false)
    (onTarget : ctx.program.target? flow = some occurrence.id.element) :
    Feature.Flow.join ctx occurrence incoming state ready flows = .ok (state.park { occurrence := occurrence.id, flow }) := by
  unfold Feature.Flow.join Feature.Flow.parksOnly
  simp only [arrived, invariant, unoffered, onTarget, bind, Except.bind]
  rw [ite_eq_right (by omega)]
  simp

theorem unpark_batchSignals (state : State) (consumed : List Parked) :
    (state.unpark consumed).batchSignals = state.batchSignals := by
  rw [Laws.State.unpark_eq]

/-- A join offered an arrival already parked that queues no signal refuses: it leaves the state as it was, the
occurrence arrived by a flow, the gateway joins more than one flow, and it is not ready. -/
theorem join_refused {ctx : Ctx} {occurrence : Occurrence} {incoming : List FlowId} {state result : State}
    {ready : State → Bool} {flows : State → Except Failure (List FlowId)}
    (parked : state.slots.parkedMap.contains occurrence.id = true)
    (ran : Feature.Flow.join ctx occurrence incoming state ready flows = .ok result)
    (same : result.batchSignals = state.batchSignals) :
    result = state ∧ occurrence.incoming.isSome ∧ 1 < incoming.length ∧ ready state = false := by
  unfold Feature.Flow.join at ran
  cases arrived : occurrence.incoming with
  | none => simp [arrived] at ran
  | some flow =>
  simp only [arrived, bind, Except.bind] at ran
  by_cases short : incoming.length ≤ 1
  · rw [ite_eq_left short] at ran
    split at ran
    · cases ran
    · rename_i _ selected _
      cases ran
      have := signalComplete_length state occurrence.id (.flows selected)
      rw [same] at this
      omega
  rw [ite_eq_right short] at ran
  simp only [parked, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, Bool.false_or] at ran
  cases isReady : ready state with
  | false =>
    simp only [isReady, Bool.not_false, ite_true] at ran
    exact ⟨(Except.ok.inj ran).symm, rfl, by omega, rfl⟩
  | true =>
    simp only [isReady, Bool.not_true, Bool.false_eq_true, ite_false] at ran
    split at ran
    · cases ran
    · rename_i _ selected _
      cases ran
      have grows := foldl_signalComplete_length
        ((List.map (·.occurrence) (Feature.Flow.consumed ctx state incoming occurrence.scope)).filter
          (· != Feature.Flow.continuing ctx occurrence.id (Feature.Flow.consumed ctx state incoming occurrence.scope)))
        (.flows []) (state.unpark (Feature.Flow.consumed ctx state incoming occurrence.scope))
      rw [unpark_batchSignals] at grows
      have last := signalComplete_length (List.foldl (fun s id => Feature.Flow.signalComplete s id (.flows []))
        (state.unpark (Feature.Flow.consumed ctx state incoming occurrence.scope))
        ((List.map (·.occurrence) (Feature.Flow.consumed ctx state incoming occurrence.scope)).filter
          (· != Feature.Flow.continuing ctx occurrence.id (Feature.Flow.consumed ctx state incoming occurrence.scope))))
        (Feature.Flow.continuing ctx occurrence.id (Feature.Flow.consumed ctx state incoming occurrence.scope)) (.flows selected)
      rw [same] at last
      omega

/-- A refusal carries to a join offered, in a state `t`, a parked occurrence that arrived by the same flow, when its
readiness there is the refused one's: the join leaves `t` as it is. -/
theorem join_refused_congr {ctx' : Ctx} {occurrence occurrence' : Occurrence} {incoming : List FlowId}
    {state t : State} {ready ready' : State → Bool} {flows' : State → Except Failure (List FlowId)}
    (arrived : occurrence.incoming.isSome) (several : 1 < incoming.length) (refused : ready state = false)
    (incoming' : occurrence'.incoming = occurrence.incoming) (parkedT : t.slots.parkedMap.contains occurrence'.id = true)
    (readyT : ready' t = ready state) :
    Feature.Flow.join ctx' occurrence' incoming t ready' flows' = .ok t := by
  unfold Feature.Flow.join
  cases flow : occurrence.incoming with
  | none => rw [flow] at arrived; cases arrived
  | some f =>
  rw [incoming', flow]
  simp only [bind, Except.bind]
  rw [ite_eq_right (by omega)]
  simp only [parkedT, readyT, refused, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, Bool.not_false,
    Bool.false_or, ite_true]

/-- The Parallel join reads, of its parked state, only the reach entry of the offered occurrence's scope occurrence
(`Feature.Flow.filled`). -/
theorem filled_congr {s t : State} {incoming : List FlowId} {scope scope' : ScopeOccurrenceId}
    (agree : s.reachIn.getD scope ∅ = t.reachIn.getD scope' ∅) :
    Feature.Flow.filled t incoming scope' = Feature.Flow.filled s incoming scope := by
  unfold Feature.Flow.filled
  rw [agree]

/-- The skip-soundness law of the Parallel join: an offer of a parked occurrence that the gateway refused in `s` is
refused, leaving the state as it is, in every state `t` whose reach entry at the offered occurrence's scope occurrence
is `s`'s, for any context, offering a parked occurrence that arrived by the same flow. -/
theorem parallel_refused_congr {ctx ctx' : Ctx} {header : Header} {payload : GatewayPayload}
    {occurrence occurrence' : Occurrence} {s t r : State} (kind : payload.kind = .parallel)
    (agree : s.reachIn.getD occurrence.scope ∅ = t.reachIn.getD occurrence'.scope ∅)
    (incoming' : occurrence'.incoming = occurrence.incoming)
    (parkedS : s.slots.parkedMap.contains occurrence.id = true)
    (parkedT : t.slots.parkedMap.contains occurrence'.id = true)
    (ran : Feature.Flow.arriveGateway ctx header payload occurrence s = .ok r) (same : r.batchSignals = s.batchSignals) :
    Feature.Flow.arriveGateway ctx' header payload occurrence' t = .ok t := by
  unfold Feature.Flow.arriveGateway Feature.Flow.gatewayRun at ran ⊢
  simp only [kind, Option.getD_some] at ran ⊢
  obtain ⟨-, arrived, several, refused⟩ := join_refused parkedS ran same
  exact join_refused_congr (state := s)
    (ready := fun parked => (Feature.Flow.filled parked payload.incoming occurrence.scope).length == payload.incoming.length)
    arrived several refused incoming' parkedT (by simp only [filled_congr agree])

/-- The skip-soundness law of the Inclusive join: an offer of a parked occurrence that the gateway refused in `s` is
refused, leaving the state as it is, in every state `t` that agrees with `s` at the offered occurrences' scope
occurrences, under a context of the same program, offering a parked occurrence that arrived by the same flow. -/
theorem inclusive_refused_congr {ctx ctx' : Ctx} {header : Header} {payload : GatewayPayload}
    {candidates : List FlowId} {default : Option FlowId}
    {occurrence occurrence' : Occurrence} {s t r : State} (kind : payload.kind = .inclusive candidates default)
    (program : ctx'.program = ctx.program) (agree : Laws.State.OfferAgree s t occurrence.scope occurrence'.scope)
    (incoming' : occurrence'.incoming = occurrence.incoming)
    (parkedS : s.slots.parkedMap.contains occurrence.id = true)
    (parkedT : t.slots.parkedMap.contains occurrence'.id = true)
    (ran : Feature.Flow.arriveGateway ctx header payload occurrence s = .ok r) (same : r.batchSignals = s.batchSignals) :
    Feature.Flow.arriveGateway ctx' header payload occurrence' t = .ok t := by
  unfold Feature.Flow.arriveGateway Feature.Flow.gatewayRun at ran ⊢
  simp only [kind, Option.getD_some] at ran ⊢
  obtain ⟨-, arrived, several, refused⟩ := join_refused parkedS ran same
  refine join_refused_congr (state := s)
    (ready := fun parked =>
      let empty := payload.incoming.filter (!(Feature.Flow.filled parked payload.incoming occurrence.scope).contains ·)
      !Feature.Flow.reaches ctx header.id empty (Feature.Flow.positions ctx parked header.id occurrence.scope))
    arrived several refused incoming' parkedT ?_
  simp only [filled_congr agree.1, positions_congr program agree, reaches_congr_ctx program]

/-- An Exclusive Gateway that completes queues its completion signal, so it never refuses an offer. -/
theorem exclusive_signals {ctx : Ctx} {header : Header} {payload : GatewayPayload} {candidates : List FlowId}
    {default : Option FlowId} {occurrence : Occurrence} {s r : State}
    (kind : payload.kind = .exclusive candidates default)
    (ran : Feature.Flow.arriveGateway ctx header payload occurrence s = .ok r) :
    r.batchSignals.length = s.batchSignals.length + 1 := by
  unfold Feature.Flow.arriveGateway Feature.Flow.gatewayRun at ran
  simp only [kind, Option.getD_some] at ran
  unfold Feature.Flow.exclusive at ran
  cases chosen : Feature.Flow.firstTrue ctx (s.evalContext ctx.program occurrence.scope) candidates with
  | error e => simp [chosen, bind, Except.bind] at ran
  | ok c =>
    simp only [chosen, bind, Except.bind] at ran
    split at ran
    · cases ran; exact signalComplete_length _ _ _
    · cases ran

/-- **The Gateway hook's refusal reads only what `Laws.State.OfferAgree` names**: a refusal of a parked occurrence in
`s` carries to every `t` that agrees there and holds a parked occurrence of the same incoming flow, under a context of
the same program, as a refusal that leaves `t` as it is; an Exclusive Gateway never refuses, and an Event-Based one
leaves every state as it is. -/
theorem arriveGateway_refused_congr {ctx ctx' : Ctx} {header : Header} {payload : GatewayPayload}
    {o o' : Occurrence} {s t r : State} (program : ctx'.program = ctx.program) (incoming' : o'.incoming = o.incoming)
    (agree : Laws.State.OfferAgree s t o.scope o'.scope) (parkedS : s.slots.parkedMap.contains o.id = true)
    (parkedT : t.slots.parkedMap.contains o'.id = true)
    (ran : Feature.Flow.arriveGateway ctx header payload o s = .ok r)
    (same : r.batchSignals = s.batchSignals) :
    Feature.Flow.arriveGateway ctx' header payload o' t = .ok t := by
  cases kind : payload.kind with
  | exclusive candidates default =>
    have grows := exclusive_signals kind ran
    rw [same] at grows
    omega
  | parallel => exact parallel_refused_congr kind agree.1 incoming' parkedS parkedT ran same
  | inclusive candidates default => exact inclusive_refused_congr kind program agree incoming' parkedS parkedT ran same
  | eventBased instantiation =>
    unfold Feature.Flow.arriveGateway Feature.Flow.gatewayRun at ran ⊢
    simp only [kind, Option.getD_none] at ran ⊢

section Turn

open Kernel.Laws.State

/-! ## A round's turns (DC16)

A round fires every join ready at one rest, each in its turn, on the state the earlier firings left. Two laws of the
Gateway hook carry readiness there. `join_turn` is what one firing changes: it consumes arrivals of its own join slot and
queues completions, and moves nothing else a parked join's offer reads (`Laws.State.JoinsFired`). `fires_after` is that
another join which fires at rest fires after such changes: an incoming flow of it is filled as it was, since an arrival
on that flow waits at the flow's target (`Laws.State.ParkedTargets`), which is the gateway listing it
(`Laws.IL.IncomingEnds`), so it was not consumed; the positions only lose entries, and the reach is monotone in them
(`reaches_iff`); and its conditions read the same variables at the same time, since no signal runs between two firings.
So its flows are chosen alike in its turn, and a condition that fails in a turn fails at rest already. -/

/-- `State.leastParked` reads an arrival on the flow it is asked. -/
theorem leastParked_flow {s : State} {scope : ScopeOccurrenceId} {element : ElementId} {flow : FlowId} {w : Parked}
    (found : s.leastParked scope element flow = some w) : w.flow = flow := by
  rw [leastParked_def] at found
  obtain ⟨p, first, made⟩ := Option.map_eq_some_iff.mp found
  subst made
  exact (first?_some (Option.filter_eq_some_iff.mp first).1).2.1.2.2

/-- Under `orderInvariant` a firing consumes arrivals on the incoming flows it lists. -/
theorem consumed_incoming {ctx : Ctx} {state : State} {incoming : List FlowId} {scope : ScopeOccurrenceId} {waiting : Parked}
    (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    (member : waiting ∈ Feature.Flow.consumed ctx state incoming scope) :
    waiting.flow ∈ incoming ∧ waiting.occurrence.scope = scope := by
  refine ⟨?_, (consumed_scope member).2⟩
  unfold Feature.Flow.consumed at member
  obtain ⟨flow, listed, found⟩ := List.mem_filterMap.mp member
  obtain ⟨element, _, least⟩ := Option.bind_eq_some_iff.mp found
  simp only [invariant] at least
  rw [leastParked_flow least]
  exact listed

/-- Queuing a completion changes nothing a parked join's offer reads. -/
theorem signalComplete_fired (fired : SlotKey → Prop) (s : State) (id : OccurrenceId) (leave : Leave) :
    JoinsFired fired s (Feature.Flow.signalComplete s id leave) ∧
      QueuesCompletions s (Feature.Flow.signalComplete s id leave) := by
  simp only [Feature.Flow.signalComplete, signal_eq]
  exact ⟨.same rfl rfl rfl rfl rfl rfl, ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, fun signal inside => by
    rw [List.mem_singleton.mp inside]; exact ⟨_, _, _, _, rfl⟩⟩⟩

/-- **What a join's firing changes** (DC16): an offer of a parked arrival, under `orderInvariant`, consumes arrivals of
its own join slot, where every flow it lists leads to it, and queues completions; a refusal changes nothing. -/
theorem join_changes {ctx : Ctx} {occurrence : Occurrence} {incoming : List FlowId} {gateway : ElementId} {s r : State}
    {ready : State → Bool} {flows : State → Except Failure (List FlowId)}
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (positive : ReachPositive s.reachIn)
    (targets : ParkedTargets ctx.program s.slots.parkedMap)
    (ends : ∀ flow ∈ incoming, ctx.program.target? flow = some gateway)
    (parked : s.slots.parkedMap.contains occurrence.id = true)
    (ran : Feature.Flow.join ctx occurrence incoming s ready flows = .ok r) :
    JoinsFired (· = { scope := occurrence.scope, element := gateway }) s r ∧ QueuesCompletions s r := by
  unfold Feature.Flow.join at ran
  split at ran
  rotate_left
  · cases ran
  split at ran
  · obtain ⟨selected, _, made⟩ := ok_bind ran
    cases made
    exact signalComplete_fired _ _ _ _
  simp only [parked, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, Bool.false_or, ite_true] at ran
  split at ran
  · cases ran
    exact ⟨.same rfl rfl rfl rfl rfl rfl, .refl _⟩
  obtain ⟨selected, _, made⟩ := ok_bind ran
  cases made
  rw [completeAll_eq]
  generalize consumedIs : Feature.Flow.consumed ctx s incoming occurrence.scope = consumed
  have own : ∀ w ∈ consumed, w ∈ s.slots.parked → joinSlotOf w = { scope := occurrence.scope, element := gateway } := by
    intro w inside here
    rw [← consumedIs] at inside
    obtain ⟨listed, scope⟩ := consumed_incoming invariant inside
    have target := (targets w here).target
    rw [ends _ listed] at target
    simp only [joinSlotOf, scope, Option.some.inj target]
  have taken := unpark_fired positive own
  refine ⟨?_, ?_⟩
  · simp only [Feature.Flow.signalComplete, signal_eq]
    exact ⟨taken.scopes, taken.records, taken.variables, taken.time, taken.resumes, taken.parked, taken.kept, taken.reach,
      taken.reachKept⟩
  simp only [Feature.Flow.signalComplete, signal_eq, unpark_eq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, _, List.append_assoc .., fun signal inside => ?_⟩
  rcases List.mem_append.mp inside with other | last
  · obtain ⟨id, _, rfl⟩ := List.mem_map.mp other
    exact ⟨_, _, _, _, rfl⟩
  · rw [List.mem_singleton.mp last]; exact ⟨_, _, _, _, rfl⟩

/-- **What an offer of a parked arrival changes** (`join_changes`), for the Gateway hook: an Exclusive Gateway only
completes, and an Event-Based one changes nothing. -/
theorem join_turn {ctx : Ctx} {header : Header} {payload : GatewayPayload} {occurrence : Occurrence} {s r : State}
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (positive : ReachPositive s.reachIn)
    (targets : ParkedTargets ctx.program s.slots.parkedMap)
    (ends : ∀ flow ∈ payload.incoming, ctx.program.target? flow = some header.id)
    (parked : s.slots.parkedMap.contains occurrence.id = true)
    (ran : Feature.Flow.arriveGateway ctx header payload occurrence s = .ok r) :
    JoinsFired (· = { scope := occurrence.scope, element := header.id }) s r ∧ QueuesCompletions s r := by
  unfold Feature.Flow.arriveGateway Feature.Flow.gatewayRun at ran
  split at ran <;> simp only [Option.getD_some, Option.getD_none] at ran
  · unfold Feature.Flow.exclusive at ran
    obtain ⟨chosen, _, ran⟩ := ok_bind ran
    split at ran
    · cases ran; exact signalComplete_fired _ _ _ _
    · cases ran
  · exact join_changes invariant positive targets ends parked ran
  · exact join_changes invariant positive targets ends parked ran
  · cases ran
    exact ⟨.same rfl rfl rfl rfl rfl rfl, .refl _⟩

section After

variable {ctx : Ctx} {fired : SlotKey → Prop} {s t : State} {scope : ScopeOccurrenceId} {gateway : ElementId}

/-- The flows a join slot that did not fire has filled are those it had. -/
theorem filled_after (change : JoinsFired fired s t) (apart : ¬ fired { scope, element := gateway })
    (targets : ParkedTargets ctx.program s.slots.parkedMap) {incoming : List FlowId}
    (ends : ∀ flow ∈ incoming, ctx.program.target? flow = some gateway) :
    Feature.Flow.filled t incoming scope = Feature.Flow.filled s incoming scope := by
  unfold Feature.Flow.filled
  refine List.filter_congr fun flow listed => ?_
  rw [Bool.eq_iff_iff, ← Std.ExtTreeMap.mem_iff_contains, ← Std.ExtTreeMap.mem_iff_contains]
  refine ⟨change.reach scope _, fun held => ?_⟩
  rcases change.reachKept scope _ held with stays | ⟨w, here, went, ⟨inScope, same⟩⟩
  · exact stays
  · cases same
    have target := (targets w here).target
    rw [ends _ listed] at target
    exact absurd (by rw [← inScope, Option.some.inj target]; exact went) apart

/-- Conditions read after such changes what they read before. -/
theorem evalContext_after (change : JoinsFired fired s t) (scope : ScopeOccurrenceId) :
    t.evalContext ctx.program scope = s.evalContext ctx.program scope := by
  rw [Laws.Hooks.evalContext_eq, Laws.Hooks.evalContext_eq, visible_congr change.scopes change.variables, change.time]

end After

/-- A join that fired for a parked arrival fires for one of the same gateway in a state where it is still ready and
chooses its flows alike. -/
theorem join_again {ctx : Ctx} {occurrence occurrence' : Occurrence} {incoming : List FlowId} {s t r : State}
    {ready ready' : State → Bool} {flows flows' : State → Except Failure (List FlowId)}
    (parkedS : s.slots.parkedMap.contains occurrence.id = true) (parkedT : t.slots.parkedMap.contains occurrence'.id = true)
    (arrived : occurrence'.incoming.isSome = true) (still : ready s = true → ready' t = true)
    (alike : flows' t = flows s) (alikeAfter : ∀ c c', flows' (t.unpark c') = flows (s.unpark c))
    (ran : Feature.Flow.join ctx occurrence incoming s ready flows = .ok r) (fires : r.batchSignals ≠ s.batchSignals) :
    ∃ r', Feature.Flow.join ctx occurrence' incoming t ready' flows' = .ok r' ∧ r'.batchSignals ≠ t.batchSignals := by
  obtain ⟨flow', arrives⟩ := Option.isSome_iff_exists.mp arrived
  have longer : ∀ {u v : State}, u.batchSignals.length < v.batchSignals.length → v.batchSignals ≠ u.batchSignals :=
    fun lt same => by rw [same] at lt; omega
  unfold Feature.Flow.join at ran ⊢
  simp only [arrives]
  split at ran
  rotate_left
  · cases ran
  split at ran
  · rename_i short
    obtain ⟨selected, chosen, made⟩ := ok_bind ran
    rw [ite_eq_left short, alike, chosen]
    exact ⟨_, rfl, longer (by rw [signalComplete_length]; omega)⟩
  rename_i several
  rw [ite_eq_right several]
  simp only [parkedS, parkedT, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, Bool.false_or, ite_true] at ran ⊢
  split at ran
  · cases ran; exact absurd rfl fires
  rename_i isReady
  obtain ⟨selected, chosen, _⟩ := ok_bind ran
  have readyT : ready' t = true := still (by simpa using isReady)
  simp only [readyT, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [alikeAfter (Feature.Flow.consumed ctx s incoming occurrence.scope), chosen]
  refine ⟨_, rfl, longer ?_⟩
  rw [signalComplete_length, completeAll_eq]
  simp only [List.length_append, unpark_batchSignals]
  omega

/-- **A gateway that fires at rest fires in its turn**: an offer that queued a signal in `s` queues one in every `t`
other joins' firings left (`JoinsFired`), for an arrival of the same join slot still parked there. Its conditions read
alike, so a turn's offer fails on no condition an offer at rest passed. -/
theorem fires_after {ctx : Ctx} {fired : SlotKey → Prop} {header : Header} {payload : GatewayPayload}
    {occurrence occurrence' : Occurrence} {s t r : State} (change : JoinsFired fired s t)
    (apart : ¬ fired { scope := occurrence.scope, element := header.id })
    (targets : ParkedTargets ctx.program s.slots.parkedMap)
    (ends : ∀ flow ∈ payload.incoming, ctx.program.target? flow = some header.id)
    (parkedS : s.slots.parkedMap.contains occurrence.id = true) (parkedT : t.slots.parkedMap.contains occurrence'.id = true)
    (beside : occurrence'.scope = occurrence.scope) (arrived : occurrence'.incoming.isSome = true)
    (ran : Feature.Flow.arriveGateway ctx header payload occurrence s = .ok r)
    (fires : r.batchSignals ≠ s.batchSignals) :
    ∃ r', Feature.Flow.arriveGateway ctx header payload occurrence' t = .ok r' ∧
      r'.batchSignals ≠ t.batchSignals := by
  have reads := evalContext_after (ctx := ctx) change occurrence.scope
  have unparked : ∀ (u : State) c, (u.unpark c).evalContext ctx.program occurrence.scope = u.evalContext ctx.program occurrence.scope :=
    fun u c => by
      have scopes : (u.unpark c).scopeMap = u.scopeMap := by rw [unpark_eq]
      have variables : (u.unpark c).variables = u.variables := by rw [unpark_eq]
      have time : (u.unpark c).logicalTimeMs = u.logicalTimeMs := by rw [unpark_eq]
      rw [Laws.Hooks.evalContext_eq, Laws.Hooks.evalContext_eq, visible_congr scopes variables, time]
  have full := filled_after change apart targets ends
  unfold Feature.Flow.arriveGateway Feature.Flow.gatewayRun at ran ⊢
  cases kind : payload.kind with
  | exclusive candidates default =>
    simp only [kind, Option.getD_some] at ran ⊢
    unfold Feature.Flow.exclusive at ran ⊢
    rw [beside, reads]
    obtain ⟨chosen, first, ran⟩ := ok_bind ran
    simp only [first, bind, Except.bind]
    split at ran
    · refine ⟨_, rfl, fun same => ?_⟩
      have grows := signalComplete_length t occurrence'.id (.flows [‹FlowId›])
      rw [same] at grows
      omega
    · cases ran
  | parallel =>
    simp only [kind, beside, Option.getD_some] at ran ⊢
    obtain ⟨r', made, grows⟩ := join_again parkedS parkedT arrived
      (ready' := fun parked => (Feature.Flow.filled parked payload.incoming occurrence.scope).length == payload.incoming.length)
      (flows' := fun _ => .ok payload.outgoing) (fun ready => by simp only [full]; exact ready) rfl (fun _ _ => rfl) ran fires
    exact ⟨r', made, grows⟩
  | inclusive candidates default =>
    simp only [kind, beside, Option.getD_some] at ran ⊢
    obtain ⟨r', made, grows⟩ := join_again parkedS parkedT arrived
      (ready' := fun parked =>
        let empty := payload.incoming.filter (!(Feature.Flow.filled parked payload.incoming occurrence.scope).contains ·)
        !Feature.Flow.reaches ctx header.id empty (Feature.Flow.positions ctx parked header.id occurrence.scope))
      (flows' := Feature.Flow.inclusiveFlows ctx candidates default payload.outgoing occurrence.scope)
      (fun ready => by
        simp only [Bool.not_eq_true'] at ready ⊢
        rw [full]
        exact unreached_mono (positions_after change) ready)
      (by unfold Feature.Flow.inclusiveFlows; rw [reads])
      (fun _ _ => by unfold Feature.Flow.inclusiveFlows; rw [unparked, unparked, reads]) ran fires
    exact ⟨r', made, grows⟩
  | eventBased instantiation =>
    simp only [kind] at ran
    cases ran
    exact absurd rfl fires

end Turn

end Kernel.Laws.Flow
