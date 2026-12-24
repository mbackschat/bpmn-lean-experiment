module

public import Queues
public import Waking
import all Kernel.State
import all Kernel.Laws.Admission.Profile
import all Kernel.IL.Types.Options
import all Kernel.Hooks
import all Kernel.Step.Context
import all Kernel.Laws.Step.Context
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk
import all Kernel.Feature.Flow

/-! Scratch (K5b Q3, second half): the hooks that choose flows.

`select`, an Exclusive Gateway and a leave by no job read at most the conditions of the element's flows, seen from where the occurrence
runs, and add to the running micro-step's batches alone. `Posts` is the class, `Posts.runs_at` its one footprint lemma, in success and
in failure. The state-reading options that would make a leave depend on its siblings (`rootOutputsRerun`, `conditionOrder`) are the
standards' under the order-invariant schedule, by admission (`Wired.options`). -/

@[expose] public section

namespace K5bLeaves

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit Walked VisitRun Visit)
open Kernel.Laws.IL (SameAt)
open Kernel.Feature.Flow
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State}

/-! ## A hook that adds to the batches alone -/

/-- `g` changes the running micro-step's own part alone, and changes it alike from states that hold the same there. -/
structure Batched (g : State → State) : Prop where
  rest : ∀ c, c ≠ .running → ∀ s, Cell.Agree c s (g s)
  running : ∀ s s', Cell.running.Agree s s' → Cell.running.Agree (g s) (g s')

/-- `f` adds to the batches what it picks from the cells `R`, or fails as they say, and does nothing else. -/
structure Posts (f : State → Outcome) (R : Cell → Prop) (pick : State → Except Failure (State → State)) : Prop where
  runs : ∀ s, f s = (pick s).map (· s)
  seen : ∀ s s', (∀ c, R c → c.Agree s s') → pick s' = pick s
  batched : ∀ s g, pick s = .ok g → Batched g

/-- **The footprint of the class**, in success and in failure, from any state. -/
theorem Posts.runs_at {f : State → Outcome} {R : Cell → Prop} {pick : State → Except Failure (State → State)} (posts : Posts f R pick)
    (Holds : State → Prop) (s : State) : Runs Holds (lift f) (queueCells R) s := by
  refine ⟨fun s' _ agree t a ran => ?_, fun s' _ agree e ran => ?_⟩
  · have same := posts.seen s s' fun c reads => agree c (.inr reads)
    rw [lift_ok, posts.runs] at ran
    cases found : pick s with
    | error e => rw [found] at ran; cases ran
    | ok g =>
      rw [found] at ran
      cases ran
      have batched := posts.batched s g found
      refine ⟨g s', by rw [lift_ok, posts.runs, same, found]; rfl, fun c => ⟨fun written _ => ?_, fun other => ⟨batched.rest c other s, batched.rest c other s'⟩⟩⟩
      cases (show c = .running from written)
      exact batched.running _ _ (agree _ (.inl rfl))
  · have same := posts.seen s s' fun c reads => agree c (.inr reads)
    refine ⟨e, ?_⟩
    unfold lift at ran ⊢
    rw [posts.runs] at ran ⊢
    rw [same]
    cases found : pick s with
    | error e' => rw [found] at ran; exact ran
    | ok made => rw [found] at ran; cases ran

theorem batched_id : Batched id := ⟨fun c _ s => .refl c s, fun _ _ run => run⟩

theorem batched_signal (signal : Signal) : Batched (·.signal signal) :=
  ⟨fun c other s => signal_agree c s signal other, fun _ _ run => signal_running run⟩

theorem batched_emit (flows : List FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) : Batched (·.emit flows scope source) := by
  refine ⟨fun c other s => ?_, fun s s' run => ?_⟩
  · cases c <;> first | exact (other rfl).elim | (simp only [Cell.Agree, seatIn, emit_eq])
  · simp only [Cell.Agree, runningOf, emit_eq, Prod.mk.injEq] at run ⊢
    exact ⟨run.1, run.2.1, by rw [run.2.2.1], run.2.2.2.1, run.2.2.2.2.1, run.2.2.2.2.2.1, run.2.2.2.2.2.2⟩

/-! ## The names a choice reads -/

/-- The names the conditions of `flows` read, as admission's account lists an element's (`Kernel.footprint`). -/
def conditionsOf (program : Program) (flows : List FlowId) : NameSet :=
  (flows.filterMap fun flow => (program.flow? flow).bind (·.condition)).foldl (fun found condition => found.union (expressionReads condition)) {}

theorem union_every {names : NameSet} : ∀ {conditions : List Expression}, names.all = true ∨ (∃ one ∈ conditions, (expressionReads one).all = true) →
    (conditions.foldl (fun found condition => found.union (expressionReads condition)) names).all = true
  | [], held => held.elim id fun found => by obtain ⟨_, inside, _⟩ := found; cases inside
  | first :: rest, held => by
    refine union_every (conditions := rest) ?_
    rcases held with every | ⟨one, inside, every⟩
    · exact .inl (by simp [NameSet.union, every])
    · rcases List.mem_cons.mp inside with rfl | later
      · exact .inl (by simp [NameSet.union, every])
      · exact .inr ⟨one, later, every⟩

theorem union_held {name : String} {names : NameSet} : ∀ {conditions : List Expression}, Laws.IL.Holds names name ∨ (∃ one ∈ conditions, Laws.IL.Holds (expressionReads one) name) →
    Laws.IL.Holds (conditions.foldl (fun found condition => found.union (expressionReads condition)) names) name
  | [], held => held.elim id fun found => by obtain ⟨_, inside, _⟩ := found; cases inside
  | first :: rest, held => by
    refine union_held (conditions := rest) ?_
    rcases held with held | ⟨one, inside, held⟩
    · exact .inl (Laws.IL.NameSet.union_holds (.inl held))
    · rcases List.mem_cons.mp inside with rfl | later
      · exact .inl (Laws.IL.NameSet.union_holds (.inr held))
      · exact .inr ⟨one, later, held⟩

/-- Two contexts that read alike at the names of the flows' conditions choose alike among them. -/
theorem condition_same (declared : Laws.Hooks.Declared ctx) {flows : List FlowId} {context : EvalContext} {variables : List (String × Value)}
    (same : SameAt (conditionsOf ctx.program flows) context.variables variables) {flow : FlowId} (inside : flow ∈ flows) :
    condition ctx { context with variables } flow = condition ctx context flow := by
  unfold condition
  cases found : ctx.program.flow? flow with
  | none => rfl
  | some record =>
    dsimp only
    cases conditioned : record.condition with
    | none => rfl
    | some body =>
      dsimp only
      have listed : body ∈ flows.filterMap fun flow => (ctx.program.flow? flow).bind (·.condition) :=
        List.mem_filterMap.mpr ⟨flow, inside, by rw [found]; exact conditioned⟩
      rw [declared.expression (same.of (fun every => union_every (.inr ⟨body, listed, every⟩)) fun name held => union_held (.inr ⟨body, listed, held⟩))]

theorem holding_same {one two : EvalContext} : ∀ {flows : List FlowId}, (∀ flow ∈ flows, condition ctx two flow = condition ctx one flow) →
    holding ctx two flows = holding ctx one flows
  | [], _ => rfl
  | flow :: rest, same => by
    unfold holding
    rw [same flow (List.mem_cons_self ..), holding_same fun other inside => same other (List.mem_cons_of_mem _ inside)]

theorem firstTrue_same {one two : EvalContext} : ∀ {flows : List FlowId}, (∀ flow ∈ flows, condition ctx two flow = condition ctx one flow) →
    firstTrue ctx two flows = firstTrue ctx one flows
  | [], _ => rfl
  | flow :: rest, same => by
    unfold firstTrue
    rw [same flow (List.mem_cons_self ..), firstTrue_same fun other inside => same other (List.mem_cons_of_mem _ inside)]

theorem ownFlows_same (declared : Laws.Hooks.Declared ctx) {element : Element} {context : EvalContext} {variables : List (String × Value)}
    (same : SameAt (conditionsOf ctx.program element.outgoing) context.variables variables) :
    ownFlows ctx element { context with variables } = ownFlows ctx element context := by
  unfold ownFlows inclusiveChoice
  dsimp only
  rw [holding_same fun flow inside => condition_same declared same (List.mem_filter.mp inside).1]

/-! ## Telling a choice -/

/-- What a choice at `place` does: it reads the names of its conditions around the place, where its work goes on. -/
def choosingEffect (place : Place) (names : NameSet) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads cell := Laws.IL.Holds names cell.2
  writes _ := False
  removes _ := False
  places := (· = place)

/-- One of the unit's visits reads `name` in its run. -/
def Asks (program : Program) (unit : WorkUnit) (name : String) : Prop :=
  ∃ visit chain run, Walked program unit visit chain ∧ VisitRun program unit.walk visit run ∧ Laws.IL.Holds run.reads name

/-- A visit that runs `element` through reads the names of its outgoing conditions. -/
theorem run_asks {program : Program} {element : Element} {name : String} (held : Laws.IL.Holds (conditionsOf program element.outgoing) name) :
    Laws.IL.Holds (Laws.Flow.runFootprint program element).reads name := by
  show Laws.IL.Holds (footprint program element).reads name
  unfold footprint
  exact Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inr held)))

theorem choosing_told {names : ElementId → String → Prop} {program : Program} {place : Place} (stands : place.scope ∈ s.scopeMap) (asked : NameSet) (unit : UnitKey) :
    Told names program unit s (choosingEffect place asked) (queueCells (EvalAt place.scope asked)) :=
  queued_told fun c read => by
    cases read with
    | clock => exact .clock
    | seen read =>
      cases read with
      | scope above => exact .placed (place := place) rfl stands (.scope above)
      | binding above held => exact .binding (place := place) rfl stands above held

theorem choosing_sound {program : Program} {place : Place} {asked : NameSet} {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {unit : WorkUnit}
    (asks : ∀ name, Laws.IL.Holds asked name → Asks program unit name) :
    Kernel.Proofs.Concurrency.Bridge.Sound program bounded (unit.account program) (choosingEffect place asked) where
  reads cell held := by
    obtain ⟨visit, chain, run, walked, ran, reads⟩ := asks cell.2 held
    exact ⟨run, ⟨visit, chain, walked, .inl ran⟩, reads⟩
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws _ removed := removed.elim

/-- **What Q3 asks of a hook of the class that chooses among flows.** -/
theorem Posts.held {f : State → Outcome} {place : Place} {asked : NameSet} {pick : State → Except Failure (State → State)}
    (posts : Posts f (EvalAt place.scope asked) pick) {names : ElementId → String → Prop} {program : Program} (stands : place.scope ∈ s.scopeMap) (Holds : State → Prop) :
    Runs Holds (lift f) (queueCells (EvalAt place.scope asked)) s ∧
      (∀ unit, Told names program unit s (choosingEffect place asked) (queueCells (EvalAt place.scope asked))) ∧
      ∀ bounded unit, (∀ name, Laws.IL.Holds asked name → Asks program unit name) →
        Kernel.Proofs.Concurrency.Bridge.Sound program bounded (unit.account program) (choosingEffect place asked) :=
  ⟨posts.runs_at Holds s, choosing_told stands asked, fun _ _ => choosing_sound⟩

/-! ## The registered hooks -/

/-- **`select` picks nothing**: the standards order evaluates a completion's conditions after its outputs, in `outflow`. -/
theorem select_idle (wired : Wired ctx) (occurrence : Occurrence) (leave : Leave) (s : State) : Registry.hooks.select ctx occurrence leave s = .ok leave := by
  rw [Laws.Registry.hooks_select]
  unfold select
  rw [show ctx.program.options.conditionOrder = .afterOutputs by rw [wired.options]; rfl]

/-- An Exclusive Gateway reads its candidates' conditions and queues its own completion. -/
theorem exclusive_posts (wired : Wired ctx) (header : Header) (payload : GatewayPayload) (occurrence : Occurrence) {candidates : List FlowId} {default : Option FlowId}
    (kind : payload.kind = .exclusive candidates default) :
    Posts (Registry.hooks.arriveGateway ctx header payload occurrence) (EvalAt occurrence.scope (conditionsOf ctx.program candidates)) fun s =>
      match firstTrue ctx (s.evalContext ctx.program occurrence.scope) candidates with
      | .error e => .error e
      | .ok chosen => match chosen <|> default with
        | some flow => .ok (·.signal (.complete occurrence.id (.flows [flow]) (.values []) .outward))
        | none => .error (.rolledBack "exclusive-gateway-no-outgoing-flow") := by
  rw [Laws.Registry.hooks_arriveGateway]
  refine ⟨fun s => ?_, fun s s' agree => ?_, fun s g picked => ?_⟩
  · unfold arriveGateway gatewayRun
    rw [kind]
    dsimp only [Option.getD_some]
    unfold exclusive
    cases firstTrue ctx (s.evalContext ctx.program occurrence.scope) candidates with
    | error => rfl
    | ok chosen => simp only [bind, Except.bind]; cases chosen <|> default <;> rfl
  · obtain ⟨variables, same, reads⟩ := evalContext_sameAt (program := ctx.program) agree
    rw [same, firstTrue_same fun flow inside => condition_same wired.declared reads inside]
  · split at picked
    · cases picked
    · split at picked <;> cases picked
      exact batched_signal _

/-- Under the order-invariant schedule no leave is refused for the last path it might be. -/
theorem rerun_none (wired : Wired ctx) (occurrence : Occurrence) (s : State) : endsByRerun ctx occurrence s = false := by
  unfold endsByRerun Ctx.rerunsOutputs
  rw [show ctx.program.options.rootOutputsRerun = .none by rw [wired.options]; rfl, Bool.and_false]

/-- **A leave that stands no `asyncAfter` job** reads the conditions of its element's outgoing flows, or none where its completion named
the flows, and emits one token a flow. -/
theorem outflow_posts (wired : Wired ctx) (declaredOrder : ∀ s id, ctx.takeOrder s id = .declared) (occurrence : Occurrence) (leave : Leave)
    (jobless : leavesByJobs ctx occurrence = false) :
    Posts (Registry.hooks.outflow ctx occurrence leave)
      (EvalAt occurrence.scope (conditionsOf ctx.program (((ctx.program.element? occurrence.element).map (·.outgoing)).getD []))) fun s =>
      match leave with
      | .flows selected => .ok (·.emit (queued ctx false selected) occurrence.scope (leaveSource occurrence))
      | .raised => .error (.semanticFailure .invariant "outflow-of-raised-occurrence")
      | .outgoing => match ctx.program.element? occurrence.element with
        | none => .error (.semanticFailure .invariant "outflow-without-element")
        | some element => (ownFlows ctx element (s.evalContext ctx.program occurrence.scope)).map fun selected =>
            (·.emit (queued ctx false selected) occurrence.scope (leaveSource occurrence)) := by
  have leaves : ∀ selected (s : State), leaveBy ctx occurrence selected s = .ok (s.emit (queued ctx false selected) occurrence.scope (leaveSource occurrence)) := fun selected s => by
    unfold leaveBy
    rw [declaredOrder, jobless]
    rfl
  rw [Laws.Registry.hooks_outflow]
  refine ⟨fun s => ?_, fun s s' agree => ?_, fun s g picked => ?_⟩
  · unfold outflow
    cases leave with
    | raised => rfl
    | flows selected => dsimp only; rw [rerun_none wired, Bool.and_false, leaves]; rfl
    | outgoing =>
      dsimp only
      cases ctx.program.element? occurrence.element with
      | none => rfl
      | some element =>
        dsimp only
        rw [rerun_none wired, Bool.and_false]
        simp only [Bool.false_eq_true, ite_false, leaves]
        cases ownFlows ctx element (s.evalContext ctx.program occurrence.scope) <;> rfl
  · cases leave with
    | raised => rfl
    | flows => rfl
    | outgoing =>
      cases located : ctx.program.element? occurrence.element with
      | none => rfl
      | some element =>
        rw [located] at agree
        obtain ⟨variables, same, reads⟩ := evalContext_sameAt (program := ctx.program) agree
        simp only [located]
        rw [same, ownFlows_same wired.declared reads]
  · cases leave with
    | raised => cases picked
    | flows => cases picked; exact batched_emit _ _ _
    | outgoing =>
      dsimp only at picked
      split at picked
      · cases picked
      · cases chosen : ownFlows ctx _ (s.evalContext ctx.program occurrence.scope) with
        | error => rw [chosen] at picked; cases picked
        | ok => rw [chosen] at picked; cases picked; exact batched_emit _ _ _

/-- Every context an input's closure runs in takes a leave's flows in declaration order under the order-invariant schedule. -/
theorem taken_declared {program : Program} (invariant : program.options.branchSchedule = .orderInvariant) (hooks : Hooks) (before : Option State) (input : Input) :
    ∀ s id, (Laws.Step.inputCtx hooks program before input).takeOrder s id = .declared := by
  intro s id
  rw [Laws.Step.inputCtx_orderInvariant invariant]
  cases input <;> simp only [Laws.Step.inputCtx, Step.withTakeOrder, Step.issuerContext, Step.context, invariant]

end K5bLeaves

#print axioms K5bLeaves.exclusive_posts
#print axioms K5bLeaves.outflow_posts
#print axioms K5bLeaves.Posts.held
#print axioms K5bLeaves.run_asks
