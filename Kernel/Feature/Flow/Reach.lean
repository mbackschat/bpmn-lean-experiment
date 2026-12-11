module

public import Kernel.Hooks

/-! # Flow: the Inclusive join's reach

Whether a token still upstream in a scope occurrence can reach an empty incoming flow of an Inclusive join (BPMN 2.0.2
§13.4.3, Table 13.3): the flows each position continues on (`successors`, `leaving`, Links included), the search over
them (`reaches`), and the positions a join reads off the reach index (`positions`). Part of `Kernel.Feature.Flow`, which
re-exports it; its laws are `Kernel.Laws.Flow`'s and `Kernel.Laws.Flow.Reach`'s.
-/

public section

namespace Kernel.Feature.Flow

/-- The flows a position held by `element` continues on: its outgoing flows and, under the standards reach, its Boundary
Events' flows, since an attached Event can still fire (BPMN 2.0.2 §10.5.4); CIB's `isReachable` follows outgoing
transitions only (CIB-INT-0020). -/
def leaving (ctx : Ctx) (element : Element) : List FlowId :=
  match element.envelope?, ctx.program.options.inclusiveJoinReach with
  | some envelope, .withBoundaries => envelope.outgoing ++ envelope.boundaries.flatMap (·.outgoing)
  | some envelope, .outgoingOnly => envelope.outgoing
  | none, _ => element.outgoing

/-- The Link catch Events named `name` on the level of `header`'s element. -/
def linkCatches (program : Program) (header : Header) (name : String) : List (Header × EventPayload) :=
  (program.siblings header).filterMap fun element =>
    element.event?.bind fun (header, payload) =>
      if payload.linkCatch? == some name then some (header, payload) else none

/-- The flows a token continues on after reaching `element`; a throwing Link continues at its catching Links. -/
def successors (ctx : Ctx) (element : Element) : List FlowId :=
  match element.event?.bind fun (header, payload) => payload.linkThrow?.map (header, ·) with
  | some (header, name) => (linkCatches ctx.program header name).flatMap (·.2.outgoing)
  | none => leaving ctx element

/-- The flows a token on `flow` continues on in the reach query: none past the join `gateway`, and none after a flow
the program does not declare. -/
def reachNext (ctx : Ctx) (gateway : ElementId) (flow : FlowId) : List FlowId :=
  match ctx.program.target? flow with
  | some target => if target == gateway then [] else ((ctx.program.element? target).map (successors ctx)).getD []
  | none => []

/-- The search behind `reaches`: the flows of `frontier` in order, each expanded once, `seen` holding those expanded.
It needs no fuel: an expansion marks a declared flow seen, so fewer declared flows are unseen, and a flow already seen
or one the program does not declare, which leads nowhere, only shrinks the frontier; a duplicate entry costs one
membership test. A fuel figure answered "reachable" once exhausted, which kept a join waiting behind enough parked
duplicates (DC3). -/
def reachSearch (ctx : Ctx) (gateway : ElementId) (targets : List FlowId) (seen frontier : List FlowId) : Bool :=
  match frontier with
  | [] => false
  | flow :: rest =>
    if targets.contains flow then true
    else if _old : seen.contains flow then reachSearch ctx gateway targets seen rest
    else if _declared : (ctx.program.flows.map (·.id)).contains flow then
      reachSearch ctx gateway targets (flow :: seen) (rest ++ reachNext ctx gateway flow)
    else reachSearch ctx gateway targets seen rest
termination_by ((ctx.program.flows.map (·.id)).countP (fun declared => !seen.contains declared), frontier.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    have declared : flow ∈ ctx.program.flows.map (·.id) := by simpa using _declared
    generalize ctx.program.flows.map (·.id) = flows at declared ⊢
    induction flows with
    | nil => cases declared
    | cons head tail ih =>
      rw [List.countP_cons, List.countP_cons]
      by_cases same : head = flow
      · subst same
        have le : tail.countP (fun declared => !(head :: seen).contains declared) ≤
            tail.countP (fun declared => !seen.contains declared) :=
          List.countP_mono_left fun x _ unseen => by simp_all
        simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true, _old] at le ⊢
        simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
        omega
      · have inTail : flow ∈ tail := by
          rcases List.mem_cons.mp declared with first | rest
          · exact absurd first.symm same
          · exact rest
        have step := ih inTail
        have unchanged : (!(flow :: seen).contains head) = !seen.contains head := by simp [same]
        rw [unchanged]
        omega
  · exact Prod.Lex.right _ (by simp)

/-- Whether a token on one of `start` can reach one of `targets` without passing through `gateway`: the set of flows
reachable from `start` holds a target, so it answers from the members of `start` alone, and from more members at
least as much (`Laws.Flow.reaches_mono`). -/
def reaches (ctx : Ctx) (gateway : ElementId) (targets start : List FlowId) : Bool :=
  reachSearch ctx gateway targets [] start

/-- The flows a position held at `id` continues on: at `gateway` itself, the join whose reach is asked, the join's own
incoming flows, as CIB reads an execution standing at the join as one that can reach it (`isReachable` of an activity
and itself, `InclusiveGatewayActivityBehavior.java:141-143`), which only a job at the join is, its `asyncBefore` job
waiting with the arrival or its `asyncAfter` job (R-36); at any other element its successors; at a boundary, which only
the boundary's `asyncAfter` job holds (`OpenItem.positionElement`), the boundary's own flows, from which CIB's job
execution continues (`canReachActivity`, `:132-138`). -/
def positionFlows (ctx : Ctx) (gateway id : ElementId) : List FlowId :=
  if id == gateway then ((ctx.program.element? gateway).map (·.incoming)).getD []
  else
    match ctx.program.element? id with
    | some element => successors ctx element
    | none => ((ctx.program.boundary? id).map (·.2.outgoing)).getD []

/-- The flows a position of key `key` continues on: a flow its own, an element or boundary as `positionFlows` reads it,
and a parked arrival its flow target's successors, none when that is `gateway`, the join whose reach is asked. -/
def reachFlows (ctx : Ctx) (gateway : ElementId) : ReachKey → List FlowId
  | .flow sequenceFlow => [sequenceFlow]
  | .element element => positionFlows ctx gateway element
  | .parked sequenceFlow => reachNext ctx gateway sequenceFlow

/-- The flows from which the remaining work of scope occurrence `scope` continues, excluding the tokens parked at
`gateway`: queued tokens, the elements of open items and child scope occurrences, tokens parked at other joins, the
held occurrences and the compensation runs' resumes, by the flows each continues on. Read off the reach indexes
(`State.reachIn` and `Compensations.resumes`, DC21), so one read costs the scope occurrence's distinct position keys,
not its positions; as a set, the flows of every position of `scope` (`Laws.Flow.Reach.positions_mem`). A passive item keeps nothing alive and is no
position; an attached item, a boundary's or an Event-Based Gateway arm's subscription, is a position of its host
(`OpenItem.positionElement`), which covers a boundary's flows as far as `leaving` follows them. -/
def positions (ctx : Ctx) (state : State) (gateway : ElementId) (scope : ScopeOccurrenceId) : List FlowId :=
  ((state.reachIn.getD scope ∅).keys ++ (state.slots.compensation.resumes.getD scope ∅).keys).flatMap (reachFlows ctx gateway)

end Kernel.Feature.Flow
