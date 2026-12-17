module

public import Kernel.Feature.Flow.Reach
public import Kernel.Laws.IL.Types
public import Kernel.Laws.State.Tokens
public import Kernel.Laws.State.Reached
public import Kernel.Laws.State.JoinsFired
import all Kernel.Feature.Flow.Reach

/-! # Laws of flow: the reach search and the reach indexes' positions

What `Kernel.Feature.Flow.Reach` computes, which `Kernel.Laws.Flow` re-exports: the catching Links lie on the throwing
Link's level (`linkCatches_siblings`), and the reach search answers exactly whether a path leads to a target
(`reaches_iff`). `Feature.Flow.positions` reads a scope occurrence's positions off the reach indexes (`State.reachIn`,
`Compensations.resumes`). In every state the indexes count (`Laws.State.ReachCounted`, `Laws.State.ResumesCounted`) and
the token index indexes (`Laws.State.TokensIndexed`), it holds the same flows as the scan of every position it replaced
(`positionsScan`, `positions_mem`), so the reach query answers alike (`reaches_congr`). A suspended occurrence
of the slots is a position (`suspended_mem_positions`), so it keeps a join waiting while it can reach an empty input
(`suspended_keeps_waiting`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Flow

open Kernel Kernel.Feature.Flow Kernel.Laws.State

/-- The catching Links `Feature.Flow.linkCatches` finds lie on the throwing Link's level. -/
theorem linkCatches_siblings {program : Program} {header found : Header} {name : String} {payload : EventPayload}
    (member : (found, payload) ∈ Feature.Flow.linkCatches program header name) :
    ∃ link ∈ program.siblings header, link.event? = some (found, payload) := by
  obtain ⟨link, inside, made⟩ := List.mem_filterMap.mp member
  refine ⟨link, inside, ?_⟩
  cases event : link.event? with
  | none => simp [event] at made
  | some pair =>
    simp only [event, Option.bind_some] at made
    split at made
    · cases made; rfl
    · cases made


/-! ## The reach search (DC3) and suspended positions (DC19)

`Feature.Flow.reaches` answers exactly whether a path of `reachNext` steps leads from a member of its start list to a
target (`reaches_iff`), so it answers from the members of the start list alone: more members answer at least as much
(`reaches_mono`) and duplicates change nothing (`reaches_congr`). Before DC3 a fuel figure bounded the search, and an
exhausted fuel answered "reachable" whatever the graph, which no such law admits. `ReachPath` is the search's own step
relation; relating it to `CanReach` (`Kernel.Laws.Flow.Rules`) is the proof wave's. That a suspended occurrence of the
slots is a position, read off the reach index, follows below. -/

section Reach

open Kernel.Feature.Flow

/-- A path of the reach query's steps from `flow` to `target`, passing no join `gateway`. -/
inductive ReachPath (ctx : Ctx) (gateway : ElementId) : FlowId → FlowId → Prop where
  | here (flow : FlowId) : ReachPath ctx gateway flow flow
  | step {flow after target : FlowId} :
      after ∈ reachNext ctx gateway flow → ReachPath ctx gateway after target → ReachPath ctx gateway flow target

/-- A flow the program does not declare leads nowhere. -/
theorem reachNext_undeclared {ctx : Ctx} {gateway : ElementId} {flow : FlowId}
    (undeclared : ¬(ctx.program.flows.map (·.id)).contains flow = true) : reachNext ctx gateway flow = [] := by
  simp [reachNext, Laws.IL.target?_undeclared undeclared]

/-- Some target is at the end of a path from `start`. -/
def ReachLeads (ctx : Ctx) (gateway : ElementId) (targets : List FlowId) (start : FlowId) : Prop :=
  ∃ target ∈ targets, ReachPath ctx gateway start target

/-- What the search answers "reachable" for is reachable: some frontier flow leads to a target. -/
theorem reachSearch_sound {ctx : Ctx} {gateway : ElementId} {targets seen frontier : List FlowId}
    (found : reachSearch ctx gateway targets seen frontier = true) :
    ∃ start ∈ frontier, ReachLeads ctx gateway targets start := by
  fun_induction reachSearch ctx gateway targets seen frontier with
  | case1 => simp at found
  | case2 _ flow rest hit => exact ⟨flow, by simp, flow, by simpa using hit, .here flow⟩
  | case3 _ flow rest _ _ ih =>
    obtain ⟨start, mem, leads⟩ := ih found
    exact ⟨start, List.mem_cons_of_mem _ mem, leads⟩
  | case4 _ flow rest _ _ _ ih =>
    obtain ⟨start, mem, leads⟩ := ih found
    obtain ⟨target, isTarget, path⟩ := leads
    rcases List.mem_append.mp mem with inRest | after
    · exact ⟨start, List.mem_cons_of_mem _ inRest, target, isTarget, path⟩
    · exact ⟨flow, by simp, target, isTarget, .step after path⟩
  | case5 _ flow rest _ _ _ ih =>
    obtain ⟨start, mem, leads⟩ := ih found
    exact ⟨start, List.mem_cons_of_mem _ mem, leads⟩

/-- What the search answers "unreachable" for is unreachable: when it ends without a target, no path from a seen or
frontier flow reaches one, given that no seen flow is a target and every step out of a seen flow lands on a seen flow,
a frontier flow or a non-target flow that leads nowhere. -/
theorem reachSearch_complete {ctx : Ctx} {gateway : ElementId} {targets seen frontier : List FlowId}
    (missed : reachSearch ctx gateway targets seen frontier = false)
    (seenFree : ∀ flow ∈ seen, flow ∉ targets)
    (closed : ∀ flow ∈ seen, ∀ after ∈ reachNext ctx gateway flow,
      after ∈ seen ∨ after ∈ frontier ∨ (reachNext ctx gateway after = [] ∧ after ∉ targets)) :
    ∀ start, (start ∈ seen ∨ start ∈ frontier) → ∀ target, ReachPath ctx gateway start target → target ∉ targets := by
  fun_induction reachSearch ctx gateway targets seen frontier with
  | case1 seen =>
    -- Every path from a seen flow stays among seen flows and dead ends, none a target.
    have safe : ∀ start target, ReachPath ctx gateway start target →
        start ∈ seen ∨ (reachNext ctx gateway start = [] ∧ start ∉ targets) → target ∉ targets := by
      intro start target path
      induction path with
      | here flow =>
        rintro (mem | ⟨_, free⟩)
        · exact seenFree flow mem
        · exact free
      | step after _ ih =>
        rintro (mem | ⟨dead, _⟩)
        · rcases closed _ mem _ after with seenAfter | none | dead
          · exact ih (.inl seenAfter)
          · simp at none
          · exact ih (.inr dead)
        · simp [dead] at after
    intro start inSome target path
    exact safe start target path (.inl (by simpa using inSome))
  | case2 => simp at missed
  | case3 seen flow rest _ old ih =>
    have inSeen : flow ∈ seen := by simpa using old
    intro start inSome
    refine ih missed seenFree (fun x mem after step => ?_) start ?_
    · rcases closed x mem after step with s | f | d
      · exact .inl s
      · rcases List.mem_cons.mp f with same | r
        · exact .inl (same ▸ inSeen)
        · exact .inr (.inl r)
      · exact .inr (.inr d)
    · rcases inSome with s | f
      · exact .inl s
      · rcases List.mem_cons.mp f with same | r
        · exact .inl (same ▸ inSeen)
        · exact .inr r
  | case4 seen flow rest hit _ _ ih =>
    have free : flow ∉ targets := by simpa using hit
    intro start inSome
    refine ih missed ?_ (fun x mem after step => ?_) start ?_
    · intro x mem
      rcases List.mem_cons.mp mem with same | s
      · exact same ▸ free
      · exact seenFree x s
    · rcases List.mem_cons.mp mem with same | s
      · subst same
        exact .inr (.inl (List.mem_append_right _ step))
      · rcases closed x s after step with s' | f | d
        · exact .inl (List.mem_cons_of_mem _ s')
        · rcases List.mem_cons.mp f with same | r
          · exact .inl (same ▸ List.mem_cons_self)
          · exact .inr (.inl (List.mem_append_left _ r))
        · exact .inr (.inr d)
    · rcases inSome with s | f
      · exact .inl (List.mem_cons_of_mem _ s)
      · rcases List.mem_cons.mp f with same | r
        · exact .inl (same ▸ List.mem_cons_self)
        · exact .inr (List.mem_append_left _ r)
  | case5 seen flow rest hit _ undeclared ih =>
    have free : flow ∉ targets := by simpa using hit
    have dead : reachNext ctx gateway flow = [] := reachNext_undeclared undeclared
    intro start inSome target path
    -- The undeclared flow leads nowhere, so a path from it ends where it starts.
    have fromDead : start = flow → target ∉ targets := by
      rintro rfl
      cases path with
      | here => exact free
      | step after _ => simp [dead] at after
    refine (Classical.em (start = flow)).elim fromDead fun other => ?_
    refine ih missed seenFree (fun x mem after step => ?_) start ?_ target path
    · rcases closed x mem after step with s | f | d
      · exact .inl s
      · rcases List.mem_cons.mp f with same | r
        · exact .inr (.inr (same ▸ ⟨dead, free⟩))
        · exact .inr (.inl r)
      · exact .inr (.inr d)
    · rcases inSome with s | f
      · exact .inl s
      · rcases List.mem_cons.mp f with same | r
        · exact absurd same other
        · exact .inr r

/-- `reaches` answers exactly whether some member of `start` leads to a target. -/
theorem reaches_iff {ctx : Ctx} {gateway : ElementId} {targets start : List FlowId} :
    reaches ctx gateway targets start = true ↔ ∃ flow ∈ start, ReachLeads ctx gateway targets flow := by
  constructor
  · exact reachSearch_sound
  · rintro ⟨flow, mem, leads⟩
    obtain ⟨target, isTarget, path⟩ := leads
    cases answer : reaches ctx gateway targets start with
    | true => rfl
    | false =>
      exact absurd isTarget (reachSearch_complete answer (by simp) (by simp) flow (.inr mem) target path)

/-- **Monotone reach (DC3).** A start list holding at least the members of another answers "reachable" whenever that
one does, so more positions never let a join fire that fewer would keep waiting. -/
theorem reaches_mono {ctx : Ctx} {gateway : ElementId} {targets start more : List FlowId}
    (sub : ∀ flow ∈ start, flow ∈ more) (reached : reaches ctx gateway targets start = true) :
    reaches ctx gateway targets more = true := by
  obtain ⟨flow, mem, leads⟩ := reaches_iff.mp reached
  exact reaches_iff.mpr ⟨flow, sub flow mem, leads⟩

/-- Start lists with the same members answer alike: a duplicate entry changes nothing, the defect class DC3 removed. -/
theorem reaches_congr {ctx : Ctx} {gateway : ElementId} {targets start other : List FlowId}
    (same : ∀ flow, flow ∈ start ↔ flow ∈ other) :
    reaches ctx gateway targets start = reaches ctx gateway targets other := by
  cases answer : reaches ctx gateway targets start with
  | true => exact (reaches_mono (fun flow mem => (same flow).mp mem) answer).symm
  | false =>
    cases answer' : reaches ctx gateway targets other with
    | false => rfl
    | true => rw [reaches_mono (fun flow mem => (same flow).mpr mem) answer'] at answer; cases answer

/-- A start list that repeats one flow answers as that flow alone, however many times it repeats. -/
theorem reaches_duplicate {ctx : Ctx} {gateway : ElementId} {targets : List FlowId} (flow : FlowId) :
    reaches ctx gateway targets [flow, flow] = reaches ctx gateway targets [flow] :=
  reaches_congr fun _ => by simp

end Reach

/-- The flows a suspended occurrence leaves on once its wait ends, read as the join `gateway` reads a position at its
element (`positionFlows`). -/
def suspendedFlows (ctx : Ctx) (gateway : ElementId) (waiting : Suspended) : List FlowId :=
  match waiting.leave with
  | .outgoing => positionFlows ctx gateway waiting.element
  | .flows selected => selected
  | .raised => []

/-- The flows from which the remaining work of scope occurrence `scope` continues, by a scan of every position:
queued tokens, the open items by their keys (an `after` job's flow, any other at its position element, an attached
item's host: `OpenItem.reachKey`), child scope occurrences at their elements, tokens parked at joins other than
`gateway`, and the suspended occurrences of the slots (`Laws.State.suspendedOf`), by the flows each leaves on, a
position at an element as the join reads it (`positionFlows`). What `Feature.Flow.positions` reads off the reach indexes, as a set (`positions_mem`). -/
def positionsScan (ctx : Ctx) (state : State) (gateway : ElementId) (scope : ScopeOccurrenceId) : List FlowId :=
  let program := ctx.program
  let queued := (state.tokensOf scope).filterMap (·.arrivalFlow?)
  let items := ((itemList state.openItems).filter fun item => item.scope == scope && !item.passive)
    |>.flatMap (reachFlows ctx gateway ·.reachKey)
  let children := (state.scopes.filter (·.parent == some scope)).flatMap fun child =>
    (child.element.map (positionFlows ctx gateway)).getD []
  let parked := (state.slots.parked.filter fun waiting =>
      waiting.occurrence.scope == scope && program.target? waiting.flow != some gateway).flatMap fun waiting =>
    ((program.target? waiting.flow).map fun element => ((program.element? element).map (successors ctx)).getD []).getD []
  let suspended := ((suspendedOf state.slots).filter (·.scope == scope)).flatMap (suspendedFlows ctx gateway)
  queued ++ items ++ children ++ parked ++ suspended

/-- The queued tokens' arrival flows are the flow keys of their positions. -/
theorem queued_reach {ctx : Ctx} {s : State} (indexed : TokensIndexed s) {gateway : ElementId}
    {scope : ScopeOccurrenceId} {flow : FlowId} :
    flow ∈ (s.tokensOf scope).filterMap (·.arrivalFlow?) ↔
      ∃ key, (scope, key) ∈ s.allTokens.flatMap Token.flowReach ∧ flow ∈ reachFlows ctx gateway key := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨token, listed, arrives⟩
    obtain ⟨member, busy⟩ := (tokensOf_mem indexed scope token).mp listed
    exact ⟨.flow flow, List.mem_flatMap.mpr ⟨token, member, Laws.State.mem_flowReach.mpr ⟨flow, rfl, arrives, busy⟩⟩,
      by simp [reachFlows]⟩
  · rintro ⟨key, entry, leaves⟩
    obtain ⟨token, member, keyed⟩ := List.mem_flatMap.mp entry
    obtain ⟨arrival, rfl, arrives, busy⟩ := Laws.State.mem_flowReach.mp keyed
    simp only [reachFlows, List.mem_singleton] at leaves
    subst leaves
    exact ⟨token, (tokensOf_mem indexed _ _).mpr ⟨member, busy⟩, arrives⟩

/-- The non-passive open items' continuations are their keys'. -/
theorem items_reach {ctx : Ctx} {s : State} {gateway : ElementId} {scope : ScopeOccurrenceId} {flow : FlowId} :
    flow ∈ ((itemList s.openItems).filter fun item => item.scope == scope && !item.passive).flatMap
        (fun item => reachFlows ctx gateway item.reachKey) ↔
      ∃ key, (scope, key) ∈ (itemList s.openItems).flatMap OpenItem.elementReach ∧ flow ∈ reachFlows ctx gateway key := by
  constructor
  · intro held
    obtain ⟨item, kept, leaves⟩ := List.mem_flatMap.mp held
    obtain ⟨member, keep⟩ := List.mem_filter.mp kept
    have keep : item.scope = scope ∧ item.passive = false := by simpa using keep
    exact ⟨item.reachKey, List.mem_flatMap.mpr ⟨item, member, by simp [Laws.State.openItem_elementReach_def, keep.1, keep.2]⟩,
      leaves⟩
  · rintro ⟨key, entry, leaves⟩
    obtain ⟨item, member, keyed⟩ := List.mem_flatMap.mp entry
    simp only [Laws.State.openItem_elementReach_def] at keyed
    split at keyed
    · simp at keyed
    · rename_i live
      simp only [List.mem_singleton, Prod.mk.injEq] at keyed
      obtain ⟨rfl, rfl⟩ := keyed
      exact List.mem_flatMap.mpr ⟨item, List.mem_filter.mpr ⟨member, by simp [live]⟩, leaves⟩

/-- The child scope occurrences' continuations are their element keys'. -/
theorem children_reach {ctx : Ctx} {s : State} {gateway : ElementId} {scope : ScopeOccurrenceId} {flow : FlowId} :
    flow ∈ (s.scopes.filter (·.parent == some scope)).flatMap
        (fun child => (child.element.map (positionFlows ctx gateway)).getD []) ↔
      ∃ key, (scope, key) ∈ s.scopes.flatMap ScopeOccurrence.elementReach ∧ flow ∈ reachFlows ctx gateway key := by
  constructor
  · intro held
    obtain ⟨child, kept, leaves⟩ := List.mem_flatMap.mp held
    obtain ⟨member, parent⟩ := List.mem_filter.mp kept
    have parent : child.parent = some scope := by simpa using parent
    cases e : child.element with
    | none => simp [e] at leaves
    | some element =>
      refine ⟨.element element, List.mem_flatMap.mpr ⟨child, member, ?_⟩, by simpa [e, reachFlows] using leaves⟩
      simp [Laws.State.scopeOccurrence_elementReach_def, parent, e]
  · rintro ⟨key, entry, leaves⟩
    obtain ⟨child, member, keyed⟩ := List.mem_flatMap.mp entry
    simp only [Laws.State.scopeOccurrence_elementReach_def] at keyed
    split at keyed
    · rename_i parent element hasParent hasElement
      simp only [List.mem_singleton, Prod.mk.injEq] at keyed
      obtain ⟨rfl, rfl⟩ := keyed
      exact List.mem_flatMap.mpr ⟨child, List.mem_filter.mpr ⟨member, by simp [hasParent]⟩,
        by simpa [hasElement, reachFlows] using leaves⟩
    · simp at keyed

/-- The arrivals parked at other joins continue as their parked flow keys'; those parked at `gateway` are no position. -/
theorem parked_reach {ctx : Ctx} {s : State} {gateway : ElementId} {scope : ScopeOccurrenceId} {flow : FlowId} :
    flow ∈ (s.slots.parked.filter fun waiting =>
        waiting.occurrence.scope == scope && ctx.program.target? waiting.flow != some gateway).flatMap
        (fun waiting => ((ctx.program.target? waiting.flow).map
          fun element => ((ctx.program.element? element).map (successors ctx)).getD []).getD []) ↔
      ∃ key, (scope, key) ∈ s.slots.parked.flatMap Parked.reach ∧ flow ∈ reachFlows ctx gateway key := by
  constructor
  · intro held
    obtain ⟨waiting, kept, leaves⟩ := List.mem_flatMap.mp held
    obtain ⟨member, keep⟩ := List.mem_filter.mp kept
    have keep : waiting.occurrence.scope = scope ∧ ¬ ctx.program.target? waiting.flow = some gateway := by simpa using keep
    cases t : ctx.program.target? waiting.flow with
    | none => simp [t] at leaves
    | some target =>
      have apart : target ≠ gateway := fun same => keep.2 (by rw [t, same])
      exact ⟨.parked waiting.flow, List.mem_flatMap.mpr ⟨waiting, member, by simp [Laws.State.parkedReach_def, keep.1]⟩,
        by simpa [reachFlows, reachNext, t, apart] using leaves⟩
  · rintro ⟨key, entry, leaves⟩
    obtain ⟨waiting, member, keyed⟩ := List.mem_flatMap.mp entry
    simp only [Laws.State.parkedReach_def, List.mem_singleton, Prod.mk.injEq] at keyed
    obtain ⟨here, rfl⟩ := keyed
    cases t : ctx.program.target? waiting.flow with
    | none => simp [reachFlows, reachNext, t] at leaves
    | some target =>
      by_cases atGateway : target = gateway
      · simp [reachFlows, reachNext, t, atGateway] at leaves
      · exact List.mem_flatMap.mpr ⟨waiting, List.mem_filter.mpr ⟨member, by simp [here, t, atGateway]⟩,
          by simpa [reachFlows, reachNext, t, atGateway] using leaves⟩

/-- A suspended occurrence of `scope` leaves on the flows of its positions' keys. -/
theorem suspended_flows {ctx : Ctx} {gateway : ElementId} {scope : ScopeOccurrenceId} {flow : FlowId} (waiting : Suspended) :
    (waiting.scope = scope ∧ flow ∈ suspendedFlows ctx gateway waiting) ↔
      ∃ key, (scope, key) ∈ waiting.reach ∧ flow ∈ reachFlows ctx gateway key := by
  obtain ⟨element, here, leave⟩ := waiting
  cases leave with
  | outgoing =>
    simp only [Laws.State.suspendedReach_def, suspendedFlows, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, leaves⟩; exact ⟨.element element, ⟨rfl, rfl⟩, leaves⟩
    · rintro ⟨key, ⟨rfl, rfl⟩, leaves⟩; exact ⟨rfl, leaves⟩
  | flows selected =>
    simp only [Laws.State.suspendedReach_def, suspendedFlows, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, member⟩; exact ⟨.flow flow, ⟨flow, member, rfl, rfl⟩, by simp [reachFlows]⟩
    · rintro ⟨key, ⟨chosen, member, rfl, rfl⟩, leaves⟩
      simp only [reachFlows, List.mem_singleton] at leaves
      exact ⟨rfl, leaves ▸ member⟩
  | raised => simp [Laws.State.suspendedReach_def, suspendedFlows]

/-- The flows the suspended occurrences of `scope` among `waits` leave on are those of their positions' keys. -/
theorem suspendedList_reach {ctx : Ctx} {gateway : ElementId} {scope : ScopeOccurrenceId} {flow : FlowId} (waits : List Suspended) :
    flow ∈ (waits.filter (·.scope == scope)).flatMap (suspendedFlows ctx gateway) ↔
      ∃ key, (scope, key) ∈ waits.flatMap Suspended.reach ∧ flow ∈ reachFlows ctx gateway key := by
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨waiting, ⟨member, here⟩, leaves⟩
    obtain ⟨key, held, continues⟩ := (suspended_flows (gateway := gateway) waiting).mp ⟨here, leaves⟩
    exact ⟨key, ⟨waiting, member, held⟩, continues⟩
  · rintro ⟨key, ⟨waiting, member, held⟩, continues⟩
    obtain ⟨here, leaves⟩ := (suspended_flows waiting).mpr ⟨key, held, continues⟩
    exact ⟨waiting, ⟨member, here⟩, leaves⟩

/-- The suspended occurrences' continuations are the held occurrences' element keys' and the resumes' own. -/
theorem suspended_reach {ctx : Ctx} {s : State} {gateway : ElementId} {scope : ScopeOccurrenceId} {flow : FlowId} :
    flow ∈ ((suspendedOf s.slots).filter (·.scope == scope)).flatMap (suspendedFlows ctx gateway) ↔
      (∃ key, (scope, key) ∈ s.slots.held.flatMap Held.reach ∧ flow ∈ reachFlows ctx gateway key) ∨
        ∃ key, (scope, key) ∈ resumeEntries s.slots.compensation.runMap ∧ flow ∈ reachFlows ctx gateway key := by
  have held : (s.slots.held.map fun held => ({ element := held.occurrence.element, scope := held.scope, leave := .outgoing } :
      Suspended)).flatMap Suspended.reach = s.slots.held.flatMap Held.reach := by
    rw [List.flatMap_map]; congr 1; funext held; rw [Laws.State.suspendedReach_def, Laws.State.heldReach_def]
  rw [suspendedOf, List.filter_append, List.flatMap_append, List.mem_append, suspendedList_reach, suspendedList_reach,
    held, resumes_reach]

/-- The flows the scan collects are those of the position keys `State.reachEntries` and the runs' resumes hold. -/
theorem mem_positionsScan {ctx : Ctx} {s : State} (indexed : TokensIndexed s) {gateway : ElementId}
    {scope : ScopeOccurrenceId} {flow : FlowId} :
    flow ∈ positionsScan ctx s gateway scope ↔
      (∃ key, (scope, key) ∈ s.reachEntries ∧ flow ∈ reachFlows ctx gateway key) ∨
        ∃ key, (scope, key) ∈ resumeEntries s.slots.compensation.runMap ∧ flow ∈ reachFlows ctx gateway key := by
  unfold positionsScan
  rw [Laws.State.reachEntries_def]
  simp only [List.mem_append, items_reach (gateway := gateway), children_reach (gateway := gateway), parked_reach,
    suspended_reach (gateway := gateway), or_and_right, exists_or, or_assoc]
  -- simp does not rewrite with `queued_reach`, whose left side holds the token reader's eta-expanded projection.
  exact or_congr_left (queued_reach indexed)

/-- **The positions the indexes hold are the scan's** in every state the indexes cover. -/
theorem positions_mem {ctx : Ctx} {s : State} (counted : ReachCounted s) (resumes : ResumesCounted s.slots.compensation)
    (indexed : TokensIndexed s) {gateway : ElementId} {scope : ScopeOccurrenceId} {flow : FlowId} :
    flow ∈ positions ctx s gateway scope ↔ flow ∈ positionsScan ctx s gateway scope := by
  rw [mem_positionsScan indexed]
  unfold positions
  simp only [List.mem_flatMap, List.mem_append, Std.ExtTreeMap.mem_keys, counted.mem_iff, resumes.mem_iff, or_and_right,
    exists_or]

/-- Every flow a suspended occurrence of `scope` leaves on is a position of `scope` (DC19), in every state the indexes
cover. -/
theorem suspended_mem_positions {ctx : Ctx} {state : State} {gateway : ElementId} {scope : ScopeOccurrenceId}
    {waiting : Suspended} {flow : FlowId} (counted : ReachCounted state) (resumes : ResumesCounted state.slots.compensation)
    (indexed : TokensIndexed state) (mem : waiting ∈ suspendedOf state.slots) (here : waiting.scope = scope)
    (leaves : flow ∈ suspendedFlows ctx gateway waiting) : flow ∈ positions ctx state gateway scope := by
  rw [positions_mem counted resumes indexed]
  unfold positionsScan
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
  exact .inr ⟨waiting, ⟨mem, by simp [here]⟩, leaves⟩

/-- **A join waits for its suspended occurrences (DC19).** While a held occurrence or a compensation resume of the
join's scope occurrence leaves on a flow with a path to an empty incoming flow, the reach answers "reachable", so the
join keeps waiting (CIB-INT-0016). -/
theorem suspended_keeps_waiting {ctx : Ctx} {state : State} {gateway : ElementId} {scope : ScopeOccurrenceId}
    {waiting : Suspended} {flow target : FlowId} {empty : List FlowId} (counted : ReachCounted state)
    (resumes : ResumesCounted state.slots.compensation) (indexed : TokensIndexed state) (mem : waiting ∈ suspendedOf state.slots)
    (here : waiting.scope = scope) (leaves : flow ∈ suspendedFlows ctx gateway waiting) (path : ReachPath ctx gateway flow target)
    (isEmpty : target ∈ empty) : reaches ctx gateway empty (positions ctx state gateway scope) = true :=
  reaches_iff.mpr ⟨flow, suspended_mem_positions counted resumes indexed mem here leaves, target, isEmpty, path⟩

/-! ## What the Inclusive join's readiness reads (DC21) -/

theorem successors_congr {ctx ctx' : Ctx} (program : ctx'.program = ctx.program) :
    Feature.Flow.successors ctx' = Feature.Flow.successors ctx := by
  funext element
  simp only [Feature.Flow.successors, Feature.Flow.leaving, program]

theorem reachNext_congr {ctx ctx' : Ctx} (program : ctx'.program = ctx.program) (gateway : ElementId) (flow : FlowId) :
    Feature.Flow.reachNext ctx' gateway flow = Feature.Flow.reachNext ctx gateway flow := by
  simp only [Feature.Flow.reachNext, successors_congr program, program]

/-- The reach search reads its context's program only. -/
theorem reachSearch_congr {ctx ctx' : Ctx} (program : ctx'.program = ctx.program) (gateway : ElementId)
    (targets : List FlowId) (seen frontier : List FlowId) :
    Feature.Flow.reachSearch ctx' gateway targets seen frontier =
      Feature.Flow.reachSearch ctx gateway targets seen frontier := by
  fun_induction Feature.Flow.reachSearch ctx' gateway targets seen frontier with
  | case1 => rw [Feature.Flow.reachSearch.eq_def]
  | case2 seen flow rest hit =>
    rw [Feature.Flow.reachSearch.eq_def]
    dsimp only
    rw [ite_eq_left hit]
  | case3 seen flow rest miss old ih =>
    rw [ih]
    conv => rhs; rw [Feature.Flow.reachSearch.eq_def]
    dsimp only
    rw [ite_eq_right miss, dite_eq_left old]
  | case4 seen flow rest miss old declared ih =>
    rw [ih, reachNext_congr program]
    have declared' : (ctx.program.flows.map (·.id)).contains flow = true := by rw [← program]; exact declared
    conv => rhs; rw [Feature.Flow.reachSearch.eq_def]
    dsimp only
    rw [ite_eq_right miss, dite_eq_right old, dite_eq_left declared']
  | case5 seen flow rest miss old undeclared ih =>
    rw [ih]
    have undeclared' : ¬ (ctx.program.flows.map (·.id)).contains flow = true := by rw [← program]; exact undeclared
    conv => rhs; rw [Feature.Flow.reachSearch.eq_def]
    dsimp only
    rw [ite_eq_right miss, dite_eq_right old, dite_eq_right undeclared']

theorem reaches_congr_ctx {ctx ctx' : Ctx} (program : ctx'.program = ctx.program) (gateway : ElementId)
    (targets start : List FlowId) :
    Feature.Flow.reaches ctx' gateway targets start = Feature.Flow.reaches ctx gateway targets start :=
  reachSearch_congr program gateway targets [] start

/-- The positions a join reads are a function of the program and what `Laws.State.OfferAgree` reads. -/
theorem positions_congr {ctx ctx' : Ctx} {s t : State} {gateway : ElementId} {scope scope' : ScopeOccurrenceId}
    (program : ctx'.program = ctx.program) (agree : Laws.State.OfferAgree s t scope scope') :
    Feature.Flow.positions ctx' t gateway scope' = Feature.Flow.positions ctx s gateway scope := by
  unfold Feature.Flow.positions
  rw [← agree.1, ← agree.2]
  congr 1
  funext key
  cases key <;> simp only [Feature.Flow.reachFlows, Feature.Flow.positionFlows, reachNext_congr program,
    successors_congr program, program]


/-! ## The reach after a round's earlier firings (DC16) -/

section Turn

open Kernel.Laws.State

variable {ctx : Ctx} {fired : SlotKey → Prop} {s t : State} {scope : ScopeOccurrenceId} {gateway : ElementId}

/-- The positions after such changes are among those before. -/
theorem positions_after (change : JoinsFired fired s t) :
    ∀ flow ∈ Feature.Flow.positions ctx t gateway scope, flow ∈ Feature.Flow.positions ctx s gateway scope := by
  unfold Feature.Flow.positions
  intro flow member
  obtain ⟨key, held, leaves⟩ := List.mem_flatMap.mp member
  refine List.mem_flatMap.mpr ⟨key, ?_, leaves⟩
  rcases List.mem_append.mp held with reach | resume
  · exact List.mem_append_left _ (Std.ExtTreeMap.mem_keys.mpr (change.reach scope key (Std.ExtTreeMap.mem_keys.mp reach)))
  · exact List.mem_append_right _ (change.resumes ▸ resume)

/-- **The reach is monotone**: what no position of a set reaches, none of a smaller one does. -/
theorem unreached_mono {targets start start' : List FlowId} (sub : ∀ flow ∈ start', flow ∈ start)
    (unreached : Feature.Flow.reaches ctx gateway targets start = false) :
    Feature.Flow.reaches ctx gateway targets start' = false := by
  rw [Bool.eq_false_iff] at unreached ⊢
  intro reached
  obtain ⟨flow, inside, leads⟩ := reaches_iff.mp reached
  exact unreached (reaches_iff.mpr ⟨flow, sub flow inside, leads⟩)

end Turn

end Kernel.Laws.Flow
