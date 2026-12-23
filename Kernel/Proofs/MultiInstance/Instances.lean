module

public import Kernel.Laws.MultiInstance
public import Kernel.Proofs.MultiInstance.Numbered.Frame
public import Kernel.Proofs.MultiInstance.Hooks

/-! # Proofs: the numbering through a body's instances

What beginning a body's instances keeps of `Numbered`: the slots it opens lie in scope occurrences issued since, which
no occurrence and no begin queued before names, and their begins queue in slot order behind every begin queued before;
it opens a slot only of a body none of whose slots is active, so no begin queued before is one of its body's. The
Multi-Instance hooks keep `Numbered` beside `WellFormed` and the slot invariant's ownership, given the ownership of the
states a hook passes through (`numbered_arrive`, `numbered_completeBody`, `numbered_instanceLeft`). It imports no
feature but Multi-Instance (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.MultiInstance

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed scopeIds Precedes)
open Kernel.Laws.MultiInstance (LoopOf QueuedFor Begun Requested instanceRequest)
open Kernel.Laws.Step (OccurPending)

/-! ## Lists -/

/-- A pair in order in an appended list lies in order in the front, across the seam, or in the back. -/
theorem precedes_split {α : Type} {front back : List α} {first second : α}
    (precedes : Precedes (front ++ back) first second) :
    Precedes front first second ∨ (first ∈ front ∧ second ∈ back) ∨ Precedes back first second := by
  obtain ⟨one, two, rest⟩ := List.sublist_append_iff.mp precedes
  obtain ⟨split, oneIn, twoIn⟩ := rest
  rcases one with _ | ⟨x, _ | ⟨y, _ | ⟨z, more⟩⟩⟩
  · rw [List.nil_append] at split
    exact .inr (.inr (show [first, second].Sublist back from split ▸ twoIn))
  · obtain ⟨rfl, tail⟩ := List.cons.inj split
    simp only [List.append_eq, List.nil_append] at tail
    exact .inr (.inl ⟨oneIn.subset (List.mem_singleton_self _),
      twoIn.subset (tail ▸ List.mem_singleton_self second)⟩)
  · obtain ⟨rfl, tail⟩ := List.cons.inj split
    obtain ⟨rfl, _⟩ := List.cons.inj tail
    exact .inl oneIn
  · obtain ⟨_, tail⟩ := List.cons.inj split
    obtain ⟨_, empty⟩ := List.cons.inj tail
    exact absurd empty.symm (List.cons_ne_nil _ _)

/-- A pair in order in a reversed list lies in the other order in the list. -/
theorem precedes_reverse {α : Type} {l : List α} {first second : α} (precedes : Precedes l.reverse first second) :
    Precedes l second first := by
  exact List.reverse_sublist.mp (show [second, first].reverse.Sublist l.reverse from precedes)

/-- The instance begin a slot's request names. -/
theorem instanceRequest_fields (run : MultiInstanceRun) (scope : ScopeOccurrenceId) :
    (instanceRequest run scope).continuation = .multiInstance run.occurrence ∧ (instanceRequest run scope).scope = scope ∧
      (instanceRequest run scope).element = run.element ∧ (instanceRequest run scope).reserved = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two branch schedules differ. -/
theorem schedule_ne : BranchSchedule.orderInvariant ≠ .declarationDepthFirst := nofun

/-- Two requests of slots `opened` lists, in order, are of slots in increasing order when `opened` increases: each the
slot its request is active in. -/
theorem requested_ordered {run : MultiInstanceRun} {opened : List Nat} {instances : List Iteration}
    {requests : List BeginRequest} (requested : Requested run opened instances requests)
    (ordered : opened.Pairwise (· < ·)) {first second : BeginRequest} (precedes : Precedes requests first second) :
    ∃ one two, one < two ∧ one ∈ opened ∧ two ∈ opened ∧ instances[one]? = some (.active first.scope) ∧
      instances[two]? = some (.active second.scope) := by
  obtain ⟨slots, indices, rest⟩ := requested
  obtain ⟨rfl, active⟩ := rest
  obtain ⟨picked, pickedIn, same⟩ := List.sublist_map_iff.mp precedes
  rcases picked with _ | ⟨x, _ | ⟨y, _ | ⟨z, more⟩⟩⟩
  · exact absurd same (List.cons_ne_nil _ _)
  · exact absurd (List.cons.inj same).2 (List.cons_ne_nil _ _)
  · obtain ⟨rfl, tail⟩ := List.cons.inj same
    obtain ⟨rfl, _⟩ := List.cons.inj tail
    have sub : ([x, y].map Prod.fst).Sublist opened := indices ▸ pickedIn.map Prod.fst
    have lower : x.1 < y.1 := List.rel_of_pairwise_cons (l := [y.1]) (ordered.sublist sub) (List.mem_singleton_self _)
    refine ⟨x.1, y.1, lower, indices ▸ List.mem_map_of_mem (f := Prod.fst) (pickedIn.subset (List.mem_cons_self ..)),
      indices ▸ List.mem_map_of_mem (f := Prod.fst) (pickedIn.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))),
      ?_, ?_⟩
    · rw [(instanceRequest_fields run x.2).2.1]
      exact active x (pickedIn.subset (List.mem_cons_self ..))
    · rw [(instanceRequest_fields run y.2).2.1]
      exact active y (pickedIn.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  · exact absurd (List.cons.inj (List.cons.inj same).2).2.symm (List.cons_ne_nil _ _)

/-- A request of the slots `opened` lists is the begin of the instance active in one of them. -/
theorem requested_mem {run : MultiInstanceRun} {opened : List Nat} {instances : List Iteration}
    {requests : List BeginRequest} (requested : Requested run opened instances requests) {request : BeginRequest}
    (member : request ∈ requests) : ∃ index ∈ opened, request = instanceRequest run request.scope ∧
      instances[index]? = some (.active request.scope) := by
  obtain ⟨slots, indices, rest⟩ := requested
  obtain ⟨rfl, active⟩ := rest
  obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp member
  rw [(instanceRequest_fields run slot.2).2.1]
  exact ⟨slot.1, indices ▸ List.mem_map_of_mem inside, rfl, active slot inside⟩

/-- A body's slot record with other slots keeps the body. -/
theorem withInstances_fields (base : MultiInstanceRun) (instances : List Iteration) (count : Nat)
    (running : ActiveIndex) :
    (Laws.MultiInstance.begunRun base instances count running).occurrence = base.occurrence ∧
      (Laws.MultiInstance.begunRun base instances count running).element = base.element ∧
      (Laws.MultiInstance.begunRun base instances count running).instances = instances :=
  ⟨rfl, rfl, Laws.MultiInstance.begunRun_instances base instances count running⟩

/-! ## Beginning a body's instances -/

/-- What setting a generated body's slot record `next` in `queued` leaves in `after` of the runs, scope occurrences and
occurrences `Numbered` reads, against `state` generation began in: the runs are `state`'s other bodies' and `next`, which
keeps the body's occurrence and element; a slot of `next` active in a scope occurrence `state` had issued is `base`'s,
and then `base` ran in `state`; and every occurrence and queued begin of `state` lies in a scope occurrence it issued. -/
structure Reruns (state queued after : State) (base next : MultiInstanceRun) (instances : List Iteration) : Prop where
  occurrence : next.occurrence = base.occurrence
  element : next.element = base.element
  instances : next.instances = instances
  runs : ∀ r ∈ after.slots.multiInstances, (r ∈ state.slots.multiInstances ∧ r.occurrence ≠ base.occurrence) ∨ r = next
  mem : next ∈ after.slots.multiInstances
  keep : ∀ r ∈ state.slots.multiInstances, r.occurrence ≠ base.occurrence → r ∈ after.slots.multiInstances
  scopes : after.scopes = queued.scopes
  occurrences : after.occurrences = queued.occurrences
  oldSlot : ∀ (i : Nat) (scope : ScopeOccurrenceId), next.instances[i]? = some (.active scope) →
    Laws.State.ScopeIssued state scope → base.instances[i]? = some (.active scope)
  baseIn : ∀ (i : Nat) (scope : ScopeOccurrenceId), base.instances[i]? = some (.active scope) →
    base ∈ state.slots.multiInstances
  occBelow : ∀ o ∈ state.occurrences, Laws.State.ScopeIssued state o.scope
  queuedBelow : ∀ request, Laws.State.Queued state request → Laws.State.ScopeIssued state request.scope

/-- Generating a body's instances, begun or staged, in the shape `Shaped` says, leaves `Reruns` when the body is running
or keyed by no running body and none of its slots active. -/
theorem reruns_of_shaped {ctx : Ctx} {loop : MultiInstance} {state queued : State} {base : MultiInstanceRun}
    {instances : List Iteration} {count : Nat} {running : ActiveIndex} (formed : WellFormed ctx.program state)
    (shaped : Laws.MultiInstance.Shaped ctx loop state base queued instances count running)
    (based : base ∈ state.slots.multiInstances ∨ (∀ run ∈ state.slots.multiInstances, run.occurrence ≠ base.occurrence) ∧
      ∀ scope, Iteration.active scope ∉ base.instances) :
    Reruns state queued (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running))
      base (Laws.MultiInstance.begunRun base instances count running) instances := by
  have fields := withInstances_fields base instances count running
  have same := Laws.MultiInstance.setRun_eq queued (Laws.MultiInstance.begunRun base instances count running)
  refine ⟨fields.1, fields.2.1, fields.2.2, fun r member => ?_, setRun_mem _ _, fun r member differs => ?_,
    by rw [same], by rw [same], fun i scope slot below => ?_, fun i scope slot => ?_, fun o member => ?_, formed.claimed.scopesIssued⟩
  · exact (mem_setRun member).imp_left fun old => ⟨shaped.slots ▸ old.1, fields.1 ▸ old.2⟩
  · exact setRun_keeps (shaped.slots ▸ member) (fields.1 ▸ differs)
  · rcases shaped.counted i scope (fields.2.2 ▸ slot) with old | fresh
    · exact old
    · exact absurd below fresh.1
  · exact based.elim id fun apart => absurd (List.mem_of_getElem? slot) (apart.2 scope)
  · obtain ⟨entry, inside, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes o member)
    exact named ▸ formed.issued.scopes entry inside

/-- Beginning a body's instances keeps `Numbered` when the body is running or keyed by no running body and none of its
slots active, it opens a slot only while none of its slots is active, and its element loops: an occurrence lies in a
scope occurrence issued before, so in none of the slots it opens, and every begin queued before targets a slot it does
not open, so the begins it queues, of the slots it opens in increasing order, follow every other of their body's. -/
theorem NumberedBy.beginInstances {below : Issue → Issue → Prop} {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx} {loop : MultiInstance}
    {state queued : State} {base : MultiInstanceRun} {instances : List Iteration} {count : Nat}
    {running : ActiveIndex}
    (formed : WellFormed ctx.program state) (owns : SlotsOwned state) (held : NumberedBy below ctx.program state)
    (begun : Begun inv settled ctx loop state base queued instances count running)
    (based : base ∈ state.slots.multiInstances ∨ (∀ run ∈ state.slots.multiInstances, run.occurrence ≠ base.occurrence) ∧
      ∀ scope, Iteration.active scope ∉ base.instances)
    (quiet : Feature.MultiInstance.opening loop.mode base ≠ [] →
      ∀ scope, Iteration.active scope ∉ base.instances)
    (looped : LoopOf ctx.program base.element loop) :
    NumberedBy below ctx.program (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)) := by
  obtain ⟨each, qs⟩ := held
  obtain ⟨requests, requested, queuedAs⟩ := begun.queues
  have reruns := reruns_of_shaped formed begun.toShaped based
  have opens := begun.opens
  have aSame := Laws.MultiInstance.setRun_eq queued (Laws.MultiInstance.begunRun base instances count running)
  have aSignals : (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)).batchSignals = queued.batchSignals := by
    rw [aSame]
  have aTokens : (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)).batchTokens = queued.batchTokens := by rw [aSame]
  have aKeyed : (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)).queuedSignals = state.queuedSignals ∧
      (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)).queuedTokens = state.queuedTokens := by
    rw [aSame]; exact begun.keyed
  have aPending : ∀ element, OccurPending (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)) element →
      OccurPending queued element := fun element => (Laws.MultiInstance.setRun_occurPending queued _ element).mp
  have aQueued : Laws.State.allSignals queued =
      Laws.State.allSignals (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)) := by
    rw [aSame]; rfl
  clear aSame
  revert reruns aSignals aTokens aKeyed aPending aQueued
  generalize Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running) = after
  intro reruns aSignals aTokens aKeyed aPending aQueued
  generalize (Laws.MultiInstance.begunRun base instances count running) = next at reruns opens
  have fields : next.occurrence = base.occurrence ∧ next.element = base.element ∧ next.instances = instances :=
    ⟨reruns.occurrence, reruns.element, reruns.instances⟩
  have aRuns := reruns.runs
  have aNext := reruns.mem
  have aKeep := reruns.keep
  have aScopes := reruns.scopes
  have aOccs : after.occurrences = state.occurrences := reruns.occurrences.trans begun.occurrences
  have oldSlot := reruns.oldSlot
  have baseIn := reruns.baseIn
  have occBelow := reruns.occBelow
  have queuedBelow := reruns.queuedBelow
  have oldEntry : ∀ entry ∈ queued.scopes, Laws.State.ScopeIssued state entry.id → entry ∈ state.scopes :=
    fun entry inside below => (begun.scopes entry inside).resolve_right fun fresh => fresh below
  have newReq : ∀ request ∈ requests, request.continuation = .multiInstance base.occurrence ∧
      request.element = base.element ∧ request.reserved = none ∧
      (∃ i ∈ Feature.MultiInstance.opening loop.mode base,
        next.instances[i]? = some (.active request.scope)) ∧ ∀ scope, Iteration.active scope ∉ base.instances :=
    fun request member => by
      obtain ⟨i, opened, same, slot⟩ := requested_mem requested member
      have parts := instanceRequest_fields base request.scope
      rw [← same] at parts
      exact ⟨parts.1, parts.2.2.1, parts.2.2.2, ⟨i, opened, fields.2.2 ▸ slot⟩, quiet (List.ne_nil_of_mem opened)⟩
  -- Where the queued begins of `after` came from.
  have queues : (Laws.Step.beginsOf after.batchSignals = Laws.Step.beginsOf state.batchSignals ++ requests ∧
        Laws.Step.deferredOf after.batchTokens = Laws.Step.deferredOf state.batchTokens) ∨
      (ctx.program.options.branchSchedule = .declarationDepthFirst ∧
        Laws.Step.beginsOf after.batchSignals = Laws.Step.beginsOf state.batchSignals ∧
        Laws.Step.deferredOf after.batchTokens = Laws.Step.deferredOf state.batchTokens ++ requests.reverse) := by
    rw [aSignals, aTokens]
    rcases queuedAs with ⟨signals, tokens⟩ | ⟨schedule, _, signals, tokens⟩
    · exact .inl ⟨by rw [signals, Laws.Step.beginsOf_append, Laws.Step.beginsOf_map], by rw [tokens]⟩
    · exact .inr ⟨schedule, by rw [signals], by
        rw [tokens, Laws.Step.deferredOf_append, ← List.map_reverse, Laws.Step.deferredOf_map]⟩
  have batchIn : ∀ signal ∈ after.batchSignals, signal ∈ state.batchSignals ∨ ∃ request ∈ requests, signal = .begin request :=
    fun signal member => by
      rw [aSignals] at member
      rcases queuedAs with ⟨signals, _⟩ | ⟨_, _, signals, _⟩
      · rw [signals] at member
        rcases List.mem_append.mp member with old | new
        · exact .inl old
        · obtain ⟨request, inside, same⟩ := List.mem_map.mp new
          exact .inr ⟨request, inside, same.symm⟩
      · exact .inl (signals ▸ member)
  have signalsIn : ∀ signal ∈ Laws.State.allSignals after,
      signal ∈ Laws.State.allSignals state ∨ ∃ request ∈ requests, signal = .begin request := fun signal member => by
    rcases List.mem_append.mp member with keyed | batch
    · exact .inl (List.mem_append_left _ (aKeyed.1 ▸ keyed))
    · exact (batchIn signal batch).imp_left (List.mem_append_right _)
  have queuedAfter : ∀ request, Laws.State.Queued after request → Laws.State.Queued state request ∨ request ∈ requests :=
    fun request inQueue => by
      rcases inQueue with signal | token
      · rcases List.mem_append.mp signal with keyed | batch
        · exact .inl (.inl (List.mem_append_left _ (aKeyed.1 ▸ keyed)))
        · have inside := Laws.Step.mem_beginsOf.mpr batch
          rcases queues with ⟨begins, _⟩ | ⟨_, begins, _⟩ <;> rw [begins] at inside
          · exact (List.mem_append.mp inside).imp_left fun old =>
              .inl (List.mem_append_right _ (Laws.Step.mem_beginsOf.mp old))
          · exact .inl (.inl (List.mem_append_right _ (Laws.Step.mem_beginsOf.mp inside)))
      · rcases List.mem_append.mp token with keyed | batch
        · exact .inl (.inr (List.mem_append_left _ (aKeyed.2 ▸ keyed)))
        · have inside := Laws.Step.mem_deferredOf.mpr batch
          rcases queues with ⟨_, deferred⟩ | ⟨_, _, deferred⟩ <;> rw [deferred] at inside
          · exact .inl (.inr (List.mem_append_right _ (Laws.Step.mem_deferredOf.mp inside)))
          · exact (List.mem_append.mp inside).imp
              (fun old => .inr (List.mem_append_right _ (Laws.Step.mem_deferredOf.mp old))) List.mem_reverse.mp
  -- A run of `after` a begin queued before is for is one of `state`, or the body's, which ran in `state`.
  have back : ∀ r ∈ after.slots.multiInstances, ∀ i request, QueuedFor r i request → Laws.State.Queued state request →
      ∃ r' ∈ state.slots.multiInstances, ∀ j other, QueuedFor r j other → Laws.State.Queued state other →
        QueuedFor r' j other := by
    intro r member i request for_ old
    rcases aRuns r member with mine | same
    · exact ⟨r, mine.1, fun _ _ for' _ => for'⟩
    · subst same
      have slot := oldSlot i request.scope for_.2.1 (queuedBelow request old)
      exact ⟨base, baseIn _ _ slot, fun j other for' old' =>
        ⟨fields.1 ▸ for'.1, oldSlot j other.scope for'.2.1 (queuedBelow other old'), for'.2.2⟩⟩
  -- A run of `after` a new begin is for is the body's, none of whose slots was active.
  have newFor : ∀ r ∈ after.slots.multiInstances, ∀ i request, QueuedFor r i request → request ∈ requests →
      r = next ∧ ∀ scope, Iteration.active scope ∉ base.instances := by
    intro r member i request for_ new
    have parts := newReq request new
    have same : r.occurrence = base.occurrence := Laws.Step.multiInstance_inj (for_.1.symm.trans parts.1)
    rcases aRuns r member with mine | here
    · exact absurd same mine.2
    · exact ⟨here, parts.2.2.2.2⟩
  have mixed : ∀ r ∈ after.slots.multiInstances, ∀ i j old new, QueuedFor r i old → Laws.State.Queued state old →
      QueuedFor r j new → new ∈ requests → False := by
    intro r member i j old new oldFor inQueue newFor' fresh
    obtain ⟨rfl, idle⟩ := newFor r member j new newFor' fresh
    exact idle _ (List.mem_of_getElem? (oldSlot i old.scope oldFor.2.1 (queuedBelow old inQueue)))
  have pair : ∀ r ∈ after.slots.multiInstances, ∀ i j first second, QueuedFor r i first → QueuedFor r j second →
      Precedes requests first second → i < j := by
    intro r member i j first second one two precedes
    obtain ⟨rfl, _⟩ := newFor r member j second two (precedes.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    obtain ⟨i', j', ordered⟩ := requested_ordered requested
      (Laws.MultiInstance.opening_ordered loop.mode base) precedes
    obtain ⟨lower, iIn, jIn, rest⟩ := ordered
    have iSame := opens.apart i' i first.scope iIn (fields.2.2 ▸ rest.1) one.2.1
    have jSame := opens.apart j' j second.scope jIn (fields.2.2 ▸ rest.2) two.2.1
    exact iSame ▸ jSame ▸ lower
  refine ⟨fun r member => ?_, ?_⟩
  · rcases aRuns r member with mine | same
    · unfold InOrderBy Laws.MultiInstance.InstancesPlaced
      rw [aOccs]
      exact each r mine.1
    · subst same
      refine ⟨fun first second firstScope secondScope lower one two earlier earlierIn later laterIn earlierAt laterAt
        earlierOn laterOn earlierRole laterRole => ?_, fun scope active o inside at_ named role => ?_⟩
      · rw [aOccs] at earlierIn laterIn
        have one' := oldSlot first firstScope one (earlierAt ▸ occBelow earlier earlierIn)
        have two' := oldSlot second secondScope two (laterAt ▸ occBelow later laterIn)
        exact (each base (baseIn _ _ one')).1 first second firstScope secondScope lower one' two' earlier earlierIn
          later laterIn earlierAt laterAt (fields.1 ▸ earlierOn) (fields.1 ▸ laterOn) earlierRole laterRole
      · rw [aOccs] at inside
        obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp active
        have slot' := oldSlot i scope slot (at_ ▸ occBelow o inside)
        exact fields.1 ▸ (each base (baseIn _ _ slot')).2 scope (List.mem_of_getElem? slot') o inside at_
          (fields.2.1 ▸ named) role
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun r member => by
      rcases aRuns r member with mine | same
      · exact qs.looped r mine.1
      · subst same
        exact ⟨loop, fields.2.1 ▸ looped⟩
  · exact fun r member o inside on role active => by
      rw [aOccs] at inside
      rcases aRuns r member with mine | same
      · exact qs.continued r mine.1 o inside on role active
      · subst same
        obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp active
        have slot' := oldSlot i o.scope slot (occBelow o inside)
        exact fields.2.1 ▸ qs.continued base (baseIn _ _ slot') o inside (fields.1 ▸ on) role (List.mem_of_getElem? slot')
  · exact fun request inQueue unreserved body on stands => by
      rcases queuedAfter request inQueue with old | new
      · have standsOld : request.scope ∈ scopeIds state := by
          rw [scopeIds, aScopes] at stands
          obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
          exact List.mem_map.mpr ⟨entry, oldEntry entry inside (named ▸ queuedBelow request old), named⟩
        obtain ⟨r, mine, owner, rest⟩ := qs.targets request old unreserved body on standsOld
        by_cases differs : r.occurrence = base.occurrence
        · have baseMember : base ∈ state.slots.multiInstances := based.elim id fun apart =>
            absurd differs (apart.1 r mine)
          obtain rfl := Laws.State.nodup_map_eq owns.keyed mine baseMember differs
          obtain ⟨element, active⟩ := rest
          obtain ⟨j, slot⟩ := List.mem_iff_getElem?.mp active
          have unopened : j ∉ Feature.MultiInstance.opening loop.mode r := fun opened =>
            quiet (List.ne_nil_of_mem opened) _ active
          refine ⟨next, aNext, fields.1.trans owner, element.trans fields.2.1.symm, ?_⟩
          exact List.mem_of_getElem? (by rw [opens.unopened j unopened]; exact slot)
        · exact ⟨r, aKeep r mine differs, owner, rest⟩
      · have parts := newReq request new
        obtain ⟨i, _, slot⟩ := parts.2.2.2.1
        have same := Laws.Step.multiInstance_inj (on.symm.trans parts.1)
        exact ⟨next, aNext, fields.1.trans same.symm, parts.2.1.trans fields.2.1.symm, List.mem_of_getElem? slot⟩
  · exact fun request inQueue id named body on o inside xid => by
      rw [aOccs] at inside
      rcases queuedAfter request inQueue with old | new
      · exact qs.released request old id named body on o inside xid
      · obtain ⟨_, _, unreserved, _⟩ := newReq request new
        rw [unreserved] at named
        cases named
  · exact fun request inQueue r member active id named o inside xid xelement xrole => by
      rw [aOccs] at inside
      rcases queuedAfter request inQueue with old | new
      · rcases aRuns r member with mine | same
        · exact qs.reserved request old r mine.1 active id named o inside xid xelement xrole
        · subst same
          obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp active
          have slot' := oldSlot i request.scope slot (queuedBelow request old)
          exact qs.reserved request old base (baseIn _ _ slot') (List.mem_of_getElem? slot') id named o inside xid
            (fields.2.1 ▸ xelement) xrole
      · obtain ⟨_, _, unreserved, _⟩ := newReq request new
        rw [unreserved] at named
        cases named
  · exact fun o inside unbegun => qs.reservations o (aOccs ▸ inside) unbegun
  · exact fun element pending => qs.occurs element (Laws.Step.occurPending_within (fun signal member =>
      (signalsIn signal (aQueued ▸ member)).imp_right fun ⟨request, _, same⟩ => same ▸ Laws.Step.occursOf_begin request)
      (.same begun.slots) (aPending element pending))
  · intro r member
    have batchS : ∀ {request}, Signal.begin request ∈ state.batchSignals → Laws.State.Queued state request :=
      fun member => .inl (List.mem_append_right _ member)
    have batchT : ∀ {request}, Token.begin request ∈ state.batchTokens → Laws.State.Queued state request :=
      fun member => .inr (List.mem_append_right _ member)
    have keyedS : ∀ (unit : UnitKey) signal, after.queuedSignals[unit]? = some signal →
        state.queuedSignals[unit]? = some signal := fun _ _ found => by rw [← aKeyed.1]; exact found
    have keyedT : ∀ (unit : UnitKey) token, after.queuedTokens[unit]? = some token →
        state.queuedTokens[unit]? = some token := fun _ _ found => by rw [← aKeyed.2]; exact found
    -- A begin of `after`'s batch is one of `state`'s batch or new.
    have batchOf : ∀ request, (Signal.begin request ∈ after.batchSignals ∨ Token.begin request ∈ after.batchTokens) →
        (Signal.begin request ∈ state.batchSignals ∨ Token.begin request ∈ state.batchTokens) ∨ request ∈ requests := by
      intro request batch
      rcases batch with signal | token
      · have inside := Laws.Step.mem_beginsOf.mpr signal
        rcases queues with ⟨begins, _⟩ | ⟨_, begins, _⟩ <;> rw [begins] at inside
        · exact (List.mem_append.mp inside).imp_left fun old => .inl (Laws.Step.mem_beginsOf.mp old)
        · exact .inl (.inl (Laws.Step.mem_beginsOf.mp inside))
      · have inside := Laws.Step.mem_deferredOf.mpr token
        rcases queues with ⟨_, deferred⟩ | ⟨_, _, deferred⟩ <;> rw [deferred] at inside
        · exact .inl (.inr (Laws.Step.mem_deferredOf.mp inside))
        · exact (List.mem_append.mp inside).imp (fun old => .inr (Laws.Step.mem_deferredOf.mp old))
            List.mem_reverse.mp
    have batchQueued : ∀ {request}, Signal.begin request ∈ state.batchSignals ∨ Token.begin request ∈ state.batchTokens →
        Laws.State.Queued state request := fun batch => batch.elim batchS batchT
    refine ⟨?inSignals, ?inTokens, ?inQueues, ?inApart, ?inKeyedSignals, ?inKeyedTokens, ?inKeyedQueues⟩
    case inSignals =>
      exact fun first second first' second' precedes one two => by
        have inBegins := Laws.Step.precedes_beginsOf.mp precedes
        have oldOrder : Precedes (Laws.Step.beginsOf state.batchSignals) first second → first' < second' := fun old => by
          have firstOld : Laws.State.Queued state first :=
            batchS (Laws.Step.mem_beginsOf.mp (old.subset (List.mem_cons_self ..)))
          obtain ⟨r', mine, conv⟩ := back r member first' first one firstOld
          exact (qs.ordered r' mine).signals first second first' second' (Laws.Step.precedes_beginsOf.mpr old)
            (conv _ _ one firstOld) (conv _ _ two
              (batchS (Laws.Step.mem_beginsOf.mp (old.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))))))
        rcases queues with ⟨begins, _⟩ | ⟨_, begins, _⟩ <;> rw [begins] at inBegins
        · rcases precedes_split inBegins with old | ⟨firstOld, secondNew⟩ | new
          · exact oldOrder old
          · exact (mixed r member first' second' first second one (batchS (Laws.Step.mem_beginsOf.mp firstOld)) two
              secondNew).elim
          · exact pair r member first' second' first second one two new
        · exact oldOrder inBegins
    case inTokens =>
      exact fun first second first' second' precedes one two => by
        have inDeferred := Laws.Step.precedes_deferredOf.mp precedes
        have oldOrder : Precedes (Laws.Step.deferredOf state.batchTokens) first second → second' < first' := fun old => by
          have firstOld : Laws.State.Queued state first :=
            batchT (Laws.Step.mem_deferredOf.mp (old.subset (List.mem_cons_self ..)))
          obtain ⟨r', mine, conv⟩ := back r member first' first one firstOld
          exact (qs.ordered r' mine).tokens first second first' second' (Laws.Step.precedes_deferredOf.mpr old)
            (conv _ _ one firstOld) (conv _ _ two
              (batchT (Laws.Step.mem_deferredOf.mp (old.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))))))
        rcases queues with ⟨_, deferred⟩ | ⟨_, _, deferred⟩ <;> rw [deferred] at inDeferred
        · exact oldOrder inDeferred
        · rcases precedes_split inDeferred with old | ⟨firstOld, secondNew⟩ | new
          · exact oldOrder old
          · exact (mixed r member first' second' first second one (batchT (Laws.Step.mem_deferredOf.mp firstOld)) two
              (List.mem_reverse.mp secondNew)).elim
          · exact pair r member second' first' second first two one (precedes_reverse new)
    case inQueues =>
      exact fun first second first' second' signal token one two => by
        have firstIn := Laws.Step.mem_beginsOf.mpr signal
        have secondIn := Laws.Step.mem_deferredOf.mpr token
        have both : Signal.begin first ∈ state.batchSignals → Token.begin second ∈ state.batchTokens → first' < second' :=
          fun signalOld tokenOld => by
            obtain ⟨r', mine, conv⟩ := back r member first' first one (batchS signalOld)
            exact (qs.ordered r' mine).queues first second first' second' signalOld tokenOld
              (conv _ _ one (batchS signalOld)) (conv _ _ two (batchT tokenOld))
        rcases queues with ⟨begins, deferred⟩ | ⟨_, begins, deferred⟩ <;> rw [begins] at firstIn <;>
          rw [deferred] at secondIn
        · have tokenOld := Laws.Step.mem_deferredOf.mp secondIn
          rcases List.mem_append.mp firstIn with old | new
          · exact both (Laws.Step.mem_beginsOf.mp old) tokenOld
          · exact (mixed r member second' first' second first two (batchT tokenOld) one new).elim
        · have signalOld := Laws.Step.mem_beginsOf.mp firstIn
          rcases List.mem_append.mp secondIn with old | new
          · exact both signalOld (Laws.Step.mem_deferredOf.mp old)
          · exact (mixed r member first' second' first second one (batchS signalOld) two
              (List.mem_reverse.mp new)).elim
    case inApart =>
      exact fun first second first' second' batch one unit keyed two => by
        have secondOld : Laws.State.Queued state second := keyed.elim
          (fun found => .inl (Laws.State.mem_allSignals_of (keyedS _ _ found)))
          (fun found => .inr (Laws.State.mem_allQueuedTokens_of (keyedT _ _ found)))
        rcases batchOf first batch with firstOld | firstNew
        · obtain ⟨r', mine, conv⟩ := back r member first' first one (batchQueued firstOld)
          exact (qs.ordered r' mine).apart first second first' second' firstOld (conv _ _ one (batchQueued firstOld))
            unit (keyed.imp (keyedS _ _) (keyedT _ _)) (conv _ _ two secondOld)
        · exact mixed r member second' first' second first two secondOld one firstNew
    case inKeyedSignals =>
      exact fun one two first second first' second' found found' a b order => by
        have firstOld : Laws.State.Queued state first := .inl (Laws.State.mem_allSignals_of (keyedS _ _ found))
        obtain ⟨r', mine, conv⟩ := back r member first' first a firstOld
        exact (qs.ordered r' mine).keyedSignals one two first second first' second' (keyedS _ _ found)
          (keyedS _ _ found') (conv _ _ a firstOld)
          (conv _ _ b (.inl (Laws.State.mem_allSignals_of (keyedS _ _ found')))) order
    case inKeyedTokens =>
      exact fun one two first second first' second' found found' a b => by
        have firstOld : Laws.State.Queued state first := .inr (Laws.State.mem_allQueuedTokens_of (keyedT _ _ found))
        obtain ⟨r', mine, conv⟩ := back r member first' first a firstOld
        exact (qs.ordered r' mine).keyedTokens one two first second first' second' (keyedT _ _ found)
          (keyedT _ _ found') (conv _ _ a firstOld)
          (conv _ _ b (.inr (Laws.State.mem_allQueuedTokens_of (keyedT _ _ found'))))
    case inKeyedQueues =>
      exact fun one two first second first' second' found found' a b => by
        have firstOld : Laws.State.Queued state first := .inl (Laws.State.mem_allSignals_of (keyedS _ _ found))
        obtain ⟨r', mine, conv⟩ := back r member first' first a firstOld
        exact (qs.ordered r' mine).keyedQueues one two first second first' second' (keyedS _ _ found)
          (keyedT _ _ found') (conv _ _ a firstOld)
          (conv _ _ b (.inr (Laws.State.mem_allQueuedTokens_of (keyedT _ _ found'))))
  · exact fun schedule request token => by
      rcases List.mem_append.mp token with keyed | batch
      · exact qs.deferred schedule request (List.mem_append_left _ (aKeyed.2 ▸ keyed))
      have inside := Laws.Step.mem_deferredOf.mpr batch
      rcases queues with ⟨_, deferred⟩ | ⟨depthFirst, _, _⟩
      · rw [deferred] at inside
        exact qs.deferred schedule request (List.mem_append_right _ (Laws.Step.mem_deferredOf.mp inside))
      · exact schedule_ne (schedule.symm.trans depthFirst)
  · exact fun r member request index queued' scope inQueue for_ slot begun' => by
      obtain ⟨o, inside, at_, on⟩ := begun'
      rw [aOccs] at inside
      rcases queuedAfter request inQueue with old | new
      · rcases aRuns r member with mine | same
        · exact qs.above r mine.1 request index queued' scope old for_ slot ⟨o, inside, at_, on⟩
        · subst same
          have slot' := oldSlot index scope slot (at_ ▸ occBelow o inside)
          exact qs.above base (baseIn _ _ slot') request index queued' scope old
            ⟨fields.1 ▸ for_.1, oldSlot queued' request.scope for_.2.1 (queuedBelow request old), for_.2.2⟩ slot'
            ⟨o, inside, at_, fields.1 ▸ on⟩
      · obtain ⟨rfl, idle⟩ := newFor r member queued' request for_ new
        exact (idle _ (List.mem_of_getElem? (oldSlot index scope slot (at_ ▸ occBelow o inside)))).elim

/-! ## The other operations of the hooks -/

/-- Queuing a signal that is no begin, reservation or compensation keeps `Numbered`. -/
theorem NumberedBy.recordWrites {below : Issue → Issue → Prop} {program : Program} {s : State} (held : NumberedBy below program s)
    (facts : List WriteFact) : NumberedBy below program (s.recordWrites facts) := by
  rw [Laws.State.recordWrites_eq]
  exact held.unmoved rfl rfl rfl rfl rfl rfl rfl fun _ pending => .inl pending

theorem SlotsOwned.recordWrites {s : State} (owns : SlotsOwned s) (facts : List WriteFact) : SlotsOwned (s.recordWrites facts) := by
  rw [Laws.State.recordWrites_eq]
  exact ⟨owns.keyed, fun run inside => have each := owns.owned run inside
    ⟨each.body, each.bodyScope, each.instanceScopes, each.ownScopes⟩, owns.bodyOwns, owns.unowned⟩

theorem NumberedBy.signalOther {below : Issue → Issue → Prop} {program : Program} {s : State} {signal : Signal}
    (apart : (∀ request, Signal.begin request ≠ signal) ∧
      (∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ≠ signal) ∧
      ∀ scope activity trigger leave resume, Signal.compensate scope activity trigger leave resume ≠ signal)
    (held : NumberedBy below program s) : NumberedBy below program (s.signal signal) := by
  rw [Laws.State.signal_eq]
  have none : Laws.Step.beginsOf [signal] = [] := List.eq_nil_iff_forall_not_mem.mpr fun request inside =>
    apart.1 request (List.mem_singleton.mp (Laws.Step.mem_beginsOf.mp inside))
  have reserves : Laws.Step.occursOf [signal] = [] := List.eq_nil_iff_forall_not_mem.mpr fun element inside =>
    (Laws.Step.mem_occursOf.mp inside).elim
      (fun ⟨scope, leave, writes, rest⟩ => rest.elim fun rule rest => rest.elim fun offers member =>
        apart.2.1 element scope leave writes rule offers (List.mem_singleton.mp member))
      fun ⟨scope, activity, trigger, rest⟩ => rest.elim fun leave rest => rest.elim fun _ rest => rest.elim fun _ member =>
        apart.2.2 scope activity trigger leave _ (List.mem_singleton.mp member)
  exact held.unmoved rfl rfl rfl (by rw [Laws.Step.beginsOf_append, none, List.append_nil]) rfl rfl rfl
    fun element pending => .inl ((Laws.Step.occurPending_append pending).resolve_right (by simp [reserves]))

/-- Holding an occurrence keeps `Numbered`. -/
theorem NumberedBy.hold {below : Issue → Issue → Prop} {program : Program} {s : State} (kept : Occurrence) (held : NumberedBy below program s) :
    NumberedBy below program (s.hold kept) := by
  rw [Laws.Hooks.hold_eq, Laws.State.putHeld_eq]
  exact held.shrink (.same rfl (fun _ inside => inside) rfl (.of_kept (.of_eq rfl rfl rfl rfl)) fun _ pending =>
    .inl pending)

/-- Setting a body's record to one of fewer active slots keeps `Numbered` when every active slot whose scope occurrence
stands stays active. -/
theorem NumberedBy.narrow {below : Issue → Issue → Prop} {program : Program} {t : State} {run next : MultiInstanceRun}
    (keyed : Laws.MultiInstance.RunsKeyed t) (member : run ∈ t.slots.multiInstances)
    (occurrence : next.occurrence = run.occurrence) (element : next.element = run.element)
    (kept : ∀ (i : Nat) (scope : ScopeOccurrenceId), next.instances[i]? = some (.active scope) →
      run.instances[i]? = some (.active scope))
    (stays : ∀ (i : Nat) (scope : ScopeOccurrenceId), run.instances[i]? = some (.active scope) → scope ∈ scopeIds t →
      next.instances[i]? = some (.active scope))
    (held : NumberedBy below program t) : NumberedBy below program (Feature.MultiInstance.setRun t next) := by
  obtain ⟨each, qs⟩ := held
  have toOld : ∀ r ∈ (Feature.MultiInstance.setRun t next).slots.multiInstances, ∃ r' ∈ t.slots.multiInstances,
      (∀ (i : Nat) (scope : ScopeOccurrenceId), r.instances[i]? = some (.active scope) →
        r'.instances[i]? = some (.active scope)) ∧ r'.occurrence = r.occurrence ∧ r'.element = r.element :=
    fun r inside => by
      rcases mem_setRun inside with old | rfl
      · exact ⟨r, old.1, fun _ _ slot => slot, rfl, rfl⟩
      · exact ⟨run, member, kept, occurrence.symm, element.symm⟩
  have act : ∀ (r r' : MultiInstanceRun), (∀ (i : Nat) (scope : ScopeOccurrenceId),
      r.instances[i]? = some (.active scope) → r'.instances[i]? = some (.active scope)) →
      ∀ scope, Iteration.active scope ∈ r.instances → Iteration.active scope ∈ r'.instances := fun _ _ slots scope active => by
    obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp active
    exact List.mem_of_getElem? (slots i scope slot)
  have forOf : ∀ (r r' : MultiInstanceRun), (∀ (i : Nat) (scope : ScopeOccurrenceId),
      r.instances[i]? = some (.active scope) → r'.instances[i]? = some (.active scope)) → r'.occurrence = r.occurrence →
      ∀ i request, QueuedFor r i request → QueuedFor r' i request := fun _ _ slots same i request for_ =>
    ⟨same ▸ for_.1, slots i request.scope for_.2.1, for_.2.2⟩
  rw [Laws.MultiInstance.setRun_eq]
  refine ⟨fun r inside => ?_, ?_⟩
  · obtain ⟨r', mine, parts⟩ := toOld r inside
    obtain ⟨slots, same, named⟩ := parts
    exact ⟨fun first second firstScope secondScope lower one two earlier earlierIn later laterIn earlierAt laterAt
      earlierOn laterOn earlierRole laterRole => (each r' mine).1 first second firstScope secondScope lower (slots _ _ one) (slots _ _ two)
        earlier earlierIn later laterIn earlierAt laterAt (same ▸ earlierOn) (same ▸ laterOn) earlierRole laterRole,
      fun scope active o present at_ named' role => same ▸ (each r' mine).2 scope (act r r' slots scope active) o present
        at_ (named ▸ named') role⟩
  exact {
    looped := fun r inside => by
      obtain ⟨r', mine, parts⟩ := toOld r inside
      obtain ⟨_, _, named⟩ := parts
      exact named ▸ qs.looped r' mine
    continued := fun r inside o present on role active => by
      obtain ⟨r', mine, parts⟩ := toOld r inside
      obtain ⟨slots, same, named⟩ := parts
      exact named ▸ qs.continued r' mine o present (same ▸ on) role (act r r' slots _ active)
    targets := fun request inQueue unreserved body on stands => by
      obtain ⟨r, mine, owner, rest⟩ := qs.targets request inQueue unreserved body on stands
      obtain ⟨named, active⟩ := rest
      by_cases differs : r.occurrence = next.occurrence
      · obtain rfl := Laws.State.nodup_map_eq keyed mine member (differs.trans occurrence)
        obtain ⟨j, slot⟩ := List.mem_iff_getElem?.mp active
        exact ⟨next, setRun_mem t next, occurrence.trans owner, named.trans element.symm,
          List.mem_of_getElem? (stays j _ slot stands)⟩
      · exact ⟨r, setRun_keeps mine differs, owner, named, active⟩
    released := qs.released
    reserved := fun request inQueue r inside active id named o present xid xelement xrole => by
      obtain ⟨r', mine, parts⟩ := toOld r inside
      obtain ⟨slots, _, same⟩ := parts
      exact qs.reserved request inQueue r' mine (act r r' slots _ active) id named o present xid (same ▸ xelement) xrole
    ordered := fun r inside => by
      obtain ⟨r', mine, parts⟩ := toOld r inside
      obtain ⟨slots, same, _⟩ := parts
      exact ordered_fewer (qs.ordered r' mine) (.of_kept (.of_eq rfl rfl rfl rfl)) (forOf r r' slots same)
    above := fun r inside request index queued' scope inQueue for_ slot begun => by
      obtain ⟨r', mine, parts⟩ := toOld r inside
      obtain ⟨slots, same, _⟩ := parts
      obtain ⟨o, present, at_, on⟩ := begun
      exact qs.above r' mine request index queued' scope inQueue (forOf r r' slots same _ _ for_) (slots _ _ slot)
        ⟨o, present, at_, same ▸ on⟩
    reservations := qs.reservations
    occurs := qs.occurs
    deferred := qs.deferred }

/-- A body opens a slot only while none of its slots is active when, run in parallel, none of them waits. -/
theorem quiet_of_parallel {mode : MultiInstanceMode} {run : MultiInstanceRun} (indexed : run.Indexed)
    (parallel : mode = .parallel → ∀ slot ∈ run.instances, slot ≠ .waiting) :
    Feature.MultiInstance.opening mode run ≠ [] → ∀ scope, Iteration.active scope ∉ run.instances := by
  intro opened scope active
  rcases Laws.MultiInstance.opening_quiet indexed opened with running | idle
  · obtain ⟨index, inside⟩ := List.exists_mem_of_ne_nil _ opened
    exact parallel running _ (List.mem_of_getElem? (Laws.MultiInstance.opening_waiting indexed inside)) rfl
  · exact idle scope active

/-- A running body stays through leaving one of its instances' scope occurrences, which lies below the body's. -/
theorem leaveScope_keeps_body {program : Program} {s : State} (formed : WellFormed program s) (owns : SlotsOwned s)
    {run : MultiInstanceRun} (member : run ∈ s.slots.multiInstances) {index : Nat} {scope : ScopeOccurrenceId}
    (slot : run.instances[index]? = some (.active scope)) : run ∈ (s.leaveScope le scope).slots.multiInstances := by
  obtain ⟨e, eIn, eNamed, eLink⟩ := (owns.owned run member).instanceScopes index scope slot
  have present : scope ∈ scopeIds s := List.mem_map.mpr ⟨e, eIn, eNamed⟩
  have away : ¬ Laws.State.Within s run.scope scope := eNamed ▸ Laws.State.parent_not_within formed eIn eLink
  rw [(Laws.State.leaveScope_slots s scope).2.1, (Laws.State.clearInside_cleared formed present []).bodies]
  refine List.mem_filter.mpr ⟨member, ?_⟩
  cases contained : (s.inside scope).contains run.scope
  · rfl
  · exact absurd ((Laws.State.inside_iff formed present _).mp (List.contains_iff_mem.mp contained)) away

/-! ## Staged instances (R-01) -/

/-- Of two requests in order in a list that leads with `head`, the second is in the rest, and the first is `head` or
the two are in order in the rest. -/
theorem precedes_cons {α : Type} {head first second : α} {rest : List α} (ordered : Precedes (head :: rest) first second) :
    second ∈ rest ∧ (first = head ∨ Precedes rest first second) := by
  unfold Precedes at ordered ⊢
  rcases List.sublist_cons_iff.mp ordered with tail | ⟨tail, same, sub⟩
  · exact ⟨tail.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _)), .inr tail⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact ⟨sub.subset (List.mem_singleton_self _), .inl rfl⟩

/-- The occurrence `o` of `after` is the instance `staging` stages from `state` for `request` (R-01): the reservation of
the request's element in its scope occurrence, unbegun, continuing into `body`, under a key `state` never issued, its
activation the issuer's at an index from `state`'s next one below `after`'s. -/
structure StagedFrom (state after : State) (body : OccurrenceId) (o : Occurrence) (request : BeginRequest) : Prop where
  element : o.element = request.element
  scope : o.scope = request.scope
  role : o.role = .element
  unbegun : o.begun = false
  continued : o.continuation = .multiInstance body
  keyed : o.id.scope = o.scope
  unissued : ¬ Laws.State.OccurrenceIssued state o.id
  activated : ∃ k, state.issueNext ≤ k ∧ k < after.issueNext ∧ o.activation = .fresh state.issuing k

/-- Staging requests whose scope occurrences stand, are distinct and lie at looping, unstarted elements numbers each
staged instance from the issuer, in request order (R-01). -/
theorem stageRequests_staged {program : Program} (body : OccurrenceId) :
    ∀ (requests : List BeginRequest) (priorities : List (Option Int)) (state : State),
    WellFormed program state → Laws.State.OccurrenceIssued state body → (requests.map (·.scope)).Nodup →
    (∀ request ∈ requests, request.scope ∈ scopeIds state ∧
      program.stagesInstances request.element = true ∧
      ((program.element? request.element).bind (·.start?)).isSome = false) →
    (Feature.MultiInstance.stageRequests body requests priorities state).issuing = state.issuing ∧
      state.issueNext ≤ (Feature.MultiInstance.stageRequests body requests priorities state).issueNext ∧
      (∀ o ∈ (Feature.MultiInstance.stageRequests body requests priorities state).occurrences, o ∈ state.occurrences ∨
        ∃ request ∈ requests, StagedFrom state (Feature.MultiInstance.stageRequests body requests priorities state) body o request) ∧
      ∀ one ∈ (Feature.MultiInstance.stageRequests body requests priorities state).occurrences,
        ∀ two ∈ (Feature.MultiInstance.stageRequests body requests priorities state).occurrences,
        one ∉ state.occurrences → two ∉ state.occurrences → ∀ first second, Precedes requests first second →
        one.scope = first.scope → two.scope = second.scope → ∀ k k', one.activation = .fresh state.issuing k →
        two.activation = .fresh state.issuing k' → k < k' := by
  intro requests
  induction requests with
  | nil =>
    intro _ state _ _ _ _
    rw [Laws.MultiInstance.stageRequests_nil]
    exact ⟨rfl, Nat.le_refl _, fun o present => .inl present, fun one present _ _ absent => absurd present absent⟩
  | cons request rest ih =>
    intro priorities state formed issuedBody nodup standing
    rw [Laws.MultiInstance.stageRequests_cons]
    have facts := standing request (List.mem_cons_self ..)
    have staged := Laws.State.openInstanceJob_staged formed.issuer formed.activations state.logicalTimeMs
      priorities.head?.join request.element request.scope body
    have formed' := Laws.State.openInstanceJob_wellFormed formed state.logicalTimeMs priorities.head?.join request.element facts.1
      issuedBody
      facts.2.1 facts.2.2
    have scopes := (Laws.State.openInstanceJob_frame state state.logicalTimeMs priorities.head?.join request.element
      request.scope body).1
    have apart : request.scope ∉ rest.map (·.scope) := (List.nodup_cons.mp nodup).1
    have folded := ih priorities.tail _ formed' (staged.2.2.1 body issuedBody) (List.nodup_cons.mp nodup).2
      fun other member => ⟨by unfold scopeIds; rw [scopes]; exact (standing other (List.mem_cons_of_mem _ member)).1,
        (standing other (List.mem_cons_of_mem _ member)).2⟩
    generalize Feature.MultiInstance.stageRequests body rest
      priorities.tail (state.openInstanceJob state.logicalTimeMs priorities.head?.join request.element request.scope body).1 =
      after at folded
    generalize (state.openInstanceJob state.logicalTimeMs priorities.head?.join request.element request.scope body).1 =
      middle
      at staged formed' scopes folded
    have issuing : middle.issuing = state.issuing := staged.1
    -- An occurrence `middle` adds is the head's reservation, numbered below `middle`'s next index.
    have head : ∀ o ∈ middle.occurrences, o ∉ state.occurrences → o.scope = request.scope ∧
        StagedFrom state middle body o request := fun o old absent => by
      rcases staged.2.2.2 o old with older | made
      · exact absurd older absent
      · exact ⟨made.2.1, made.1, made.2.1, made.2.2.1, made.2.2.2.1, made.2.2.2.2.1,
          made.2.2.2.2.2.1.trans made.2.1.symm, made.2.2.2.2.2.2.1 facts.1, made.2.2.2.2.2.2.2⟩
    -- An occurrence of `after` absent from `middle` is a later request's, numbered from `middle`'s next index.
    have later : ∀ o ∈ after.occurrences, o ∉ middle.occurrences → ∃ other ∈ rest, StagedFrom middle after body o other :=
      fun o present absent => (folded.2.2.1 o present).resolve_left absent
    -- A later request's occurrence lies outside the head's scope occurrence, so `middle` does not hold it.
    have outside : ∀ o ∈ after.occurrences, o ∉ state.occurrences → ∀ other ∈ rest, o.scope = other.scope →
        o ∉ middle.occurrences := fun o _ absent other member placed old =>
      apart (by rw [← (head o old absent).1, placed]; exact List.mem_map_of_mem member)
    refine ⟨folded.1.trans issuing, Nat.le_trans staged.2.1 folded.2.1, fun o present => ?_, ?_⟩
    · by_cases old : o ∈ middle.occurrences
      · by_cases older : o ∈ state.occurrences
        · exact .inl older
        · have made := (head o old older).2
          obtain ⟨k, above, below, at_⟩ := made.activated
          exact .inr ⟨request, List.mem_cons_self .., ⟨made.element, made.scope, made.role, made.unbegun, made.continued,
            made.keyed, made.unissued, k, above, Nat.lt_of_lt_of_le below folded.2.1, at_⟩⟩
      · obtain ⟨other, member, made⟩ := later o present old
        obtain ⟨k, above, below, at_⟩ := made.activated
        exact .inr ⟨other, List.mem_cons_of_mem _ member, ⟨made.element, made.scope, made.role, made.unbegun,
          made.continued, made.keyed, fun issued => made.unissued (staged.2.2.1 _ issued), k, Nat.le_trans staged.2.1 above, below,
          by rw [at_, issuing]⟩⟩
    · intro one oneIn two twoIn oneAbsent twoAbsent first second ordered oneAt twoAt k k' oneAct twoAct
      obtain ⟨secondRest, firstCase⟩ := precedes_cons ordered
      have twoLater : two ∉ middle.occurrences := outside two twoIn twoAbsent second secondRest twoAt
      have twoAbove : middle.issueNext ≤ k' := by
        obtain ⟨_, _, made⟩ := later two twoIn twoLater
        obtain ⟨k₂, above, _, at_⟩ := made.activated
        rw [twoAct, issuing] at at_
        obtain ⟨-, rfl⟩ := Issue.fresh.inj at_
        exact above
      rcases firstCase with rfl | inRest
      · have oneHead : one ∈ middle.occurrences := Classical.byContradiction fun absent => by
          obtain ⟨other, member, made⟩ := later one oneIn absent
          exact apart (by rw [← oneAt, made.scope]; exact List.mem_map_of_mem member)
        obtain ⟨k₁, _, below, at_⟩ := (head one oneHead oneAbsent).2.activated
        rw [oneAct] at at_
        obtain ⟨-, rfl⟩ := Issue.fresh.inj at_
        exact Nat.lt_of_lt_of_le below twoAbove
      · have oneLater : one ∉ middle.occurrences := outside one oneIn oneAbsent first
          (inRest.subset (List.mem_cons_self ..)) oneAt
        exact folded.2.2.2 one oneIn two twoIn oneLater twoLater first second inRest oneAt twoAt k k'
          (by rw [oneAct, issuing]) (by rw [twoAct, issuing])

/-- Two members of a list, distinct, are in order one way or the other. -/
theorem precedes_total {α : Type} {first second : α} : ∀ {list : List α}, first ∈ list → second ∈ list →
    first ≠ second → Precedes list first second ∨ Precedes list second first
  | [], inside, _, _ => absurd inside List.not_mem_nil
  | head :: rest, one, two, differs => by
    unfold Precedes at *
    rcases List.mem_cons.mp one with rfl | one'
    · exact .inl (List.Sublist.cons_cons _ (List.singleton_sublist.mpr ((List.mem_cons.mp two).resolve_left (Ne.symm differs))))
    · rcases List.mem_cons.mp two with rfl | two'
      · exact .inr (List.Sublist.cons_cons _ (List.singleton_sublist.mpr one'))
      · exact (precedes_total one' two' differs).imp (List.Sublist.cons _) (List.Sublist.cons _)

/-- The begins still queued are in a body's slot order when none of them is for the body. -/
theorem ordered_none {t : State} {run : MultiInstanceRun}
    (none : ∀ index request, QueuedFor run index request → Laws.State.Queued t request → False) :
    Laws.MultiInstance.BeginsOrdered t run where
  signals _ _ _ _ precedes one _ := (none _ _ one (.inl (List.mem_append_right _
    (precedes.subset (List.mem_cons_self ..))))).elim
  tokens _ _ _ _ precedes one _ := (none _ _ one (.inr (List.mem_append_right _
    (precedes.subset (List.mem_cons_self ..))))).elim
  queues _ _ _ _ signal _ one _ := (none _ _ one (.inl (List.mem_append_right _ signal))).elim
  apart _ _ _ _ batch one _ _ _ := (none _ _ one (batch.imp (List.mem_append_right _) (List.mem_append_right _))).elim
  keyedSignals _ _ _ _ _ _ found _ a _ _ := (none _ _ a (.inl (Laws.State.mem_allSignals_of found))).elim
  keyedTokens _ _ _ _ _ _ found _ a _ := (none _ _ a (.inr (Laws.State.mem_allQueuedTokens_of found))).elim
  keyedQueues _ _ _ _ _ _ found _ a _ := (none _ _ a (.inl (Laws.State.mem_allSignals_of found))).elim

/-- Staging a body's instances (R-01) keeps `Numbered` when the body is running or keyed by no running body and none of
its slots active, it opens a slot only while none of its slots is active, its element loops, and `below` orders the
issuer's fresh activations by index: it queues nothing, and each staged instance lies in a scope occurrence issued
since `state`, numbered from the issuer in slot order. -/
theorem NumberedBy.stageInstances {below : Issue → Issue → Prop} {ctx : Ctx} {loop : MultiInstance}
    {state current : State} {requests : List BeginRequest} {priorities : List (Option Int)} {base : MultiInstanceRun}
    {instances : List Iteration} {count : Nat} {running : ActiveIndex}
    (formed : WellFormed ctx.program state) (owns : SlotsOwned state) (held : NumberedBy below ctx.program state)
    (staging : Laws.MultiInstance.Staged (WellFormed ctx.program) Laws.State.Settled ctx loop state current base requests
      priorities instances count running)
    (based : base ∈ state.slots.multiInstances ∨ (∀ run ∈ state.slots.multiInstances, run.occurrence ≠ base.occurrence) ∧
      ∀ scope, Iteration.active scope ∉ base.instances)
    (quiet : Feature.MultiInstance.opening loop.mode base ≠ [] →
      ∀ scope, Iteration.active scope ∉ base.instances)
    (looped : LoopOf ctx.program base.element loop)
    (fresh : ∀ unit i j, i < j → below (.fresh unit i) (.fresh unit j)) :
    NumberedBy below ctx.program (Feature.MultiInstance.setRun
      (Feature.MultiInstance.stageRequests base.occurrence requests priorities current)
      (Laws.MultiInstance.begunRun base instances count running)) := by
  obtain ⟨eachRun, qs⟩ := held
  have shaped := staging.shaped
  have requested := staging.requested
  have occurrences := staging.occurrences
  have signals := staging.signals
  have tokens := staging.tokens
  have keyedSignals := staging.queuedSignals
  have keyedTokens := staging.queuedTokens
  have entering := staging.entering
  have nodup := staging.nodup
  have each := staging.each
  clear staging
  have staged := stageRequests_staged (program := ctx.program) base.occurrence requests priorities current entering.1 entering.2.1.1
    nodup fun request member => ⟨(entering.2.2.2.2.1 request member).2.1, (each request member).2.2⟩
  have frame := Laws.MultiInstance.stageRequests_frame base.occurrence requests priorities current
  have qTokens := Laws.MultiInstance.stageRequests_batchTokens base.occurrence requests priorities current
  generalize Feature.MultiInstance.stageRequests base.occurrence requests priorities current = queued at staged frame qTokens shaped
  have reruns := reruns_of_shaped formed shaped based
  have opens := shaped.opens
  have aSame := Laws.MultiInstance.setRun_eq queued (Laws.MultiInstance.begunRun base instances count running)
  have aFewer : BeginsFewer state (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)) := by
    rw [aSame]
    exact .same (by rw [frame.2.2.2.2.2, signals]) (by rw [qTokens, tokens]) (by rw [frame.2.2.2.1, keyedSignals])
      (by rw [frame.2.2.2.2.1, keyedTokens])
  have aSignals : Laws.State.allSignals (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)) =
      Laws.State.allSignals state := by
    rw [aSame]; unfold Laws.State.allSignals; dsimp only; rw [frame.2.2.2.2.2, signals, frame.2.2.2.1, keyedSignals]
  have aPending : ∀ element, OccurPending (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running)) element →
      OccurPending state element := fun element pending =>
    Laws.Step.occurPending_within (fun _ member => .inl (by rw [← aSignals, aSame]; exact member)) (.same shaped.slots)
      ((Laws.MultiInstance.setRun_occurPending queued _ element).mp pending)
  clear aSame
  revert reruns aFewer aSignals aPending
  generalize Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running) = after
  intro reruns aFewer aSignals aPending
  generalize (Laws.MultiInstance.begunRun base instances count running) = next at reruns opens
  have fields : next.occurrence = base.occurrence ∧ next.element = base.element ∧ next.instances = instances :=
    ⟨reruns.occurrence, reruns.element, reruns.instances⟩
  have aRuns := reruns.runs
  have aNext := reruns.mem
  have aKeep := reruns.keep
  have aScopes := reruns.scopes
  have aOccs := reruns.occurrences
  have oldSlot := reruns.oldSlot
  have baseIn := reruns.baseIn
  have occBelow := reruns.occBelow
  have queuedBelow := reruns.queuedBelow
  have runIssued : ∀ r ∈ state.slots.multiInstances, ∀ scope, Iteration.active scope ∈ r.instances →
      Laws.State.ScopeIssued state scope := fun r mine scope active => by
    obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp active
    obtain ⟨entry, inside, named, _⟩ := (owns.owned r mine).instanceScopes i scope slot
    exact named ▸ formed.issued.scopes entry inside
  -- An occurrence of `after` is one of `state` or an instance staged for a request, whose scope occurrence is new.
  have origin : ∀ o ∈ after.occurrences, o ∈ state.occurrences ∨
      ∃ request ∈ requests, StagedFrom current queued base.occurrence o request := fun o inside =>
    (staged.2.2.1 o (aOccs ▸ inside)).imp_left (occurrences ▸ ·)
  have newScope : ∀ o request, request ∈ requests → StagedFrom current queued base.occurrence o request →
      ¬ Laws.State.ScopeIssued state o.scope := fun o request member made => made.scope ▸ (each request member).1
  have idle : ∀ o ∈ after.occurrences, o ∉ state.occurrences → ∀ scope, Iteration.active scope ∉ base.instances :=
    fun o inside outside => by
      obtain ⟨request, member, _⟩ := (origin o inside).resolve_left outside
      obtain ⟨picked, indices, named, _⟩ := requested
      refine quiet fun empty => ?_
      rw [empty, List.map_eq_nil_iff] at indices
      rw [indices] at named
      simp only [List.map_nil] at named
      rw [named] at member
      cases member
  have queuedIn : ∀ request, Laws.State.Queued after request → Laws.State.Queued state request :=
    fun _ inQueue => aFewer.queued inQueue
  have unnamed : ∀ request, Laws.State.Queued state request → ∀ o request', request' ∈ requests →
      StagedFrom current queued base.occurrence o request' → request.reserved ≠ some o.id := fun request inQueue o request' member made named => by
    have issued := ((formed.claimed.named request inQueue).2 o.id (by simp only [Laws.State.names, named, Option.toList_some, List.mem_append, List.mem_singleton, true_or])).1.1
    exact newScope o request' member made (made.keyed ▸ issued.1)
  have newOrder : ∀ o ∈ after.occurrences, ∀ o' ∈ after.occurrences, ∀ request ∈ requests, ∀ request' ∈ requests,
      StagedFrom current queued base.occurrence o request → StagedFrom current queued base.occurrence o' request' →
      ∀ i j : Nat, i < j → next.instances[i]? = some (Iteration.active o.scope) →
        next.instances[j]? = some (Iteration.active o'.scope) →
      below o.activation o'.activation := by
    intro o inside o' inside' request member request' member' made made' i j lower one two
    obtain ⟨k, -, -, at_⟩ := made.activated
    obtain ⟨k', -, -, at'⟩ := made'.activated
    have slotOf : ∀ r ∈ requests, ∀ i, next.instances[i]? = some (.active r.scope) → ∀ i',
        i' ∈ Feature.MultiInstance.opening loop.mode base → instances[i']? = some (.active r.scope) → i' = i :=
      fun r _ i slot i' opened slot' => opens.apart i' i r.scope opened (fields.2.2 ▸ slot') slot
    have differs : request ≠ request' := fun same => by
      subst same
      obtain ⟨i', opened, -, slot'⟩ := requested_mem requested member
      have a := slotOf request member i (made.scope ▸ one) i' opened slot'
      have b := slotOf request member j (made'.scope ▸ two) i' opened slot'
      omega
    have outside : o ∉ current.occurrences := fun old => newScope o request member made (occBelow o (occurrences ▸ old))
    have outside' : o' ∉ current.occurrences := fun old => newScope o' request' member' made' (occBelow o' (occurrences ▸ old))
    rw [at_, at']
    rcases precedes_total member member' differs with forward | backward
    · exact fresh _ _ _ (staged.2.2.2 o (aOccs ▸ inside) o' (aOccs ▸ inside') outside outside' request request' forward
        made.scope made'.scope k k' (staged.1 ▸ at_) (staged.1 ▸ at'))
    · obtain ⟨a, b, ordered⟩ := requested_ordered requested
        (Laws.MultiInstance.opening_ordered loop.mode base) backward
      obtain ⟨reversed, aIn, bIn, slots⟩ := ordered
      have a' := slotOf request' member' j (made'.scope ▸ two) a aIn slots.1
      have b' := slotOf request member i (made.scope ▸ one) b bIn slots.2
      omega
  refine ⟨fun r member => ?_, ?_⟩
  · rcases aRuns r member with mine | same
    · refine ⟨fun first second firstScope secondScope lower one two earlier earlierIn later laterIn earlierAt laterAt
        earlierOn laterOn earlierRole laterRole => ?_, fun scope active o inside at_ named role => ?_⟩
      · rcases origin earlier earlierIn with oldE | ⟨_, _, madeE⟩
        · rcases origin later laterIn with oldL | ⟨_, _, madeL⟩
          · exact (eachRun r mine.1).1 first second firstScope secondScope lower one two earlier oldE later oldL earlierAt
              laterAt earlierOn laterOn earlierRole laterRole
          · exact absurd (Laws.Step.multiInstance_inj (madeL.continued.symm.trans laterOn)) (Ne.symm mine.2)
        · exact absurd (Laws.Step.multiInstance_inj (madeE.continued.symm.trans earlierOn)) (Ne.symm mine.2)
      · rcases origin o inside with old | ⟨request, inRequests, made⟩
        · exact (eachRun r mine.1).2 scope active o old at_ named role
        · exact absurd (at_ ▸ runIssued r mine.1 scope active) (newScope o request inRequests made)
    · subst same
      refine ⟨fun first second firstScope secondScope lower one two earlier earlierIn later laterIn earlierAt laterAt
        earlierOn laterOn earlierRole laterRole => ?_, fun scope active o inside at_ named role => ?_⟩
      · rcases origin earlier earlierIn with oldE | ⟨rE, inE, madeE⟩
        · have one' := oldSlot first firstScope one (earlierAt ▸ occBelow earlier oldE)
          rcases origin later laterIn with oldL | ⟨_, _, _⟩
          · have two' := oldSlot second secondScope two (laterAt ▸ occBelow later oldL)
            exact (eachRun base (baseIn _ _ one')).1 first second firstScope secondScope lower one' two' earlier oldE
              later oldL earlierAt laterAt (fields.1 ▸ earlierOn) (fields.1 ▸ laterOn) earlierRole laterRole
          · exact (idle later laterIn (fun old => ‹StagedFrom _ _ _ _ _› |> fun made =>
              newScope later _ ‹_› made (occBelow later old)) _ (List.mem_of_getElem? one')).elim
        · rcases origin later laterIn with oldL | ⟨rL, inL, madeL⟩
          · have two' := oldSlot second secondScope two (laterAt ▸ occBelow later oldL)
            exact (idle earlier earlierIn (fun old => newScope earlier rE inE madeE (occBelow earlier old)) _
              (List.mem_of_getElem? two')).elim
          · exact newOrder earlier earlierIn later laterIn rE inE rL inL madeE madeL first second lower
              (earlierAt ▸ one) (laterAt ▸ two)
      · rcases origin o inside with old | ⟨_, _, made⟩
        · obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp active
          have slot' := oldSlot i scope slot (at_ ▸ occBelow o old)
          exact fields.1 ▸ (eachRun base (baseIn _ _ slot')).2 scope (List.mem_of_getElem? slot') o old at_
            (fields.2.1 ▸ named) role
        · exact made.continued.trans (congrArg _ fields.1.symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun r member => by
      rcases aRuns r member with mine | same
      · exact qs.looped r mine.1
      · subst same
        exact ⟨loop, fields.2.1 ▸ looped⟩
  · exact fun r member o inside on role active => by
      rcases origin o inside with old | ⟨request, inRequests, made⟩
      · rcases aRuns r member with mine | same
        · exact qs.continued r mine.1 o old on role active
        · subst same
          obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp active
          have slot' := oldSlot i o.scope slot (occBelow o old)
          exact fields.2.1 ▸ qs.continued base (baseIn _ _ slot') o old (fields.1 ▸ on) role (List.mem_of_getElem? slot')
      · have owner := Laws.Step.multiInstance_inj (made.continued.symm.trans on)
        rcases aRuns r member with mine | same
        · exact absurd owner.symm mine.2
        · subst same
          exact made.element.trans ((each request inRequests).2.1.trans fields.2.1.symm)
  · exact fun request inQueue unreserved body on stands => by
      have old := queuedIn request inQueue
      have standsOld : request.scope ∈ scopeIds state := by
        rw [scopeIds, aScopes, frame.1] at stands
        obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
        exact List.mem_map.mpr ⟨entry, (shaped.scopes entry (frame.1 ▸ inside)).resolve_right
          fun new => new (named ▸ queuedBelow request old), named⟩
      obtain ⟨r, mine, owner, rest⟩ := qs.targets request old unreserved body on standsOld
      by_cases differs : r.occurrence = base.occurrence
      · have baseMember : base ∈ state.slots.multiInstances := based.elim id fun apart =>
          absurd differs (apart.1 r mine)
        obtain rfl := Laws.State.nodup_map_eq owns.keyed mine baseMember differs
        obtain ⟨element, active⟩ := rest
        obtain ⟨j, slot⟩ := List.mem_iff_getElem?.mp active
        have unopened : j ∉ Feature.MultiInstance.opening loop.mode r := fun opened =>
          quiet (List.ne_nil_of_mem opened) _ active
        refine ⟨next, aNext, fields.1.trans owner, element.trans fields.2.1.symm, ?_⟩
        exact List.mem_of_getElem? (by rw [opens.unopened j unopened]; exact slot)
      · exact ⟨r, aKeep r mine differs, owner, rest⟩
  · exact fun request inQueue id named body on o inside xid => by
      have old := queuedIn request inQueue
      rcases origin o inside with oldO | ⟨request', member', made⟩
      · exact qs.released request old id named body on o oldO xid
      · exact absurd (named.trans (congrArg _ xid.symm)) (unnamed request old o request' member' made)
  · exact fun request inQueue r member active id named o inside xid xelement xrole => by
      have old := queuedIn request inQueue
      rcases origin o inside with oldO | ⟨request', member', made⟩
      · rcases aRuns r member with mine | same
        · exact qs.reserved request old r mine.1 active id named o oldO xid xelement xrole
        · subst same
          obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp active
          have slot' := oldSlot i request.scope slot (queuedBelow request old)
          exact qs.reserved request old base (baseIn _ _ slot') (List.mem_of_getElem? slot') id named o oldO xid
            (fields.2.1 ▸ xelement) xrole
      · exact absurd (named.trans (congrArg _ xid.symm)) (unnamed request old o request' member' made)
  · exact fun o inside unbegun => (origin o inside).elim (fun old => qs.reservations o old unbegun)
      fun ⟨_, _, made⟩ => .inr ⟨_, made.continued⟩
  · exact fun element pending => qs.occurs element (aPending element pending)
  · intro r member
    rcases aRuns r member with mine | same
    · exact ordered_fewer (qs.ordered r mine.1) aFewer fun _ _ for_ => for_
    · subst same
      by_cases busy : ∃ scope, Iteration.active scope ∈ base.instances
      · obtain ⟨scope, active⟩ := busy
        have empty : Feature.MultiInstance.opening loop.mode base = [] :=
          Classical.byContradiction fun opened => quiet opened scope active
        obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp active
        exact ordered_fewer (qs.ordered base (baseIn _ _ slot)) aFewer fun index request for_ =>
          ⟨fields.1 ▸ for_.1, by rw [← opens.unopened index (by rw [empty]; exact List.not_mem_nil)]; exact for_.2.1,
            for_.2.2⟩
      · exact ordered_none fun index request for_ inQueue =>
          busy ⟨_, List.mem_of_getElem? (oldSlot index request.scope for_.2.1 (queuedBelow request (queuedIn request inQueue)))⟩
  · exact fun schedule request token => qs.deferred schedule request (aFewer.token_mem token)
  · exact fun r member request index queued' scope inQueue for_ slot begun' => by
      obtain ⟨o, inside, found⟩ := begun'
      obtain ⟨at_, on, role⟩ := found
      have old := queuedIn request inQueue
      rcases origin o inside with oldO | ⟨request', member', made⟩
      · rcases aRuns r member with mine | same
        · exact qs.above r mine.1 request index queued' scope old for_ slot ⟨o, oldO, at_, on, role⟩
        · subst same
          have slot' := oldSlot index scope slot (at_ ▸ occBelow o oldO)
          exact qs.above base (baseIn _ _ slot') request index queued' scope old
            ⟨fields.1 ▸ for_.1, oldSlot queued' request.scope for_.2.1 (queuedBelow request old), for_.2.2⟩ slot'
            ⟨o, oldO, at_, fields.1 ▸ on, role⟩
      · have owner := Laws.Step.multiInstance_inj (made.continued.symm.trans on)
        rcases aRuns r member with mine | same
        · exact absurd owner.symm mine.2
        · subst same
          exact (idle o inside (fun oldO => newScope o request' member' made (occBelow o oldO)) _
            (List.mem_of_getElem? (oldSlot queued' request.scope for_.2.1 (queuedBelow request old)))).elim

/-! ## The registered Multi-Instance hooks -/

/-- `Hooks.completeBody` keeps `Numbered`: it queues the body's completion. -/
theorem numbered_completeBody {below : Issue → Issue → Prop} {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State} (held : NumberedBy below ctx.program state)
    (ran : Feature.MultiInstance.completeBody ctx header envelope loop occurrence state = .ok after) :
    NumberedBy below ctx.program after := by
  obtain ⟨run, _, rfl⟩ := Laws.MultiInstance.completeBody_spec ran
  obtain ⟨writes, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop run state
  rw [same]
  exact held.signalOther Laws.Step.complete_apart

/-- `Hooks.enterBody` keeps `Numbered`: it holds the occurrence, or enters the body's scope occurrence. -/
theorem numbered_enterBody {below : Issue → Issue → Prop} {ctx : Ctx} {header : Header} {envelope : Envelope}
    {loop : MultiInstance} {occurrence : Occurrence} {state after : State} {result : Option ScopeOccurrenceId}
    (formed : WellFormed ctx.program state) (owns : SlotsOwned state) (held : NumberedBy below ctx.program state)
    (member : occurrence ∈ state.occurrences)
    (ran : Feature.MultiInstance.enterBody ctx header envelope loop occurrence state = .ok (after, result)) :
    NumberedBy below ctx.program after := by
  rcases Laws.MultiInstance.enterBody_spec ran with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact held.hold occurrence
  · exact held.enterScope formed owns header.id occurrence.scope [] (some occurrence.id)
      (formed.owned.occurrenceScopes occurrence member)

/-- `Hooks.behaveBody` keeps `Numbered`: it completes an empty body, or begins the instances of the body its entry
entered, which no running body was keyed by when it was begun, every slot waiting. -/
theorem numbered_behaveBody {below : Issue → Issue → Prop} {ctx : Ctx} {header : Header} {envelope : Envelope}
    {loop : MultiInstance} {occurrence : Occurrence} {scope : ScopeOccurrenceId} {begunState entered state after : State}
    (ops : Laws.MultiInstance.MultiInstanceOps ctx.program (WellFormed ctx.program) Laws.State.Settled)
    (formed : WellFormed ctx.program state) (owns : SlotsOwned state) (held : NumberedBy below ctx.program state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (looped : LoopOf ctx.program header.id loop)
    (unrun : ∀ run ∈ begunState.slots.multiInstances, run.occurrence ≠ occurrence.id)
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some scope))
    (frame : Laws.Step.BeginFrame entered state) (fresh : ∀ unit i j, i < j → below (.fresh unit i) (.fresh unit j))
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop occurrence scope state = .ok after) :
    NumberedBy below ctx.program after := by
  rcases Laws.MultiInstance.behaveBody_spec ran with ⟨writes, rfl⟩ | ⟨locals, strings, rest⟩
  · exact held.signalOther Laws.Step.complete_apart
  obtain ⟨count, items, ⟨-, counters⟩, ⟨facts, priorities, rfl⟩⟩ := rest
  have entered := Proofs.MultiInstance.behaveBody_entering ops entry formed member begun frame.scopes
    (congrArg (·.multiInstances) frame.slots) locals strings count items facts counters
  have entering := entered.entering
  have coherent := entered.coherent
  have runs := entered.runs
  have formed : WellFormed ctx.program ((state.bindLocals scope locals).recordWrites facts) := entering.1
  have owns := (owns.sameBut (Laws.State.bindLocals_same state scope locals)).recordWrites facts
  have held := (held.bindLocals scope locals).recordWrites facts
  have idle : ∀ scope, Iteration.active scope ∉ List.replicate count Iteration.waiting := fun _ active => by
    cases List.eq_of_mem_replicate active
  cases staged : ctx.program.stagesInstances header.id
  · rw [Laws.MultiInstance.generate_begins _ _ _ _ _ _ staged]
    obtain ⟨queued, instances, begunWith⟩ := Laws.MultiInstance.beginInstances_spec ops coherent entering staged looped
    obtain ⟨begunCount, running, made, begunAt⟩ := begunWith
    rw [made]
    exact NumberedBy.beginInstances formed owns held begunAt
      (.inr ⟨fun run inside => unrun run (runs ▸ inside), by simpa only [Laws.State.instances_mk_slotsOf] using idle⟩)
      (fun _ => by simpa only [Laws.State.instances_mk_slotsOf] using idle) looped
  · obtain ⟨current, requests, rest⟩ := Laws.MultiInstance.stageInstances_staged ops coherent entering staged
    obtain ⟨instances, begunCount, running, rest⟩ := rest
    rw [rest.1]
    exact NumberedBy.stageInstances formed owns held rest.2
      (.inr ⟨fun run inside => unrun run (runs ▸ inside), by simpa only [Laws.State.instances_mk_slotsOf] using idle⟩)
      (fun _ => by simpa only [Laws.State.instances_mk_slotsOf] using idle) looped fresh

/-- `Hooks.instanceCompleted` and `Hooks.instanceEnded` keep `Numbered` for an instance in a scope occurrence that
stands: they record the instance's slot, leaving its scope occurrence, which takes nothing else of the numbering, write
the body's counters or not, then complete the body or begin its next instances. -/
theorem numbered_instanceLeft {below : Issue → Issue → Prop} {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId}
    {state after : State} (ops : Laws.MultiInstance.MultiInstanceOps ctx.program (WellFormed ctx.program) Laws.State.Settled)
    (formed : WellFormed ctx.program state) (owns : SlotsOwned state) (held : NumberedBy below ctx.program state)
    (stands : scope ∈ scopeIds state)
    (ownsLeft : ∀ run index how results, run ∈ state.slots.multiInstances →
      run.instances[index]? = some (.active scope) → Laws.MultiInstance.OutputFits ctx.program run how →
      SlotsOwned (Laws.MultiInstance.leftWith ctx.positionLe state scope (Laws.MultiInstance.recorded run index how results)))
    (parallel : ∀ run ∈ state.slots.multiInstances, ∀ loop, LoopOf ctx.program run.element loop →
      loop.mode = .parallel → ∀ slot ∈ run.instances, slot ≠ .waiting)
    (fresh : ∀ unit i j, i < j → below (.fresh unit i) (.fresh unit j))
    (ended : Laws.MultiInstance.InstanceLeft ctx body scope state after) :
    NumberedBy below ctx.program after := by
  rcases ended with ⟨run, loop, index, found⟩ | ⟨run, loop, index, stood⟩
  rotate_left
  -- The record keeps its slots; the job's anchor numbers on the job counter (R-04).
  · obtain ⟨kept, priority, rfl⟩ := stood.stood
    have member := Laws.MultiInstance.found_mem stood.found
    have slot := (formed.settled.coherent run member).slot_of stood.named
    have view := awaiting_instances run index kept
    have set := held.narrow (next := { run with awaiting := run.awaiting.insert index kept })
      (Laws.MultiInstance.runsKeyed state) member rfl rfl (fun _ _ found => by rwa [view] at found)
      fun _ _ found _ => by rwa [view]
    have setFormed := (ops.standAfter state run index scope kept priority formed member stood.named stands
      (stand_anchored (formed.settled.placed run member) slot stands)).1
    rw [Laws.MultiInstance.stand_eq]
    exact set.openInstanceAfterJob setFormed (by rw [Laws.MultiInstance.setRun_eq]; exact stands) _ _ _ _
  obtain ⟨how, done⟩ := found
  obtain ⟨results, counted, left, ended⟩ := done.ends
  have member := Laws.MultiInstance.found_mem done.found
  have coherent := formed.settled.coherent run member
  have slotAt := done.slot coherent
  have view := done.recorded_instances coherent results
  have leaves := Laws.State.leaveScope_left (le := ctx.positionLe) formed stands
  have recordedSlot : ∀ (i : Nat) (found : ScopeOccurrenceId),
      (Laws.MultiInstance.recorded run index how results).instances[i]? = some (.active found) →
        i ≠ index ∧ run.instances[i]? = some (.active found) := fun i found slot => by
    have differs : i ≠ index := fun same => by
      rw [same, view, List.getElem?_set_self (List.getElem?_eq_some_iff.mp slotAt).1] at slot
      exact how.slot_ne_active _ (Option.some.inj slot)
    exact ⟨differs, by
      rw [view, List.getElem?_set_ne (Ne.symm differs)] at slot
      exact slot⟩
  have leftHeld : NumberedBy below ctx.program
      (Laws.MultiInstance.leftWith ctx.positionLe state scope (Laws.MultiInstance.recorded run index how results)) := by
    have keyedLeft : Laws.MultiInstance.RunsKeyed (state.leaveScope ctx.positionLe scope) := by
      unfold Laws.MultiInstance.RunsKeyed
      rw [(Laws.State.leaveScope_slots state scope).2.1,
        (Laws.State.clearInside_cleared formed stands []).bodies]
      exact owns.keyed.sublist (List.filter_sublist.map _)
    refine (held.leaveScope ctx.positionLe formed owns stands).narrow keyedLeft (leaveScope_keeps_body formed owns member slotAt)
      rfl rfl (fun i found slot => (recordedSlot i found slot).2) fun i found slot present => ?_
    have differs : i ≠ index := fun same => by
      rw [same, slotAt] at slot
      obtain rfl := Iteration.active.inj (Option.some.inj slot)
      obtain ⟨entry, inside, entryNamed⟩ := List.mem_map.mp present
      exact ((leaves.scopes entry).mp inside).2 (entryNamed ▸ .refl _)
    rw [view, List.getElem?_set_ne (Ne.symm differs)]
    exact slot
  have leftOwned := ownsLeft run index how results member slotAt done.fits
  have countedHeld : NumberedBy below ctx.program counted ∧ SlotsOwned counted := by
    obtain ⟨facts, left⟩ := left
    rcases left with rfl | ⟨target, counts, rule, -, rfl⟩
    · exact ⟨leftHeld.recordWrites facts, leftOwned.recordWrites facts⟩
    · refine ⟨(leftHeld.signalOther Laws.Step.write_apart).recordWrites facts, SlotsOwned.recordWrites ?_ facts⟩
      rw [Laws.State.signal_eq]
      have owned := leftOwned
      exact ⟨owned.keyed, fun run inside => have each := owned.owned run inside
        ⟨each.body, each.bodyScope, each.instanceScopes, each.ownScopes⟩, owned.bodyOwns, owned.unowned⟩
  rcases ended with rfl | ⟨items, priorities, rfl⟩
  · obtain ⟨written, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop
      (Laws.MultiInstance.recorded run index how results) counted
    rw [same]
    exact countedHeld.1.signalOther Laws.Step.complete_apart
  · obtain ⟨entering, _, present⟩ := counted_entering ops formed stands done left
    have recordedCoherent := done.recorded_coherent coherent results
    have quiet := quiet_of_parallel (Laws.MultiInstance.Coherent.indexed recordedCoherent) (mode := loop.mode)
      fun mode slot inside => by
        rw [view] at inside
        obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp inside
        by_cases same : i = index
        · rw [same, List.getElem?_set_self (List.getElem?_eq_some_iff.mp slotAt).1] at at_
          exact (Option.some.inj at_) ▸ how.slot_ne_waiting
        · rw [List.getElem?_set_ne (Ne.symm same)] at at_
          exact parallel run member loop done.looped mode slot (List.mem_of_getElem? at_)
    cases staged : ctx.program.stagesInstances (Laws.MultiInstance.recorded run index how results).element
    · rw [Laws.MultiInstance.generate_begins _ _ _ _ _ _ staged]
      obtain ⟨queued, instances, begunWith⟩ := Laws.MultiInstance.beginInstances_spec ops
        recordedCoherent entering staged done.looped
      obtain ⟨begunCount, running, made, begunAt⟩ := begunWith
      rw [made]
      exact NumberedBy.beginInstances entering.1 countedHeld.2 countedHeld.1 begunAt (.inl present) quiet done.looped
    · obtain ⟨current, requests, rest⟩ := Laws.MultiInstance.stageInstances_staged ops
        recordedCoherent entering staged
      obtain ⟨instances, begunCount, running, rest⟩ := rest
      rw [rest.1]
      exact NumberedBy.stageInstances entering.1 countedHeld.2 countedHeld.1 rest.2 (.inl present) quiet done.looped
        fresh

end Kernel.Proofs.MultiInstance
