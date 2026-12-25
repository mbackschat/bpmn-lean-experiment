module

public import Bounded
public import Accuracy
import all Accuracy
import all Kernel.Laws.Step
import all Kernel.State
import all Kernel.State.Removal
import all Kernel.State.Items
import all Kernel.Step.Begin
import all Kernel.Feature.Work
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws

/-! # Spike (K5b, repricing): a Terminate End beside another stretch's pending signals

The lane asks for an empty signal queue at a Terminate End, since a pending firing may be all that excuses a stale condition and the clearing
may take the firing's item. Between two stretches the queue is not empty: an admitted run reaches a Terminate End's token beside the signals a
sibling Scope's token queued. What the clearing needs is weaker, that no pending firing names an item in the cleared region. The four
theorems after `Carried.clearsPast` are the lane's own with that premise in place of the empty queue. -/

@[expose] public section

namespace K5bAccuracy

open Kernel Kernel.Laws.State Kernel.Feature.Subscriptions Kernel.Laws.Step Kernel.Step
open Laws.State (RangeKeyed AttachedIndexed)

variable [Waits] {ctx : Ctx} {s t : State}

/-- No pending firing names an item that stands in the region of `scope`. -/
def Clear (s : State) (scope : ScopeOccurrenceId) : Prop :=
  ∀ key write, Signal.fire key (.condition write) ∈ allSignals s → ∀ f, s.openItems[key]? = some f → ¬ Kernel.Proofs.Concurrency.Equal.Above f.scope scope

omit [Waits] in
theorem Clear.same {scope : ScopeOccurrenceId} (clear : Clear s scope) (signals : allSignals t = allSignals s) (items : t.openItems = s.openItems) : Clear t scope :=
  fun key write queued f found => clear key write (signals ▸ queued) f (items ▸ found)

omit [Waits] in
theorem Clear.quiet {scope : ScopeOccurrenceId} (quiet : allSignals s = []) : Clear s scope := fun _ _ queued => by rw [quiet] at queued; cases queued

omit [Waits] in
theorem above_of_within {x y : ScopeOccurrenceId} (within : Within s y x) : Kernel.Proofs.Concurrency.Equal.Above y x := by
  induction within with
  | refl => exact List.suffix_refl _
  | parent entry z x _ parent _ ih =>
    obtain ⟨segment, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp ((ScopeOccurrence.parent_eq entry).symm.trans parent)
    exact ih.trans (show z.segments <:+ entry.id.segments by rw [segments]; exact List.suffix_cons _ _)

/-- **A clearing no pending firing reaches keeps the invariant**: what a firing excuses outside the region it excuses still. -/
theorem Carried.clearsPast {awaits : OpenItem → Prop} {le : Issue → Issue → Bool} {scope : ScopeOccurrenceId} {keep : List OccurrenceId} (carried : Carried awaits ctx s)
    (present : scope ∈ scopeIds s) (clear : Clear s scope) (empty : ∀ item ∈ itemList s.openItems, item.id.occurrence ∉ keep)
    (formedC : WellFormed ctx.program (s.clearInside le scope keep)) : Carried awaits ctx (s.clearInside le scope keep) := by
  have formed := carried.1
  have cleared := clearInside_cleared (le := le) formed present keep
  have log : (s.clearInside le scope keep).writes = s.writes ∧ (s.clearInside le scope keep).draft.offered = s.draft.offered ∧
      (s.clearInside le scope keep).logicalTimeMs = s.logicalTimeMs := by
    unfold State.clearInside State.recordCancelled; exact ⟨rfl, rfl, rfl⟩
  have signals : allSignals (s.clearInside le scope keep) = allSignals s := allSignals_clearInside s scope keep
  have old : ∀ x ∈ itemList (s.clearInside le scope keep).openItems, x ∈ itemList s.openItems ∧ x.scope ∉ s.inside scope := fun x inside => by
    obtain ⟨old, away⟩ := (cleared.items x).mp inside
    exact ⟨old, fun within => away.elim (fun out => out ((inside_iff formed present _).mp within)) (empty x old)⟩
  have entries : ∀ entry ∈ (s.clearInside le scope keep).scopes, (s.clearInside le scope keep).scopeOf? entry.id = s.scopeOf? entry.id := fun entry member => by
    rw [scopeOf?_of_mem formedC.distinct.scopesKeyed member, scopeOf?_of_mem formed.distinct.scopesKeyed ((cleared.scopes entry).mp member).1]
  -- a standing scope occurrence holds the same standing places after the clearing
  have holds : ∀ entry ∈ (s.clearInside le scope keep).scopes, ∀ x ∈ scopeIds (s.clearInside le scope keep), x ∈ s.inside entry.id → x ∈ (s.clearInside le scope keep).inside entry.id := fun entry member x stands lies => by
    obtain ⟨under, inC, rfl⟩ := List.mem_map.mp stands
    rw [scopes_eq] at inC
    obtain ⟨key, found⟩ := mem_scopeList.mp inC
    have keyed := formedC.distinct.scopesKeyed _ _ found
    exact (inside_iff formedC (List.mem_map_of_mem member) _).mpr (K5bBounded.within_of_above formedC _ _ rfl (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [keyed, found]; rfl))
      (above_of_within ((inside_iff formed (List.mem_map_of_mem ((cleared.scopes entry).mp member).1) _).mp lies)))
  refine ⟨formedC, carried.2.moved formed formedC log.1 log.2.1 log.2.2 (fun x inside _ _ excused => ?_) (fun x inside => .inr ?_) (clear_shrinks formed present keep).sorts⟩
  · have placed := formedC.owned.itemScopes x inside
    rcases excused with ⟨key, write, may, queued, f, withdraw, stored, withdraws, taken⟩ | ⟨at_, root, request, queued, lies, typed⟩
    · have openF : f ∈ itemList s.openItems := mem_itemList.mpr ⟨_, stored⟩
      have outF : f.scope ∉ s.inside scope := fun within => clear key write queued f stored (above_of_within ((inside_iff formed present _).mp within))
      have stillF : f ∈ itemList (s.clearInside le scope keep).openItems := (cleared.items f).mpr ⟨openF, .inl fun within => outF ((inside_iff formed present _).mpr within)⟩
      have standsF : (s.clearInside le scope keep).openItems[key]? = some f := by
        obtain ⟨other, found⟩ := mem_itemList.mp stillF
        have one := formed.distinct.items _ _ stored
        have two := formedC.distinct.items _ _ found
        exact (one.symm.trans two) ▸ found
      refine .inl ⟨key, write, may, signals ▸ queued, f, withdraw, standsF, withdraws, ?_⟩
      cases withdraw with
      | host id =>
        have hangs : f.attachedTo = some id := by rcases withdrawal_of withdraws with ⟨_, h, hangs⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h; exact hangs
        refine taken.imp_right fun h => h.imp_right fun ⟨entry, owned, lies⟩ => ?_
        have own := mem_ownedBy owned
        have still : entry ∈ (s.clearInside le scope keep).scopes := (cleared.scopes entry).mpr ⟨own.1, owned_outside formed present openF outF own.1 own.2 (.inr hangs)⟩
        refine ⟨entry, ?_, holds entry still _ placed lies⟩
        rw [ownedBy_eq formedC.owners]
        exact List.mem_filter.mpr ⟨still, by simp [own.2]⟩
      | arms gateway => exact taken
      | inside region =>
        have same : region = f.scope := by rcases withdrawal_of withdraws with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h; rfl
        subst same
        obtain ⟨entry, member, named⟩ := List.mem_map.mp (formedC.owned.itemScopes f stillF)
        rw [← named] at taken ⊢
        exact taken.imp (holds entry member _ placed) fun ⟨called, rest⟩ => ⟨by rw [calledRoot_eq, entries entry member, ← calledRoot_eq]; exact called, by rw [entries entry member]; exact rest⟩
    · obtain ⟨entry, member, named⟩ := List.mem_map.mp placed
      refine .inr ⟨at_, ⟨?_, root.2⟩, request, signals ▸ queued, lies, typed⟩
      have called := root.1
      rw [← named] at called ⊢
      rw [calledRoot_eq, entries entry member, ← calledRoot_eq]; exact called
  · have ⟨was, outside⟩ := old x inside
    exact ⟨was, clears_home formed formedC present was outside⟩

/-! ## The lane's way to a Terminate End, with the weaker premise -/

theorem arriveThrow_clear (ops : Laws.Propagation.PropagationOps ctx.program (WellFormed ctx.program)) {header : Header} {payload : EventPayload}
    {thrown : Throw} {host : Occurrence} (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s)
    (member : host ∈ s.occurrences) (begun : host.begun = true) (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (event : ((ctx.program.element? host.element).bind (·.event?)).isSome = true) (clear : thrown = .terminate → Clear s host.scope)
    (own : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ host.id)
    (ran : Feature.Propagation.arriveThrow ctx header payload thrown host s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have may : Endable ctx s host.id := endable_begun formed member begun
  unfold Feature.Propagation.arriveThrow at ran
  cases thrown with
  | none => cases ran; exact kept.signal (.complete may)
  | terminate =>
    cases ran
    have cleared := (Carried.clearsPast (awaits := fun _ => False) ⟨formed, kept⟩ (formed.owned.occurrenceScopes host member) (clear rfl)
      (fun item inside => by simpa using own item inside) (ops.terminate ctx.positionLe s host formed member begun).1).2
    have still := (clear_shrinks (le := ctx.positionLe) formed (formed.owned.occurrenceScopes host member) [host.id]).ends may
    split
    · exact (cleared.signal (.complete still)).signal (.plain trivial)
    · exact cleared.signal (.complete still)
  | error record =>
    dsimp only at ran
    split at ran
    · cases ran
    · cases ran; exact (kept.signal (.complete may)).signal .raises
  | escalation record =>
    dsimp only at ran
    split at ran
    · cases ran
    · cases ran; exact kept.signal .raises
  | message record =>
    dsimp only at ran
    unfold Feature.Propagation.throwMessage at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals try cases ran
    · exact kept.signal (.complete may)
    · exact (Carried.waits (awaits := fun _ => False) ⟨formed, kept⟩ host (by simp [OpenKind.created, OpenKind.view])
        (.mute (Laws.State.effect_unsignalled _)) (ops.openEffect _ _ _ formed member begun unstarted role event)).2
  | signal record =>
    dsimp only at ran
    unfold Feature.Propagation.throwSignal at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals try cases ran
    have fired : ∀ (items : List OpenItem) (fire : OpenItem → Signal) (_ : ∀ item (u : State), Fits ctx u (fire item)) (u : State),
        Upkept ctx (fun _ => False) (Excused ctx) u →
        Upkept ctx (fun _ => False) (Excused ctx) (items.foldl (fun state item => state.signal (fire item)) u) := by
      intro items fire fits
      induction items with
      | nil => exact fun _ kept => kept
      | cons first rest ih => exact fun u kept => ih _ (kept.signal (fits _ _))
    have inert : ∀ (items : List OpenItem) (fire : OpenItem → Signal) (u : State), (items.foldl (fun state item => state.signal (fire item)) u).issued = u.issued ∧
        (items.foldl (fun state item => state.signal (fire item)) u).openItems = u.openItems := by
      intro items fire
      induction items with
      | nil => exact fun _ => ⟨rfl, rfl⟩
      | cons first rest ih => exact fun u => ⟨(ih _).1.trans (by dsimp only; rw [signal_eq]), (ih _).2.trans (by dsimp only; rw [signal_eq])⟩
    refine ((fired _ _ ?_ _ kept).intents _).signal (.complete (may.same (inert _ _ _).1 (inert _ _ _).2))
    exact fun _ _ => .fires
  | compensation record =>
    dsimp only at ran
    unfold Feature.Propagation.throwCompensation at ran
    split at ran
    · cases ran
    · cases ran; exact kept.signal (.plain trivial)
  | cancel => cases ran; exact (kept.signal (.complete may)).signal .raises
  | unlisted _ => cases ran

theorem beginThrow_clear {base : Program → State → Prop} (implies : ∀ program state, base program state → WellFormed program state)
    {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work)
    (ops : Laws.Propagation.PropagationOps ctx.program (WellFormed ctx.program))
    {header : Header} {payload : EventPayload} {thrown : Throw} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (unowned : Laws.Flow.OwnsNone s host.id) (named : header.id = host.element) (isThrow : payload.role = .throw thrown)
    (event : (ctx.program.element? host.element).bind (·.event?) = some (header, payload)) (clear : thrown = .terminate → Clear s host.scope)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.eventEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨entered, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨enters, rfl⟩ := Laws.Step.eventEntry_throw isThrow entering
  obtain ⟨enteredBase, stands, -⟩ := contract.enterEvent _ _ _ _ _ _ based member begun named
    (Laws.Step.unscoped_of Laws.Step.event?_scope? (by rw [event]; rfl)) unowned enters
  rw [begins.enterEvent] at enters
  unfold Feature.Work.enterEvent at enters
  obtain ⟨inputs, -, enters⟩ := Laws.ok_bind enters
  cases enters
  have items := enterInputs_items (s := s) (ctx.program.framesElement (.event header payload)) header inputs host
  have keptE : Upkept ctx (fun item => homeOwner item = host.id ∧ item ∈ itemList s.openItems) (Excused ctx)
      (Feature.Work.enterInputs (ctx.program.framesElement (.event header payload)) header inputs host s) :=
    enterInputs_awaits (kept.awaitsMore fun _ => False.elim) (implies _ _ based) (fun item inside home => ⟨home, inside⟩) (implies _ _ enteredBase)
  have bareHome : ∀ item ∈ itemList s.openItems, homeOwner item ≠ host.id := fun item inside home => by
    unfold homeOwner at home
    cases hangs : item.attachedTo with
    | none => rw [hangs] at home; exact (bare item inside).2 home
    | some other => rw [hangs] at home; exact (bare item inside).1 (hangs.trans (congrArg some home))
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  unfold Step.afterEntry Step.openStage at staged
  have arrived : hooks.arriveThrow ctx header payload thrown host
      (Feature.Work.enterInputs (ctx.program.framesElement (.event header payload)) header inputs host s) = .ok t := by simpa [pipeline.silent, bind, Except.bind] using staged
  rw [begins.arriveThrow] at arrived
  exact arriveThrow_clear ops (keptE.awaitsMore fun item awaited => bareHome item awaited.2 awaited.1) (implies _ _ enteredBase) stands begun unstarted role (by rw [event]; rfl)
    (fun is => (clear is).same (enterInputs_signals _ _ _ _) items) (fun item inside => (bare item (items ▸ inside)).2) arrived

theorem dispatch_clear {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) {host : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)}
    (based : base ctx.program s)
    (kept : Waiting ctx (fun item => item.site = .start ∧ item.scope = host.scope ∧ (s.calledRoot host.scope = true ∧ host.scope ≠ State.root) ∧
      ((ctx.program.element? host.element).bind (·.start?)).isSome = true) s)
    (member : host ∈ s.occurrences) (begun : host.begun = true) (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none)
    (inner : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable s host.scope id ∧ Laws.State.Unclaimed s id ∧
      ∀ found ∈ s.occurrences, found.id = id → found.scope = host.scope)
    (calm : ∀ id, entry.inner = some id → ¬ Terminates ctx id.element)
    (bodied : host.role = .multiInstanceBody → (((ctx.program.element? host.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true)
    (newest : s.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key s host))
    (unrun : ∀ run ∈ s.slots.multiInstances, run.occurrence ≠ host.id) (unowned : ∀ scope ∈ s.scopes, scope.occurrence ≠ some host.id)
    (flowNode : host.role.isFlowNode = true) (sole : ScopeAlone ctx s host.element host.scope) (clear : Terminates ctx host.element → Clear s host.scope)
    (early : (ctx.program.element? host.element).bind (·.start?) = none → Early ctx host.element entry.offers writes s t)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.dispatch hooks ctx host entry writes s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have element : (((ctx.program.element? host.element).bind (·.envelope?)).bind (·.multiInstance) = none ∨ host.role ≠ .multiInstanceBody) → host.role = .element := fun single => by
    cases body : host.role
    · rfl
    · rcases single with single | other
      · have := bodied body; rw [single] at this; cases this
      · exact absurd body other
    · simp [body] at flowNode
    · simp [body] at flowNode
  have plain : (ctx.program.element? host.element).bind (·.start?) = none → Upkept ctx (fun _ => False) (Excused ctx) s := fun unstarted =>
    kept.upkept fun item awaited => by rw [unstarted] at awaited; cases awaited.2.2.2
  rcases dispatch_ran ran with ⟨header, payload, isStart, ran⟩ | ⟨unstarted, arrives⟩
  · exact beginStart_upkept implies phases contract pipeline begins admits laws.starts based kept.1 kept.2.2 (fun item inside trigger condition =>
      (kept.2.1 item inside trigger condition).imp_right fun h => h.imp_left fun ⟨at_, lies, called, _⟩ => ⟨at_, lies, startsInstance_called called.1, by simp [called.2]⟩) member begun standing unheld bare ran
  have kept' := plain unstarted
  rcases arrives with ⟨header, envelope, loop, body, named, looped, ran⟩ | ⟨arrives, single⟩
  · exact beginBody_upkept implies phases contract pipeline begins admits (laws.instances admits) based kept' member begun unheld (early unstarted).1 body named looped newest ⟨unowned, unrun⟩ bare ran
  have role : host.role = .element := element (by
    by_cases body : host.role = .multiInstanceBody
    · exact .inl (single body)
    · exact .inr body)
  cases arrives with
  | atActivity named activity ran =>
    rcases beginActivity_upkept implies phases contract pipeline begins admits laws.work based kept' member begun unheld (early unstarted).1 unstarted role unowned named activity
      (fun item inside _ _ hangs => absurd hangs (bare item inside).1) ran with rfl | done
    · exact kept'.holds (unhung_bare bare)
    · exact done
  | atScope named inScope ran =>
    exact beginScope_upkept implies phases contract pipeline begins admits laws.scopes laws.flow based kept' member begun role named unowned inScope (Laws.IL.scope_envelope inScope) (unhung_bare bare) unheld (early unstarted)
      (fun item inside => (bare item inside).2) inner calm (sole (by rw [inScope]; rfl)) (fun item inside _ _ hangs => absurd hangs (bare item inside).1) ran
  | atGateway named ran => exact beginGateway_upkept implies phases contract pipeline begins admits laws.join laws.ends based kept' member begun standing unheld (early unstarted).1 named bare ran
  | atCatch _ reservable caught _ _ =>
    obtain ⟨_, _, _, named, carries, isCatch, stages⟩ := K5bAccuracy.dispatch_catch ran caught
    exact beginCatch_upkept implies phases contract pipeline begins admits based kept' member begun standing unheld unstarted role unowned named isCatch reservable carries bare stages
  | atThrow named event isThrow ran =>
    exact beginThrow_clear implies contract pipeline begins laws.propagation based kept' member begun unstarted role unowned named isThrow event
      (fun is => clear ⟨_, _, event, by rw [isThrow, is]⟩) bare ran
  | atLink _ isLink ran => exact beginLink_upkept implies phases contract pipeline begins admits based kept' member begun standing unheld isLink bare ran

theorem begin_clear {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) {request : BeginRequest} (based : base ctx.program s)
    (kept : Waiting ctx (fun item => item.site = .start ∧ item.scope = request.scope ∧ (s.calledRoot request.scope = true ∧ request.scope ≠ State.root) ∧
      ((ctx.program.element? request.element).bind (·.start?)).isSome = true ∧ request.reserved = none) s)
    (held : Laws.State.HeldBegun s) (admitted : Laws.Step.Admitted s request) (origin : Laws.Step.BeginOrigin pick base ctx.program s request)
    (sole : ∀ element, BeginsElement s request element → ScopeAlone ctx s element request.scope)
    (calm : ∀ id, request.inner = some id → ¬ Terminates ctx id.element)
    (clear : ∀ element, BeginsElement s request element → Terminates ctx element → Clear s request.scope)
    (early : ∀ element, BeginsElement s request element → (ctx.program.element? element).bind (·.start?) = none → Early ctx element request.offers request.writes s t)
    (ran : Step.begin hooks ctx request s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have formed := implies _ _ based
  obtain ⟨sourceType, begun, host, -, made, dispatched⟩ := Laws.Step.begin_ok ran
  have standing := Laws.Step.begin_scope ran
  have stands : request.scope ∈ scopeIds s := by obtain ⟨entry, inside, named⟩ := standing; exact named ▸ List.mem_map_of_mem inside
  have flowNode : host.role.isFlowNode = true := by
    have named : (s.beginOccurrence request (Step.roleOf ctx.program request) sourceType).2 = host := by rw [made]
    cases found : request.reserved.bind s.occurrence? with
    | none => rw [← named, Laws.State.beginOccurrence_role_fresh _ _ found]; exact Laws.Step.roleOf_isFlowNode
    | some reserved =>
      obtain ⟨id, reservedId, lookup⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨member, sameId⟩ := Laws.State.occurrence?_some lookup
      rw [← named, Laws.State.beginOccurrence_role_reserved _ _ found]
      exact ((admitted.2.1 id (by simp [Laws.State.names, reservedId])).1.2 reserved member sameId).2.2.2
  have facts := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) (Step.roleOf ctx.program request) sourceType
  have same := beginOccurrence_rekinds formed request (Step.roleOf ctx.program request) sourceType
  have bare := begun_bare formed request (Step.roleOf ctx.program request) sourceType stands admitted.2.1
  have begunHolds := phases.begin _ s request (Step.roleOf ctx.program request) sourceType based standing admitted
    Laws.Step.roleOf_event (fun body => (Laws.Step.roleOf_body.mp body).1) rfl origin
  have begunMember := Proofs.State.stateFacts.begun s request (Step.roleOf ctx.program request) sourceType
  have newest := phases.newest _ s request (Step.roleOf ctx.program request) sourceType based
  have unrun := phases.unrun _ s request (Step.roleOf ctx.program request) sourceType based standing admitted
  have unowned := phases.unowned _ s request (Step.roleOf ctx.program request) sourceType based standing admitted
  have unheld := Laws.State.begin_unheld formed held (Step.roleOf ctx.program request) sourceType stands
    fun id reserved occurrence there same => ((admitted.2.1 id (by simp [Laws.State.names, reserved])).1.2 occurrence there same).1
  simp only [made] at unheld facts same bare begunHolds begunMember newest unrun unowned
  have items := facts.itemMap.1
  have scope := facts.scope
  have named : BeginsElement s request host.element := by
    rcases facts.source with ⟨reserved, is⟩ | ⟨reserved, is⟩ | is
    · exact .inr ⟨reserved, is.member, is.named, is.element⟩
    · exact .inr ⟨reserved, is.member, is.named, is.element⟩
    · exact .inl is.element
  have fresh : request.reserved = none → host.element = request.element := fun none_ => by
    rcases named with same | ⟨_, _, some_, _⟩
    · exact same
    · rw [none_] at some_; cases some_
  obtain ⟨entry, inside, id⟩ := standing
  refine dispatch_clear implies phases contract pipeline begins admits laws begunHolds.1 ?_ begunMember.1 begunMember.2.1
    ⟨entry, begunMember.2.2.2 ▸ inside, id.trans scope.symm⟩ unheld begunHolds.2 calm (phases.bodied _ _ _ begunHolds.1 begunMember.1) newest unrun unowned flowNode ?_
    (fun terminates => scope ▸ (clear _ named terminates).same facts.signals items) (fun unstarted => by
      have mine := early _ named unstarted
      unfold Early at mine ⊢; rw [same.writes, same.offered, facts.signals]; exact mine) (by rw [items]; exact bare) dispatched
  · have moved := kept.same same items
    refine ⟨moved.1, fun item here trigger condition => (moved.2.1 item here trigger condition).imp_right (·.imp_left fun ⟨at_, lies, called, isStart, none_⟩ => ?_), moved.2.2⟩
    rw [scope, calledRoot_same facts.scopeMap, fresh none_]
    exact ⟨at_, lies, called, isStart⟩
  · exact fun inScope => scope ▸ (sole _ named inScope).same facts.scopeMap same.owners


end K5bAccuracy
