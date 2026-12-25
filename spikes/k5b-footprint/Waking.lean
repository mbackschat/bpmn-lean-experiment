module

public import Offered
public import EqualEffect
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.Laws.IL.Reads
import all Kernel.State
import all Kernel.State.Wait
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b Q3, second half): the offer's footprint in the law's vocabulary, and admission's account over it.

`offer_told`: whatever an offer touches, an effect that writes the batch's names and says of every woken item what
`Equal.Wakened` asks tells of. `waking_sound`: the offer's own effect stays within the account of any unit one of whose visits
writes each name, so a pair admission holds apart is apart in what its offers touch (`Equal.told_apart`). -/

@[expose] public section

namespace K5bWaking

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge Kernel.Feature.Subscriptions K5bOffered K5bQ3.Offer
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (Visit ProgramCatching Conditional Anchors visitSubscription TakesSubscription MayMakeTrue WorkUnit Walked VisitRun)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {names : List String} {s : State}

/-- The names the condition declared at an element reads. -/
def conditionReads (ctx : Ctx) (id : ElementId) (name : String) : Prop :=
  ∃ trigger, conditionOf? ctx id = some trigger ∧ Laws.IL.Holds (expressionReads trigger.condition) name

theorem Woken.meets {item : OpenItem} (awake : wakes ctx names item = true) : ∃ name ∈ names, conditionReads ctx item.element name := by
  obtain ⟨-, trigger, condition, name, inside, holds⟩ := wakes_iff.mp awake
  exact ⟨name, inside, trigger, condition, holds⟩

/-- A job or a Timer waits for no Signal. -/
theorem unsignalled {kind : OpenKind} (timed : kind.view.job.isSome = true ∨ kind.view.timer.isSome = true) : kind.view.signal = none := by
  unfold OpenKind.view at timed ⊢
  cases kind <;> dsimp only at timed ⊢ <;> first | rfl | (split <;> rfl) | simp at timed

/-- What waits for a condition is no job. -/
theorem unjobbed {kind : OpenKind} (waits : kind.view.conditional.isSome = true) : kind.view.job = none := by
  cases kind <;> first | rfl | (unfold OpenKind.view at waits ⊢; dsimp only at waits ⊢; split at waits <;> cases waits)

/-- An open item's home is the scope occurrence it waits in, or one its host owns, directly within that. -/
theorem home_lies {program : Program} (formed : WellFormed program s) {item : OpenItem} (stands : s.openItems[item.id]? = some item) {y : ScopeOccurrenceId}
    (above : Above (homeScope s item) y) : homeScope s item ∈ s.scopeMap ∧ (Above item.id.occurrence.scope y ∨ Hosts s item y) := by
  have member := mem_itemList.mpr ⟨_, stands⟩
  refine ⟨scopeMap_of_ids formed.distinct (K5bAccuracy.home_stands formed member), ?_⟩
  obtain ⟨waited, inside, named, _, scope⟩ := formed.owned.itemOccurrences _ member
  have at_ := formed.owned.occurrenceKeys _ inside
  rw [named, scope] at at_
  unfold homeScope State.ownScope at above
  cases found : s.localScope? (homeOwner item) with
  | none => rw [found, Option.getD_none] at above; exact .inl (at_ ▸ above)
  | some inner =>
    rw [found, Option.getD_some] at above
    obtain ⟨entry, owned, same⟩ := localScope?_owned found
    obtain ⟨key, stored⟩ := mem_scopeList.mp (scopes_eq s ▸ owned.1)
    have keyed := formed.distinct.scopesKeyed _ _ stored
    obtain ⟨_, _, home⟩ := home_stands_at formed stands
    have parent := owned_parent formed stored owned.2.1
    rw [← keyed, same, show (homeOwner item).scope = item.id.occurrence.scope from home] at parent
    obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
    unfold Above at above ⊢
    rw [segments] at above
    rcases List.suffix_cons_iff.mp above with whole | rest
    · refine .inr ?_
      rw [← segments] at whole
      have whole : y = inner := by rw [← ScopeOccurrenceId.ofSegments_eta y, whole, ScopeOccurrenceId.ofSegments_eta]
      rw [whole]
      exact ⟨parent, _, by rw [← same, keyed]; exact stored, owned.2.1⟩
    · exact .inl rest

/-- **Evaluating the items `W` is told** by any effect that wakes each of them, and where it scans for them, writes a name the condition of each reads. -/
theorem evaluation_told {W : OpenItem → Bool} {scans : Prop} (formed : WellFormed ctx.program s) {unit : UnitKey} {effect : Effect}
    (meets : scans → ∀ item, W item = true → item.kind.view.job = none ∧ ∃ name scope, conditionReads ctx item.element name ∧ effect.writes (scope, name))
    (wakened : ∀ item, Woken W s item → Wakened (conditionReads ctx) ctx.program s effect item) :
    Told (conditionReads ctx) ctx.program unit s effect (offerCells ctx W scans s) where
  writes c written := by
    cases written with
    | running => exact .own .running
    | entry woken => exact .recorded (wakened _ woken) rfl
    | scan woken conditional met => exact .rescanned (wakened _ woken) conditional met
  reads c reads := by
    cases reads with
    | running => exact .own .running
    | clock => exact .clock
    | instanceId => exact .instanceId
    | scan scans => exact .wakened (meets scans) fun key item found awake => .inl <| wakened _ ⟨by rw [formed.distinct.items _ _ found]; exact found, awake⟩
    | entry woken => exact .woken (wakened _ woken) .item
    | home woken home =>
      cases home with
      | owners => exact .woken (wakened _ woken) .owners
      | @scope k inside =>
        have owned := (formed.owners.members _ k).mp (Std.ExtTreeMap.mem_keys.mp inside)
        obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
        have parent := owned_parent formed found named
        obtain ⟨_, _, home⟩ := home_stands_at formed woken.1
        rw [show (homeOwner _).scope = _ from home] at parent
        exact .woken (wakened _ woken) (.scope (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) (List.suffix_refl _) (.inr ⟨parent, _, found, named⟩))
    | above woken above => exact .woken (wakened _ woken) (.scope (home_lies formed woken.1 above).1 above (home_lies formed woken.1 above).2)
    | deep woken above =>
      have member := mem_itemList.mpr ⟨_, woken.1⟩
      obtain ⟨waited, inside, named, _, scope⟩ := formed.owned.itemOccurrences _ member
      have at_ := formed.owned.occurrenceKeys _ inside
      rw [named, scope] at at_
      exact .woken (wakened _ woken) (.scope (scopeMap_of_ids formed.distinct (formed.owned.itemScopes _ member)) above (.inl (at_ ▸ above)))
    | binding woken condition above held =>
      exact .woken (wakened _ woken) (.binding (home_lies formed woken.1 above).1 above (home_lies formed woken.1 above).2 ⟨_, condition, held⟩)
    | record woken => exact .woken (wakened _ woken) .record
    | named woken stands above =>
      have member := mem_itemList.mpr ⟨_, woken.1⟩
      have inside := mem_occurrenceList.mpr ⟨_, stands⟩
      have at_ := formed.owned.occurrenceKeys _ inside
      rw [formed.distinct.occurrencesKeyed _ _ stands] at at_
      obtain ⟨waited, inside', named, _, scope⟩ := formed.owned.itemOccurrences _ member
      have here := formed.owned.occurrenceKeys _ inside'
      rw [named, scope] at here
      refine .woken (wakened _ woken) (.scope (scopeMap_of_ids formed.distinct (formed.owned.itemScopes _ member)) ?_ (.inl (at_ ▸ above)))
      rw [← here, at_]; exact above

/-- **An offer's cells are told** by any effect that writes the batch's names and wakes every woken item. -/
theorem offer_told (formed : WellFormed ctx.program s) {unit : UnitKey} {effect : Effect} (writes : ∀ name ∈ names, ∃ scope, effect.writes (scope, name))
    (wakened : ∀ item, Woken (wakes ctx names) s item → Wakened (conditionReads ctx) ctx.program s effect item) :
    Told (conditionReads ctx) ctx.program unit s effect (offerCells ctx (wakes ctx names) True s) := by
  refine evaluation_told formed (fun _ item awake => ?_) wakened
  obtain ⟨name, inside, named⟩ := Woken.meets awake
  obtain ⟨scope, written⟩ := writes name inside
  exact ⟨unjobbed (wakes_iff.mp awake).1, name, scope, named, written⟩

/-! ## The visit that resumes a woken item -/

theorem unstarted {element : Element} {found : Header × EventPayload} (evented : element.event? = some found) : element.start? = none := by
  cases element <;> simp_all [Element.event?, Element.start?]

theorem unstarted_event {element : Element} {found : Header × StartPayload} (started : element.start? = some found) : element.event? = none := by
  cases element <;> simp_all [Element.event?, Element.start?]

/-- An item that waits on its own element waits at an Activity or an Event. -/
theorem wait_typed {program : Program} (formed : WellFormed program s) {item : OpenItem} (stands : s.openItems[item.id]? = some item) (site : item.site = .wait) :
    ((program.element? item.element).bind (·.activity?)).isSome = true ∨ ((program.element? item.element).bind (·.event?)).isSome = true := by
  obtain ⟨⟨task, -, -, -, effect, -⟩, -, -, fits⟩ := formed.sited _ (mem_itemList.mpr ⟨_, stands⟩)
  rw [site] at fits
  obtain ⟨unjobbed, declared⟩ := fits
  have subscribed : Subscribed item.kind → ((program.element? item.element).bind (·.activity?)).isSome = true ∨ ((program.element? item.element).bind (·.event?)).isSome = true :=
    fun waits => (declared waits).imp id fun declares => by
      have declares : (((program.element? item.element).bind (·.event?)).bind (·.2.catch?)).isSome = true := declares
      cases evented : (program.element? item.element).bind (·.event?) with
      | none => rw [evented] at declares; cases declares
      | some _ => rfl
  generalize item.kind = kind at *
  cases kind with
  | userTask => exact .inl (task rfl)
  | message => exact subscribed (.inl rfl)
  | signal => exact subscribed (.inr (.inl rfl))
  | timer => exact subscribed (.inr (.inr (.inl (by simp only [OpenKind.view]; split <;> rfl))))
  | conditional => exact subscribed (.inr (.inr (.inr rfl)))
  | effect => exact effect (.inl rfl)
  | incident => exact effect (.inr rfl)
  | job =>
    unfold OpenKind.view at unjobbed
    dsimp only at unjobbed
    split at unjobbed <;> cases unjobbed

/-- **An open item whose element has a subscription is resumed by a visit of the law**, which catches with that subscription and anchors where the
item is used. -/
theorem item_catching (wired : Wired ctx) (formed : WellFormed ctx.program s) {item : OpenItem} (stands : s.openItems[item.id]? = some item)
    {subscription : Subscription} (subscribed : Kernel.subscription? ctx item.element = some subscription) {waits : Subscription → Prop} (picks : waits subscription) :
    ∃ visit, ProgramCatching ctx.program waits visit ∧ visitSubscription visit = some subscription ∧
      ∀ id, UsedAt ctx.program item id → Anchors ctx.program visit id := by
  have unbound := wired.admits.unbound
  have named := wired.admits.named
  have member := mem_itemList.mpr ⟨_, stands⟩
  obtain ⟨sited, -, -, fits⟩ := formed.sited _ member
  have found := subscribed
  unfold Kernel.subscription? at found
  split at found
  · rename_i host boundary bounded
    cases found
    obtain ⟨hosted, envelope, has, inside, same⟩ := Laws.IL.boundary?_declared bounded
    refine ⟨.fires boundary, ⟨host, hosted, .attached has inside picks⟩, rfl, fun id hangs => ?_⟩
    refine ⟨host, boundary, by rw [same]; exact bounded, ?_⟩
    cases hangs with
    | boundary site =>
      rw [site] at fits
      obtain ⟨-, -, envelope', enveloped, boundary', inside', same'⟩ := fits
      obtain ⟨host', located, has'⟩ := Option.bind_eq_some_iff.mp enveloped
      have one := (Laws.Admission.Flow.boundaryIds_of_references (Laws.AdmissionRegistry.references_of_admit wired.stage.admitted) _ (Laws.IL.element?_mem located) _ hosted _ _ has' has _ inside' _ inside (same'.trans same.symm)).1
      rw [← one]
      exact (Laws.IL.element?_header located).symm
    | arm site =>
      rw [site] at fits
      have declared := fits.2.1
      cases located : ctx.program.element? item.element with
      | none => simp [Declares, located] at declared
      | some _ => rw [unbound _ (by rw [located]; rfl)] at bounded; cases bounded
    | start site located => rw [unbound _ (by rw [located]; rfl)] at bounded; cases bounded
    | wait site =>
      cases located : ctx.program.element? item.element with
      | none => rcases wait_typed formed stands site with typed | typed <;> simp [located] at typed
      | some _ => rw [unbound _ (by rw [located]; rfl)] at bounded; cases bounded
  · dsimp only at found
    rw [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at found
    rcases found with caught | ⟨uncaught, started⟩
    · obtain ⟨⟨header, payload⟩, evented, caught⟩ := Option.bind_eq_some_iff.mp caught
      obtain ⟨event, located, evented⟩ := Option.bind_eq_some_iff.mp evented
      have same := Laws.IL.element?_header located
      refine ⟨.completes event, ⟨event, Laws.IL.element?_mem located, .caught evented caught picks⟩, by simp only [visitSubscription, evented, Option.bind_some, caught], fun id hangs => ?_⟩
      cases hangs with
      | wait _ => exact .inl same.symm
      | boundary site =>
        rw [site] at fits
        have bound : (ctx.program.boundary? item.element).isSome = true := fits.2.1
        rw [unbound _ (by rw [located]; rfl)] at bound; cases bound
      | arm _ => exact .inl same.symm
      | start site found' _ =>
        rw [site] at fits
        obtain ⟨-, start, listed, startId, parented⟩ := fits
        rw [← startId, named start listed] at located
        cases located
        rw [K5bWaking.unstarted evented] at parented
        cases parented
    · obtain ⟨⟨header, payload⟩, within, started⟩ := Option.bind_eq_some_iff.mp started
      obtain ⟨handler, handled, within⟩ := Option.bind_eq_some_iff.mp within
      obtain ⟨parent, parented, handled⟩ := Option.bind_eq_some_iff.mp handled
      obtain ⟨start, starts, rfl⟩ := Option.map_eq_some_iff.mp started
      have starts := wired.starts starts
      refine ⟨.enters handler, ⟨handler, Laws.IL.element?_mem handled, .started ⟨header, payload, within, starts⟩ picks⟩, by simp only [visitSubscription, within, Option.bind_some, starts], fun id hangs => ?_⟩
      obtain ⟨⟨startHeader, startPayload⟩, typed, parented⟩ := Option.bind_eq_some_iff.mp parented
      obtain ⟨own, located, typed⟩ := Option.bind_eq_some_iff.mp typed
      cases hangs with
      | wait site =>
        rcases wait_typed formed stands site with activity | evented
        · rw [located, Option.bind_some] at activity
          cases own <;> simp_all [Element.activity?, Element.start?]
        · rw [located, Option.bind_some] at evented
          rw [unstarted_event typed] at evented; cases evented
      | boundary site =>
        rw [site] at fits
        have bound : (ctx.program.boundary? item.element).isSome = true := fits.2.1
        rw [unbound _ (by rw [located]; rfl)] at bound; cases bound
      | arm site =>
        rw [site] at fits
        have evented : (((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?)).isSome = true := fits.2.1
        rw [located, Option.bind_some, unstarted_event typed] at evented; cases evented
      | start site found' under =>
        obtain ⟨scope, outer, first, at_, second⟩ := under
        rw [located] at found'
        cases found'
        have header := Laws.Step.start?_header typed
        rw [header] at first
        rw [show startHeader.parent = some scope from first] at parented
        cases parented
        rw [handled] at at_
        cases at_
        exact .inl second

/-- **An open item whose element declares a condition is resumed by a visit of the law**, which anchors where the item is
used. -/
theorem item_visit (wired : Wired ctx) (formed : WellFormed ctx.program s) {item : OpenItem} (stands : s.openItems[item.id]? = some item)
    {trigger : ConditionTrigger} (condition : conditionOf? ctx item.element = some trigger) :
    ∃ visit subscription, ProgramCatching ctx.program Conditional visit ∧ visitSubscription visit = some subscription ∧
      subscription.trigger.condition? = some trigger ∧ ∀ id, UsedAt ctx.program item id → Anchors ctx.program visit id := by
  obtain ⟨subscription, subscribed, conditional⟩ := Option.bind_eq_some_iff.mp condition
  obtain ⟨visit, catching, visits, anchors⟩ := item_catching wired formed stands subscribed (waits := Conditional) (by unfold Conditional; rw [conditional]; rfl)
  exact ⟨visit, subscription, catching, visits, conditional, anchors⟩

/-! ## The offer's own effect, and the account over it -/

/-- What an offer of `writes` does: it writes them, reads every name a woken condition reads, at every scope, and uses the
woken items where they are used, each as the visit that resumes it does. -/
def wakingEffect (ctx : Ctx) (writes : List WriteEvent) (s : State) : Effect where
  opens _ := False
  ends _ := False
  removes _ := False
  places _ := False
  writes cell := ∃ write ∈ writes, cell = (write.scope, write.name)
  reads cell := ∃ item, Woken (wakes ctx (writes.map (·.name))) s item ∧ conditionReads ctx item.element cell.2
  uses used := ∃ item name visit subscription trigger id takes, Woken (wakes ctx (writes.map (·.name))) s item ∧ name ∈ writes.map (·.name) ∧
    conditionOf? ctx item.element = some trigger ∧ Laws.IL.Holds (expressionReads trigger.condition) name ∧
    ProgramCatching ctx.program Conditional visit ∧ visitSubscription visit = some subscription ∧ subscription.trigger.condition? = some trigger ∧
    Anchors ctx.program visit id ∧ (takes = true ↔ TakesSubscription visit) ∧ used = { thing := .subscriptions id, takes, named := true }

/-- An offer wakes, in its own effect's sense, what it wakes. -/
theorem waking_wakes (wired : Wired ctx) (formed : WellFormed ctx.program s) {writes : List WriteEvent} {item : OpenItem}
    (woken : Woken (wakes ctx (writes.map (·.name))) s item) : Wakened (conditionReads ctx) ctx.program s (wakingEffect ctx writes s) item := by
  obtain ⟨-, trigger, condition, name, inside, holds⟩ := wakes_iff.mp woken.2
  obtain ⟨visit, subscription, catching, subscribed, conditional, anchors⟩ := item_visit wired formed woken.1 condition
  refine ⟨woken.1, fun id used => ?_, fun name reads scope => ⟨item, woken, reads⟩, ?_⟩
  · by_cases takes : TakesSubscription visit
    · exact ⟨true, item, name, visit, subscription, trigger, id, true, woken, inside, condition, holds, catching, subscribed, conditional, anchors id used, ⟨fun _ => takes, fun _ => rfl⟩, rfl⟩
    · exact ⟨false, item, name, visit, subscription, trigger, id, false, woken, inside, condition, holds, catching, subscribed, conditional, anchors id used, ⟨nofun, fun holds => absurd holds takes⟩, rfl⟩
  · obtain ⟨write, among, rfl⟩ := List.mem_map.mp inside
    exact .inl ⟨_, write.scope, ⟨trigger, condition, holds⟩, write, among, rfl⟩

/-- One of the unit's visits writes `name` in its run. Each name of a batch may have a visit of its own. -/
def Charged (program : Program) (unit : WorkUnit) (name : String) : Prop :=
  ∃ visit chain run, Walked program unit visit chain ∧ VisitRun program unit.walk visit run ∧ Laws.IL.Holds run.writes name

/-- **Admission's account covers the offer**: a unit whose visits write the batch's names, each name one of them, is charged
with what the offer reads, writes and uses. -/
theorem waking_sound (wired : Wired ctx) {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {unit : WorkUnit} {writes : List WriteEvent}
    (charged : ∀ write ∈ writes, Charged ctx.program unit write.name) (formed : WellFormed ctx.program s) :
    Sound ctx.program bounded (unit.account ctx.program) (wakingEffect ctx writes s) := by
  have makes : ∀ {name : String} {run : Kernel.Footprint} {visit : Visit} {subscription : Subscription} {trigger : ConditionTrigger} {element : ElementId},
      conditionOf? ctx element = some trigger → Laws.IL.Holds (expressionReads trigger.condition) name → Laws.IL.Holds run.writes name →
      visitSubscription visit = some subscription → subscription.trigger.condition? = some trigger → MayMakeTrue ctx.program run.writes visit :=
    fun condition holds written subscribed conditional =>
      ⟨_, _, subscribed, conditional, fun _ filtered => absurd filtered (by rw [(wired.condition condition).1.1]; nofun),
        .inr (Laws.IL.NameSet.meets_of_holds holds written)⟩
  refine ⟨?_, ?_, fun _ opens => opens.elim, ?_, fun _ ends => ends.elim, fun _ removes => removes.elim⟩
  · rintro ⟨scope, read⟩ ⟨item, woken, own, condition', reads⟩
    obtain ⟨-, other, condition, name, inside, holds⟩ := wakes_iff.mp woken.2
    obtain rfl : other = own := Option.some.inj (Eq.trans (Eq.symm condition) condition')
    obtain ⟨write, among, rfl⟩ := List.mem_map.mp inside
    obtain ⟨visit, chain, run, walked, ran, written⟩ := charged write among
    obtain ⟨resumed, subscription, catching, subscribed, conditional, -⟩ := item_visit wired formed woken.1 condition'
    exact ⟨{ reads := expressionReads other.condition }, ⟨visit, chain, walked,
      .inr ⟨_, .inr ⟨run, resumed, subscription, other, ran, catching, makes condition' holds written subscribed conditional, subscribed, conditional, rfl⟩, rfl⟩⟩, reads⟩
  · rintro _ ⟨write, among, rfl⟩
    obtain ⟨visit, chain, run, walked, ran, written⟩ := charged write among
    exact ⟨run, ⟨visit, chain, walked, .inl ran⟩, written⟩
  · rintro _ ⟨item, name, resumed, subscription, trigger, id, takes, woken, inside, condition, holds, catching, subscribed, conditional, anchors, taking, rfl⟩
    obtain ⟨write, among, rfl⟩ := List.mem_map.mp inside
    obtain ⟨visit, chain, run, walked, ran, written⟩ := charged write among
    refine ⟨_, .writes ⟨visit, chain, run, walked, .inl ran, rfl⟩ ?_ catching (makes condition holds written subscribed conditional) anchors taking, rfl, rfl, fun same => same⟩
    exact Laws.IL.NameSet.holds_of_meets (Laws.IL.NameSet.meets_of_holds holds written)

/-- An offer to a start of a called process asks for a write in that process's own root. -/
theorem offer_called (wired : Wired ctx) {item : OpenItem} {write : WriteEvent} (formed : WellFormed ctx.program s) (stands : s.openItems[item.id]? = some item)
    (site : item.site = .start) (called : s.calledRoot item.scope = true) (elsewhere : write.scope ≠ item.scope) : offer ctx s write item = none := by
  have unhosted : item.attachedTo = none := by unfold OpenItem.attachedTo; rw [site]; rfl
  have home : homeScope s item = item.scope := by
    unfold homeScope State.ownScope homeOwner
    rw [unhosted, Option.getD_none]
    cases found : s.localScope? item.id.occurrence with
    | none => rfl
    | some inner =>
      obtain ⟨entry, owned, same⟩ := localScope?_owned found
      have member := mem_itemList.mpr ⟨_, stands⟩
      have fits := (formed.sited _ member).2.2.2
      rw [site] at fits
      obtain ⟨-, start, listed, startId, parented⟩ := fits
      have started : ((ctx.program.element? item.element).bind (·.start?)).isSome = true := by
        rw [← startId, wired.admits.named start listed, Option.bind_some]
        cases typed : start.start? with
        | none => rw [typed] at parented; cases parented
        | some _ => rfl
      obtain ⟨owner, inside, named, begun⟩ := formed.owned.scopeOwners _ owned.1 _ owned.2.1
      rw [(formed.typed _ member started).1 _ inside named] at begun
      cases begun
  unfold offer
  cases itemCondition? ctx item with
  | none => rfl
  | some trigger =>
    rw [Option.bind_some, home, inSubtree_def, climbsTo_succ, beq_false_of_ne (fun same => elsewhere same.symm), called]
    simp

/-- **The premise from the accuracy theorem**: where every open Conditional is accurate or waits for a called process to start,
and the batch writes nothing in such a process's root, the offer is ready. -/
theorem readied_of (wired : Wired ctx) {writes : List WriteEvent} (formed : WellFormed ctx.program s)
    (fine : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → K5bAccuracy.Accurate ctx s item trigger ∨ K5bAccuracy.Unstarted ctx s item)
    (apart : ∀ item ∈ itemList s.openItems, K5bAccuracy.Unstarted ctx s item → ∀ write ∈ writes, write.scope ≠ item.scope) : Readied (fun _ => false) ctx writes s :=
  fun item trigger stands _ condition _ => (fine item (mem_itemList.mpr ⟨_, stands⟩) trigger condition).imp id fun waits write inside =>
    offer_called wired formed stands waits.1 waits.2.1.1 (apart item (mem_itemList.mpr ⟨_, stands⟩) waits write inside)

/-- **The second half of Q3 for `written`**: where every condition the batch does not concern is accurate or out of its reach, the
registered hook reads and writes what `offerCells` says and fails alike; its effect tells of those cells; and the account of any
unit whose visits write the batch's names covers that effect. -/
theorem written_held [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) {writes : List WriteEvent} (formed : WellFormed ctx.program s) (ready : Readied (fun _ => false) ctx writes s) :
    Runs (fun s => WellFormed ctx.program s ∧ Readied (fun _ => false) ctx writes s) (lift (Registry.hooks.written ctx writes)) (offerCells ctx (wakes ctx (writes.map (·.name))) True s) s ∧
      (∀ unit, Told (conditionReads ctx) ctx.program unit s (wakingEffect ctx writes s) (offerCells ctx (wakes ctx (writes.map (·.name))) True s)) ∧
      ∀ bounded unit, (∀ write ∈ writes, Charged ctx.program unit write.name) → Sound ctx.program bounded (unit.account ctx.program) (wakingEffect ctx writes s) :=
  ⟨written_runs wired.declared wired.edge writes formed ready,
    fun _ => offer_told formed (fun name inside => by
      obtain ⟨write, among, rfl⟩ := List.mem_map.mp inside
      exact ⟨write.scope, write, among, rfl⟩) fun _ woken => waking_wakes wired formed woken,
    fun _ _ charged => waking_sound wired charged formed⟩

end K5bWaking

#print axioms K5bWaking.written_held
#print axioms K5bWaking.readied_of
