module

public import Lines
public import Bound
import all Lines
import all Fork
import all Born
import all Twins
import all Queued
import all Broods
import all Growing
import all Heirs
import all Batch
import all Survive
import all Kinds
import all Tells
import all Bared
import all Cancels
import all Crosses
import all Fired
import all Passes
import all Strangers
import all Signalled
import all Stages
import all Unit
import all Arrived
import all Begun
import all Mixed
import all Lineage
import all Strands
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Step
import all Kernel.Step.Order

/-! # Spike (K5b, second pilot): the separation read off the accounts

`forked_lined` gives the lineage at the state the write leaves. `Lined.clear` reads the separation off it: what one unit's stretch removes holds no
place another works at, since the other's account exposes the element it goes on to there. It says nothing of which occurrences two units act on, which
no account names. -/

@[expose] public section

namespace K5bLines

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal
open Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired
open K5bGeneral K5bSignalled K5bDue K5bTwins
open K5bAccuracy (Wired)
open K5bMixed (Mixed)
open K5bPasses (passes)
open Kernel.Laws.Flow (WorkUnit Account Shared Targets Visit Wakeable Together PendingApart Region)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {program : Program} {s t : State} {v w : UnitKey} {jobs : List Job}

/-! ## The first lineage -/

/-- The visit the firing queued at `k` makes. -/
def WokenAt (ctx : Ctx) (s : State) (k : UnitKey) (visit : Visit) : Prop :=
  ∃ (item : OpenItem) (fired : Fired) (owner : Element) (boundary : Boundary), s.queuedSignals[k]? = some (.fire item.id fired) ∧ s.openItems[item.id]? = some item ∧ ctx.program.boundary? item.element = some (owner, boundary) ∧ visit = .fires boundary

/-- **What the accounts ask of the first fork** beside `Forked`: each firing's condition is one some write makes true, no two are kept from waiting
together by a level that holds one token, and no boundary fires twice. -/
structure Wakes (ctx : Ctx) (s : State) : Prop where
  wakeable : ∀ k visit, WokenAt ctx s k visit → Wakeable ctx.program visit
  pending : ∀ k k' visit other, WokenAt ctx s k visit → WokenAt ctx s k' other → visit ≠ other → ¬ PendingApart ctx.program visit other
  once : ∀ k k' visit, WokenAt ctx s k visit → WokenAt ctx s k' visit → k = k'

theorem Forked.rivals (forked : Forked ctx s) (wakes : Wakes ctx s) : Rivals ctx.program fun visit => ∃ k, WokenAt ctx s k visit where
  wakes visit := fun ⟨k, woken⟩ => wakes.wakeable k visit woken
  together visit other := fun ⟨k, woken⟩ ⟨k', woken'⟩ apart => by
    refine ⟨⟨apart, ?_⟩, wakes.pending k k' _ _ woken woken' apart⟩
    obtain ⟨one, fired, _, _, queued, stands, found, rfl⟩ := woken
    obtain ⟨two, fired', _, _, queued', stands', found', rfl⟩ := woken'
    refine forked.uncontested k k' one two fired fired' _ _ _ _ (fun same => apart ?_) queued queued' stands stands' found found'
    subst same
    have same := Signal.fire.inj (Option.some.inj (queued.symm.trans queued'))
    rw [← same.1, stands] at stands'; cases stands'
    rw [found] at found'; cases found'; rfl

/-- **The lineage at the first fork**: each firing is its branch of the write's fan-out. -/
theorem forked_lined (wired : Wired ctx) (forked : Forked ctx s) (wakes : Wakes ctx s) (origin : UnitKey) : ∃ g, Lined ctx.program s g := by
  have rivals := Forked.rivals forked wakes
  have formed := forked.whole.mixed.placed.1
  have fires : ∀ {k : UnitKey} {sig}, s.queuedSignals[k]? = some sig → ∃ (item : OpenItem) (fired : Fired), sig = .fire item.id fired ∧ ∃ (owner : Element) (boundary : Boundary), s.openItems[item.id]? = some item ∧ ctx.program.boundary? item.element = some (owner, boundary) ∧ item.id.occurrence.element = boundary.id := by
    intro k sig found
    obtain ⟨strike, rfl, stands⟩ := forked.struck k sig found
    obtain ⟨owner, boundary, declared, _⟩ := stands.brood.known.1.found
    have items := stands.brood.known.2.start.stands
    have queued := stands.brood.known.site.queued
    obtain ⟨occurrence, inside, named, element, _⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, items⟩)
    refine ⟨strike.item, strike.fired, Option.some.inj (found.symm.trans queued), owner, boundary, items, declared, ?_⟩
    rw [(owner_host wired formed items stands.brood.known.1.site declared).2.2, ← named, formed.owned.occurrenceElements _ inside, element]
  let g : Lineage ctx.program := fun x l => ∃ k visit, x = .signal k ∧ ∃ woken : WokenAt ctx s k visit, l = [⟨wakeFan ctx.program _ rivals, origin, .resumed visit 0, ⟨⟨k, woken⟩, rfl⟩⟩]
  have wokenAt : ∀ {x}, Live s x → ∃ k visit, x = .signal k ∧ WokenAt ctx s k visit ∧ ∀ unit, Shared ctx.program unit visit → Meets ctx.program s unit x := by
    intro x live
    cases x with
    | token => obtain ⟨_, found⟩ := live; rw [forked.tokenless] at found; cases found
    | signal k =>
      obtain ⟨⟨sig, found⟩, _⟩ := live
      obtain ⟨item, fired, rfl, owner, boundary, items, declared, named⟩ := fires found
      refine ⟨k, _, rfl, ⟨item, fired, owner, boundary, found, items, declared, rfl⟩, fun unit reached => ⟨owner, boundary, ?_, .fire found named, reached⟩⟩
      obtain ⟨_, _, _, _, same⟩ := Laws.IL.boundary?_declared declared; rw [same]; exact declared
    | idle => exact live.elim
    | parked => exact live.elim
  refine ⟨g, ⟨fun k id found => ?_, fun k o flows writes rule found => ?_⟩, ⟨fun x live => ?_, fun x y live live' apart => ?_⟩, fun x l held a inside p q => ?_⟩
  · obtain ⟨_, _, no, _⟩ := fires found; cases no
  · obtain ⟨_, _, no, _⟩ := fires found; cases no
  · obtain ⟨k, visit, rfl, woken, _⟩ := wokenAt live
    exact ⟨_, k, visit, rfl, woken, rfl⟩
  · obtain ⟨k, visit, rfl, woken, meets⟩ := wokenAt live
    obtain ⟨k', other, rfl, woken', meets'⟩ := wokenAt live'
    have differ : visit ≠ other := fun same => apart (by rw [wakes.once k k' visit woken (same ▸ woken')])
    let a : Branch ctx.program := ⟨wakeFan ctx.program _ rivals, origin, .resumed visit 0, ⟨⟨k, woken⟩, rfl⟩⟩
    let b : Branch ctx.program := ⟨wakeFan ctx.program _ rivals, origin, .resumed other 0, ⟨⟨k', woken'⟩, rfl⟩⟩
    exact ⟨{ left := [a], right := [b], a, b, inLeft := ⟨k, visit, rfl, woken, rfl⟩, inRight := ⟨k', other, rfl, woken', rfl⟩,
             parts := ⟨⟨rfl, rfl, fun same => differ (Tag.resumed.inj same).1⟩, [], ⟨[], rfl⟩, [], rfl⟩
             coverLeft := ⟨_, rfl, meets _ (.start rfl)⟩, coverRight := ⟨_, rfl, meets' _ (.start rfl)⟩ }⟩
  · obtain ⟨_, _, _, _, rfl⟩ := held
    cases List.mem_singleton.mp inside; exact fun no => no

/-! ## The separation the accounts give -/

/-- Every scope occurrence but a process's own is of an element of the program. -/
def Declared (program : Program) (s : State) : Prop := ∀ entry ∈ s.scopes, ∀ id, entry.element = some id → (program.element? id).isSome = true

/-- **A boundary's flow ends where the boundary's reservation lies** (`K5bBorn.pass_seats`, said of the state before the flow is queued). -/
theorem flow_placed (admitted : AdmissionRegistry.admit ctx.program = none) (listed : Listed ctx) (nests : Nests ctx.program s) (declared_ : Declared ctx.program s) {o : Occurrence} (record : s.occurrenceMap[o.id]? = some o) (alien : ctx.program.element? o.element = none)
    {owner : Element} {boundary : Boundary} (found : ctx.program.boundary? o.element = some (owner, boundary)) {flow : FlowId} (inside : flow ∈ boundary.outgoing) {target : ElementId} (lands : ctx.program.target? flow = some target) : PlacedAt ctx.program s o.scope target := fun holder member named => by
  have references := Laws.AdmissionRegistry.references_of_admit admitted
  obtain ⟨declared, there, leaving, rfl⟩ := Laws.IL.source?_target? (listed.sources _ _ _ found _ inside) lands
  obtain ⟨element, there_⟩ := Option.isSome_iff_exists.mp (Laws.Admission.Flow.references_resolve references declared there)
  have level : ilParent ctx.program declared.target = ilParent ctx.program o.element := by
    rw [ilParent_of_element there_, Laws.Admission.Flow.flowParents_of_references references there (source := owner) (.inr ⟨leaving ▸ alien, boundary, leaving ▸ found⟩) there_]
    simp only [ilParent, alien, found, Option.bind_some]
  have process : Laws.IL.processAt ctx.program declared.target = Laws.IL.processAt ctx.program o.element := leaving ▸ Laws.Admission.Flow.flows_of_references references there
  have moves : LiesIn ctx.program holder o.element → LiesIn ctx.program holder declared.target := fun lies => by
    cases lies with
    | root none_ parent none' => exact .root none_ (level.trans parent) (process.trans none')
    | top _ top =>
      obtain ⟨element, inside, keyed⟩ := top
      have := (Laws.AdmissionRegistry.canonical_of_admit admitted).element _ (Laws.IL.mem_children inside)
      rw [keyed, alien] at this; cases this
    | inside held parent => exact .inside held (level.trans parent)
    | self held _ => have := declared_ holder member _ held; rw [alien] at this; cases this
    | called is_ held at_ activity work bound definition => exact .called is_ held at_ activity work bound (process ▸ definition)
  cases nests.2.occurrences o (mem_occurrenceList.mpr ⟨_, record⟩) holder member named with
  | lies lies => exact .lies (moves lies)
  | below parent lies => exact .below (level.trans parent) lies

/-- What the case asks of the program and the state so that accounts part units: `onward`, each boundary leads somewhere. -/
structure Seated (ctx : Ctx) (s : State) : Prop where
  listed : Listed ctx
  onward : ∀ id owner boundary, ctx.program.boundary? id = some (owner, boundary) → boundary.outgoing ≠ []
  nests : Nests ctx.program s
  own : K5bOwned.EntersOwn ctx.program s
  declared : Declared ctx.program s

/-- The unit works on at an element its account exposes, in the scope occurrence `home`. -/
def WorksOn (program : Program) (s : State) (unit : WorkUnit) (home : ScopeOccurrenceId) : Prop :=
  home ∈ s.scopeMap ∧ ∃ element, program.element? element.header.id = some element ∧ Shared program unit (.enters element) ∧ PlacedAt program s home element.header.id

/-- A stretch goes on where its boundary's reservation lies. -/
theorem bear_on (wired : Wired ctx) (whole : Whole ctx s) (seated : Seated ctx s) {o : Occurrence} (record : s.occurrenceMap[o.id]? = some o) (alien : ctx.program.element? o.element = none) {owner : Element} {boundary : Boundary}
    (found : ctx.program.boundary? o.element = some (owner, boundary)) (leads : ∀ flow ∈ boundary.outgoing, Leads ctx flow) {unit : WorkUnit} (reached : Shared ctx.program unit (.fires boundary)) : WorksOn ctx.program s unit o.scope := by
  have formed := whole.mixed.placed.1
  obtain ⟨flow, rest, listed⟩ := List.exists_cons_of_ne_nil (seated.onward _ _ _ found)
  have inside : flow ∈ boundary.outgoing := listed ▸ .head _
  obtain ⟨task, header, payload, work, type_, lands, _, plain, _⟩ := leads flow inside
  have keyed := Laws.IL.element?_header plain.declared
  refine ⟨scopeMap_of_ids formed.distinct (formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, record⟩)), _, keyed.symm ▸ plain.declared, .fires reached inside ⟨task, lands, plain.declared⟩, ?_⟩
  rw [keyed]; exact flow_placed wired.stage.admitted seated.listed seated.nests seated.declared record alien found inside lands

/-- **Every live unit of the case works on where it works**, as whatever account covers it exposes. -/
theorem Lined.on (wired : Wired ctx) (seated : Seated ctx s) (inv : Inv ctx jobs s) {g : Lineage ctx.program} (lined : Lined ctx.program s g) {b : Job} (inside : b ∈ jobs) (known : b.2.Known ctx b.1 s) {unit : WorkUnit} (meets : Meets ctx.program s unit (itemOf b)) :
    WorksOn ctx.program s unit b.2.own.home := by
  have formed := inv.whole.mixed.placed.1
  have key : ∀ {o : Occurrence}, s.occurrenceMap[o.id]? = some o → o.id.element = o.element ∧ o.id.scope = o.scope := fun record => ⟨formed.owned.occurrenceElements _ (mem_occurrenceList.mpr ⟨_, record⟩), (formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩))⟩
  -- a queued completion's stretch
  have completes : ∀ {k : UnitKey} {o flows writes rule}, s.queuedSignals[k]? = some (.complete o (.flows flows) writes rule) → ∀ {owner boundary}, ctx.program.boundary? o.element = some (owner, boundary) → Shared ctx.program unit (.fires boundary) → WorksOn ctx.program s unit o.scope := by
    intro k o flows writes rule found owner boundary declared reached
    obtain ⟨kind, there, work⟩ := inv.signals _ _ found
    have known := inv.known there (by rw [work]; exact found)
    cases inv.shaped _ there with
    | pass leads =>
      cases work
      obtain ⟨_, _, declared', same⟩ := lined.drawn _ _ _ _ _ found
      rw [declared] at declared'; cases declared'
      rw [(key known.start.record).1] at declared
      rw [(key known.start.record).2]
      exact bear_on wired inv.whole seated known.start.record known.passer.alien declared (same ▸ leads) reached
    | fire => cases work
    | cancel => cases work
    | bare => cases work
    | enter => cases work
  have cancels : ∀ {id : OccurrenceId}, s.queuedSignals[b.1]? = some (.cancel id) → Meets ctx.program s unit (.signal b.1) → WorksOn ctx.program s unit id.scope := by
    intro id queued ⟨owner, boundary, declared, stretch, reached⟩
    obtain ⟨p, keyed, o, flows, writes, rule, after, bears⟩ := lined.followed _ _ queued
    cases stretch with
    | fire found _ => rw [queued] at found; cases found
    | pass found _ => rw [queued] at found; cases found
    | cancel keyed' _ after' named =>
      rw [← (UnitKey.signalUnit_inj.mp (keyed.symm.trans keyed')).1, after] at after'; cases after'
      exact bears.beside ▸ completes after (named ▸ declared) reached
  cases inv.shaped b inside with
  | enter =>
    obtain ⟨flow, scope, source, queued, reached⟩ := meets
    have here := known.start.site.queued
    rw [here] at queued; cases queued
    have keyed := Laws.IL.element?_header known.plain.declared
    refine ⟨queued_stands formed here, _, keyed.symm ▸ known.plain.declared, reached _ ⟨_, known.target, known.plain.declared⟩, ?_⟩
    rw [keyed]; exact seated.nests.2.flows _ _ _ (List.mem_append_left _ (mem_values.mpr ⟨_, here⟩)) _ known.target
  | @pass v o flows type_ =>
    obtain ⟨owner, boundary, declared, stretch, reached⟩ := meets
    have queued : s.queuedSignals[v]? = some (K5bPasses.passes o flows) := known.start.site.queued
    cases stretch with
    | fire found _ => rw [queued] at found; cases found
    | cancel _ found _ _ => rw [queued] at found; cases found
    | pass found named => rw [queued] at found; cases found; exact (show WorksOn ctx.program s unit o.scope from (key known.start.record).2 ▸ completes queued (named ▸ declared) reached)
  | cancel => exact cancels known.site.queued meets
  | bare => exact cancels known.site.queued meets
  | @fire v item fired host k o b flows type_ heir _ second =>
    obtain ⟨owner, boundary, declared, stretch, reached⟩ := meets
    have queued : s.queuedSignals[v]? = some (.fire item.id fired) := known.site.queued
    have lies : b.scope = host.scope := K5bDisarms.hung_scope formed ⟨known.2.start.stands, known.1.hangs⟩ (by rw [← heir.named]; exact heir.reserved)
    have place : b.element = item.element := by
      obtain ⟨occurrence, there, named, element, _⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, known.2.start.stands⟩)
      rw [← (key heir.reserved).1, heir.named, ← named, formed.owned.occurrenceElements _ there, element]
    have named : boundary.id = b.element := by
      cases stretch with
      | fire found named => rw [queued] at found; cases found; rw [← heir.named, (key heir.reserved).1] at named; exact named.symm
      | cancel _ found _ _ => rw [queued] at found; cases found
      | pass found _ => rw [queued] at found; cases found
    rw [named] at declared
    have leads : ∀ flow ∈ flows, Leads ctx flow := by cases inv.shaped _ second with | pass leads => exact leads
    have same : boundary.outgoing = flows := by
      obtain ⟨_, _, found, same⟩ := heir.leads
      rw [← place, declared] at found; cases found; exact same
    exact (show WorksOn ctx.program s unit host.scope from lies ▸ bear_on wired inv.whole seated heir.reserved heir.passer.alien declared (same ▸ leads) reached)

/-- **What a unit's occurrence owns, its account withdraws**, and only a firing or a cancellation acts on one that owns something. -/
theorem Lined.takes (wired : Wired ctx) (seated : Seated ctx s) (inv : Inv ctx jobs s) {g : Lineage ctx.program} (lined : Lined ctx.program s g) {a : Job} (inside : a ∈ jobs) (known : a.2.Known ctx a.1 s) {unit : WorkUnit} (meets : Meets ctx.program s unit (itemOf a))
    {x : ScopeOccurrenceId} (region : a.2.own.region s x) : ∃ (owner : Element) (host : OccurrenceId), x ∈ s.owners.getD host ∅ ∧ ctx.program.element? host.element = some owner ∧ ∃ boundary, Laws.Flow.Interruption ctx.program boundary { source := owner.header.id, root := some owner.header.id, inclusive := true } ∧
      Shared ctx.program unit (.fires boundary) := by
  have formed := inv.whole.mixed.placed.1
  obtain ⟨id, acts, owns⟩ := region
  have interrupts : ∀ {owner : Element} {boundary : Boundary}, ctx.program.boundary? boundary.id = some (owner, boundary) → boundary.interrupting = true → Laws.Flow.Interruption ctx.program boundary { source := owner.header.id, root := some owner.header.id, inclusive := true } := fun declared yes => ⟨yes, _, _, declared, rfl⟩
  have declares : ∀ {owner : Element} {boundary : Boundary} {i : ElementId}, ctx.program.boundary? i = some (owner, boundary) → ctx.program.element? owner.header.id = some owner := fun declared => by
    obtain ⟨member, _⟩ := Laws.IL.boundary?_declared declared
    exact (Laws.AdmissionRegistry.canonical_of_admit wired.stage.admitted).element _ member
  have cancels : ∀ {k : UnitKey} {id : OccurrenceId}, s.queuedSignals[k]? = some (.cancel id) → Meets ctx.program s unit (.signal k) → ∃ owner boundary, ctx.program.boundary? boundary.id = some (owner, boundary) ∧ boundary.interrupting = true ∧ owner.header.id = id.element ∧ Shared ctx.program unit (.fires boundary) := by
    intro k id queued ⟨owner, boundary, declared, stretch, reached⟩
    obtain ⟨p, keyed, o, flows, writes, rule, after, ⟨owner', boundary', hangs, yes, at_⟩, _⟩ := lined.followed _ _ queued
    cases stretch with
    | fire found _ => rw [queued] at found; cases found
    | pass found _ => rw [queued] at found; cases found
    | cancel keyed' _ after' named =>
      rw [← (UnitKey.signalUnit_inj.mp (keyed.symm.trans keyed')).1, after] at after'; cases after'
      rw [named, declared] at hangs; cases hangs
      exact ⟨owner, boundary, declared, yes, at_, reached⟩
  have done : ∀ {k : UnitKey} {id : OccurrenceId}, x ∈ s.owners.getD id ∅ → s.queuedSignals[k]? = some (.cancel id) → Meets ctx.program s unit (.signal k) → ∃ (owner : Element) (host : OccurrenceId), x ∈ s.owners.getD host ∅ ∧ ctx.program.element? host.element = some owner ∧
      ∃ boundary, Laws.Flow.Interruption ctx.program boundary { source := owner.header.id, root := some owner.header.id, inclusive := true } ∧ Shared ctx.program unit (.fires boundary) := fun owns queued meets => by
    obtain ⟨owner, boundary, declared, yes, at_, reached⟩ := cancels queued meets
    exact ⟨owner, _, owns, at_ ▸ declares declared, boundary, interrupts declared yes, reached⟩
  cases inv.shaped a inside with
  | enter => cases acts
  | cancel => cases acts; exact done owns known.site.queued meets
  | bare => cases acts; exact done owns known.site.queued meets
  | @pass v o flows type_ =>
    -- a boundary's reservation is of no element, so it owns nothing
    cases acts
    have owned := (formed.owners.members _ _).mp owns
    unfold ownerIn at owned
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
    have member : entry ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
    have := seated.declared _ member _ (seated.own.element _ member _ named)
    rw [formed.owned.occurrenceElements _ (mem_occurrenceList.mpr ⟨_, known.start.record⟩), known.passer.alien] at this; cases this
  | @fire v item fired host k o b flows type_ heir _ _ =>
    cases acts
    have queued : s.queuedSignals[v]? = some (.fire item.id fired) := known.site.queued
    obtain ⟨owner, boundary, declared, stretch, reached⟩ := meets
    obtain ⟨owner', boundary', found, yes⟩ := known.1.found
    obtain ⟨at_, hosted, same⟩ := owner_host wired formed known.2.start.stands known.1.site found
    have named : boundary.id = item.element := by
      cases stretch with
      | fire found named =>
        rw [queued] at found; cases found
        obtain ⟨occurrence, there, named', element, _⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, known.2.start.stands⟩)
        rw [← named, ← named', formed.owned.occurrenceElements _ there, element]
      | cancel _ found _ _ => rw [queued] at found; cases found
      | pass found _ => rw [queued] at found; cases found
    rw [named, found] at declared; cases declared
    exact ⟨owner, _, owns, hosted, boundary, interrupts (named ▸ found) yes, reached⟩

/-- **Accounts apart keep the regions apart**: in an admitted program no scope occurrence one live unit's occurrence owns holds the place another works
at. The lineage gives the pair, admission that the two do not interfere, and the scope tree that a place in the region is an element of it. -/
theorem Lined.clear (wired : Wired ctx) (ordered : ctx.program.options.branchSchedule = .orderInvariant) (seated : Seated ctx s) (inv : Inv ctx jobs s) {g : Lineage ctx.program} (lined : Lined ctx.program s g) {a b : Job} (inA : a ∈ jobs) (inB : b ∈ jobs) (known : a.2.Known ctx a.1 s) (known' : b.2.Known ctx b.1 s)
    (live : Live s (itemOf a)) (live' : Live s (itemOf b)) (other : itemOf a ≠ itemOf b) {x : ScopeOccurrenceId} (region : a.2.own.region s x) : ¬ Above b.2.own.home x := fun above => by
  have formed := inv.whole.mixed.placed.1
  have admitted := wired.stage.admitted
  have il := Laws.AdmissionRegistry.ilNested_of_admit admitted fun _ typed => Laws.Step.activity?_scope? typed
  have apart := Laws.AdmissionRegistry.apart_of_admit admitted (Laws.AdmissionRegistry.grounded_of_admit admitted fun _ _ _ _ typed => Laws.Step.scope?_header typed) ordered
  obtain ⟨parting, paired⟩ := lined.holds.paired live live' other
  have pair := paired fun either => either.elim (lined.free _ _ parting.inLeft _ (by obtain ⟨common, ⟨rest, same⟩, _⟩ := parting.parts.splits; rw [same]; simp) _ _) (lined.free _ _ parting.inLeft _ (by obtain ⟨common, ⟨rest, same⟩, _⟩ := parting.parts.splits; rw [same]; simp) _ _)
  obtain ⟨unit, same, meets⟩ := parting.coverLeft
  obtain ⟨unit', same', meets'⟩ := parting.coverRight
  obtain ⟨owner, host, owns, hosted, boundary, interrupts, reached⟩ := lined.takes wired seated inv inA known meets region
  obtain ⟨stands, element, declared, enters, placed⟩ := lined.on wired seated inv inB known' meets'
  -- the region holds the element the other goes on to
  have owned := (formed.owners.members _ _).mp owns
  unfold ownerIn at owned
  obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
  have member : entry ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  have keyed := Laws.IL.element?_header hosted
  obtain ⟨holder, held⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  have holds : holder ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, held⟩
  have at_ := formed.distinct.scopesKeyed _ _ held
  have bounded := K5bBounded.beneath_removes formed found (region := { source := owner.header.id, root := some owner.header.id, inclusive := true })
    (.root rfl (by rw [seated.own.element _ member host named, keyed]) (keyed.symm ▸ hosted) (fun no => nomatch no)) rfl
  have gone := Proofs.Concurrency.Removal.removes_of_run il seated.nests.1 formed.distinct bounded (place := ⟨b.2.own.home, element.header.id⟩) holds at_ (placed holder holds at_) (by rw [declared]; rfl) ⟨stands, above⟩
  have clash : Laws.Flow.Interferes ctx.program (parting.a.against parting.b) (parting.b.against parting.a) := by
    rw [same, same']
    exact .inl ⟨_, _, ⟨_, _, reached, interrupts⟩, .inl ⟨element, rfl, .inl enters⟩, .removes gone⟩
  rcases pair with pair | pair
  · exact (apart.1 _ (Laws.Flow.mechanism_mem_all _) _ _ pair).2.1 clash
  · exact (apart.1 _ (Laws.Flow.mechanism_mem_all _) _ _ pair).2.2 clash

/-- **No two live units are rivals by their accounts**, in any clause of admission's `Apart`, variables included. `Lined.clear` uses one half of it; a kind
that writes variables needs the other. -/
theorem Lined.unrivalled (wired : Wired ctx) (ordered : ctx.program.options.branchSchedule = .orderInvariant) {g : Lineage ctx.program} (lined : Lined ctx.program s g) {x y : Item} (live : Live s x) (live' : Live s y) (other : x ≠ y) :
    ∃ own rival : Account, Covers ctx.program s own x ∧ Covers ctx.program s rival y ∧ (¬ Laws.Flow.Races own rival ∨ ¬ Laws.Flow.Races rival own) ∧ ¬ Laws.Flow.Interferes ctx.program own rival ∧ ¬ Laws.Flow.Interferes ctx.program rival own := by
  have admitted := wired.stage.admitted
  have apart := Laws.AdmissionRegistry.apart_of_admit admitted (Laws.AdmissionRegistry.grounded_of_admit admitted fun _ _ _ _ typed => Laws.Step.scope?_header typed) ordered
  obtain ⟨parting, paired⟩ := lined.holds.paired live live' other
  have pair := paired fun either => either.elim (lined.free _ _ parting.inLeft _ (by obtain ⟨common, ⟨rest, same⟩, _⟩ := parting.parts.splits; rw [same]; simp) _ _) (lined.free _ _ parting.inLeft _ (by obtain ⟨common, ⟨rest, same⟩, _⟩ := parting.parts.splits; rw [same]; simp) _ _)
  refine ⟨_, _, parting.coverLeft, parting.coverRight, ?_⟩
  rcases pair with pair | pair
  · obtain ⟨races, one, two⟩ := apart.1 _ (Laws.Flow.mechanism_mem_all _) _ _ pair; exact ⟨.inl races, one, two⟩
  · obtain ⟨races, one, two⟩ := apart.1 _ (Laws.Flow.mechanism_mem_all _) _ _ pair; exact ⟨.inr races, two, one⟩

open Kernel.Proofs.Concurrency.Bridge (Effect Place ExposedApart Apart' Sound apart'_of_accounts) in
/-- **Two live units have effects apart**, whatever kind each is and whatever variables it writes: what `told_apart` asks of a pair that `kinds_meet` does
not cover, since a `Calm` unit writes none. Owed per kind: that an account that covers the unit bounds its effect, and what it exposes to a removal. -/
theorem Lined.effects_apart (wired : Wired ctx) (ordered : ctx.program.options.branchSchedule = .orderInvariant) {g : Lineage ctx.program} (lined : Lined ctx.program s g) {x y : Item} (live : Live s x) (live' : Live s y) (other : x ≠ y)
    {bounded : Region → (Place → Prop) → Prop} {e e' : Effect} (sound : ∀ account, Covers ctx.program s account x → Sound ctx.program bounded account e) (sound' : ∀ account, Covers ctx.program s account y → Sound ctx.program bounded account e')
    (exposed : ∀ own rival, Covers ctx.program s own x → Covers ctx.program s rival y → ExposedApart ctx.program bounded own rival e e' ∧ ExposedApart ctx.program bounded rival own e' e) : Apart' e e' := by
  obtain ⟨own, rival, covers, covers', races, one, two⟩ := lined.unrivalled wired ordered live live' other
  obtain ⟨here, there⟩ := exposed own rival covers covers'
  rcases races with races | races
  · exact apart'_of_accounts races one two (sound _ covers) (sound' _ covers') here there
  · exact (apart'_of_accounts races two one (sound' _ covers') (sound _ covers) there here).symm

/-- **The separation the exchange asks, from the accounts and one fact they do not hold**: that the two units act on different occurrences. Two units that
withdraw one host do not interfere by their accounts, since neither exposes it. -/
theorem Lined.sep (wired : Wired ctx) (ordered : ctx.program.options.branchSchedule = .orderInvariant) (seated : Seated ctx s) (inv : Inv ctx jobs s) {g : Lineage ctx.program} (lined : Lined ctx.program s g) {a b : Job} (inA : a ∈ jobs) (inB : b ∈ jobs) (known : a.2.Known ctx a.1 s) (known' : b.2.Known ctx b.1 s)
    (live : Live s (itemOf a)) (live' : Live s (itemOf b)) (other : itemOf a ≠ itemOf b) (acts : ∀ id, a.2.own.acts = some id → b.2.own.acts ≠ some id) : Sep s a.2.own b.2.own := by
  have formed := inv.whole.mixed.placed.1
  have one := fun {x} => lined.clear wired ordered seated inv inA inB known known' live live' other (x := x)
  have two := fun {x} => lined.clear wired ordered seated inv inB inA known' known live' live other.symm (x := x)
  -- what an occurrence owns lies directly below it, so it lies in another's only with the occurrence
  have step : ∀ {p q : Job} {x y}, q.2.Known ctx q.1 s → (∀ id, p.2.own.acts = some id → q.2.own.acts ≠ some id) → p.2.own.region s x → q.2.own.region s y → Above y x → Above q.2.own.home x := fun {p q x y} known apart ⟨i, actsP, inP⟩ ⟨j, actsQ, inQ⟩ above => by
    have here := (formed.owners.members _ _).mp inP
    have there := (formed.owners.members _ _).mp inQ
    unfold ownerIn at here there
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp there
    rw [← known.seat _ actsQ]
    refine (above_or_eq above (owned_parent formed found named)).resolve_right fun same => ?_
    subst same
    obtain ⟨entry', found', named'⟩ := Option.bind_eq_some_iff.mp here
    rw [found] at found'; cases found'
    exact apart _ actsP ((Option.some.inj (named'.symm.trans named)) ▸ actsQ)
  exact ⟨acts, fun x inside => ⟨one inside, fun y inside' above => one inside (step known' acts inside inside' above)⟩,
    fun y inside => ⟨two inside, fun x inside' above => two inside (step known (fun id i j => acts id j i) inside inside' above)⟩⟩

/-- **A due signal waits behind no cancellation of its own stretch**, so it is live. -/
theorem due_live {e : Enabled} (due : Due s e) {k : UnitKey} {sig : Signal} (is_ : e = .signal k sig (batchOf k)) : Live s (.signal k) := by
  subst is_
  have loud : ∃ (j : UnitKey) (n : Signal), s.queuedSignals[j]? = some n := by
    rcases Classical.em (∃ (j : UnitKey) (n : Signal), s.queuedSignals[j]? = some n) with loud | quiet
    · exact loud
    · have quiet : ∀ j : UnitKey, s.queuedSignals[j]? = none := fun j => by
        cases found : s.queuedSignals[j]? with
        | none => rfl
        | some n => exact (quiet ⟨j, n, found⟩).elim
      rcases (due_rest quiet).mp due with ⟨_, _, no, _⟩ | ⟨_, _, no⟩ <;> cases no
  obtain ⟨j, n, found⟩ := loud
  obtain ⟨_, _, same, head, _⟩ := (due_signal found).mp due
  cases same
  refine ⟨⟨_, head.queued⟩, fun ⟨p, id, same, ahead⟩ => ?_⟩
  subst same
  refine head.least _ _ ahead (by rw [batchOf_signalUnit, batchOf_signalUnit]) ?_
  rw [show p.signalUnit 0 = p.push (.signal 0) from rfl, show p.signalUnit 1 = p.push (.signal 1) from rfl, UnitKey.breadth_siblings, UnitKey.compare_signal]; rfl

end K5bLines
