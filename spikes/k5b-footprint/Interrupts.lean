module

public import Scoped
import Kernel.Proofs.Step.Scopes
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Feature.Scopes

/-! Scratch (K5b Q3, second half): `Ctx.interruptInside`, by which an interrupting Event Sub-Process ends the work of the scope
occurrence it begins in, with the boundaries of the Sub-Process that owns it. -/

@[expose] public section

namespace K5bInterrupts

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bWrites K5bLeaves K5bOpens K5bHosted K5bJobs K5bBegins K5bEnters K5bDisarms K5bScoped
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit Walked Visit VisitRun Acts)
open K5bAccuracy (Wired)
open Kernel.State (atOrBelow below)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {base : ScopeOccurrenceId}

/-- The occurrence whose boundaries go with the work of `base`: the one that owns it, but a Call. -/
def hostAt (s : State) (base : ScopeOccurrenceId) : Option OccurrenceId :=
  if s.calledRoot base then none else (s.scopeOf? base).bind (·.occurrence)

theorem withdrawHost_at (s : State) (base : ScopeOccurrenceId) : s.withdrawHost base = match hostAt s base with
    | some host => s.disarm host
    | none => s := by
  rw [withdrawHost_def]
  unfold hostAt
  split <;> rfl

theorem hostAt_seen {s' : State} (agree : (Cell.scope base).Agree s s') : hostAt s' base = hostAt s base := by
  unfold hostAt State.calledRoot State.scopeOf?
  simp only [Cell.Agree] at agree
  rw [agree]

inductive InterruptReads (base : ScopeOccurrenceId) (s : State) (ends : Bool) : Cell → Prop where
  | base : InterruptReads base s ends (.scope base)
  | hosted {host c} : hostAt s base = some host → DisarmReads host s c → InterruptReads base s ends c
  | cleared {c} : ClearReads base s c → InterruptReads base s ends c
  | marked : InterruptReads base s ends (.interrupted base)
  | handled : ends = true → InterruptReads base s ends .handledError

inductive InterruptWrites (base : ScopeOccurrenceId) (s : State) (ends : Bool) : Cell → Prop where
  | hosted {host c} : hostAt s base = some host → DisarmWrites host s c → InterruptWrites base s ends c
  | cleared {c} : Clears base s c → InterruptWrites base s ends c
  | marked : InterruptWrites base s ends (.interrupted base)
  | handled : ends = true → InterruptWrites base s ends .handledError

def interruptCells (base : ScopeOccurrenceId) (s : State) (ends : Bool) : Kernel.Proofs.Concurrency.Equal.Footprint :=
  ⟨InterruptReads base s ends, InterruptWrites base s ends⟩

theorem interrupt_covers {ends : Bool} (c : Cell) (written : (interruptCells base s ends).writes c) (keyed : ¬ c.Scan) : (interruptCells base s ends).reads c := by
  cases written with
  | hosted at_ written => exact .hosted at_ (.own written keyed)
  | cleared cleared => exact .cleared (.cleared cleared keyed)
  | marked => exact .marked
  | handled ends => exact .handled ends

/-- A clearing reaches no more in a state that has lost items and reservations alone. -/
theorem clears_fewer (scopes : t.scopeMap = s.scopeMap) (slots : t.slots = s.slots) (queued : t.queuedTokens = s.queuedTokens) (issuing : t.issuing = s.issuing)
    (instance_ : t.instanceId = s.instanceId) (items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item)
    (records : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o) {c : Cell} (written : Clears base t c) : Clears base s c := by
  have named : ∀ o, key t o = key s o := fun o => by
    rw [← keyOf_eq_key, ← keyOf_eq_key]
    exact keyOf_seen (fun c seen => by cases seen with | scope _ => simp only [Cell.Agree, scopes]) instance_
  cases written with
  | running => exact .running
  | idled => rw [issuing]; exact .idled
  | reported => rw [issuing]; exact .reported
  | run inside at_ => exact .run inside (slots ▸ at_)
  | retained inside at_ => exact .retained inside (slots ▸ at_)
  | scope inside at_ => exact .scope inside (scopes ▸ at_)
  | scopeOrdinal inside at_ => exact .scopeOrdinal inside (scopes ▸ at_)
  | occurrenceOrdinal inside at_ => exact .occurrenceOrdinal inside (scopes ▸ at_)
  | binding name inside at_ => exact .binding name inside (scopes ▸ at_)
  | bound inside at_ => exact .bound inside (scopes ▸ at_)
  | calls inside at_ => exact .calls inside (scopes ▸ at_)
  | owners inside at_ named => exact .owners inside (scopes ▸ at_) named
  | left inside at_ named => exact .left inside (scopes ▸ at_) named
  | body inside at_ => exact .body inside (slots ▸ at_)
  | seat inside at_ seated => exact .seat inside (slots ▸ at_) seated
  | record inside at_ => exact .record inside (records _ _ at_)
  | itemOrdinal inside at_ => exact .itemOrdinal inside (records _ _ at_)
  | ref inside at_ => rw [named]; exact .ref inside (records _ _ at_)
  | item inside at_ => exact .item inside (items _ _ at_)
  | itemsWhere inside at_ hit => exact .itemsWhere inside (items _ _ at_) hit
  | attached inside at_ named => exact .attached inside (items _ _ at_) named
  | token inside at_ => exact .token inside (queued ▸ at_)
  | parked inside at_ => exact .parked inside (slots ▸ at_)
  | held inside at_ => exact .held inside (slots ▸ at_)
  | heldWhere inside at_ hit => exact .heldWhere inside (slots ▸ at_) hit
  | interrupted inside at_ => exact .interrupted inside (scopes ▸ at_)
  | endRaised inside at_ => exact .endRaised inside (records _ _ at_)
  | holder held inside => exact .holder (slots ▸ held) inside

/-- Disarming a host drops the items hung there and their reservations alone. -/
theorem disarm_record (ready : RangeKeyed s) (indexed : AttachedIndexed s) (host id : OccurrenceId) :
    (s.disarm host).occurrenceMap[id]? = s.occurrenceMap[id]? ∨ (s.disarm host).occurrenceMap[id]? = none ∧ ∃ item, Hung host s item ∧ item.id.occurrence = id := by
  rw [disarm_def]
  dsimp only
  rw [Kernel.Laws.State.Range.foldl_erase_getElem?]
  split
  · rename_i inside
    obtain ⟨item, hung, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp made
    exact .inr ⟨rfl, item, (mem_attachedItems ⟨ready, indexed⟩).mp hung, same⟩
  · exact .inl rfl

/-- What the interruption leaves the clearing: the owner's boundaries gone, all else as it was. -/
theorem hostless_fewer (formed : WellFormed program s) :
    (s.withdrawHost base).scopeMap = s.scopeMap ∧ (s.withdrawHost base).slots = s.slots ∧ (s.withdrawHost base).queuedTokens = s.queuedTokens ∧
      (s.withdrawHost base).issuing = s.issuing ∧ (s.withdrawHost base).instanceId = s.instanceId ∧
      (∀ (key : ItemKey) item, (s.withdrawHost base).openItems[key]? = some item → s.openItems[key]? = some item) ∧
      ∀ (id : OccurrenceId) o, (s.withdrawHost base).occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o := by
  rw [withdrawHost_at]
  cases hostAt s base with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => id, fun _ _ => id⟩
  | some host =>
    dsimp only
    refine ⟨by rw [disarm_def], by rw [disarm_def], by rw [disarm_def], by rw [disarm_def], by rw [disarm_def], fun key item found => ?_, fun id o found => ?_⟩
    · rw [K5bContests.disarm_stored formed.rangeKeyed formed.attached] at found
      exact (Option.filter_eq_some_iff.mp found).1
    · rcases disarm_record formed.rangeKeyed formed.attached host id with same | ⟨gone, _⟩
      · rw [same] at found; exact found
      · rw [gone] at found; cases found

theorem hostAt_scope {program : Program} (formed : WellFormed program s) {host : OccurrenceId} (at_ : hostAt s base = some host) :
    ∃ entry, s.scopeMap[base]? = some entry ∧ entry.occurrence = some host ∧ entry.calledInstance = none := by
  unfold hostAt at at_
  split at at_
  · cases at_
  · rename_i uncalled
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp at_
    refine ⟨entry, (Option.filter_eq_some_iff.mp (by simpa only [State.scopeOf?] using found)).1, named, ?_⟩
    rw [calledRoot_eq, found] at uncalled
    cases called : entry.calledInstance <;> simp_all

/-- **What hangs on the owner of `base` lies outside `base`**: right around it. -/
theorem hung_outside {program : Program} (formed : WellFormed program s) {host : OccurrenceId} (at_ : hostAt s base = some host) {item : OpenItem} (hung : Hung host s item) :
    atOrBelow base item.id.occurrence.scope = false := by
  obtain ⟨entry, found, named, _⟩ := hostAt_scope formed at_
  have around := owned_parent formed found named
  obtain ⟨waited, inside, same, _, scope⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, hung.1⟩)
  obtain ⟨owner, inside', same', _, scope'⟩ := formed.owned.attachments _ (mem_itemList.mpr ⟨_, hung.1⟩) _ hung.2
  have lies : item.id.occurrence.scope = host.scope := by
    rw [← same, ← same', formed.owned.occurrenceKeys _ inside, formed.owned.occurrenceKeys _ inside', scope, scope']
  rw [lies]
  cases inside_ : atOrBelow base host.scope with
  | false => rfl
  | true =>
    have long := (atOrBelow_suffix.mp inside_).length_le
    obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp around
    rw [segments] at long
    simp at long; omega

theorem hostless_same {program : Program} (formed : WellFormed program s) : SameInside base s (s.withdrawHost base) := by
  obtain ⟨scopes, slots, queued, _, _, _, _⟩ := hostless_fewer (base := base) formed
  refine ⟨fun x _ => by rw [scopes], fun id inside => ?_, fun key inside => ?_, fun unit token _ => by rw [queued], fun id _ => by rw [slots], fun id _ => by rw [slots],
    fun key _ => by rw [slots], fun issue record _ => by rw [slots], fun id run _ => by rw [slots]⟩
  all_goals
    rw [withdrawHost_at]
    cases at_ : hostAt s base with
    | none => rfl
    | some host => ?_
  · rcases disarm_record formed.rangeKeyed formed.attached host id with same | ⟨_, item, hung, rfl⟩
    · exact same
    · rw [hung_outside formed at_ hung] at inside; cases inside
  · dsimp only
    rw [K5bContests.disarm_stored formed.rangeKeyed formed.attached]
    cases found : s.openItems[key]? with
    | none => rfl
    | some item =>
      have keyed := formed.distinct.items _ _ found
      have free : ¬ item.attachedTo = some host := fun hangs => by
        have out := hung_outside formed at_ (item := item) ⟨by rw [keyed]; exact found, hangs⟩
        rw [keyed, inside] at out; cases out
      simp [free]

theorem SameInside.symm (same : SameInside base s t) : SameInside base t s :=
  ⟨fun x h => (same.scopes x h).symm, fun x h => (same.records x h).symm, fun x h => (same.items x h).symm, fun u k h => (same.tokens u k h).symm,
    fun x h => (same.parked x h).symm, fun x h => (same.held x h).symm, fun x h => (same.runs x h).symm, fun x k h => (same.retained x k h).symm, fun x k h => (same.bodies x k h).symm⟩

/-- What a state the interruption runs in holds. -/
structure Interruptible (ctx : Ctx) (base : ScopeOccurrenceId) (s u : State) : Prop where
  formed : WellFormed ctx.program u
  stands : u.scopeMap[base]?.isSome = true
  same : SameInside base s u

theorem Interruptible.clearable {u : State} (at_ : Interruptible ctx base s u) : Clearable base s u :=
  ⟨at_.formed.rangeKeyed, at_.formed.tokensIn, at_.formed.retainedIn, at_.stands, at_.same, at_.formed.holders⟩

theorem Interruptible.hostless {u : State} (at_ : Interruptible ctx base s u) (formed : WellFormed ctx.program s) :
    Interruptible ctx base (s.withdrawHost base) (u.withdrawHost base) := by
  refine ⟨?_, by rw [(hostless_fewer (base := base) at_.formed).1]; exact at_.stands, ((SameInside.symm (hostless_same formed)).trans at_.same).trans (hostless_same at_.formed)⟩
  rcases withdrawHost_cases u base with same | ⟨host, same⟩ <;> rw [same]
  · exact at_.formed
  · exact disarm_wellFormed at_.formed host

/-- **The interruption is local.** -/
theorem interrupt_runs (at_ : Interruptible ctx base s s) (keep : List OccurrenceId) (handled : Option InstanceFailure) :
    Runs (Interruptible ctx base s) (fun u => .ok (ctx.interruptInside base keep handled u, ())) (interruptCells base s (ctx.interruptionEndsInstance base)) s := by
  have formed := at_.formed
  obtain ⟨scopes, slots, queued, issuing, instance_, items, records⟩ := hostless_fewer (base := base) formed
  have fewer : ∀ c, Clears base (s.withdrawHost base) c → Clears base s c := fun c => clears_fewer scopes slots queued issuing instance_ items records
  have first : Runs (Interruptible ctx base s) (fun u => .ok (u.withdrawHost base, ())) (interruptCells base s (ctx.interruptionEndsInstance base)) s := by
    cases host : hostAt s base with
    | none =>
      refine ⟨LocalAt.congr (f := fun u => .ok (u, ())) ?_ at_ fun u _ agree => ?_, fun _ _ _ _ failed => by cases failed⟩
      · exact (runs_answer interrupt_covers (q := fun _ => ()) fun _ _ _ => rfl).located
      · rw [withdrawHost_at, hostAt_seen (agree _ .base), host]
    | some host' =>
      have one := (disarm_local (host := host') ⟨formed.rangeKeyed, formed.attached⟩).weaken (Fewer := Interruptible ctx base s) fun u at_ => ⟨at_.formed.rangeKeyed, at_.formed.attached⟩
      refine ⟨LocalAt.congr (f := fun u => .ok (u.disarm host', ())) (one.widen (fun _ => .hosted host) (fun _ => .hosted host) fun c written keyed => .inr (interrupt_covers c written keyed)) at_
        fun u _ agree => ?_, fun _ _ _ _ failed => by cases failed⟩
      rw [withdrawHost_at, hostAt_seen (agree _ .base), host]
  have second : Runs (Interruptible ctx base (s.withdrawHost base)) (fun u => .ok (u.clearInside ctx.positionLe base keep, ())) (interruptCells base s (ctx.interruptionEndsInstance base)) (s.withdrawHost base) :=
    ⟨((clear_local (at_.hostless formed).clearable).weaken fun u at_ => at_.clearable).widen
      (fun c read => .cleared (by cases read with
        | cleared written keyed => exact .cleared (fewer _ written) keyed
        | above above => exact .above above
        | instanceId => exact .instanceId)) (fun c written => .cleared (fewer c written)) fun c written keyed => .inr (interrupt_covers c written keyed),
      fun _ _ _ _ failed => by cases failed⟩
  have third : ∀ t, Runs Any (fun u => .ok (if ctx.interruptedEnds then u.interrupt base else u, ())) (interruptCells base s (ctx.interruptionEndsInstance base)) t := fun t => by
    cases ctx.interruptedEnds with
    | false => exact runs_answer interrupt_covers (q := fun _ => ()) fun _ _ _ => rfl
    | true =>
      refine ⟨LocalAt.step interrupt_covers fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
      cases c
      case interrupted x =>
        by_cases same : base = x
        · subst same; exact .inl ⟨.marked, fun _ => by simp [Cell.Agree, State.interrupt]⟩
        · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, State.interrupt, Std.ExtTreeMap.getElem?_insert, same]
      all_goals exact .inr ⟨rfl, rfl⟩
  have fourth : ∀ t, Runs Any (fun u => .ok (if ctx.interruptionEndsInstance base then u.handling handled else u, ())) (interruptCells base s (ctx.interruptionEndsInstance base)) t := fun t => by
    cases ends : ctx.interruptionEndsInstance base with
    | false => exact runs_answer interrupt_covers (q := fun _ => ()) fun _ _ _ => rfl
    | true =>
      refine ⟨LocalAt.step interrupt_covers fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
      cases c
      case handledError => exact .inl ⟨.handled rfl, fun _ => rfl⟩
      all_goals exact .inr ⟨rfl, rfl⟩
  refine (Runs.next (Then := Interruptible ctx base (s.withdrawHost base)) (g := fun _ => andThen
    (fun u => .ok (u.clearInside ctx.positionLe base keep, ())) fun _ => andThen (fun u => .ok (if ctx.interruptedEnds then u.interrupt base else u, ())) fun _ u =>
      .ok (if ctx.interruptionEndsInstance base then u.handling handled else u, ())) interrupt_covers first at_ (fun t _ ran => ?_) fun u t _ held _ ran => ?_).map id fun u => ?_
  · cases ran
    exact Runs.next (Then := Any) interrupt_covers second (at_.hostless formed) (fun t _ _ => Runs.next (Then := Any) interrupt_covers (third t) trivial (fun t _ _ => fourth t) fun _ _ _ _ _ _ => trivial)
      fun _ _ _ _ _ _ => trivial
  · cases ran; exact held.hostless formed
  · rw [Laws.Hooks.interruptInside_eq]; rfl

/-! ## What it does, told -/

/-- What an interruption of `base` asks of its unit: it removes the work of `base`, reading what the conditions there read, ends the
boundaries of the owner, and at the instance's root removes everything. -/
structure Interrupting (ctx : Ctx) (v : UnitKey) (s : State) (effect : Effect) (base : ScopeOccurrenceId) : Prop where
  signals : BySignal v
  placed : ∃ place, effect.places place ∧ place.scope = base
  reaches : Reaches ctx.program s effect base
  ends : Ends (conditionReads ctx) s effect base
  hosted : ∀ host, hostAt s base = some host → Parting ctx v s effect host
  whole : ctx.interruptionEndsInstance base = true → ∃ removed, effect.removes removed ∧ ∀ place : Place, place.scope ∈ s.scopeMap → removed place

theorem interrupt_told (formed : WellFormed ctx.program s) (issuing : s.issuing = v) (stands : base ∈ s.scopeMap) {effect : Effect} (does : Interrupting ctx v s effect base) :
    Told (conditionReads ctx) ctx.program v s effect (interruptCells base s (ctx.interruptionEndsInstance base)) := by
  obtain ⟨place, places, lies⟩ := does.placed
  have inside : place.scope ∈ s.scopeMap := lies ▸ stands
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · cases written with
    | hosted at_ written => exact (disarm_told formed issuing (does.hosted _ at_)).writes c written
    | cleared clears =>
      by_cases idled : c = .idled s.issuing
      · subst idled; rw [issuing]; exact .own .idled
      · by_cases reported : c = .parkedBy s.issuing
        · subst reported; rw [issuing]; exact .own .reported
        · exact .removed does.reaches does.ends idled reported clears
    | marked => exact .marked does.reaches places lies does.signals rfl
    | handled ends => obtain ⟨removed, removes, all⟩ := does.whole ends; exact .ended removes all places inside .handledError
  · cases read with
    | base => exact .placed places inside (.scope (lies ▸ List.suffix_refl _))
    | hosted at_ read => exact (disarm_told formed issuing (does.hosted _ at_)).reads c read
    | cleared read =>
      cases read with
      | cleared clears keyed =>
        by_cases idled : c = .idled s.issuing
        · subst idled; rw [issuing]; exact .own .idled
        · by_cases reported : c = .parkedBy s.issuing
          · subst reported; rw [issuing]; exact .own .reported
          · exact .removing does.reaches does.ends keyed idled reported clears
      | above above => exact .placed places inside (.scope (lies ▸ above))
      | instanceId => exact .instanceId
    | marked => exact .marked places stands (.inl lies) rfl
    | handled => exact .handledError places inside

/-! ## `enterSubProcess`, for an Event Sub-Process its start begins -/

/-- What a state an interrupting Event Sub-Process begins in holds: the begin as it enters, with its start's reservation beginnable. -/
structure Starts (ctx : Ctx) (v : UnitKey) (occurrence : Occurrence) (inner : Option OccurrenceId) (s u : State) : Prop where
  entry : Entry ctx v occurrence u
  stands : u.scopeMap[occurrence.scope]?.isSome = true
  same : SameInside occurrence.scope s u
  ready : ∀ id ∈ inner.toList, Beginnable u occurrence.scope id ∧ Unclaimed u id ∧ ∀ found ∈ u.occurrences, found.id = id → found.scope = occurrence.scope

theorem Starts.interruptible {occurrence : Occurrence} {inner : Option OccurrenceId} {u : State} (at_ : Starts ctx v occurrence inner s u) : Interruptible ctx occurrence.scope s u :=
  ⟨at_.entry.formed, at_.stands, at_.same⟩

/-- **The begun handler still enters after its interruption**: the clearing keeps its occurrence, which nothing holds. -/
theorem entry_after {occurrence : Occurrence} (begun : occurrence.begun = true) {inner : Option OccurrenceId} {u : State} (at_ : Starts ctx v occurrence inner s u) (handled : Option InstanceFailure) :
    Entry ctx v occurrence (ctx.interruptInside occurrence.scope (occurrence.id :: inner.toList) handled u) := by
  have member : occurrence ∈ u.occurrences := mem_occurrenceList.mpr ⟨_, at_.entry.recorded⟩
  have ops := Kernel.Proofs.Step.scopesOps (program := ctx.program)
  obtain ⟨formedW, memberW, readyW, _⟩ := Laws.Scopes.withdrawHost_keeps (scope := occurrence.scope) ops at_.entry.formed member begun at_.ready
  obtain ⟨formedC, memberC, _⟩ := ops.clear ctx.positionLe _ occurrence inner formedW memberW begun readyW
  obtain ⟨formedM, sameM, _⟩ := Laws.Scopes.interrupt_keeps ops formedC ctx.interruptedEnds occurrence.scope
  obtain ⟨formedH, sameH, _⟩ := Laws.Scopes.handling_keeps ops formedM (ctx.interruptionEndsInstance occurrence.scope) handled
  obtain ⟨scopes, slots, _, issuing, _, _, _⟩ := hostless_fewer (base := occurrence.scope) at_.entry.formed
  have boundW : VarsBound (u.withdrawHost occurrence.scope) := by
    refine at_.entry.bound.frame scopes ?_
    rcases withdrawHost_cases u occurrence.scope with same | ⟨host, same⟩ <;> rw [same]
    rw [disarm_def]
  have boundC := clearInside_bound (le := ctx.positionLe) boundW formedW.distinct.scopesKeyed occurrence.scope (occurrence.id :: inner.toList)
  obtain ⟨_, made⟩ := clearInside_eq (le := ctx.positionLe) (u.withdrawHost occurrence.scope) occurrence.scope (occurrence.id :: inner.toList)
  rw [Laws.Hooks.interruptInside_eq]
  dsimp only
  have final := formedH
  refine ⟨formedH, ?_, ?_, ?_, ?_, ?_⟩
  · refine (boundC.frame ?_ ?_) <;> (split <;> split <;> rfl)
  · rw [← at_.entry.issuing, ← issuing]
    have cleared : ((u.withdrawHost occurrence.scope).clearInside ctx.positionLe occurrence.scope (occurrence.id :: inner.toList)).issuing = (u.withdrawHost occurrence.scope).issuing := by rw [made]
    rw [← cleared]
    split <;> split <;> rfl
  · have stays := memberC
    rw [← sameM, ← sameH] at stays
    obtain ⟨key, found⟩ := mem_occurrenceList.mp stays
    have named := formedH.distinct.occurrencesKeyed _ _ found
    subst named; exact found
  · have cleared : ((u.withdrawHost occurrence.scope).clearInside ctx.positionLe occurrence.scope (occurrence.id :: inner.toList)).slots.heldMap[occurrence.id]? = none := by
      rw [made]
      simp only [Std.ExtTreeMap.getElem?_filter']
      rw [slots, at_.entry.unheld]; rfl
    rw [← cleared]
    split <;> split <;> rfl
  · intro x inside
    have owned := (formedH.owners.members _ _).mp inside
    have old : ownerIn u.scopeMap x = some occurrence.id := by
      have cleared : ownerIn ((u.withdrawHost occurrence.scope).clearInside ctx.positionLe occurrence.scope (occurrence.id :: inner.toList)).scopeMap x = some occurrence.id := by
        rw [← owned]
        split <;> split <;> rfl
      rw [made] at cleared
      simp only [ownerIn, Std.ExtTreeMap.getElem?_filter', scopes] at cleared ⊢
      cases found : u.scopeMap[x]? with
      | none => simp [found] at cleared
      | some entry =>
        rw [found] at cleared
        simp only [Option.filter] at cleared
        split at cleared
        · exact cleared
        · simp at cleared
    exact ⟨(at_.entry.framing x ((at_.entry.formed.owners.members _ _).mpr old)).1, fun entry' found' => formedH.distinct.scopesKeyed _ _ found'⟩

end K5bInterrupts

#print axioms K5bInterrupts.entry_after

#print axioms K5bInterrupts.interrupt_runs

#print axioms K5bInterrupts.interrupt_told
