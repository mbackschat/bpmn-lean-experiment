module

public import Neighbours
public import Growing
public import Broods
import all Neighbours
import all Growing
import all Broods
import all Heirs
import all Raised
import all Queues
import all Kinds
import all Taken
import all Kernel.Feature.Propagation
import all Blending
import all Hearing
import all Overheard
import all Crossing
import all Mixing
import all Waking
import all Offered
import all Offer
import all Bounded
import all Ends
import all Accuracy
import all AccuracyLaws
import all Stands
import all Kernel.Feature.Subscriptions.Conditions
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Tells
import all Stretch
import all EqualLeave
import all EqualBound
import all EqualIndex
import all Kernel.Proofs.Concurrency.Absence
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
import all Pair
import all Batches
import all Grid
import all Begun
import all Stays
import all Exchange
import all Kernel.State.MultiInstanceRun
import all Kernel.Feature.MultiInstance
import all Kernel.Laws.Step.Finish
import all Kernel.Laws.State.Issue
import all Disarms
import all Breaks
import all Wipes
import all Kernel.Laws.State

/-! # Spike (K5b, sixth pilot): the firing a write queues

A completion that writes ends with a firing queued for each condition its writes made true. `Perch` is what must be known of the host while the
completion waits, `Perch.born` that the firing is known, as one of the ten kinds, once it ran. So `heard_stretch_meet` exchanges the completion and
all that follows from it with a unit of another branch. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes K5bBreaks K5bFires K5bDisarms K5bFired
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bWaking (conditionReads)
open K5bTallied (tally Bare)
open K5bSignalled (Rim Brim)
open K5bAccuracy (Wired)

local instance waitsQueueing : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String}
  {writes : List (String × Value)} {flows : List FlowId} {item : OpenItem} {host : OccurrenceId}

/-- The two kinds an item may have before and after a write: the same, or a condition's both. -/
def Rekinded (a b : OpenKind) : Prop := a = b ∨ a.view.conditional.isSome = true ∧ b.view.conditional.isSome = true

/-- A condition's item is neither a job's nor a Timer's nor a Signal's. -/
theorem conditional_alone {kind : OpenKind} (conditional : kind.view.conditional.isSome = true) : kind.view.job = none ∧ kind.view.timer = none ∧ kind.view.signal = none := by
  cases kind with
  | timer detail | job detail => cases incident : detail.incidentOpen <;> simp [OpenKind.view, incident] at conditional
  | conditional _ => exact ⟨rfl, rfl, rfl⟩
  | _ => simp [OpenKind.view] at conditional

/-- What the completion wrote of an item: a condition's last value alone. -/
theorem heard_kinds [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows) (c : Listened ctx v x entry o s) (ran : tally ctx v x entry s = .ok t) {key : ItemKey} {now : OpenItem} (found : t.openItems[key]? = some now) :
    ∃ kind, s.openItems[key]? = some { now with kind } ∧ Rekinded kind now.kind := by
  obtain ⟨kind, was⟩ := (heard_attuned wired frame c.pends.closes c.pends.found c.attuned whole.mixed.rests.sorts ran).2 key now found
  obtain ⟨_, _, kept⟩ := (heard_held wired frame (c.tuned whole)).located s (c.tuned whole) (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  refine ⟨kind, was, ?_⟩
  have keyed := whole.mixed.placed.1.distinct.items _ _ was
  by_cases written : (heardCells ctx v o x writes s).writes (.item key)
  · have woken : ∃ old, Woken (wakes ctx (writes.map (·.1))) s old ∧ old.id = key := by
      rcases written with (leaving | named) | offered
      · cases leaving with
        | brim brim => cases brim with | rim rim => cases rim
        | inner kept => cases kept
      · cases named
      · generalize at_ : Cell.item key = c at offered
        cases offered with
        | entry woken => exact ⟨_, woken, (Cell.item.inj at_).symm⟩
        | _ => cases at_
    obtain ⟨old, woken, same⟩ := woken
    subst same
    obtain rfl : old = { now with kind } := Option.some.inj (woken.1.symm.trans was)
    have conditional := (wakes_iff.mp woken.2).1
    refine .inr ⟨conditional, ?_⟩
    -- No scan for the item without a condition finds it before, so none does after.
    let p : OpenItem → Bool := fun i => i.id == now.id && i.kind.view.conditional.isNone
    have unwritten : ¬ (heardCells ctx v o x writes s).writes (.itemsWhere p) := fun written => by
      rcases written with (leaving | named) | offered
      · cases leaving with
        | brim brim => cases brim with | rim rim => cases rim
        | inner kept => cases kept
      · cases named
      · generalize at_ : Cell.itemsWhere p = c at offered
        cases offered with
        | scan _ some_ hit =>
          cases at_
          simp only [p, Bool.and_eq_true, Option.isNone_iff_eq_none] at hit
          rw [hit.2] at some_; cases some_
        | _ => cases at_
    have agree := ((kept _).2 unwritten).1
    simp only [Cell.Agree] at agree
    cases seen : now.kind.view.conditional with
    | some _ => rfl
    | none =>
      have there : (t.openItems.filter fun _ i => p i)[now.id]? = some now := by
        rw [Std.ExtTreeMap.getElem?_filter', show t.openItems[now.id]? = some now from found]
        simp [Option.filter, p, seen]
      rw [agree, Std.ExtTreeMap.getElem?_filter', show s.openItems[now.id]? = some { now with kind } from was] at there
      simp only [Option.filter, p] at there
      split at there
      · rename_i hit; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hit; rw [hit.2] at conditional; cases conditional
      · cases there
  · have agree := ((kept _).2 written).1
    simp only [Cell.Agree] at agree
    rw [found, was] at agree
    exact .inl (congrArg OpenItem.kind (Option.some.inj agree)).symm

/-- What the completion may write of the records, scope occurrences and tokens. -/
def Narrow (v : UnitKey) (o : Occurrence) (x : ScopeOccurrenceId) : Cell → Prop
  | .record id | .owners id => id = o.id
  | .scope z => z = x
  | .token key => ∃ j, key = v.tokenUnit j
  | _ => True

theorem heard_touches {c : Cell} (written : (heardCells ctx v o x writes s).writes c) : Narrow v o x c := by
  rcases written with (leaving | named) | offered
  · cases leaving with
    | brim brim =>
      cases brim with
      | rim rim => cases rim <;> trivial
      | token j => exact ⟨j, rfl⟩
    | inner kept => cases kept <;> first | trivial | rfl
    | _ => first | trivial | rfl
  · cases named <;> trivial
  · cases offered <;> trivial

/-- **What is known of a host while a completion that may fire its boundary waits.** -/
structure Perch (ctx : Ctx) (o : Occurrence) (item : OpenItem) (host : OccurrenceId) (s : State) : Prop where
  stood : s.openItems[item.id]? = some item
  site : item.site = .boundary host
  hangs : item.attachedTo = some host
  evented : ((ctx.program.element? item.element).bind (·.activity?)) = none
  seized : Seized ctx s host
  interior : ∀ x ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[x]? = some entry → Interior ctx.program entry
  unlooped : s.slots.multiInstanceMap[item.id.occurrence]? = none
  other : host ≠ o.id

theorem used_rekinded {now : OpenItem} {kind : OpenKind} {id : ElementId} : UsedAt ctx.program { now with kind } id ↔ UsedAt ctx.program now id :=
  ⟨fun used => by cases used with | wait site => exact .wait site | boundary site => exact .boundary site | arm site => exact .arm site | start site found deep => exact .start site found deep,
    fun used => by cases used with | wait site => exact .wait (item := { now with kind }) site | boundary site => exact .boundary (item := { now with kind }) site | arm site => exact .arm (item := { now with kind }) site | start site found deep => exact .start (item := { now with kind }) site found deep⟩

/-- **What rides or fires at the host does after the write.** -/
theorem Perch.after [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows) (c : Listened ctx v x entry o s) (perch : Perch ctx o item host s) (ran : tally ctx v x entry s = .ok t) (draftless : t.draft = {}) :
    Seized ctx t host := by
  have left := heard_left wired frame c.pends.closes c.pends.found c.attuned whole.mixed.rests.sorts ran draftless
  have adds := left.adds
  obtain ⟨_, _, kept⟩ := (heard_held wired frame (c.tuned whole)).located s (c.tuned whole) (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have still : ∀ c, ¬ Narrow v o x c → c.Agree s t := fun c off => ((kept c).2 fun written => off (heard_touches written)).1
  have back := fun {key now} (found : t.openItems[key]? = some now) => heard_kinds wired whole frame c ran found
  have records : ∀ {id : OccurrenceId}, id ≠ o.id → t.occurrenceMap[id]? = s.occurrenceMap[id]? := fun {id} other => still (.record id) other
  have waits := c.pends.closes.waits
  have scopes : ∀ (z : ScopeOccurrenceId) e, t.scopeMap[z]? = some e → s.scopeMap[z]? = some e := fun z e found => by
    obtain ⟨r, less, scopes, _⟩ := left.less; exact less.scopes z e (scopes ▸ found)
  have riding : ∀ {now : OpenItem} {kind}, s.openItems[now.id]? = some { now with kind } → Rekinded kind now.kind → Riding ctx s { now with kind } → Riding ctx t now := fun {now kind} was same riding => by
    have plain : kind = now.kind := by
      rcases same with same | ⟨conditional, _⟩
      · exact same
      · obtain ⟨job, timer, _⟩ := conditional_alone conditional
        rcases riding.timed with timed | timed
        · rw [show ({ now with kind } : OpenItem).kind.view.job = none from job] at timed; cases timed
        · rw [show ({ now with kind } : OpenItem).kind.view.timer = none from timer] at timed; cases timed
    subst plain
    exact ⟨riding.timed, riding.unnamed, riding.calm, by rw [records (waits _ _ was).1]; exact riding.record, fun key other found at_ => (back found).elim fun _ ⟨was, _⟩ => riding.alone key _ was at_,
      fun key other found => (back found).elim fun _ ⟨was, _⟩ => fun hangs => riding.bare key _ was hangs, fun z e found => riding.unowning z e (scopes z e found)⟩
  have addressed : ∀ {now : OpenItem} {kind}, Rekinded kind now.kind → Addressed UsedAt ctx.program { now with kind } → Addressed UsedAt ctx.program now := fun {now kind} same addressed => by
    rcases same with same | ⟨_, conditional⟩
    · subst same; exact addressed
    · intro detail signal; rw [(conditional_alone conditional).2.2] at signal; cases signal
  refine ⟨by rw [records perch.other]; exact perch.seized.record, ?_, fun other hung => ?_, fun other found at_ => ?_⟩
  · refine Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr ?_
    have apart : host.scope ≠ x := fun same => by
      obtain ⟨r, record⟩ := perch.seized.record
      exact c.pends.closes.bare.records host r record (atOrBelow_suffix.mpr (same ▸ List.suffix_refl _))
    rw [show t.scopeMap[host.scope]? = s.scopeMap[host.scope]? from still (.scope host.scope) apart]
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mp perch.seized.stands
  · obtain ⟨kind, was, same⟩ := back hung.1
    refine (perch.seized.hung { other with kind } ⟨was, hung.2⟩).imp (fun ⟨fires, used⟩ => ⟨?_, used_rekinded.mp used⟩) (riding was same)
    exact ⟨by rw [records (waits _ _ was).1]; exact fires.record, addressed same fires.addressed, fun key other' found at_ => (back found).elim fun _ ⟨was, _⟩ => fires.alone key _ was at_,
      fun key other' found at_ => (back found).elim fun _ ⟨was', same'⟩ => (fires.bare key _ was' at_).imp id fun rides => by
        have keyed := whole.mixed.placed.1.distinct.items _ _ was'
        exact riding ((congrArg (s.openItems[·]?) (show other'.id = key from keyed)).trans was') same' rides, fun z e found => fires.unowning z e (scopes z e found)⟩
  · obtain ⟨kind, was, same⟩ := back found
    obtain ⟨one, two, three⟩ := perch.seized.waits { other with kind } was at_
    exact ⟨addressed same one, used_rekinded.mp two, three⟩

/-- **The firing a write queued is one the exchange knows**, in the state the write left. -/
theorem Perch.born [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows) (c : Listened ctx v x entry o s) (perch : Perch ctx o item host s)
    (interrupts : ∃ owner boundary, ctx.program.boundary? item.element = some (owner, boundary) ∧ boundary.interrupting = true) (ran : tally ctx v x entry s = .ok t) (draftless : t.draft = {}) {i : Nat} {write : Option WriteEvent} (queued : t.queuedSignals[v.signalUnit i]? = some (.fire item.id (.condition write))) {now : OpenItem} (stands : t.openItems[item.id]? = some now) :
    (Kind.fire now (.condition write) host).Known ctx (v.signalUnit i) t := by
  have left := heard_left wired frame c.pends.closes c.pends.found c.attuned whole.mixed.rests.sorts ran draftless
  have wholeT := closer_whole wired asked whole c.pends c.untokened left.bound ran
  have formed := whole.mixed.placed.1
  have formedT := wholeT.mixed.placed.1
  have rest : Rested ctx.program t := ⟨formedT, left.compact, left.quiet, left.running⟩
  obtain ⟨_, _, kept⟩ := (heard_held wired frame (c.tuned whole)).located s (c.tuned whole) (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have still : ∀ c, ¬ Narrow v o x c → c.Agree s t := fun c off => ((kept c).2 fun written => off (heard_touches written)).1
  have idles := c.pends.closes.idles
  obtain ⟨unrun, untokened, _⟩ := childless whole.mixed idles.unseeded idles.unrun i
  obtain ⟨kind, was, _⟩ := heard_kinds wired whole frame c ran stands
  obtain rfl : item = { now with kind } := Option.some.inj (perch.stood.symm.trans was)
  have runless : t.slots.compensation.runMap = ∅ := Std.ExtTreeMap.ext_getElem? fun key => (Kernel.Proofs.Concurrency.Absence.no_run (wholeT.mixed.absent.2 asked.plain) key).trans Std.ExtTreeMap.getElem?_empty.symm
  have unrunT : t.transitions.contains (v.signalUnit i) = false := by
    obtain ⟨raw, step, rfl⟩ := tally_step c.pends ran
    obtain ⟨ran, -⟩ := K5bMixed.ran_mixed asked whole.mixed (.fired step)
    refine Bool.eq_false_iff.mpr fun found => ((ran.journal _).mp (.inl found)).elim (fun old => old.elim (fun old => by rw [unrun] at old; cases old) (child_unseeded i)) fun same => ?_
    have := congrArg (·.path.length) same
    simp [UnitKey.signalUnit] at this
  refine ⟨⟨child_unseeded i, trivial, perch.site, perch.hangs, interrupts, perch.evented⟩, ⟨⟨⟨rest, queued, unrunT⟩, stands, alike_self formedT runless, ?_⟩, perch.after wired whole frame c ran draftless,
    interior_beside formed formedT left.adds perch.seized.record (fun same => perch.other (Option.some.inj same).symm) perch.interior, ?_⟩⟩
  · unfold Unlooped
    cases found : t.slots.multiInstanceMap[now.id.occurrence]? with
    | none => rfl
    | some run =>
      obtain ⟨r, less, _, _, _, slots, _⟩ := left.less
      obtain ⟨_, no, _⟩ := less.bodies _ _ (slots ▸ found)
      exact nomatch perch.unlooped.symm.trans no
  · have same := still (.token (v.signalUnit i)) (fun ⟨j, same⟩ => by
      have := congrArg (·.path) same
      simp [UnitKey.signalUnit, UnitKey.tokenUnit] at this)
    simp only [Cell.Agree] at same
    exact same.trans untokened

/-- **A completion conditions hear with all that follows from it, then a unit of another branch**: the unit passes the whole stretch. What the write queued and
what that queues wait, where the completion ends, as a row the exchange knows (`Perch.born`, `Heir.born`). -/
theorem heard_stretch_meet [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows) (c : Listened ctx v x entry o s) {k : Kind} (a : k.Known ctx w s) (blends : Blends ctx v w o writes k s)
    (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {}) (attuned : ∀ r, k.next.run ctx w s = .ok r → Attuned ctx r) {jobs : List Job} {z y : State} (ran : tally ctx v x entry s = .ok t) (waiting : Waiting ctx jobs [(w, k)] t)
    (follows : K5bExchange.Path (works ctx) t (jobs.map Job.act) z) (last : k.next.run ctx w z = .ok y) :
    ∃ u u', k.next.run ctx w s = .ok u ∧ tally ctx v x entry u = .ok u' ∧ K5bExchange.Path (works ctx) u' (jobs.map Job.act) y := by
  obtain ⟨n, first, second⟩ := stretches_meet wired asked waiting follows (.cons (work_iff (a := (w, k.next)).mpr last) .nil)
  cases first with
  | cons one nothing =>
    cases nothing
    obtain ⟨u, before, after⟩ := heard_kind_meet wired asked whole frame c a blends draftless attuned ran (work_iff.mp one)
    exact ⟨u, _, before, after, second⟩

/-! ## The whole stretch of a write that fires an interrupting boundary -/

section
variable [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (frame : Frame ctx o header payload type_ writes flows) (c : Listened ctx v x entry o s)
include wired whole frame c

/-- Nothing but the completed occurrence loses what it owns. -/
theorem heard_owners (ran : tally ctx v x entry s = .ok t) {id : OccurrenceId} (other : id ≠ o.id) : t.owners[id]? = s.owners[id]? := by
  obtain ⟨_, _, kept⟩ := (heard_held wired frame (c.tuned whole)).located s (c.tuned whole) (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  exact ((kept (.owners id)).2 fun written => other (heard_touches written)).1

/-- Two units apart from the completion are as far apart after it. -/
theorem sep_after (ran : tally ctx v x entry s = .ok t) {p q : Own} (sep : Sep s p q) (one : p.acts ≠ some o.id) (two : q.acts ≠ some o.id) : Sep t p q := by
  have same : ∀ {r : Own}, r.acts ≠ some o.id → ∀ {y}, r.region t y → r.region s y := fun {r} other {y} ⟨id, acts, inside⟩ => by
    refine ⟨id, acts, ?_⟩
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, heard_owners wired whole frame c ran (fun no => other (no ▸ acts)), ← Std.ExtTreeMap.getD_eq_getD_getElem?] at inside
    exact inside
  exact ⟨sep.acts, fun y inside => ⟨(sep.clear y (same one inside)).1, fun z other => (sep.clear y (same one inside)).2 z (same two other)⟩, fun z inside => ⟨(sep.clear' z (same two inside)).1, fun y other => (sep.clear' z (same two inside)).2 y (same one other)⟩⟩

include asked in
/-- What the firing will owe is owed after the write as before it. -/
theorem Perch.heir (perch : Perch ctx o item host s) {k : Kind} {h b : Occurrence} {out : List FlowId} {sort : String} (heir : Heir ctx item host k h b out sort s) (ran : tally ctx v x entry s = .ok t) (draftless : t.draft = {}) {now : OpenItem} (stands : t.openItems[item.id]? = some now) :
    Heir ctx now host k h b out sort t := by
  have left := heard_left wired frame c.pends.closes c.pends.found c.attuned whole.mixed.rests.sorts ran draftless
  obtain ⟨_, _, kept⟩ := (heard_held wired frame (c.tuned whole)).located s (c.tuned whole) (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have records : ∀ {id : OccurrenceId}, id ≠ o.id → t.occurrenceMap[id]? = s.occurrenceMap[id]? := fun {id} other => ((kept (.record id)).2 fun written => other (heard_touches written)).1
  obtain ⟨kind, was, _⟩ := heard_kinds wired whole frame c ran stands
  obtain rfl : item = { now with kind } := Option.some.inj (perch.stood.symm.trans was)
  have owners := heard_owners wired whole frame c ran perch.other
  have formed := whole.mixed.placed.1
  have owned : (t.ownedBy host).map (·.id) = (s.ownedBy host).map (·.id) := by
    rw [K5bWipes.owned_ids formed, K5bWipes.owned_ids (closer_whole wired asked whole c.pends c.untokened left.bound ran).mixed.placed.1, Std.ExtTreeMap.getD_eq_getD_getElem?, owners, ← Std.ExtTreeMap.getD_eq_getD_getElem?]
  exact {
    record := (records perch.other).trans heir.record
    keyed := heir.keyed
    cancels := by rw [owned]; exact heir.cancels
    unheld := by
      cases found : t.slots.heldMap[host]? with
      | none => rfl
      | some e =>
        obtain ⟨_, less, _, _, _, slots, _⟩ := left.less
        exact nomatch heir.unheld.symm.trans (less.held _ _ (slots ▸ found))
    reserved := (records (fun same => (c.pends.closes.waits _ _ perch.stood).1 (heir.named.symm.trans same))).trans heir.reserved
    named := heir.named
    passer := heir.passer
    leads := heir.leads }

include asked in
/-- **A write that fires an interrupting boundary, with the firing, the host's cancellation and the boundary's completion, against a unit of another branch**: known where the
completion waits, the unit passes all four. -/
theorem heard_fires_meet (perch : Perch ctx o item host s) (interrupts : ∃ owner boundary, ctx.program.boundary? item.element = some (owner, boundary) ∧ boundary.interrupting = true) {k k' : Kind} {h b : Occurrence} {out : List FlowId} {sort : String} (heir : Heir ctx item host k' h b out sort s) (a : k.Known ctx w s) (blends : Blends ctx v w o writes k s)
    (hosts : Sep s ⟨host.scope, some host, true⟩ k.own) (bears : Sep s ⟨b.scope, some b.id, true⟩ k.own)
    (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {}) (attuned : ∀ r, k.next.run ctx w s = .ok r → Attuned ctx r) {i : Nat} {write : Option WriteEvent} {now : OpenItem} {z y : State}
    (keys : ∀ job ∈ units (v.signalUnit i) now (.condition write) host k' h b out sort, Unrelated job.1 w) (ran : tally ctx v x entry s = .ok t) (queued : t.queuedSignals[v.signalUnit i]? = some (.fire item.id (.condition write))) (stands : t.openItems[item.id]? = some now)
    (follows : K5bExchange.Path (works ctx) t ((units (v.signalUnit i) now (.condition write) host k' h b out sort).map Job.act) z) (last : k.next.run ctx w z = .ok y) :
    ∃ u u', k.next.run ctx w s = .ok u ∧ tally ctx v x entry u = .ok u' ∧ K5bExchange.Path (works ctx) u' ((units (v.signalUnit i) now (.condition write) host k' h b out sort).map Job.act) y := by
  have empty := draftless t ran
  have brood : Brood ctx (v.signalUnit i) now (.condition write) host k' h b out sort t := ⟨perch.born wired asked whole frame c interrupts ran empty queued stands, perch.heir wired asked whole frame c heir ran empty stands⟩
  obtain ⟨wholeT, _, knownT, _⟩ := kind_after wired asked whole frame c a blends ran empty
  have mine : k.own.acts ≠ some o.id := fun same => blends.sep.acts o.id rfl same
  have bear : b.id ≠ o.id := fun same => (c.pends.closes.waits _ _ perch.stood).1 (heir.named.symm.trans same)
  have hosts' := sep_after wired whole frame c ran hosts (fun same => perch.other (Option.some.inj same)) mine
  have bears' := sep_after wired whole frame c ran bears (fun same => bear (Option.some.inj same)) mine
  refine heard_stretch_meet wired asked whole frame c a blends draftless attuned ran ⟨wholeT, brood.row wholeT.mixed.placed.1, ⟨fun job inside => ?_, List.pairwise_singleton _ _⟩, fun one inside two only => ?_⟩ follows last
  · obtain rfl := List.mem_singleton.mp inside; exact .inl knownT
  · obtain rfl := List.mem_singleton.mp only
    refine ⟨?_, keys one inside⟩
    simp only [units, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact ⟨hosts'.acts, hosts'.clear, hosts'.clear'⟩
    · dsimp only; rw [brood.heir.own.1]; exact hosts'
    · exact bears'
end

/-! ## Two stretches, each begun by a write -/

/-- **What a waiting completion must share no cell with, unit by unit**: at every state the row `jobs` passes, the completion is pending, the next unit is known and the two blend. -/
def Alongside (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (writes : List (String × Value)) : List Job → State → Prop
  | [], _ => True
  | job :: jobs, s => Whole ctx s ∧ Listened ctx v x entry o s ∧ job.2.Known ctx job.1 s ∧ Blends ctx v job.1 o writes job.2 s ∧ (∀ r, tally ctx v x entry s = .ok r → r.draft = {}) ∧
      ∀ r, job.2.next.run ctx job.1 s = .ok r → Attuned ctx r ∧ Alongside ctx v x entry o writes jobs r

section
variable [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (frame : Frame ctx o header payload type_ writes flows)
include wired asked frame

/-- The completion passes a row to its left. -/
theorem heard_before {jobs : List Job} : ∀ {s z y : State}, Alongside ctx v x entry o writes jobs s → K5bExchange.Path (works ctx) s (jobs.map Job.act) z → tally ctx v x entry z = .ok y →
    ∃ r, tally ctx v x entry s = .ok r ∧ K5bExchange.Path (works ctx) r (jobs.map Job.act) y := by
  induction jobs with
  | nil => intro s z y _ path ran; cases path; exact ⟨y, ran, .nil⟩
  | cons job jobs ih =>
    intro s z y at_ path ran
    obtain ⟨whole, c, a, blends, draftless, next⟩ := at_
    cases path with
    | cons one rest =>
      have one := work_iff.mp one
      obtain ⟨attuned, at'⟩ := next _ one
      obtain ⟨r, ran, rest⟩ := ih at' rest ran
      obtain ⟨u, ran, one⟩ := kind_heard_meet wired asked whole frame c a blends draftless one attuned ran
      exact ⟨u, ran, .cons (work_iff.mpr one) rest⟩

/-- The completion passes a row to its right. -/
theorem heard_behind {jobs : List Job} : ∀ {s r y : State}, Alongside ctx v x entry o writes jobs s → tally ctx v x entry s = .ok r → K5bExchange.Path (works ctx) r (jobs.map Job.act) y →
    ∃ z, K5bExchange.Path (works ctx) s (jobs.map Job.act) z ∧ tally ctx v x entry z = .ok y := by
  induction jobs with
  | nil => intro s r y _ ran path; cases path; exact ⟨s, .nil, ran⟩
  | cons job jobs ih =>
    intro s r y at_ ran path
    obtain ⟨whole, c, a, blends, draftless, next⟩ := at_
    cases path with
    | cons one rest =>
      obtain ⟨u, one, ran⟩ := heard_kind_meet wired asked whole frame c a blends draftless (fun r made => (next r made).1) ran (work_iff.mp one)
      obtain ⟨z, rest, ran⟩ := ih (next u one).2 ran rest
      exact ⟨z, .cons (work_iff.mpr one) rest, ran⟩

/-- **Two writes that conditions hear, each with all that follows from it.** -/
theorem heard_stretches_meet {o' : Occurrence} {header' : Header} {payload' : ScopePayload} {type' : String} {writes' : List (String × Value)} {flows' : List FlowId} {x' : ScopeOccurrenceId} {entry' : ScopeOccurrence}
    (whole : Whole ctx s) (frame' : Frame ctx o' header' payload' type' writes' flows') (a : Listened ctx v x entry o s) (b : Listened ctx w x' entry' o' s) (pair : Pair v w o o') (apart : Apart' (heardEffect ctx o writes s) (heardEffect ctx o' writes' s))
    (draftless : ∀ r, tally ctx v x entry s = .ok r → r.draft = {}) (draftless' : ∀ r, tally ctx w x' entry' s = .ok r → r.draft = {}) {one two : List Job} {z y m : State}
    (ran : tally ctx v x entry s = .ok t) (left : Alongside ctx w x' entry' o' writes' one t) (follows : K5bExchange.Path (works ctx) t (one.map Job.act) z)
    (ran' : tally ctx w x' entry' z = .ok y) (follows' : K5bExchange.Path (works ctx) y (two.map Job.act) m)
    (right : ∀ u, tally ctx w x' entry' s = .ok u → Alongside ctx v x entry o writes two u) (waiting : ∀ r, tally ctx w x' entry' t = .ok r → Waiting ctx one two r) :
    ∃ u p q, tally ctx w x' entry' s = .ok u ∧ K5bExchange.Path (works ctx) u (two.map Job.act) p ∧ tally ctx v x entry p = .ok q ∧ K5bExchange.Path (works ctx) q (one.map Job.act) m := by
  obtain ⟨r, passed, first⟩ := heard_before wired asked frame' left follows ran'
  obtain ⟨u, two', one'⟩ := heard_meet wired asked whole frame frame' a b pair apart draftless draftless' ran passed
  obtain ⟨n, second, first⟩ := stretches_meet wired asked (waiting r passed) first follows'
  obtain ⟨p, second, last⟩ := heard_behind wired asked frame (right u two') one' second
  exact ⟨u, p, n, two', second, last, first⟩
end

end K5bClosers

#print axioms K5bClosers.Perch.born
#print axioms K5bClosers.heard_stretch_meet
#print axioms K5bClosers.heard_fires_meet
#print axioms K5bClosers.heard_stretches_meet
