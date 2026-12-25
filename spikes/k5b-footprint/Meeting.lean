module

public import Paths
public import Closes
import all Paths
import all Closes
import all Tended
import all Queued
import all Lanes
import all Allots
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
import all Signalled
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
import all Accounts
import all Fork
import all Alone
import all Twins
import all Ties
import all Exchange
import all Growing
import all Due
import all Heirs
import all Tells
import all Bared
import all Arrived
import all Begun
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Step.Order
import all Kernel.Step.Offer

/-!
# The square of two idle checks

Where two idle Sub-Processes are due, the closure relation's two units change places: what `square_of_units` asks for that pair. The premise that the
two write apart is the lineage's; nothing about the pair is assumed.
-/

public section

namespace K5bLanes

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open Kernel.Proofs.Concurrency.Paired (Item Lineage)
open K5bGeneral K5bDue K5bExchange K5bTies K5bClosers
open K5bTallied (tally Less)
open K5bAccuracy (Wired)

local instance waitsMeeting : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {R : ElementId → Prop} {s t : State} {v w : UnitKey} {x x' : ScopeOccurrenceId} {entry entry' : ScopeOccurrence} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String}
  {writes writes' : List (String × Value)} {flows flows' : List FlowId}

theorem closed_silent {ref : OccurrenceKey} {m : State} (none_ : ((m.withoutRecord o.id).leaveScope ctx.positionLe x).batchSignals = []) :
    (closed ctx v x entry o flows ref m).queuedSignals = m.queuedSignals ∧ (closed ctx v x entry o flows ref m).status = m.status := by
  have same : ((m.withoutRecord o.id).leaveScope ctx.positionLe x).queuedSignals = m.queuedSignals ∧ ((m.withoutRecord o.id).leaveScope ctx.positionLe x).status = m.status := by
    rw [leave_erased]
    obtain ⟨_, made⟩ := clearInside_eq (le := ctx.positionLe) (m.withoutRecord o.id) x []
    rw [made, withoutRecord_eq]; exact ⟨rfl, rfl⟩
  unfold closed finishes
  generalize (m.withoutRecord o.id).leaveScope ctx.positionLe x = q at *
  rw [← same.1, ← same.2]
  simp [K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, recordEnd_eq, emit_eq, none_]

/-- The unit queues no signal. -/
theorem closer_silent (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (ran : tally ctx v x entry s = .ok t) : t.queuedSignals = s.queuedSignals ∧ t.status = s.status := by
  obtain ⟨m, made, rfl⟩ := closer_leaves wired model closes ran
  have dry : Dry v x o s m := Wet.dry (ctx := ctx) (entry := entry) (writes := writes) (ref := key s o) ⟨s, ⟨closes, rfl⟩, made⟩
  have silent := closed_silent (ctx := ctx) (v := v) (x := x) (entry := entry) (o := o) (flows := flows) (ref := key s o) (m := m) (dry.quieted ctx.positionLe).signals
  obtain ⟨_, _, _, shape⟩ := (wrote_penned made).same
  exact ⟨silent.1.trans (by rw [shape]), silent.2.trans (by rw [shape])⟩

/-- **The other idle check is still due.** -/
theorem idle_stays (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (pends : Pends ctx v x entry o s) (other : Pends ctx w x' entry' o' s) (pair : Pair v w o o') (formed : WellFormed ctx.program t)
    (idle : ∃ e ∈ idleChecks s, e.id = x') (ran : tally ctx v x entry s = .ok t) : entry' ∈ idleChecks t := by
  have left := closer_left wired model pends.closes ran
  have after := pends.survives wired model other pair formed ran
  obtain ⟨r, less, scopes, records, items, slots, queue⟩ := left.less
  have run := left.running
  have runS := pends.closes.rest.running
  simp only [runningOf, Prod.mk.injEq] at run runS
  obtain ⟨e, found, below, free⟩ := (K5bTwins.idle_iff pends.closes.rest.formed runS.2.2.1).mp idle
  cases found.symm.trans other.found
  have busy : ∀ c, ¬ K5bTwins.Busies t x' c := fun c busy => by
    cases busy with
    | token there same =>
      rcases queue _ _ there with old | new
      · exact free _ (.token (less.tokens _ _ old) same)
      · refine other.closes.beside pends.closes ?_
        rw [← new, same]; exact List.suffix_refl _
    | item there waits same =>
      obtain ⟨_, was⟩ := items _ _ there
      exact free _ (.item (less.items _ _ was) waits same)
    | record there begun same => exact free _ (.record (less.records _ _ (records ▸ there)) begun same)
    | scope there same => exact free _ (.scope (less.scopes _ _ (scopes ▸ there)) same)
    | parked there same => exact free _ (.parked (less.parked _ _ (slots ▸ there)) same)
    | held there same => exact free _ (.held (less.held _ _ (slots ▸ there)) same)
  obtain ⟨e, inside, named⟩ := (K5bTwins.idle_iff formed run.2.2.1).mpr ⟨entry', after.found, below, busy⟩
  obtain ⟨_, there, _⟩ := (K5bTwins.idle_iff formed run.2.2.1).mp ⟨e, inside, named⟩
  have : e = entry' := by
    rw [Laws.Step.idleChecks_eq] at inside
    obtain ⟨k, stands⟩ := mem_scopeList.mp (by have := (List.mem_filter.mp inside).1; rwa [scopes_eq] at this)
    have := formed.distinct.scopesKeyed _ _ stands
    subst this
    rw [named, after.found] at stands; cases stands; rfl
  exact this ▸ inside

/-- The idle unit of the closure relation is the completion. -/
theorem idle_run (unit : UnitKey.idleUnit? entry.id = some v) : ranUnit Registry.hooks ctx (.idle entry) s = some t ↔ tally ctx v entry.id entry s = .ok t := by
  unfold ranUnit runEnabled tally
  simp only [unit]
  cases microStep Registry.hooks ctx v (.idle entry.id) entry.element entry.id (completeIdleScope Registry.hooks ctx entry) s <;> simp [Except.toOption, Except.map, bind, Except.bind, pure, Except.pure]

/-- A due idle check waits with no signal queued. -/
theorem idle_quiet (due : Due s (.idle entry)) : ∀ k : UnitKey, s.queuedSignals[k]? = none := fun k => by
  cases found : s.queuedSignals[k]? with
  | none => rfl
  | some sig => obtain ⟨_, _, same, _⟩ := (K5bTwins.due_signal found).mp due; cases same

theorem entry_at (flat : Flat ctx R s) {e : ScopeOccurrence} (inside : e ∈ idleChecks s) : s.scopeMap[e.id]? = some e := by
  rw [Laws.Step.idleChecks_eq] at inside
  obtain ⟨k, stands⟩ := mem_scopeList.mp (by have := (List.mem_filter.mp inside).1; rwa [scopes_eq] at this)
  have := flat.rest.formed.distinct.scopesKeyed _ _ stands
  subst this; exact stands

/-- **Two due idle checks change places.** -/
theorem idles_square (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (modelled : Modelled ctx R) {c : Config} (flat : Flat ctx R c.state) {g : Lineage ctx.program} (lined : Lined ctx.program R c.state g) (running : c.state.status = .running)
    (due : Due c.state (.idle entry)) (due' : Due c.state (.idle entry')) (other : entry ≠ entry') : SquareAt (closure Registry.hooks ctx) Eq c (.unit (.idle entry)) (.unit (.idle entry')) := by
  have quiet := idle_quiet due
  have mem : ∀ {e : ScopeOccurrence}, Due c.state (.idle e) → e ∈ idleChecks c.state := fun due => by
    rcases (K5bTwins.due_rest quiet).mp due with ⟨_, _, no, _⟩ | ⟨_, inside, same⟩
    · cases no
    · cases same; exact inside
  have inside := mem due
  have inside' := mem due'
  have entryAt := fun {e : ScopeOccurrence} (inside : e ∈ idleChecks c.state) => entry_at flat inside
  have ids : entry.id ≠ entry'.id := fun same => other (Option.some.inj ((entryAt inside).symm.trans (same ▸ entryAt inside')))
  have live : ∀ {e : ScopeOccurrence}, e ∈ idleChecks c.state → K5bLanes.Live c.state (.idle e.id) := fun inside => ⟨⟨_, inside, rfl⟩, fun key _ queued => by rw [quiet key] at queued; cases queued⟩
  obtain ⟨v, w, e, e', o, o', _, _, _, _, _, _, writes, writes', _, _, model, model', pends, pends', bare, bare', pair, apart⟩ := idles_apart wired asked modelled flat lined (live inside) (live inside') ids
  obtain rfl := Option.some.inj ((entryAt inside).symm.trans pends.found)
  obtain rfl := Option.some.inj ((entryAt inside').symm.trans pends'.found)
  have whole := flat.whole
  have stands := fun {t : State} (ran : tally ctx v entry.id entry c.state = .ok t) =>
    have formed := (closer_whole wired asked whole pends bare (closer_left wired model pends.closes ran).bound ran).mixed.placed.1
    have silent := closer_silent wired model pends.closes ran
    show (closure Registry.hooks ctx).offered ⟨[], false, t⟩ (.unit (.idle entry')) from
      ⟨rfl, silent.2.trans running, rfl, (K5bTwins.due_rest fun k => by rw [silent.1]; exact quiet k).mpr (.inr ⟨_, idle_stays wired model pends pends' pair formed ⟨_, inside', rfl⟩ ran, rfl⟩)⟩
  have stands' := fun {t : State} (ran : tally ctx w entry'.id entry' c.state = .ok t) =>
    have formed := (closer_whole wired asked whole pends' bare' (closer_left wired model' pends'.closes ran).bound ran).mixed.placed.1
    have silent := closer_silent wired model' pends'.closes ran
    show (closure Registry.hooks ctx).offered ⟨[], false, t⟩ (.unit (.idle entry)) from
      ⟨rfl, silent.2.trans running, rfl, (K5bTwins.due_rest fun k => by rw [silent.1]; exact quiet k).mpr (.inr ⟨_, idle_stays wired model' pends' pends pair.symm formed ⟨_, inside, rfl⟩ ran, rfl⟩)⟩
  refine fun {_} => SquareAt.ofUnits (fun {m} made => ?_) fun {m n} made made' => ?_
  · obtain ⟨t, ran, rfl⟩ := K5bTwins.unit_run.mp made
    exact stands ((idle_run pends.unit).mp ran)
  · obtain ⟨t, ran, rfl⟩ := K5bTwins.unit_run.mp made
    obtain ⟨y, ran', rfl⟩ := K5bTwins.unit_run.mp made'
    obtain ⟨u, one, two⟩ := closers_meet wired asked whole model model' pends pends' pair bare bare' apart ((idle_run pends.unit).mp ran) ((idle_run pends'.unit).mp ran')
    exact ⟨_, K5bTwins.unit_run.mpr ⟨u, (idle_run pends'.unit).mpr one, rfl⟩, stands' one, _, K5bTwins.unit_run.mpr ⟨y, (idle_run pends.unit).mpr two, rfl⟩, rfl⟩

#print axioms idles_square

end K5bLanes
