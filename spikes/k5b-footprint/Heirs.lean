module

public import Batch
public import Needs
import all Batch
import all Needs
import all Survive
import all Kinds
import all Tells
import all Batches
import all Grid
import all Strangers
import all Passes
import all Begun
import all Settles
import all Removes
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Stays
import all Mixed
import all Lineage
import all Counts
import all Exchange
import all Wipes
import Stands
import all Breaks
import all Disarms
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.Laws.State
import all Kernel.Laws.Step

/-! # Spike (K5b, second trial): the units a firing queues

A stretch does not wait whole at its first state: a boundary's firing queues the host's cancellation and the boundary's own completion. `Heir`
says what must be known of the host and of the boundary's reservation while the firing waits, `Heir.born` that both units are known once it ran,
and `Heir.survives` that any other unit that lies apart leaves it so. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bStages K5bPlain K5bWaking K5bWipes K5bBreaks K5bFires K5bDisarms K5bInterrupts K5bFired K5bCarried K5bCancels
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open K5bMixed (Mixed MixedStep)
open K5bPasses (Passer PassStart passes passUnit)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey}

/-- What waits behind a firing: the host's cancellation and the boundary's own completion, by what the state holds of the host and of the
reservation. -/
structure Heir (ctx : Ctx) (item : OpenItem) (host : OccurrenceId) (k : Kind) (o b : Occurrence) (flows : List FlowId) (type_ : String) (s : State) : Prop where
  record : s.occurrenceMap[host]? = some o
  keyed : o.id = host
  /-- The cancellation, by whether the host owns a scope occurrence. -/
  cancels : (∃ x, k = .cancel host x o ∧ (s.ownedBy host).map (·.id) = [x]) ∨ k = .bare host o ∧ (s.ownedBy host).map (·.id) = []
  unheld : s.slots.heldMap[host]? = none
  reserved : s.occurrenceMap[b.id]? = some b
  named : b.id = item.id.occurrence
  passer : Passer ctx b type_
  leads : ∃ owner boundary, ctx.program.boundary? item.element = some (owner, boundary) ∧ boundary.outgoing = flows

theorem Heir.own {item : OpenItem} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String} (heir : Heir ctx item host k o b flows type_ s) :
    k.own = ⟨host.scope, some host, true⟩ ∧ ∀ item fired host, k ≠ .fire item fired host := by
  rcases heir.cancels with ⟨_, rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨rfl, fun _ _ _ same => Kind.noConfusion same⟩
  · exact ⟨rfl, fun _ _ _ same => Kind.noConfusion same⟩

/-! ## The keys -/

/-- A unit that has not run has no child, run or queued. -/
theorem childless (mixed : Mixed ctx s) (unseeded : v ≠ .ofRoot .seed) (unrun : s.transitions.contains v = false) (i : Nat) :
    s.transitions.contains (v.signalUnit i) = false ∧ s.queuedTokens[v.signalUnit i]? = none ∧ s.queuedSignals[v.signalUnit i]? = none := by
  have none_ : ¬ K5bDue.Hung s (v.signalUnit i) := fun hung => (hung v _ rfl).elim (fun ran => by rw [unrun] at ran; cases ran) unseeded
  refine ⟨Bool.eq_false_iff.mpr fun ran => none_ (mixed.rooted.ran _ (.inl ran)), ?_, ?_⟩
  · cases found : s.queuedTokens[v.signalUnit i]? with
    | none => rfl
    | some _ => exact (none_ (mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))).elim
  · cases found : s.queuedSignals[v.signalUnit i]? with
    | none => rfl
    | some _ => exact (none_ (mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))).elim

/-- What a unit journals is itself. -/
theorem journals_own (asked : K5bDue.Asked ctx.program) (mixed : Mixed ctx s) {next : Signal} (queued : s.queuedSignals[v]? = some next) (ran : act ctx v next s = .ok t) {key : UnitKey} (other : key ≠ v)
    (unseeded : key ≠ .ofRoot .seed) (unrun : s.transitions.contains key = false) : t.transitions.contains key = false := by
  obtain ⟨raw, step, rfl⟩ := act_steps queued ran
  obtain ⟨ran, -⟩ := K5bMixed.ran_mixed asked mixed (.fired step)
  exact Bool.eq_false_iff.mpr fun found => ((ran.journal key).mp (.inl found)).elim (fun old => old.elim (fun old => by rw [unrun] at old; cases old) unseeded) other

/-! ## What the withdrawal leaves of the host and of the reservation -/

theorem inside_fewer : ∀ (scopes : List ScopeOccurrence) (u : State) {key : ItemKey} {other : OpenItem},
    (scopes.foldl (fun t entry => t.withdrawInside entry.id) u).openItems[key]? = some other → u.openItems[key]? = some other
  | [], _, _, _, found => found
  | first :: rest, u, key, other, found => by
    have inner := inside_fewer rest _ found
    dsimp only at inner
    rw [withdrawInside_eq] at inner
    simp only [Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff] at inner
    exact inner.1

/-- **After the withdrawal nothing waits for the host or hangs on it, both records stand, and the boundary's reservation is bare.** -/
theorem withdrawn_leaves {item : OpenItem} {host : OccurrenceId} {u : State} (formed : WellFormed ctx.program u) (runless : u.slots.compensation.runMap = ∅) (stands : u.openItems[item.id]? = some item)
    (seized : Seized ctx u host) (hangs : item.attachedTo = some host) :
    (∀ (key : ItemKey) other, (interrupted item host u).openItems[key]? = some other → key.occurrence ≠ host ∧ other.attachedTo ≠ some host ∧ key ≠ item.id) ∧
      (interrupted item host u).occurrenceMap[host]? = u.occurrenceMap[host]? ∧ (interrupted item host u).occurrenceMap[item.id.occurrence]? = u.occurrenceMap[item.id.occurrence]? := by
  have formedC : WellFormed ctx.program (u.closeItem item.id) := (closeItem_fired formed (mem_itemList.mpr ⟨_, stands⟩)).1
  have closedItems : ∀ {key : ItemKey} {other}, (u.closeItem item.id).openItems[key]? = some other → u.openItems[key]? = some other ∧ key ≠ item.id := fun {key other} found => by
    simp only [State.closeItem, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i other; exact ⟨found, fun same => other (by rw [same]; exact Std.ReflCmp.compare_self)⟩
  have step := interrupted_step (ctx := ctx) (a := cancelArea host (u.closeItem item.id)) (host := host) ⟨rfl, fun _ same => same, fun _ inside => inside, rfl⟩ (alike_self formedC (by exact runless)) (.refl (u.closeItem item.id))
  have kept : ∀ {id : OccurrenceId}, (∀ other, Hung host (u.closeItem item.id) other → other.id.occurrence ≠ id) → (interrupted item host u).occurrenceMap[id]? = u.occurrenceMap[id]? := fun {id} none_ => by
    obtain ⟨_, _, agree⟩ := step.runs.located (u.closeItem item.id) (alike_self formedC (by exact runless)) (fun c _ => .refl c _) _ () rfl
    have := ((agree (.record id)).2 fun written => by
      generalize at_ : Cell.record id = c at written
      cases written with
      | hosted same written => cases same; cases written with
        | record hung => cases at_; exact none_ _ hung rfl
        | _ => cases at_
      | held _ written => cases written <;> cases at_
      | _ => cases at_).1
    simp only [Cell.Agree] at this
    exact this
  refine ⟨fun key other found => ?_, kept fun other hung same => ?_, kept fun other hung same => ?_⟩
  · have found' : ((u.closeItem item.id).withdrawOccurrence host).openItems[key]? = some other := by
      have := withdrawHeldOf_induction (fun t => t.openItems = ((u.closeItem item.id).withdrawOccurrence host).openItems) (fun t scope same => by rw [withdrawHeld_def, dropHeld_eq]; exact same) ((u.closeItem item.id).withdrawOccurrence host) host rfl
      unfold interrupted at found; rw [this] at found; exact found
    have hung := (Laws.Subscriptions.withdrawOccurrence_items formedC.rangeKeyed formedC.attached host other (mem_itemList.mpr ⟨key, found'⟩)).2
    rw [withdrawOccurrence_def] at found'
    have closed := inside_fewer _ _ found'
    have own := mem_itemList.mp (disarm_items _ _ (mem_itemList.mpr ⟨key, closed⟩))
    have named := (disarm_wellFormed (closeOwnItems_wellFormed formedC host) host).distinct.items _ _ closed
    have apart := (closeOwnItems_facts (u.closeItem item.id) host formedC.distinct.items).2.2.2 other (mem_itemList.mpr own)
    have inC := (closeOwnItems_facts (u.closeItem item.id) host formedC.distinct.items).2.2.1 other (mem_itemList.mpr own)
    obtain ⟨key', there⟩ := mem_itemList.mp inC
    have named' := formedC.distinct.items _ _ there
    exact ⟨named ▸ apart, hung, by rw [← named, named']; exact (closedItems there).2⟩
  · have := (seized.waits other (closedItems hung.1).1 same).2.2; rw [hung.2] at this; cases this
  · have before : Hung host u other := ⟨(closedItems hung.1).1, hung.2⟩
    have alone : ∀ (key : ItemKey) one, u.openItems[key]? = some one → key.occurrence = item.id.occurrence → key = item.id :=
      (seized.hung item ⟨stands, hangs⟩).elim (·.1.alone) (·.alone)
    exact (closedItems hung.1).2 (alone _ _ before.1 same)

/-! ## The two units are born known -/

/-- Its two signals, under its first two keys. -/
theorem ended_two {next a b : Signal} (batch : s.batchSignals = [a, b]) :
    (K5bSignalled.ended v next s).queuedSignals = (s.queuedSignals.insert (v.signalUnit 0) a).insert (v.signalUnit 1) b := by
  simp [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq, batch, batchKey, signalPlace]

theorem child_unseeded (i : Nat) : v.signalUnit i ≠ .ofRoot .seed := fun same => by
  have := congrArg (·.path) same
  simp [UnitKey.ofRoot] at this

/-- What a fired boundary leaves its two heirs. -/
structure Bequest (ctx : Ctx) (v : UnitKey) (item : OpenItem) (host : OccurrenceId) (o b : Occurrence) (flows : List FlowId) (s t : State) : Prop where
  rest : Rested ctx.program t
  runless : t.slots.compensation.runMap = ∅
  journal : ∀ i, t.transitions.contains (v.signalUnit i) = false
  untokened : ∀ i, t.queuedTokens[v.signalUnit i]? = none
  first : t.queuedSignals[v.signalUnit 0]? = some (.cancel host)
  second : t.queuedSignals[v.signalUnit 1]? = some (passes b flows)
  fewer : K5bWipes.Fewer s t
  record : t.occurrenceMap[host]? = some o
  reserved : t.occurrenceMap[b.id]? = some b
  bare : ∀ (key : ItemKey) other, t.openItems[key]? = some other → key.occurrence ≠ host ∧ other.attachedTo ≠ some host ∧ key ≠ item.id
  lies : b.scope = host.scope
  alone : ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id
  unhung : ∀ (key : ItemKey) other, s.openItems[key]? = some other → other.attachedTo ≠ some item.id.occurrence
  unowning : ∀ (y : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[y]? = some entry → entry.occurrence ≠ some item.id.occurrence
  unlooped : t.slots.multiInstanceMap[b.id]? = none
  stands : host.scope ∈ t.scopeMap

theorem Heir.bequest (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String}
    (known : (Kind.fire item fired host).Known ctx v s) (heir : Heir ctx item host k o b flows type_ s) (ran : (Kind.fire item fired host).next.run ctx v s = .ok t) :
    Bequest ctx v item host o b flows s t := by
  have rest := known.rested wired asked whole ran
  have unrun := known.site.unrun
  obtain ⟨firing, ready⟩ := known
  have start := ready.start
  have seized := ready.seized
  obtain ⟨-, -, runless, bodies, tokens⟩ := fire_leaves wired firing start ran
  have journal : ∀ i, t.transitions.contains (v.signalUnit i) = false := fun i =>
    journals_own asked whole.mixed start.site.queued ran (K5bStands.signalUnit_ne v i) (child_unseeded i) (childless whole.mixed firing.unseeded unrun i).1
  have untokened : ∀ i, t.queuedTokens[v.signalUnit i]? = none := fun i => tokens ▸ (childless whole.mixed firing.unseeded unrun i).2.1
  obtain ⟨owner, boundary, found, interrupts⟩ := firing.found
  obtain ⟨_, _, found', leads⟩ := heir.leads
  rw [found] at found'; cases found'
  have works := fire_works (v := v) wired firing.queued firing.site firing.hangs found interrupts firing.evented (taken v s)
  obtain ⟨made, dispatched, batched, rfl⟩ := act_ended wired firing.unseeded works start.site start.body ran
  obtain rfl := fire_left wired firing.queued firing.site firing.hangs found interrupts firing.evented start.body dispatched
  have formed := start.site.rest.formed
  have formedT := rest.formed
  obtain ⟨bare, hostSame, bearSame⟩ := withdrawn_leaves (taken_formed start.site) start.alike.runless start.stands (seized_taken seized) firing.hangs
  have queued := ended_two (v := v) (next := .fire item.id fired) batched.signals
  obtain ⟨scopes, owners, -, items, records, slots, -⟩ := ended_same (v := v) (next := .fire item.id fired) (s := left item host boundary (taken v s))
  have steady : (left item host boundary (taken v s)).openItems = (interrupted item host (taken v s)).openItems ∧ (left item host boundary (taken v s)).occurrenceMap = (interrupted item host (taken v s)).occurrenceMap ∧
      (left item host boundary (taken v s)).slots = (interrupted item host (taken v s)).slots := by simp only [left, signal_eq, and_self]
  have fewer := (fire_leaves wired firing start ran).1
  generalize K5bSignalled.ended v (.fire item.id fired) (left item host boundary (taken v s)) = t at *
  generalize left item host boundary (taken v s) = u at *
  have record : t.occurrenceMap[host]? = some o := by rw [records, steady.2.1, hostSame]; exact heir.record
  have reserved : t.occurrenceMap[b.id]? = some b := by rw [records, steady.2.1, heir.named, bearSame, ← heir.named]; exact heir.reserved
  have bareT : ∀ (key : ItemKey) other, t.openItems[key]? = some other → key.occurrence ≠ host ∧ other.attachedTo ≠ some host ∧ key ≠ item.id := fun key other found => by
    rw [items, steady.1] at found; exact bare key other found
  have hung : Hung host s item := ⟨start.stands, firing.hangs⟩
  have lies : b.scope = host.scope := hung_scope formed hung (by rw [← heir.named]; exact heir.reserved)
  have facts : (∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id) ∧
      (∀ (key : ItemKey) other, s.openItems[key]? = some other → other.attachedTo ≠ some item.id.occurrence) ∧ ∀ (y : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[y]? = some entry → entry.occurrence ≠ some item.id.occurrence := by
    rcases seized.hung item hung with ⟨fires, -⟩ | rides
    · exact ⟨fires.alone, fun key other found on => (nomatch firing.hangs.symm.trans (fires.bare key other found on).1), fires.unowning⟩
    · exact ⟨rides.alone, rides.bare, rides.unowning⟩
  have unlooped : t.slots.multiInstanceMap[b.id]? = none := by rw [bodies, heir.named]; exact start.unlooped
  have stands : host.scope ∈ t.scopeMap := by rw [fewer.scopes]; exact seized.stands
  refine ⟨rest, runless, journal, untokened, ?_, ?_, fewer, record, reserved, bareT, lies, facts.1, facts.2.1, facts.2.2, unlooped, stands⟩
  · rw [queued, Std.ExtTreeMap.getElem?_insert, ite_eq_right (by simp [Std.LawfulEqCmp.compare_eq_iff_eq])]
    exact Std.ExtTreeMap.getElem?_insert_self
  · rw [queued, Std.ExtTreeMap.getElem?_insert_self, ← heir.named, leads]

theorem Heir.first_born {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String} (known : (Kind.fire item fired host).Known ctx v s) (heir : Heir ctx item host k o b flows type_ s)
    (left : Bequest ctx v item host o b flows s t) : k.Known ctx (v.signalUnit 0) t := by
  obtain ⟨rest, runless, journal, untokened, first, second, fewer, record, reserved, bareT, lies, alone, unhung, unowning, unlooped, stands⟩ := left
  have formed := known.site.rest.formed
  have formedT := rest.formed
  have site : Site ctx (v.signalUnit 0) (.cancel host) t := ⟨rest, first, journal 0⟩
  have owned := fun {l : List ScopeOccurrenceId} (at_ : (s.ownedBy host).map (·.id) = l) => (show (t.ownedBy host).map (·.id) = l by
    rw [owned_ids formedT, fewer.owners, ← owned_ids formed]; exact at_)
  have seizedT : Seized ctx t host :=
    ⟨⟨o, record⟩, stands, fun other hung => ((bareT _ _ hung.1).2.1 hung.2).elim, fun other found at_ => ((bareT _ _ found).1 at_).elim⟩
  have unheld : t.slots.heldMap[host]? = none := by
    cases held : t.slots.heldMap[host]? with
    | none => rfl
    | some e => have := fewer.held _ _ held; rw [heir.unheld] at this; cases this
  rcases heir.cancels with ⟨x, rfl, one⟩ | ⟨rfl, none_⟩
  · refine ⟨child_unseeded 0, site, ⟨⟨alike_self formedT runless, record, owned one, .refl _ _⟩, heir.keyed, seizedT, fun y inside entry at_ => ?_⟩, unheld, untokened 0⟩
    rw [fewer.owners] at inside; rw [fewer.scopes] at at_; exact known.2.interior y inside entry at_
  · exact ⟨child_unseeded 0, site, ⟨⟨alike_self formedT runless, record, owned none_⟩, heir.keyed, seizedT⟩, unheld, untokened 0⟩

theorem Heir.second_born {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String} (known : (Kind.fire item fired host).Known ctx v s) (heir : Heir ctx item host k o b flows type_ s)
    (left : Bequest ctx v item host o b flows s t) (wholeT : Whole ctx t) : (Kind.pass b flows type_).Known ctx (v.signalUnit 1) t := by
  obtain ⟨rest, runless, journal, untokened, first, second, fewer, record, reserved, bareT, lies, alone, unhung, unowning, unlooped, stands⟩ := left
  have formed := known.site.rest.formed
  have formedT := rest.formed
  refine ⟨child_unseeded 1, heir.passer, ⟨⟨rest, ?_, journal 1⟩, reserved, fun other inside => ?_, ?_, unlooped⟩, lies ▸ stands, ?_, untokened 1⟩
  · exact second
  · obtain ⟨key, found⟩ := mem_itemList.mp inside
    have named := formedT.distinct.items _ _ found
    have before := fewer.items _ _ found
    rw [heir.named]
    exact ⟨fun at_ => (bareT _ _ found).2.2 (alone _ _ before (named ▸ at_)), unhung _ _ before⟩
  · rw [fewer.owners, heir.named]
    refine Std.ExtTreeMap.ext_getElem? fun y => ?_
    cases at_ : (s.owners.getD item.id.occurrence ∅)[y]? with
    | none => simp
    | some _ =>
      have owned := (formed.owners.members _ _).mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [at_]; rfl))
      unfold ownerIn at owned
      obtain ⟨entry, found, owns⟩ := Option.bind_eq_some_iff.mp owned
      exact (unowning _ _ found owns).elim
  · cases held : t.slots.heldMap[b.id]? with
    | none => rfl
    | some e =>
      have := wholeT.mixed.beside.held.2 ⟨b.id, e.scope⟩ (mem_heldList.mpr (by dsimp only; rw [held]; rfl)) b (mem_occurrenceList.mpr ⟨_, reserved⟩) rfl
      rw [heir.passer.reserved] at this; cases this

theorem Heir.born (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String}
    (known : (Kind.fire item fired host).Known ctx v s) (heir : Heir ctx item host k o b flows type_ s) (ran : (Kind.fire item fired host).next.run ctx v s = .ok t) :
    k.Known ctx (v.signalUnit 0) t ∧ (Kind.pass b flows type_).Known ctx (v.signalUnit 1) t := by
  have left := heir.bequest wired asked whole known ran
  exact ⟨heir.first_born known left, heir.second_born known left (whole.next wired asked known ran)⟩

/-! ## They stay owed beside any other unit -/

theorem Heir.survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String}
    {j : Kind} (a : (Kind.fire item fired host).Known ctx v s) (c : j.Known ctx w s) (sep : Sep s (Kind.fire item fired host).own j.own) (unrelated : Unrelated v w) (ran : j.next.run ctx w s = .ok t)
    (heir : Heir ctx item host k o b flows type_ s) : Heir ctx item host k o b flows type_ t := by
  have rest := c.site.rest
  have formed := rest.formed
  have formed' := (whole.next wired asked c ran).mixed.placed.1
  have adds := c.adds wired ran
  have apart := (tells_apart formed (Kind.idle_of rest) whole.called (a.tells wired) (c.tells wired) sep unrelated a.seat c.seat).2
  have same : ∀ {c}, ((Kind.fire item fired host).wide ctx v s).reads c → c ≠ .running → c.Agree s t := fun reads own => c.still wired ran fun written => apart _ written own reads
  have start := a.2.start
  have hung : Hung host (taken v s) item := ⟨start.stands, a.1.hangs⟩
  refine { heir with record := ?_, cancels := ?_, unheld := ?_, reserved := ?_ }
  · have := same (c := .record host) (.inr (.inr (.inr ⟨_, _, _, rfl, rfl⟩))) nofun; simp only [Cell.Agree] at this; exact this.trans heir.record
  · have := same (c := .owners host) (.inl (.inr (.asks rfl))) nofun; simp only [Cell.Agree] at this
    have kept : (t.ownedBy host).map (·.id) = (s.ownedBy host).map (·.id) := by
      rw [owned_ids formed, owned_ids formed', Std.ExtTreeMap.getD_eq_getD_getElem?, this, ← Std.ExtTreeMap.getD_eq_getD_getElem?]
    rw [kept]; exact heir.cancels
  · cases found : t.slots.heldMap[host]? with
    | none => rfl
    | some e =>
      rcases adds.held host e found with ⟨_, no⟩ | ⟨_, new⟩
      · rw [heir.unheld] at no; cases no
      · exact new.elim (fun no => by rw [heir.record] at no; cases no) fun no => absurd no (sep.acts host rfl)
  · have := same (c := .record item.id.occurrence) (.inl (.inr (.own (.hosted rfl (.record hung)) fun no => no))) nofun; simp only [Cell.Agree] at this
    rw [heir.named, this, ← heir.named]; exact heir.reserved

end K5bGeneral
