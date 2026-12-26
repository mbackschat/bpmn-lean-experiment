module

public import Forced
public import Leaving
public import Fork
import all Accounts
import all Acting
import all Allots
import all Alone
import all Always
import all Arrived
import all Arriving
import all Bared
import all Batch
import all Begins
import all Begun
import all Born
import all Bounded
import all Breaks
import all Broods
import all Cancels
import all Casting
import all Casts
import all Caught
import all Closers
import all Closes
import all Counts
import all Crosses
import all Crossing
import all Due
import all Enters
import all EqualBegin
import all EqualBound
import all EqualCompact
import all EqualEffect
import all EqualHook
import all EqualLeave
import all EqualNames
import all EqualScan
import all EqualSettled
import all EqualTask
import all EqualWrite
import all Exchange
import all Exits
import all Family
import all Fired
import all Fires
import all Forced
import all Fork
import all Freely
import all Growing
import all Guarded
import all Heirs
import all Homing
import all Hosted
import all Hosts
import all Inner
import all Jobs
import all Joining
import all Kernel.Feature.Compensation
import all Kernel.Feature.Data
import all Kernel.Feature.Flow
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Work
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Hooks
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.ParkedOrder
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Jobs
import all Kernel.Step.Offer
import all Kernel.Step.Order
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Kinds
import all Lanes
import all Leads
import all Leaves
import all Leaving
import all Lineage
import all Lines
import all Meeting
import all Mingling
import all Mixed
import all Mixing
import all Moves
import all Neighbours
import all Opens
import all Own
import all Owned
import all Pair
import all Parking
import all Parks
import all Passages
import all Passers
import all Passes
import all Paths
import all Queued
import all Raised
import all Removes
import all Scoped
import all Settles
import all Shifting
import all Siblings
import all Signalled
import all Solo
import all Squares
import all Stages
import all Standing
import all Strands
import all Strangers
import all Stretch
import all Survive
import all Swaps
import all Tallied
import all Tells
import all Tended
import all Throughs
import all Thrown
import all Ties
import all Twins
import all Tying
import all Unit
import all Works
import all Writes

/-!
# Spike (K5b, sixteenth pilot): what a throw forces, where interrupting boundaries hear it

The local invariant of the stretch for one class of receivers: every firing with its host's cancellation and its boundary's completion, and the throw's own
completion. Nothing is said of a token but that the other one waits.
-/

@[expose] public section

namespace K5bCasting

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open K5bDue K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bPasses (passes)

local instance waitsDrained : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey}

/-! ## Any unit beside those that wait -/

section beside
variable {p : Own} {e' : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop}

/-- What a known unit is stays known beside any unit apart from it. -/
theorem known_beside (wired : Wired ctx) (whole : Whole ctx s) (a : Neighbour ctx v p e' F W run Holds s) {k : Kind} (b : k.Known ctx w s) (sep : Sep s p k.own) (unrelated : Unrelated v w) (ran : run s = .ok t) : k.Known ctx w t := by
  have rest := b.site.rest
  have cells := (tells_apart rest.formed (Kind.idle_of rest) whole.called a.tells (b.tells wired) sep unrelated a.seat b.seat).1
  exact (kind_lasts wired whole.bound b sep a.tells.waits (a.adds t ran) (a.rested ran).formed fun {c} reads own => a.still ran fun written => (cells c (a.writes c written) own).1 reads).1

/-- What a waiting firing owes it owes still. -/
theorem heir_beside (wired : Wired ctx) (whole : Whole ctx s) (a : Neighbour ctx v p e' F W run Holds s) {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String}
    (known : (Kind.fire item fired host).Known ctx w s) (heir : Heir ctx item host k o b flows type_ s) (sep : Sep s p (Kind.fire item fired host).own) (unrelated : Unrelated v w) (ran : run s = .ok t) : Heir ctx item host k o b flows type_ t := by
  have rest := known.site.rest
  have formed := rest.formed
  have formed' := (a.rested ran).formed
  have adds := a.adds t ran
  have apart := (tells_apart formed (Kind.idle_of rest) whole.called a.tells (known.tells wired) sep unrelated a.seat known.seat).1
  have same : ∀ {c}, ((Kind.fire item fired host).wide ctx w s).reads c → c ≠ .running → c.Agree s t := fun reads own => a.still ran fun written => (apart _ (a.writes _ written) own).1 reads
  have start := known.2.start
  have hung : K5bDisarms.Hung host (taken w s) item := ⟨start.stands, known.1.hangs⟩
  refine { heir with record := ?_, cancels := ?_, unheld := ?_, reserved := ?_ }
  · have := same (c := .record host) (.inr (.inr (.inr ⟨_, _, _, rfl, rfl⟩))) nofun; simp only [Cell.Agree] at this; exact this.trans heir.record
  · have := same (c := .owners host) (.inl (.inr (.asks rfl))) nofun; simp only [Cell.Agree] at this
    have kept : (t.ownedBy host).map (·.id) = (s.ownedBy host).map (·.id) := by
      rw [K5bWipes.owned_ids formed, K5bWipes.owned_ids formed', Std.ExtTreeMap.getD_eq_getD_getElem?, this, ← Std.ExtTreeMap.getD_eq_getD_getElem?]
    rw [kept]; exact heir.cancels
  · cases found : t.slots.heldMap[host]? with
    | none => rfl
    | some e =>
      rcases adds.held host e found with ⟨_, no⟩ | ⟨_, new⟩
      · rw [heir.unheld] at no; cases no
      · exact new.elim (fun no => by rw [heir.record] at no; cases no) fun no => absurd rfl (sep.acts host no)
  · have := same (c := .record item.id.occurrence) (.inl (.inr (.own (.hosted rfl (.record hung)) fun no => no))) nofun; simp only [Cell.Agree] at this
    rw [heir.named, this, ← heir.named]; exact heir.reserved

theorem sep_kept {a b : Own} (sep : Sep s a b) (one : ∀ {x}, a.region t x → a.region s x) (two : ∀ {x}, b.region t x → b.region s x) : Sep t a b :=
  ⟨sep.acts, fun x there => ⟨(sep.clear x (one there)).1, fun y other => (sep.clear x (one there)).2 y (two other)⟩, fun y there => ⟨(sep.clear' y (two there)).1, fun x other => (sep.clear' y (two there)).2 x (one other)⟩⟩

/-- A unit gives no occurrence another goes on with more to own. -/
theorem region_kept (whole : Whole ctx s) (a : Neighbour ctx v p e' F W run Holds s) (ran : run s = .ok t) {q : Own} (record : ∀ id, q.acts = some id → ∃ o, s.occurrenceMap[id]? = some o) (sep : Sep s p q) {x : ScopeOccurrenceId} (inside : q.region t x) : q.region s x := by
  obtain ⟨id, acts, inside⟩ := inside
  exact ⟨id, acts, (a.adds t ran).region_old whole.mixed.placed.1 (a.rested ran).formed (record id acts) (fun same => sep.acts id same acts) inside⟩

/-- **A row waits on beside any unit apart from all of it.** -/
theorem row_beside (wired : Wired ctx) (whole : Whole ctx s) (a : Neighbour ctx v p e' F W run Holds s) {jobs : List Job} (row : Row ctx s jobs) (apart : ∀ b ∈ jobs, Sep s p b.2.own ∧ Unrelated v b.1) (ran : run s = .ok t) : Row ctx t jobs := by
  have child : ∀ {b c : Job}, b ∈ jobs → Child ctx s b c → Child ctx t b c := fun {b c} inside child => by
    have known := row.parent inside child
    obtain ⟨key, kind⟩ := b
    obtain ⟨item, fired, host, k, o, bear, flows, type_, same, heir, which⟩ := child
    dsimp only at same; subst same
    exact ⟨item, fired, host, k, o, bear, flows, type_, rfl, heir_beside wired whole a known heir (apart _ inside).1 (apart _ inside).2 ran, which⟩
  refine ⟨fun b inside => (row.status b inside).imp (fun known => known_beside wired whole a known (apart b inside).1 (apart b inside).2 ran) fun ⟨c, there, owed⟩ => ⟨c, there, child there owed⟩,
    row.apart.imp_of_mem fun {b c} inB inC rel => rel.imp (fun lies => ⟨sep_kept lies.sep ?_ ?_, lies.unrelated⟩) (child inB)⟩
  · exact region_kept whole a ran (fun id acts => row.record inB acts) (apart b inB).1
  · exact region_kept whole a ran (fun id acts => row.record inC acts) (apart c inC).1
end beside

/-! ## The invariant -/

/-- The throw's own completion, waiting. -/
structure Leaver where
  key : UnitKey
  o : Occurrence
  flows : List FlowId
  type_ : String

structure Leaver.Stands (ctx : Ctx) (l : Leaver) (s : State) : Prop where
  goes : Goes ctx l.o l.type_ l.flows
  own : Settled_ l.o
  unoffered : ∀ s' : State, s'.issuing = l.key → offerFiring ctx s' = false
  unseeded : l.key ≠ .ofRoot .seed
  at_ : LeaveAt ctx l.key l.o l.flows s
  stands : l.o.scope ∈ s.scopeMap
  unheld : s.slots.heldMap[l.o.id]? = none

theorem Leaver.Stands.near {l : Leaver} (stands : l.Stands ctx s) (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) :
    Neighbour ctx l.key (leaveOwn l.o) (K5bQueues.idlingEffect l.o.id l.o.element) (K5bPasses.passUnit l.key l.o s) (leaveWide l.key l.o s) (act ctx l.key (passes l.o l.flows)) (LeaveAt ctx l.key l.o l.flows) s :=
  leave_neighbour wired asked whole stands.goes stands.own stands.unoffered stands.unseeded stands.at_ stands.stands stands.unheld

/-- It waits on beside any unit apart from it. -/
theorem Leaver.Stands.beside {l : Leaver} (stands : l.Stands ctx s) (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) {p : Own} {e' : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop}
    (a : Neighbour ctx v p e' F W run Holds s) (sep : Sep s p (leaveOwn l.o)) (unrelated : Unrelated v l.key) (rest : Rested ctx.program s) (ran : run s = .ok t) : l.Stands ctx t := by
  have near := stands.near wired asked whole
  have cells := (tells_apart rest.formed (Kind.idle_of rest) whole.called a.tells near.tells sep unrelated a.seat near.seat).1
  have same : ∀ c, (leaveWide l.key l.o s).reads c → c ≠ .running → c.Agree s t := fun c read own => a.still ran fun written => (cells c (a.writes c written) own).1 read
  have adds := a.adds t ran
  refine ⟨stands.goes, stands.own, stands.unoffered, stands.unseeded, (near.lasts p t sep a.tells.waits adds (a.whole t ran) same).1, ?_, ?_⟩
  · have := same (.scope l.o.scope) (.inr (.inr rfl)) nofun; simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (this ▸ Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands.stands)
  · cases found : t.slots.heldMap[l.o.id]? with
    | none => rfl
    | some e =>
      rcases adds.held _ e found with ⟨_, no⟩ | ⟨_, new⟩
      · rw [stands.unheld] at no; cases no
      · exact new.elim (fun no => by rw [stands.at_.1.record] at no; cases no) fun no => absurd rfl (sep.acts l.o.id no)

/-- What waits in the stretch. -/
inductive Drawn (ctx : Ctx) (s : State) (jobs : List Job) : Job → Prop where
  | fire {v item fired host k o b flows type_} : Heir ctx item host k o b flows type_ s → (v.signalUnit 0, k) ∈ jobs → (v.signalUnit 1, .pass b flows type_) ∈ jobs → Drawn ctx s jobs (v, .fire item fired host)
  | cancel {v id x o} : Drawn ctx s jobs (v, .cancel id x o)
  | bare {v id o} : Drawn ctx s jobs (v, .bare id o)
  | pass {v o flows type_} : Drawn ctx s jobs (v, .pass o flows type_)

/-- **All the signals that wait**, apart from the unit beside them. -/
structure Drain (ctx : Ctx) (y : Rival) (jobs : List Job) (l : Option Leaver) (s : State) : Prop where
  row : Row ctx s jobs
  drawn : ∀ job ∈ jobs, Drawn ctx s jobs job
  idle : y.own.acts = none
  beside : ∀ b ∈ jobs, Sep s b.2.own y.own ∧ Unrelated b.1 y.key
  signals : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → (∃ kind, (k, kind) ∈ jobs ∧ kind.next = .signal sig) ∨ ∃ r, l = some r ∧ k = r.key ∧ sig = passes r.o r.flows
  leaver : ∀ r, l = some r → r.Stands ctx s ∧ ∀ b ∈ jobs, Sep s (leaveOwn r.o) b.2.own ∧ Unrelated r.key b.1
  last : ∀ r, l = some r → Unrelated r.key y.key

variable {y : Rival} {jobs : List Job} {l : Option Leaver}

/-- The throw's own completion lies apart from it too. -/
theorem Drain.apart_last (drain : Drain ctx y jobs l s) {r : Leaver} (is : l = some r) : Sep s (leaveOwn r.o) y.own ∧ Unrelated r.key y.key := by
  have stands := (drain.leaver r is).1
  refine ⟨⟨fun _ _ no => (by rw [drain.idle] at no; cases no), fun x ⟨_, acts, inside⟩ => ?_, fun x inside => (regionless drain.idle x inside).elim⟩, drain.last r is⟩
  cases acts; rw [stands.at_.1.unowning] at inside; simp at inside

theorem Drain.known (drain : Drain ctx y jobs l s) (whole : Whole ctx s) {k : UnitKey} {kind : Kind} {sig : Signal} (inside : (k, kind) ∈ jobs) (work : kind.next = .signal sig) (queued : s.queuedSignals[k]? = some sig) : kind.Known ctx k s :=
  (drain.row.status _ inside).resolve_right fun ⟨a, there, child⟩ => by
    have none_ := (owed_absent whole.mixed (Row.parent drain.row there child) child).1
    rw [queued] at none_; cases none_

/-- The signals after one of the row's units: those before it but its own, and a firing's two. -/
theorem Drain.left (wired : Wired ctx) (drain : Drain ctx y jobs l s) {k : UnitKey} {kind : Kind} {sig : Signal} (inside : (k, kind) ∈ jobs) (work : kind.next = .signal sig) (known : kind.Known ctx k s) (ran : kind.next.run ctx k s = .ok t)
    {key : UnitKey} {other : Signal} (found : t.queuedSignals[key]? = some other) : s.queuedSignals[key]? = some other ∧ key ≠ k ∨ ∃ i kind', key = k.signalUnit i ∧ (key, kind') ∈ jobs ∧ kind'.next = .signal other := by
  have erased : ∀ {m : TreeMap UnitKey Signal compare} {v : UnitKey}, (m.erase v)[key]? = some other → m[key]? = some other ∧ key ≠ v := fun {m v} found => by
    rw [Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i differs; exact ⟨found, fun same => differs (by rw [same]; exact Std.ReflCmp.compare_self)⟩
  have inserted : ∀ {m : TreeMap UnitKey Signal compare} {v : UnitKey} {x : Signal}, (m.insert v x)[key]? = some other → key = v ∧ x = other ∨ m[key]? = some other := fun {m v x} found => by
    rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; exact .inl ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, Option.some.inj found⟩
    · exact .inr found
  cases drain.drawn _ inside with
  | fire heir first second =>
    rw [fire_signals wired known heir ran] at found
    rcases inserted found with ⟨rfl, rfl⟩ | found
    · exact .inr ⟨1, _, rfl, second, rfl⟩
    · rcases inserted found with ⟨rfl, rfl⟩ | found
      · refine .inr ⟨0, _, rfl, first, ?_⟩
        rcases heir.cancels with ⟨_, rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      · exact .inl (erased found)
  | cancel => rw [cancel_signals wired known ran] at found; exact .inl (erased found)
  | bare => rw [bare_signals wired known ran] at found; exact .inl (erased found)
  | pass => rw [(K5bSolo.pass_shape wired known.unseeded known.passer known.start ran).2.1] at found; exact .inl (erased found)

/-- The throw's own completion waits on beside one of the row's units. -/
theorem Drain.last_beside (wired : Wired ctx) (asked : Asked ctx.program) (drain : Drain ctx y jobs l s) (whole : Whole ctx s) {k : UnitKey} {kind : Kind} (inside : (k, kind) ∈ jobs) (known : kind.Known ctx k s) (ran : kind.next.run ctx k s = .ok t)
    {r : Leaver} (is : l = some r) : r.Stands ctx t ∧ ∀ b ∈ jobs, (∀ {x}, b.2.own.region t x → b.2.own.region s x) → Sep t (leaveOwn r.o) b.2.own ∧ Unrelated r.key b.1 := by
  have near := known_neighbour wired asked whole known
  obtain ⟨stands, apart⟩ := drain.leaver r is
  have mine := apart _ inside
  exact ⟨stands.beside wired asked whole near mine.1.symm (K5bGeneral.Unrelated.symm mine.2) known.site.rest ran, fun b there kept => ⟨sep_kept (apart b there).1 (region_kept whole near ran (fun id acts => by cases acts; exact ⟨_, stands.at_.1.record⟩) mine.1.symm) kept, (apart b there).2⟩⟩

/-- One of the row's units runs, and the rest waits on. -/
theorem Drain.next (wired : Wired ctx) (asked : Asked ctx.program) (drain : Drain ctx y jobs l s) (whole : Whole ctx s) {k : UnitKey} {kind : Kind} {sig : Signal} (inside : (k, kind) ∈ jobs) (work : kind.next = .signal sig)
    (known : kind.Known ctx k s) (ran : kind.next.run ctx k s = .ok t) : ∃ jobs', Drain ctx y jobs' l t ∧ ∀ b ∈ jobs', b ∈ jobs := by
  have near := known_neighbour wired asked whole known
  have signals := fun {key other} => drain.left wired inside work known ran (key := key) (other := other)
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
  have front := drain.row.front whole.mixed (c := (k, kind)) known
  have old : ∀ {b : Job}, b ∈ before ++ after → b ∈ before ++ (k, kind) :: after := fun {b} there =>
    (List.mem_append.mp there).elim (List.mem_append_left _) fun two => List.mem_append_right _ (.tail _ two)
  have stays : ∀ {b : Job}, b ∈ before ++ (k, kind) :: after → b ≠ (k, kind) → b ∈ before ++ after := fun {b} there other => by
    rcases List.mem_append.mp there with one | two
    · exact List.mem_append_left _ one
    · exact List.mem_append_right _ ((List.mem_cons.mp two).resolve_left other)
  have kept : ∀ {b : Job}, b ∈ before ++ after → ∀ {x}, b.2.own.region t x → b.2.own.region s x := fun {b} there {_} => owns_no_more wired whole (near.rested ran).formed (c := (k, kind)) known ran (fun _ acts => drain.row.record (old there) acts) ((List.pairwise_cons.mp front.apart).1 b there)
  have rowT := (Waiting.next wired asked (c := (k, kind)) ⟨whole, front, ⟨fun _ no => (nomatch no), .nil⟩, fun _ _ _ no => (nomatch no)⟩ ran : Waiting ctx (before ++ after) [] t).left
  refine ⟨before ++ after, ⟨rowT, fun b there => ?_, drain.idle, fun b there => ⟨sep_kept (drain.beside b (old there)).1 ?_ fun inside => (regionless drain.idle _ inside).elim, (drain.beside b (old there)).2⟩, fun key other found => ?_, fun r is => ?_, drain.last⟩, fun _ => old⟩
  · cases drain.drawn b (old there) with
    | @fire v item fired host k' o bear flows type_ heir first second =>
      have child : Child ctx s (v, .fire item fired host) (v.signalUnit 0, k') := ⟨_, _, _, _, _, _, _, _, rfl, heir, .inl rfl⟩
      have child' : Child ctx s (v, .fire item fired host) (v.signalUnit 1, .pass bear flows type_) := ⟨_, _, _, _, _, _, _, _, rfl, heir, .inr rfl⟩
      have knownB := Row.parent front (.tail _ there) child
      have apart := ((List.pairwise_cons.mp front.apart).1 _ there).resolve_right fun no => no.childless child
      refine .fire (heir_beside wired whole near knownB heir apart.sep apart.unrelated ran) (stays first fun same => ?_) (stays second fun same => ?_)
      · exact unowed whole.mixed knownB (b := (k, kind)) known (same ▸ child)
      · exact unowed whole.mixed knownB (b := (k, kind)) known (same ▸ child')
    | cancel => exact .cancel
    | bare => exact .bare
    | pass => exact .pass
  · exact kept there
  · rcases signals found with ⟨before', other'⟩ | ⟨i, kind', rfl, there, work'⟩
    · exact (drain.signals _ _ before').imp_left fun ⟨kind', there, work'⟩ => ⟨kind', stays there fun same => other' (congrArg Prod.fst same), work'⟩
    · exact .inl ⟨kind', stays there fun same => K5bStands.signalUnit_ne k i (congrArg Prod.fst same), work'⟩
  · have last := drain.last_beside wired asked whole inside known ran is
    exact ⟨last.1, fun b there => last.2 b (old there) (kept there)⟩

/-- The throw's own completion runs, and the rest waits on. -/
theorem Drain.leaves (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) {r : Leaver} (drain : Drain ctx y jobs (some r) s) (ran : act ctx r.key (passes r.o r.flows) s = .ok t) : Drain ctx y jobs none t := by
  obtain ⟨stands, apart⟩ := drain.leaver r rfl
  have near := stands.near wired asked whole
  have left := act_left wired stands.goes stands.unseeded stands.at_.1 (left_fresh stands.own stands.at_.1 stands.unoffered) ran
  refine ⟨row_beside wired whole near drain.row apart ran, fun b there => ?_, drain.idle, fun b there => ⟨sep_kept (drain.beside b there).1 (region_kept whole near ran (fun id acts => drain.row.record there acts) (apart b there).1) fun inside => (regionless drain.idle _ inside).elim, (drain.beside b there).2⟩, fun key other found => ?_, (fun _ no => nomatch no), fun _ no => nomatch no⟩
  · cases drain.drawn b there with
    | fire heir first second => exact .fire (heir_beside wired whole near (Row.parent drain.row there ⟨_, _, _, _, _, _, _, _, rfl, heir, .inl rfl⟩) heir (apart _ there).1 (apart _ there).2 ran) first second
    | cancel => exact .cancel
    | bare => exact .bare
    | pass => exact .pass
  · rw [left.signals, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i differs
      refine .inl ((drain.signals _ _ found).resolve_right fun ⟨_, same, at_, _⟩ => differs ?_)
      cases same; rw [at_]; exact Std.ReflCmp.compare_self

/-- **It is such an invariant**: no kind was asked what the throw does. -/
theorem drains (wired : Wired ctx) (asked : Asked ctx.program) (y : Rival) : Forces ctx y fun s => ∃ jobs l, Drain ctx y jobs l s where
  aside := by
    intro s key sig ⟨jobs, l, drain⟩ _ whole head _
    rcases drain.signals _ _ head.queued with ⟨kind, inside, work⟩ | ⟨r, rfl, rfl, rfl⟩
    · have known := drain.known whole inside work head.queued
      have apart := drain.beside _ inside
      have near := known_neighbour wired asked whole known
      rw [work] at near
      exact ⟨⟨_, _, _, _, _, near, apart.1⟩, apart.2⟩
    · have apart := drain.apart_last rfl
      exact ⟨⟨_, _, _, _, _, (drain.leaver r rfl).1.near wired asked whole, apart.1⟩, apart.2⟩
  next := by
    intro s t key sig ⟨jobs, l, drain⟩ _ whole head _ ran
    rcases drain.signals _ _ head.queued with ⟨kind, inside, work⟩ | ⟨r, rfl, rfl, rfl⟩
    · obtain ⟨jobs', next, _⟩ := drain.next wired asked whole inside work (drain.known whole inside work head.queued) (by rw [work]; exact ran)
      exact ⟨jobs', l, next⟩
    · exact ⟨jobs, none, drain.leaves wired asked whole ran⟩

end K5bCasting

#print axioms K5bCasting.drains
