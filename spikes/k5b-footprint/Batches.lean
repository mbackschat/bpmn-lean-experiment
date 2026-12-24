module

public import Strangers
public import Grid
import all Strangers
import all Grid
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
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.Laws.Step

/-! # Spike (K5b, repricing): the grid for the batch a fired boundary queues

One stretch is what an interrupting firing leaves queued, the cancellation of its host and then the completion of the boundary's own occurrence;
the other is the pending firing of a boundary elsewhere. The second signal runs in what the first left, so the invariant of the grid says of a
state what each unit still to run needs there, and each of the three units keeps it for the others. -/

@[expose] public section

namespace K5bBatches

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bStages K5bPlain K5bWaking K5bWipes K5bBreaks K5bFires K5bDisarms K5bInterrupts K5bFired K5bCarried K5bCancels
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open K5bMixed (Mixed MixedStep)
open K5bPasses (Passer PassStart passes pass_leaves pass_meets)
open K5bBegun (Act signals ran_iff)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v v' w : UnitKey} {id : OccurrenceId} {x : ScopeOccurrenceId} {o b : Occurrence} {flows : List FlowId} {item : OpenItem} {fired : Fired} {host : OccurrenceId} {type_ : String}

/-- A unit that only removes: what stands after it stood before. -/
structure Shrunk (s t : State) : Prop where
  scopes : ∀ (y : ScopeOccurrenceId) entry, t.scopeMap[y]? = some entry → s.scopeMap[y]? = some entry
  items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item

theorem Shrunk.owners (shrunk : Shrunk s t) (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t) {y : ScopeOccurrenceId} (inside : y ∈ t.owners.getD host ∅) : y ∈ s.owners.getD host ∅ := by
  have owned := (formed'.owners.members _ _).mp inside
  unfold ownerIn at owned
  obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
  exact (formed.owners.members _ _).mpr (by unfold ownerIn; rw [shrunk.scopes _ _ found]; exact named)

theorem Shrunk.interior (shrunk : Shrunk s t) (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t)
    (interior : ∀ y ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[y]? = some entry → Interior ctx.program entry) : ∀ y ∈ t.owners.getD host ∅, ∀ entry, t.scopeMap[y]? = some entry → Interior ctx.program entry :=
  fun y inside entry found => interior y (shrunk.owners formed formed' inside) entry (shrunk.scopes _ _ found)

/-- **A host that still stands stays seized where units only remove.** -/
theorem Shrunk.seized (shrunk : Shrunk s t) (formed : WellFormed ctx.program t) (record : ∃ occurrence, t.occurrenceMap[host]? = some occurrence) (stands : host.scope ∈ t.scopeMap) (seized : Seized ctx s host) : Seized ctx t host := by
  have there : ∀ {key : ItemKey} {other : OpenItem}, t.openItems[key]? = some other → ∃ occurrence, t.occurrenceMap[other.id.occurrence]? = some occurrence := fun {key other} found => by
    obtain ⟨occurrence, inside, same, _⟩ := formed.owned.itemOccurrences other (mem_itemList.mpr ⟨_, found⟩)
    obtain ⟨key', at_⟩ := mem_occurrenceList.mp inside
    exact ⟨occurrence, by rw [← same, formed.distinct.occurrencesKeyed _ _ at_]; exact at_⟩
  have ride : ∀ {key : ItemKey} {other : OpenItem}, t.openItems[key]? = some other → Riding ctx s other → Riding ctx t other := fun {key other} found rides =>
    { timed := rides.timed, unnamed := rides.unnamed, calm := rides.calm, record := there found
      alone := fun key one found => rides.alone key one (shrunk.items _ _ found)
      bare := fun key one found => rides.bare key one (shrunk.items _ _ found)
      unowning := fun y entry found => rides.unowning y entry (shrunk.scopes _ _ found) }
  refine ⟨record, stands, fun other hung => ?_, fun other found => seized.waits other (shrunk.items _ _ found)⟩
  refine (seized.hung other ⟨shrunk.items _ _ hung.1, hung.2⟩).imp (fun ⟨fires, used⟩ => ⟨{ fires with record := there hung.1, alone := ?_, bare := ?_, unowning := ?_ }, used⟩) (ride hung.1)
  · exact fun key one found => fires.alone key one (shrunk.items _ _ found)
  · exact fun key one found on => (fires.bare key one (shrunk.items _ _ found) on).imp _root_.id (ride found)
  · exact fun y entry found => fires.unowning y entry (shrunk.scopes _ _ found)

/-- The cancellation only removes. -/
theorem removal_shrunk (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (ending : Ending ctx id x o s) (site : Site ctx v (.cancel id) s) (ran : act ctx v (.cancel id) s = .ok t) : Shrunk s t := by
  have start : CancelStart ctx v id x o s s := ⟨site, ending.cancelable⟩
  obtain ⟨left, dispatched, batched, rfl⟩ := act_ended wired unseeded (cancel_works ending.keyed (taken v s)) site start.body ran
  have body := start.body.held
  rw [dispatch_cancel body.record ending.keyed, cancel_eq body.record ending.keyed body.alike.formed body.owned] at dispatched
  cases dispatched
  have fewer := K5bCounts.leave_fewer (x := x) (le := ctx.positionLe) (((taken v s).withdrawOccurrence id).withoutRecord id)
  have withdrawn : K5bWipes.Fewer (taken v s) ((taken v s).withdrawOccurrence id) :=
    (withdrawOccurrence_step (a := cancelArea id (taken v s)) ⟨rfl, fun _ same => same, fun _ inside => inside, rfl⟩ (alike_self body.alike.formed body.alike.runless) (.refl _)).fewer
  rw [withoutRecord_eq] at fewer
  refine ⟨fun y entry found => ?_, fun key other found => ?_⟩
  · rw [ended_same.1] at found
    have := fewer.scopes y entry (by rw [← withoutRecord_eq]; exact found)
    dsimp only at this; rw [withdrawn.scopes] at this; exact this
  · rw [ended_same.2.2.2.1] at found
    exact withdrawn.items _ _ (fewer.items key other (by rw [← withoutRecord_eq]; exact found))

/-! ## What is known between the two stretches -/

/-- What never changes: which units these are. -/
structure Fixed (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (x : ScopeOccurrenceId) (v' : UnitKey) (b : Occurrence) (type_ : String) (w : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) : Prop where
  firing : Firing ctx w item fired host
  passer : Passer ctx b type_
  unseeded : v ≠ .ofRoot .seed
  unseeded' : v' ≠ .ofRoot .seed
  unrelated : Unrelated v w
  unrelated' : Unrelated v' w
  /-- The two signals of the batch have keys of their own. -/
  keys : v ≠ v'
  /-- The boundary's occurrence is neither host. -/
  own : b.id ≠ id
  hosts : b.id ≠ host
  /-- It lies beside the region its firing removes. -/
  beyond : ¬ Above b.scope x

/-- The cancellation is still to run. -/
structure Removal (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (host : OccurrenceId) (ys : List Act) (s : State) : Prop where
  site : Site ctx v (.cancel id) s
  ending : Ending ctx id x o s
  untokened : s.queuedTokens[v]? = none
  apart : ys ≠ [] → Separate s id host ∧ CalledOnce s

/-- The completion is still to run. -/
structure Completion (ctx : Ctx) (v : UnitKey) (b : Occurrence) (flows : List FlowId) (host : OccurrenceId) (ys : List Act) (s : State) : Prop where
  start : PassStart ctx v b flows s
  stands : b.scope ∈ s.scopeMap
  untokened : s.queuedTokens[v]? = none
  outside : ys ≠ [] → ∀ y ∈ s.owners.getD host ∅, ¬ Above b.scope y

/-- What is known after some of either stretch: `xs` is what of the batch is still to run, `ys` the other firing or nothing. -/
structure Among (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (v' : UnitKey) (b : Occurrence) (flows : List FlowId) (w : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId)
    (xs ys : List Act) (s : State) : Prop where
  mixed : Mixed ctx s
  batch : (xs = [(v, .cancel id), (v', passes b flows)] ∧ Removal ctx v id x o host ys s ∧ Completion ctx v' b flows host ys s) ∨ (xs = [(v', passes b flows)] ∧ Completion ctx v' b flows host ys s) ∨ xs = []
  firing : ys = [] ∨ ys = [(w, .fire item.id fired)] ∧ Ready ctx w item fired host s

theorem Removal.offered (fixed : Fixed ctx v id x v' b type_ w item fired host) (removal : Removal ctx v id x o host [(w, .fire item.id fired)] s) (ready : Ready ctx w item fired host s) : Offered ctx v id x o w item fired host s :=
  have ⟨apart, called⟩ := removal.apart nofun
  ⟨fixed.unseeded, removal.site, removal.ending, removal.untokened, fixed.firing, ready, apart, fixed.unrelated, called⟩

theorem Completion.beside (fixed : Fixed ctx v id x v' b type_ w item fired host) (completion : Completion ctx v' b flows host [(w, .fire item.id fired)] s) (ready : Ready ctx w item fired host s) : K5bPasses.Beside ctx v' b flows w item fired host s :=
  ⟨fixed.unseeded', completion.start, completion.stands, completion.untokened, fixed.firing, ready, fixed.hosts, completion.outside nofun, fixed.unrelated'⟩

/-- **The batch's own completion survives its cancellation.** -/
theorem Completion.after_removal {ys : List Act} (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (mixed : Mixed ctx s) (fixed : Fixed ctx v id x v' b type_ w item fired host) (removal : Removal ctx v id x o host ys s)
    (completion : Completion ctx v' b flows host ys s) (ran : act ctx v (.cancel id) s = .ok t) : Completion ctx v' b flows host ys t := by
  have shrunk := removal_shrunk wired fixed.unseeded removal.ending removal.site ran
  obtain ⟨_, _, bodies, tokens, _, compact, quiet, running⟩ := cancel_absent wired fixed.unseeded removal.ending removal.site ran
  have kept := act_mixed wired asked mixed removal.untokened removal.site.queued ran
  have formed := removal.site.rest.formed
  have begun : CancelStart ctx v id x o s s := ⟨removal.site, removal.ending.cancelable⟩
  obtain ⟨_, _, agree⟩ := (cancel_held wired fixed.unseeded removal.ending.keyed removal.ending.around begun).located s begun (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have still : ∀ c, ¬ (cancelUnit v id x o s).writes c → c.Agree s t := fun c unwritten => ((agree c).2 unwritten).1
  obtain ⟨raw, step, same⟩ := act_steps removal.site.queued ran
  have start := completion.start
  refine ⟨⟨⟨⟨kept.placed.1, compact, quiet, running⟩, ?_, ?_⟩, ?_, fun other inside => ?_, ?_, bodies _ start.unlooped⟩, ?_, tokens _ completion.untokened, fun some_ y inside => completion.outside some_ y (shrunk.owners formed kept.placed.1 inside)⟩
  · rw [same]; exact mixed.keeps (.fired step) fixed.keys.symm start.site.queued
  · have := still (.transition v') fun written => by
      rcases written with rim | written
      · cases rim; exact fixed.keys rfl
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with | cleared clears => cases clears
    simp only [Cell.Agree] at this
    exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.site.unrun)
  · have := still (.record b.id) fun written => by
      generalize at_c : Cell.record b.id = c at written
      rcases written with rim | written
      · cases rim <;> cases at_c
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written with
            | record hung => exact (start.bare _ (mem_itemList.mpr ⟨_, hung.1⟩)).1 (Cell.record.inj at_c).symm
            | _ => cases at_c
          | held _ written => cases written <;> cases at_c
          | _ => cases at_c
        | gone gone => cases gone with
          | record => exact fixed.own (Cell.record.inj at_c)
          | _ => cases at_c
        | leaves left => cases left with
          | cleared clears => cases clears with
            | record inside _ => cases at_c; exact fixed.beyond (start.seat ▸ above_of inside)
            | _ => cases at_c
          | _ => cases at_c
    simp only [Cell.Agree] at this; exact this.trans start.record
  · obtain ⟨key, found⟩ := mem_itemList.mp inside
    exact start.bare other (mem_itemList.mpr ⟨key, shrunk.items key other found⟩)
  · refine Std.ExtTreeMap.ext_getElem? fun y => ?_
    cases found : (t.owners.getD b.id ∅)[y]? with
    | none => simp
    | some a =>
      have := shrunk.owners formed kept.placed.1 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
      rw [start.unowning] at this; simp at this
  · have := still (.scope b.scope) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with
          | cleared clears => cases clears with | scope inside _ => exact fixed.beyond (above_of_below inside)
          | scope => exact fixed.beyond (List.suffix_refl _)
    simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (this ▸ Std.ExtTreeMap.mem_iff_isSome_getElem?.mp completion.stands)

/-- The pending firing's own needs, after the cancellation. -/
theorem ready_after_removal (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (mixed : Mixed ctx s) (at_ : Offered ctx v id x o w item fired host s) (ran : act ctx v (.cancel id) s = .ok t) : Ready ctx w item fired host t := by
  have shrunk := removal_shrunk wired at_.unseeded at_.ending at_.site ran
  have kept := (act_mixed wired asked mixed at_.untokened at_.site.queued ran).placed.1
  have formed := at_.site.rest.formed
  have start := at_.firing_survives wired asked mixed ran
  have begun : CancelStart ctx v id x o s s := ⟨at_.site, at_.ending.cancelable⟩
  obtain ⟨_, _, agree⟩ := (cancel_held wired at_.unseeded at_.ending.keyed at_.ending.around begun).located s begun (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have still : ∀ c, ¬ (cancelUnit v id x o s).writes c → c.Agree s t := fun c unwritten => ((agree c).2 unwritten).1
  have seized := at_.ready.seized
  have outside := (at_.apart.outside x at_.ending.region).1
  obtain ⟨occurrence, record⟩ := seized.record
  refine ⟨start.self, shrunk.seized kept ⟨occurrence, ?_⟩ ?_ seized, shrunk.interior formed kept at_.ready.interior, (cancel_absent wired at_.unseeded at_.ending at_.site ran).2.2.2.1 w at_.ready.untokened⟩
  · have := still (.record host) fun written => by
      generalize at_c : Cell.record host = c at written
      rcases written with rim | written
      · cases rim <;> cases at_c
      · cases written with
        | withdrawn written => cases written with
          | hosted at_ written => cases written with
            | record hung =>
              have := (seized.waits _ hung.1 (Cell.record.inj at_c).symm).2.2
              exact absurd (this.symm.trans hung.2) nofun
            | _ => cases at_c
          | held _ written => cases written <;> cases at_c
          | _ => cases at_c
        | gone gone => cases gone with
          | record => exact at_.apart.hosts (Cell.record.inj at_c).symm
          | _ => cases at_c
        | leaves left => cases left with
          | cleared clears => cases clears with
            | record inside _ => cases at_c; exact outside (above_of inside)
            | _ => cases at_c
          | _ => cases at_c
    simp only [Cell.Agree] at this; exact this.trans record
  · have := still (.scope host.scope) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with
          | cleared clears => cases clears with | scope inside _ => exact outside (above_of_below inside)
          | scope => exact outside (List.suffix_refl _)
    simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (this ▸ Std.ExtTreeMap.mem_iff_isSome_getElem?.mp seized.stands)

/-- And after the completion, which erases its own record alone. -/
theorem ready_after_completion (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (passer : Passer ctx b type_) (mixed : Mixed ctx s) (at_ : K5bPasses.Beside ctx v' b flows w item fired host s) (ran : act ctx v' (passes b flows) s = .ok t) :
    Ready ctx w item fired host t := by
  obtain ⟨items, _, scopes, _⟩ := pass_leaves wired at_.unseeded passer at_.start ran
  have shrunk : Shrunk s t := ⟨fun y entry found => scopes ▸ found, fun key other found => items ▸ found⟩
  have kept := (act_mixed wired asked mixed at_.untokened at_.start.site.queued ran).placed.1
  obtain ⟨start, untokened⟩ := at_.firing_survives wired asked passer mixed ran
  have seized := at_.ready.seized
  obtain ⟨occurrence, record⟩ := seized.record
  obtain ⟨_, _, agree⟩ := (K5bPasses.pass_held wired at_.unseeded passer at_.start).located s at_.start (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  refine ⟨start.self, shrunk.seized kept ⟨occurrence, ?_⟩ (scopes ▸ seized.stands) seized, shrunk.interior at_.start.site.rest.formed kept at_.ready.interior, untokened⟩
  have := ((agree (.record host)).2 fun written => ?_).1
  · simp only [Cell.Agree] at this; exact this.trans record
  · have run := at_.start.site.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    rcases written with brim | written
    · cases brim with | rim rim => cases rim
    · cases written with
      | own owned => cases owned with | record own =>
          rw [of_new at_.start.site.rest.formed (untabled_of at_.start.site.rest.formed run.1 at_.start.site.unrun at_.unseeded) own] at record; cases record
      | gone gone => cases gone; exact at_.hosts rfl

/-! ## Each unit keeps it -/

theorem Among.left (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (fixed : Fixed ctx v id x v' b type_ w item fired host) {a : Act} {xs ys : List Act}
    (at_ : Among ctx v id x o v' b flows w item fired host (a :: xs) ys s) (ran : (signals ctx).run a s = some t) : Among ctx v id x o v' b flows w item fired host xs ys t := by
  have ran := ran_iff.mp ran
  rcases at_.batch with ⟨shape, removal, completion⟩ | ⟨shape, completion⟩ | no
  · cases shape
    refine ⟨act_mixed wired asked at_.mixed removal.untokened removal.site.queued ran, .inr (.inl ⟨rfl, completion.after_removal wired asked at_.mixed fixed removal ran⟩), at_.firing.imp_right fun ⟨shape, ready⟩ => ⟨shape, ?_⟩⟩
    subst shape; exact ready_after_removal wired asked at_.mixed (removal.offered fixed ready) ran
  · cases shape
    refine ⟨act_mixed wired asked at_.mixed completion.untokened completion.start.site.queued ran, .inr (.inr rfl), at_.firing.imp_right fun ⟨shape, ready⟩ => ⟨shape, ?_⟩⟩
    subst shape; exact ready_after_completion wired asked fixed.passer at_.mixed (completion.beside fixed ready) ran
  · cases no

theorem Among.right (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (fixed : Fixed ctx v id x v' b type_ w item fired host) {y : Act} {xs ys : List Act}
    (at_ : Among ctx v id x o v' b flows w item fired host xs (y :: ys) s) (ran : (signals ctx).run y s = some u) : Among ctx v id x o v' b flows w item fired host xs ys u := by
  obtain ⟨shape, ready⟩ := at_.firing.resolve_left nofun
  cases shape
  have ran := ran_iff.mp ran
  have mixed' := act_mixed wired asked at_.mixed ready.untokened ready.start.site.queued ran
  obtain ⟨fewer, _, _, _, tokens⟩ := fire_leaves wired fixed.firing ready.start ran
  have done : ∀ {P : Prop}, ([] : List Act) ≠ [] → P := fun no => absurd rfl no
  have completed : Completion ctx v' b flows host [(w, .fire item.id fired)] s → Completion ctx v' b flows host [] u := fun completion =>
    ⟨(completion.beside fixed ready).pass_survives wired asked at_.mixed ran, by rw [fewer.scopes]; exact completion.stands, by rw [tokens]; exact completion.untokened, done⟩
  refine ⟨mixed', at_.batch.imp (fun ⟨shape, removal, completion⟩ => ⟨shape, ?_, completed completion⟩) fun rest => rest.imp_left fun ⟨shape, completion⟩ => ⟨shape, completed completion⟩, .inl rfl⟩
  have start := ((removal.offered fixed ready).removal_survives wired asked at_.mixed ran).self
  have shrunk : Shrunk s u := ⟨fun y entry found => fewer.scopes ▸ found, fewer.items⟩
  have ending := removal.ending
  exact ⟨start.site, ⟨start.held, ending.keyed, shrunk.seized mixed'.placed.1 ⟨_, start.held.record⟩ (by rw [fewer.scopes]; exact ending.seized.stands) ending.seized, shrunk.interior removal.site.rest.formed mixed'.placed.1 ending.interior⟩,
    by rw [tokens]; exact removal.untokened, done⟩

/-- One of the batch's units against the firing. -/
theorem Among.meets (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (fixed : Fixed ctx v id x v' b type_ w item fired host) {a y : Act} {as bs : List Act}
    (at_ : Among ctx v id x o v' b flows w item fired host (a :: as) (y :: bs) s) {p q : State} (ran : act ctx a.1 a.2 s = .ok p) (ran' : act ctx y.1 y.2 p = .ok q) :
    ∃ n, act ctx y.1 y.2 s = .ok n ∧ act ctx a.1 a.2 n = .ok q := by
  obtain ⟨shape, ready⟩ := at_.firing.resolve_left nofun
  cases shape
  rcases at_.batch with ⟨shape, removal, _⟩ | ⟨shape, completion⟩ | no
  · cases shape
    obtain ⟨n, one, two, _⟩ := removal_meets wired asked at_.mixed (removal.offered fixed ready) ran ran'
    exact ⟨n, one, two⟩
  · cases shape
    have beside := completion.beside fixed ready
    have both := (pass_meets (y := q) wired asked fixed.passer at_.mixed beside).1 p
    obtain ⟨n, one, two, _⟩ := both ran ran'
    exact ⟨n, one, two⟩
  · cases no

/-- **The batch a fired boundary queues exchanges with a firing elsewhere**, the region it removes and the tokens it queues included. -/
theorem fired_batch_meets (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (fixed : Fixed ctx v id x v' b type_ w item fired host) {xs : List Act}
    (at_ : Among ctx v id x o v' b flows w item fired host xs [(w, .fire item.id fired)] s) {m : State} (first : K5bExchange.Path (signals ctx) s xs t) (second : K5bExchange.Path (signals ctx) t [(w, .fire item.id fired)] m) :
    ∃ n, K5bExchange.Path (signals ctx) s [(w, .fire item.id fired)] n ∧ K5bExchange.Path (signals ctx) n xs m := by
  exact K5bExchange.grid (At := Among ctx v id x o v' b flows w item fired host) (fun at_ ran => at_.left wired asked fixed ran) (fun at_ ran => at_.right wired asked fixed ran) (fun {_ _ _ _ _} at_ {_ _} ran ran' => (at_.meets wired asked fixed (ran_iff.mp ran) (ran_iff.mp ran')).imp fun _ both => ⟨ran_iff.mpr both.1, ran_iff.mpr both.2⟩) at_ first second

end K5bBatches
