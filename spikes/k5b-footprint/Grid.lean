module

public import Begun
public import Exchange
import all Begun
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Stays
import all Mixed
import all Lineage
import all Exchange
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Registry
import all Kernel.Feature.Work
import all Kernel.Laws.Step

/-! # Spike (K5b, repricing): the grid, instantiated once

One stretch is a batch of begins of plain User Tasks, of any length; the other is the firing of an interrupting boundary. `Between` is what is known
at every state after some of either: the mixed invariant, and that each unit still to run is offered and apart from the other stretch's. Both
stretches' units keep it, and `K5bExchange.grid` then runs the two in the other order to the same state. -/

@[expose] public section

namespace K5bBegun

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bStages K5bPlain K5bWaking K5bWipes K5bBreaks K5bFires K5bDisarms K5bInterrupts K5bFired K5bCarried
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open K5bMixed (Mixed MixedStep)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload} {work : UserWork}
  {item : OpenItem} {fired : Fired} {host : OccurrenceId} {type_ : String}

/-- A queued signal under its unit's key. -/
abbrev Act := UnitKey × Signal

def signals (ctx : Ctx) : K5bExchange.Sys State Act := ⟨fun s a => s.queuedSignals[a.1]? = some a.2, fun a s => (act ctx a.1 a.2 s).toOption⟩

theorem ran_iff {a : Act} : (signals ctx).run a s = some t ↔ act ctx a.1 a.2 s = .ok t := by
  unfold signals
  dsimp only
  cases act ctx a.1 a.2 s <;> simp [Except.toOption]

theorem opens_new (state : State) (kind : OpenKind) (occurrence : Occurrence) : ∃ new : OpenItem, new.id.occurrence = occurrence.id ∧ new.attachedTo = none ∧ (state.openItem kind occurrence).openItems = state.openItems.insert new.id new := by
  rw [openItem_eq, putItem_eq]
  exact ⟨{ id := ⟨occurrence.id, .wait, .fresh state.issuing (state.issueNext + 1)⟩, position := .fresh state.issuing state.issueNext, kind := kind.created (state.definitionSuspended occurrence.scope) occurrence.element, element := occurrence.element, scope := occurrence.scope }, rfl, rfl, rfl⟩

/-- What the begin changes of what the other units ask after. -/
theorem begin_adds (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (start : BeginStart ctx v task scope s)
    (ran : act ctx v (.begin (asks task scope)) s = .ok t) :
    t.scopeMap = s.scopeMap ∧ t.owners = s.owners ∧ t.variables = s.variables ∧ (∃ fact, t.transitions = s.transitions.insert v fact) ∧ t.occurrenceMap = s.occurrenceMap.insert ⟨scope, task, .fresh v 0⟩ (made v task scope) ∧
      ∃ new : OpenItem, new.id.occurrence = ⟨scope, task, .fresh v 0⟩ ∧ new.attachedTo = none ∧ t.openItems = s.openItems.insert new.id new := by
  have opened : Opened ctx v task scope (taken v s) := ⟨s, start, rfl⟩
  obtain ⟨left, dispatched, -, rfl⟩ := act_ended wired unseeded (begin_works wired unseeded plain typed) start.site opened ran
  rw [dispatch_begin wired plain typed opened] at dispatched
  cases made_ : behaves ctx v task scope header payload (begun task scope type_ (taken v s)) with
  | error e => rw [made_] at dispatched; cases dispatched
  | ok t' =>
    rw [made_] at dispatched; cases dispatched
    obtain ⟨detail, rfl⟩ := behaves_opens plain made_
    obtain ⟨new, own, free, put⟩ := opens_new (begun task scope type_ (taken v s)) (.userTask detail) (made v task scope)
    have items : (begun task scope type_ (taken v s)).openItems = s.openItems := by rw [begun_shape (t := taken v s) rfl rfl (opened.absent unseeded)]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, new, own, free, (ended_same.2.2.2.1.trans put).trans (by rw [items])⟩
    all_goals
     rw [begun_shape (t := taken v s) rfl rfl (opened.absent unseeded), openItem_eq, putItem_eq]
     simp only [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq]
     first | rfl | exact ⟨_, rfl⟩

/-- A host stays seized beside a begin: what is new is of the begin's own occurrence and hangs on nothing. -/
theorem seized_begun (absent : s.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none) (scopes : t.scopeMap = s.scopeMap)
    (records : t.occurrenceMap = s.occurrenceMap.insert ⟨scope, task, .fresh v 0⟩ (made v task scope)) {new : OpenItem} (own : new.id.occurrence = ⟨scope, task, .fresh v 0⟩) (free : new.attachedTo = none)
    (items : t.openItems = s.openItems.insert new.id new) (seized : Seized ctx s host) : Seized ctx t host := by
  have stood : ∀ {id : OccurrenceId}, (∃ o, s.occurrenceMap[id]? = some o) → id ≠ ⟨scope, task, .fresh v 0⟩ := fun ⟨_, found⟩ same => by rw [same, absent] at found; cases found
  have still : ∀ {id : OccurrenceId}, (∃ o, s.occurrenceMap[id]? = some o) → ∃ o, t.occurrenceMap[id]? = some o := fun {id} there => by
    rw [records, Std.ExtTreeMap.getElem?_insert]; split
    · exact ⟨_, rfl⟩
    · exact there
  have old : ∀ (key : ItemKey) other, t.openItems[key]? = some other → s.openItems[key]? = some other ∨ key.occurrence = ⟨scope, task, .fresh v 0⟩ ∧ other.attachedTo = none := fun key other found => by
    rw [items, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; cases found; exact .inr ⟨own, free⟩
    · exact .inl found
  have ride : ∀ {other}, Riding ctx s other → Riding ctx t other := fun rides =>
    { timed := rides.timed, unnamed := rides.unnamed, calm := rides.calm, record := still rides.record
      alone := fun key one found same => (old key one found).elim (rides.alone key one · same) fun fresh => absurd (same.symm.trans fresh.1) (stood rides.record)
      bare := fun key one found => (old key one found).elim (rides.bare key one ·) fun fresh => by rw [fresh.2]; nofun
      unowning := fun x entry found => rides.unowning x entry (scopes ▸ found) }
  refine ⟨still seized.record, scopes ▸ seized.stands, fun other hung => ?_, fun other found at_ => ?_⟩
  · have hung' : K5bDisarms.Hung host s other := ⟨(old _ _ hung.1).elim id fun fresh => absurd (hung.2.symm.trans fresh.2) nofun, hung.2⟩
    refine (seized.hung other hung').imp (fun ⟨fires, used⟩ => ⟨{ record := still fires.record, addressed := fires.addressed, alone := fun key one found same => ?_, bare := fun key one found on => ?_, unowning := fun x entry found => fires.unowning x entry (scopes ▸ found) }, used⟩) ride
    · exact (old key one found).elim (fires.alone key one · same) fun fresh => absurd (same.symm.trans fresh.1) (stood fires.record)
    · exact (old key one found).elim (fun there => (fires.bare key one there on).imp id ride) fun fresh => by rw [fresh.2] at on; cases on
  · exact seized.waits other ((old _ _ found).elim id fun fresh => absurd (at_.symm.trans fresh.1) (stood seized.record)) at_

/-- A begin still to run: of a plain task, its signal queued under a key apart from the firing's. -/
structure Child (ctx : Ctx) (w : UnitKey) (a : Act) (task : ElementId) (scope : ScopeOccurrenceId) (s : State) : Prop where
  asked : a.2 = .begin (asks task scope)
  plain : ∃ header payload work type_, PlainTask ctx task header payload work ∧ ctx.program.sourceType? task = some type_
  unseeded : a.1 ≠ .ofRoot .seed
  start : BeginStart ctx a.1 task scope s
  untokened : s.queuedTokens[a.1]? = none
  unrelated : Unrelated a.1 w

/-- What is known after some of either stretch: `xs` are the begins still to run, `ys` the firing or nothing. -/
structure Between (ctx : Ctx) (w : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (xs ys : List Act) (s : State) : Prop where
  mixed : Mixed ctx s
  distinct : xs.Pairwise fun a b => a.1 ≠ b.1
  children : ∀ a ∈ xs, ∃ task scope, Child ctx w a task scope s ∧ (ys ≠ [] → ∀ y ∈ s.owners.getD host ∅, ¬ Above scope y)
  firing : ys = [] ∨ ys = [(w, .fire item.id fired)] ∧ Ready ctx w item fired host s

theorem Between.beside (at_ : Between ctx w item fired host xs [(w, .fire item.id fired)] s) (firing : Firing ctx w item fired host) {a : Act} (child : Child ctx w a task scope s)
    (outside : ∀ y ∈ s.owners.getD host ∅, ¬ Above scope y) : Beside ctx a.1 task scope w item fired host s :=
  ⟨child.unseeded, child.start, child.untokened, firing, (at_.firing.resolve_left nofun).2, outside, child.unrelated⟩

/-- **A begin keeps it.** -/
theorem Between.left (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (firing : Firing ctx w item fired host) {x : Act} {xs ys : List Act}
    (at_ : Between ctx w item fired host (x :: xs) ys s) (ran : (signals ctx).run x s = some t) : Between ctx w item fired host xs ys t := by
  obtain ⟨task, scope, child, outside⟩ := at_.children x (.head _)
  obtain ⟨v, sig⟩ := x
  obtain ⟨rfl, ⟨header, payload, work, type_, plain, typed⟩, unseeded, start, untokened, unrelated⟩ := child
  have ran := ran_iff.mp ran
  have mixed' := act_mixed wired asked at_.mixed untokened start.site.queued ran
  obtain ⟨_, slots, tokens, compact, quiet, running⟩ := begin_leaves wired unseeded plain typed start ran
  obtain ⟨scopes, owners, variables, ⟨_, transitions⟩, records, new, own, free, items⟩ := begin_adds wired unseeded plain typed start ran
  have absent : s.occurrenceMap[(⟨scope, task, .fresh v 0⟩ : OccurrenceId)]? = none := of_new start.site.rest.formed (start.untabled unseeded) ⟨0, rfl⟩
  obtain ⟨raw, step, same⟩ := act_steps start.site.queued ran
  refine ⟨mixed', at_.distinct.of_cons, fun b among => ?_, at_.firing.imp_right fun ⟨shape, ready⟩ => ⟨shape, ?_⟩⟩
  · obtain ⟨task', scope', child, outside'⟩ := at_.children b (.tail _ among)
    have other : b.1 ≠ v := fun same => (List.pairwise_cons.mp at_.distinct).1 b among same.symm
    refine ⟨task', scope', ⟨child.asked, child.plain, child.unseeded, ⟨⟨⟨mixed'.placed.1, compact, quiet, running⟩, ?_, ?_⟩, scopes ▸ child.start.stands, ?_, by rw [slots]; exact child.start.runless⟩, by rw [tokens]; exact child.untokened, child.unrelated⟩, by rw [owners]; exact outside'⟩
    · rw [same]; exact at_.mixed.keeps (.fired step) other child.start.site.queued
    · rw [transitions, Std.ExtTreeMap.contains_insert, child.start.site.unrun, Bool.or_false]
      exact beq_eq_false_iff_ne.mpr fun equal => other (Std.LawfulEqCmp.eq_of_compare equal).symm
    · intro x stands; rw [variables]; exact child.start.bound x (scopes ▸ stands)
  · subst shape
    have beside : Beside ctx v task scope w item fired host s := ⟨unseeded, start, untokened, firing, ready, outside nofun, unrelated⟩
    exact ⟨(beside.firing_survives wired asked plain typed at_.mixed ran).self, seized_begun absent scopes records own free items ready.seized,
      by rw [owners, scopes]; exact ready.interior, by rw [tokens]; exact ready.untokened⟩

/-- **The firing keeps it.** -/
theorem Between.right (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (firing : Firing ctx w item fired host) {y : Act} {xs ys : List Act}
    (at_ : Between ctx w item fired host xs (y :: ys) s) (ran : (signals ctx).run y s = some u) : Between ctx w item fired host xs ys u := by
  obtain ⟨shape, ready⟩ := at_.firing.resolve_left nofun
  cases shape
  have ran := ran_iff.mp ran
  have mixed' := act_mixed wired asked at_.mixed ready.untokened ready.start.site.queued ran
  have tokens := (fire_leaves wired firing ready.start ran).2.2.2.2
  refine ⟨mixed', at_.distinct, fun a among => ?_, .inl rfl⟩
  obtain ⟨task, scope, child, outside⟩ := at_.children a among
  obtain ⟨_, _, _, _, plain, _⟩ := child.plain
  exact ⟨task, scope, ⟨child.asked, child.plain, child.unseeded, (at_.beside firing child (outside nofun)).begin_survives wired asked plain at_.mixed ran, by rw [tokens]; exact child.untokened, child.unrelated⟩, fun no => absurd rfl no⟩

/-- **A batch of begins and a firing run in either order to the same state.** -/
theorem batch_meets (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (firing : Firing ctx w item fired host) {xs : List Act}
    (at_ : Between ctx w item fired host xs [(w, .fire item.id fired)] s) {m : State} (first : K5bExchange.Path (signals ctx) s xs t) (second : K5bExchange.Path (signals ctx) t [(w, .fire item.id fired)] m) :
    ∃ b, K5bExchange.Path (signals ctx) s [(w, .fire item.id fired)] b ∧ K5bExchange.Path (signals ctx) b xs m := by
  refine K5bExchange.grid (At := Between ctx w item fired host) (fun at_ ran => at_.left wired asked firing ran) (fun at_ ran => at_.right wired asked firing ran) (fun {as x bs y c} at_ {a m} ran ran' => ?_) at_ first second
  obtain ⟨shape, ready⟩ := at_.firing.resolve_left nofun
  cases shape
  obtain ⟨task, scope, child, outside⟩ := at_.children x (.head _)
  obtain ⟨_, _, _, _, plain, typed⟩ := child.plain
  have beside := at_.beside firing child (outside nofun)
  obtain ⟨v, sig⟩ := x
  obtain rfl := child.asked
  obtain ⟨b, one, two, _⟩ := (begin_meets wired asked plain typed at_.mixed beside).1 a (ran_iff.mp ran) (ran_iff.mp ran')
  exact ⟨b, ran_iff.mpr one, ran_iff.mpr two⟩

#print axioms batch_meets

end K5bBegun
