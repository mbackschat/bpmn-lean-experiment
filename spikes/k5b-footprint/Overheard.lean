module

public import Crossing
public import Waking
public import Mixing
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
import all Crossing
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Kinds
import all Raised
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

/-! # Spike (K5b, sixth pilot): a completion whose write a condition hears

The unit is the third pilot's, and ends otherwise: it offers what it wrote to the open conditions and queues a firing for each that turns true. No law
says that nothing waits (`Model.deaf`). It asks one thing more of the state it starts in, that every open condition is as its variables stand
(`Attuned`), since an offer evaluates each it reaches, and it leaves that so. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Feature.Flow Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bTallied
open Kernel.Laws.State hiding ordered HangsOn Fired Within
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil)
open K5bSignalled (Rim Brim)
open Kernel.Feature.Subscriptions (itemCondition? homeScope offer)
open K5bWaking (conditionReads)
open K5bAccuracy (Wired Upkept Accurate NamesDecide Sorts Owed Minds)
open K5bGeneral (Whole)

local instance waitsOverheard : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u m : State} {v w : UnitKey} {x x' : ScopeOccurrenceId} {entry entry' : ScopeOccurrence} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String}
  {writes writes' : List (String × Value)} {flows flows' : List FlowId} {ref : OccurrenceKey}

/-- **Every open condition is as its variables stand.** -/
def Attuned (ctx : Ctx) (s : State) : Prop := ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger

/-! ## How it ends -/

/-- It journals its transition; the writes it did not offer yet are what it goes on with. -/
def journals (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (flows : List FlowId) (ref : OccurrenceKey) (u : State) : State × List WriteEvent :=
  let r := (u.emit (queued ctx false flows) o.scope (leaveSource o)).recordEnd ref .completed
  (journalDraft v (.idle x) entry.element x r, r.writes.drop r.draft.offered)

/-- What the offer left in its batches is queued under its key, and the draft is closed. -/
def queues (v : UnitKey) (u : State) : State := { u.queueBatch v (fun _ => none) with issuing := .ofRoot .seed, issueNext := 0, reporting := [] }

theorem journals_runs (quiet : Quieted v t) : Runs (Quieted v) (fun u => .ok (journals ctx v x entry o flows ref u)) ⟨Brim v, Brim v⟩ t := by
  refine ⟨fun t' quiet' agree u a ran => ?_, fun _ _ _ _ failed => by cases failed⟩
  cases ran
  have run := agree _ (.rim .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  refine ⟨(journals ctx v x entry o flows ref t').1, congrArg Except.ok (Prod.ext rfl (by simp only [journals, recordEnd_eq, emit_eq, r6, r7])), fun c => ?_⟩
  simp only [journals, recordEnd_eq, emit_eq, journalDraft_eq]
  cases c
  case running => exact ⟨fun _ _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5], fun h => absurd (.rim .running) h⟩
  case transition key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp [Cell.Agree, r7], fun h => absurd (.rim .transition) h⟩
    · exact ⟨fun h => (by cases h with | rim h => cases h; exact absurd rfl same), fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]⟩
  all_goals exact ⟨fun h _ => agree _ h, fun _ => ⟨rfl, rfl⟩⟩

/-- What it queues from. -/
structure Queueing (v : UnitKey) (t : State) : Prop where
  intents : t.batchIntents = []
  issuing : t.issuing = v

theorem queues_runs (left : Queueing v t) : Runs (Queueing v) (fun u => .ok (queues v u, ())) ⟨Brim v, Brim v⟩ t := by
  refine ⟨fun t' left' agree u a ran => ?_, fun _ _ _ _ failed => by cases failed⟩
  cases ran
  have run := agree _ (.rim .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.rim .idled)
  have replaced : ∀ index : Nat, t'.queuedTokens[v.tokenUnit index]? = t.queuedTokens[v.tokenUnit index]? := fun index => agree _ (.token index)
  refine ⟨_, rfl, fun c => ?_⟩
  simp only [queues, queueBatch_grouped_eq, replaced, r3, r4, left.intents, left'.intents, List.isEmpty_nil, ite_true]
  cases c
  case running => exact ⟨fun _ _ => by simp [Cell.Agree, runningOf, r6, r7], fun h => absurd (.rim .running) h⟩
  case signal key =>
    refine ⟨fun h _ => (inserted_getElem? _ _ _).1 (agree _ h), fun unwritten => ?_⟩
    have apart : ∀ x ∈ t.batchSignals.zipIdx, batchKey v (fun _ => none) x.2 ≠ key := fun x _ same => unwritten (same ▸ by rw [batchKey_none rfl]; exact .rim (.signal _))
    exact ⟨(inserted_getElem? (m' := t.queuedSignals) _ _ _).2 apart, (inserted_getElem? (m' := t'.queuedSignals) _ _ _).2 apart⟩
  case token key =>
    refine ⟨fun h _ => (inserted_getElem? _ _ _).1 (agree _ h), fun unwritten => ?_⟩
    have apart : ∀ x ∈ t.batchTokens.zipIdx, v.tokenUnit x.2 ≠ key := fun x _ same => unwritten (same ▸ .token _)
    exact ⟨(inserted_getElem? (m' := t.queuedTokens) _ _ _).2 apart, (inserted_getElem? (m' := t'.queuedTokens) _ _ _).2 apart⟩
  case idled key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp only [Cell.Agree, left.issuing, left'.issuing]; exact idleReport_congr _ report, fun h => absurd (.rim .idled) h⟩
    · exact ⟨fun h => (by cases h with | rim h => cases h; exact absurd rfl same), fun _ => by simp only [Cell.Agree, left.issuing, left'.issuing]; exact ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  all_goals exact ⟨fun h _ => agree _ h, fun _ => ⟨rfl, rfl⟩⟩

/-- **What an offer leaves of the running unit**: firings in its batch of signals, and its draft; no token, no intent and no key of another. -/
structure Offers (s t : State) : Prop where
  signals : ∃ shots, t.batchSignals = s.batchSignals ++ shots ∧ ∀ signal ∈ shots, ∃ key write, signal = .fire key (.condition write)
  tokens : t.batchTokens = s.batchTokens
  intents : t.batchIntents = s.batchIntents
  issuing : t.issuing = s.issuing
  /-- Nothing else changed but what a condition was last seen as and what counts by that. -/
  rest : ∃ openItems reachIn reporting batchSignals draft, t = { s with openItems, reachIn, reporting, batchSignals, draft }
  reached : (∀ (k : ScopeOccurrenceId) inner, s.reachIn[k]? = some inner → inner ≠ ∅) → ∀ (k : ScopeOccurrenceId) inner, t.reachIn[k]? = some inner → inner ≠ ∅

theorem Offers.refl (s : State) : Offers s s := ⟨⟨[], by simp, by simp⟩, rfl, rfl, rfl, ⟨_, _, _, _, _, rfl⟩, id⟩
theorem Offers.trans (one : Offers s t) (two : Offers t u) : Offers s u := by
  obtain ⟨a, one1, a'⟩ := one.signals
  obtain ⟨b, two1, b'⟩ := two.signals
  exact ⟨⟨a ++ b, by rw [two1, one1, List.append_assoc], fun signal inside => (List.mem_append.mp inside).elim (a' signal) (b' signal)⟩, two.tokens.trans one.tokens, two.intents.trans one.intents, two.issuing.trans one.issuing,
    by obtain ⟨_, _, _, _, _, rfl⟩ := one.rest; obtain ⟨_, _, _, _, _, rfl⟩ := two.rest; exact ⟨_, _, _, _, _, rfl⟩, two.reached ∘ one.reached⟩

theorem evaluate_offers {item : OpenItem} {trigger : ConditionTrigger} {fires : Bool} (ran : Feature.Subscriptions.evaluateItem ctx item trigger s = .ok (t, fires)) : Offers s t := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind, pure, Except.pure] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; first | exact .refl _ | (rw [rekindItem_eq]; exact ⟨⟨[], by simp, by simp⟩, rfl, rfl, rfl, ⟨_, _, _, _, _, rfl⟩, fun full => NoEmpty.reachUnmark (NoEmpty.reachMark full)⟩))

theorem written_offers {events : List WriteEvent} (ran : Registry.hooks.written ctx events s = .ok t) : Offers s t := by
  rw [Laws.Registry.hooks_written] at ran
  unfold Feature.Subscriptions.offerWrites at ran
  obtain ⟨⟨u, fired⟩, beside, ran⟩ := Laws.ok_bind ran
  cases ran
  unfold Feature.Subscriptions.offerBeside at beside
  refine Laws.Compensation.foldlM_keeps (fun a : State × List OpenItem => Offers s a.1) _ events _ _ (fun a write c _ held ran => ?_) (Offers.refl s) beside
  obtain ⟨⟨v, struck⟩, walked, ran⟩ := Laws.ok_bind ran
  obtain ⟨⟨firings, dropped⟩, -, ran⟩ := Laws.ok_bind ran
  cases ran
  have toV : Offers s v := by
    refine Laws.Compensation.foldlM_keeps (fun a : State × List OpenItem => Offers s a.1) _ _ (a.1, []) _ (fun b item d _ held ran => ?_) held walked
    obtain ⟨⟨w, fires⟩, evaluated, ran⟩ := Laws.ok_bind ran
    cases ran
    exact held.trans (evaluate_offers evaluated)
  refine toV.trans ?_
  rw [K5bQ3.Offer.fireAll_eq, recordDropped_eq]
  exact ⟨⟨_, rfl, fun signal inside => by obtain ⟨item, _, rfl⟩ := List.mem_map.mp inside; exact ⟨_, _, rfl⟩⟩, rfl, rfl, rfl, ⟨_, _, _, _, _, rfl⟩, id⟩

/-- **How any unit ends that queues tokens alone, whatever it wrote and whoever hears it**: it offers what it wrote, and queues. -/
theorem closes_heard (unlistened : Unlistened ctx) (unreleased : ∀ events u, releases ctx events u = []) {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} (signals : t.batchSignals = []) :
    (conclude Registry.hooks ctx v cause element owner t).map (fun u => { u with reporting := [] }) =
      (Registry.hooks.written ctx (t.writes.drop t.draft.offered) (journalDraft v cause element owner t)).map (queues v) := by
  have none_ : ∀ events u, queueReleases ctx events u = u := fun events u => by simp [queueReleases, unreleased]
  have batch : (journalDraft v cause element owner t).batchSignals = [] := by simp [journalDraft_eq, signals]
  have silent : ∀ (gone : List Occurrence) (u : State), ∃ frames, gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) u = .ok { u with draft := { u.draft with frames } } := fun gone => by
    clear none_ batch signals
    induction gone with
    | nil => exact fun u => ⟨u.draft.frames, rfl⟩
    | cons o rest ih =>
      intro u
      obtain ⟨frames, one⟩ := unlistened.cancelled o u
      obtain ⟨frames', two⟩ := ih { u with draft := { u.draft with frames } }
      exact ⟨frames', by rw [List.foldlM_cons, one]; exact two⟩
  obtain ⟨u, silent, unframed, same⟩ : ∃ u, t.draft.cancelled.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) t = .ok u ∧
      journalDraft v cause element owner u = journalDraft v cause element owner t ∧ u.writes.drop u.draft.offered = t.writes.drop t.draft.offered := by
    obtain ⟨frames, silent⟩ := silent t.draft.cancelled t
    exact ⟨_, silent, by simp only [journalDraft_eq, Draft.transition, State.offerCounted], rfl⟩
  unfold conclude
  simp only [silent, unframed, same, pure, Except.pure, bind, Except.bind, unlistened.processEnd, none_]
  cases offered : Registry.hooks.written ctx (t.writes.drop t.draft.offered) (journalDraft v cause element owner t) with
  | error e => rfl
  | ok r =>
    obtain ⟨shots, batched, shot⟩ := (written_offers offered).signals
    rw [batch, List.nil_append] at batched
    have grouped : shots.mapM (fun signal => groupKey? ctx r (signalWork Registry.hooks ctx signal)) = .ok (shots.map fun _ => none) := by
      clear batched
      induction shots with
      | nil => rfl
      | cons first rest ih =>
        obtain ⟨key, write, rfl⟩ := shot _ (.head _)
        have one : groupKey? ctx r (signalWork Registry.hooks ctx (.fire key (.condition write))) = .ok none := by
          have : finishOf? ctx r (signalWork Registry.hooks ctx (.fire key (.condition write))) = none := by
            unfold finishOf? signalWork; cases ctx.program.options.branchSchedule <;> rfl
          have quiet : readyKey? r (signalWork Registry.hooks ctx (.fire key (.condition write))) = .ok none := by unfold readyKey? signalWork; rfl
          simp only [groupKey?, finishKey?, this, quiet, bind, Except.bind]
        simp only [List.mapM_cons, one, ih fun s inside => shot s (.tail _ inside), bind, Except.bind, pure, Except.pure, List.map_cons]
    have fresh : ∀ (l : List Signal), groupsFresh r (l.map fun _ => none) = true := fun l => by
      induction l with
      | nil => rfl
      | cons _ _ ih => exact ih
    have ordered : writeAheadOfEnd r (shots.map (signalWork Registry.hooks ctx)) = false := by
      clear batched grouped
      induction shots with
      | nil => rfl
      | cons first rest ih =>
        obtain ⟨key, write, rfl⟩ := shot _ (.head _)
        simp only [List.map_cons, writeAheadOfEnd, ih fun s inside => shot s (.tail _ inside), Bool.or_false]; rfl
    have keyless : (fun index : Nat => ((shots.map fun _ => (none : Option UnitKey))[index]?).join) = fun _ => none := by
      funext index; rw [List.getElem?_map]; cases shots[index]? <;> rfl
    simp only [batched, grouped, fresh, ordered, Bool.not_true, Bool.false_eq_true, ite_false, keyless, Except.map, queues]

/-! ## What it writes is owed to each condition that reads it -/

/-- No item waits for the Sub-Process or in what ends with it, so none reads there. -/
theorem home_apart (formed : WellFormed ctx.program s) (bare : Bare x (some o.id) s) (waits : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id)
    {item : OpenItem} (stored : s.openItems[item.id]? = some item) {y : ScopeOccurrenceId} (above : Above (homeScope s item) y) : y ≠ x := fun same => by
  subst same
  rcases (K5bWaking.home_lies formed stored above).2 with outside | hosts
  · exact bare.items _ _ stored (atOrBelow_suffix.mpr outside)
  · obtain ⟨e, found, owns⟩ := hosts.owned
    obtain ⟨e', found', owns', _⟩ := bare.entry
    cases found.symm.trans found'
    have same := Option.some.inj (owns.symm.trans owns')
    have waits := waits _ _ stored
    cases attached : item.attachedTo with
    | none => rw [attached] at same; exact waits.1 same
    | some host => rw [attached] at same waits; exact waits.2 (congrArg some same)

/-- Each owed the running unit's writes or accurate: no item excused. -/
abbrev Paid (ctx : Ctx) (s : State) : Prop := Upkept ctx (fun _ => False) (fun _ _ => False) s

theorem wrote_kept (plain : NamesDecide ctx) (formed : WellFormed ctx.program s) (kept : Paid ctx s) (ran : wrote ctx o writes ref s = .ok t) :
    WellFormed ctx.program t ∧ Paid ctx t ∧ t.writes.map (·.name) = s.writes.map (·.name) ++ writes.map (·.1) ∧ t.draft.offered = s.draft.offered := by
  unfold wrote at ran
  rw [Laws.Registry.hooks_writeOutputs] at ran
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing s with
  | nil => cases ran; exact ⟨formed, kept, by simp, rfl⟩
  | cons first rest ih =>
    rw [List.foldlM_cons] at ran
    cases one : Feature.Data.write ctx (penned ref) o.scope s first with
    | error e => rw [one] at ran; cases ran
    | ok m =>
      rw [one] at ran
      obtain ⟨target, noted, note, rfl⟩ := K5bAccuracy.write_records one rfl
      obtain ⟨facts, rfl⟩ := note
      have formedN := recordWrites_wellFormed formed facts
      have keptN : Paid ctx (s.recordWrites facts) := kept.moved formed formedN (by rw [recordWrites_eq]) (by rw [recordWrites_eq]) (by rw [recordWrites_eq]) (fun _ _ _ _ doom => doom)
        (fun item inside => .inr (by rw [recordWrites_eq] at inside ⊢; exact ⟨inside, rfl, fun _ _ => ⟨rfl, rfl⟩⟩)) (fun sorts => by rw [recordWrites_eq]; exact sorts.same rfl rfl rfl rfl)
      have keptM : Paid ctx ((s.recordWrites facts).setVariable target first.1 first.2) := keptN.wrote formedN plain (K5bAccuracy.setVariable_wrote _ target first.1 first.2) (K5bAccuracy.setVariable_alone _ target first.1 first.2)
        (by rw [setVariable_eq]) (by rw [setVariable_eq]) (fun _ doom => doom) (by rw [setVariable_eq]; exact .same rfl rfl rfl rfl)
      have ops := Proofs.Step.dataOps Proofs.State.operations Proofs.State.stateFacts ctx.program
      have formedM : WellFormed ctx.program ((s.recordWrites facts).setVariable target first.1 first.2) := (Laws.Data.writeOutputs_keeps ops (scope := o.scope) (writes := [first]) (writer := penned ref) formed nofun (by
        unfold Feature.Data.writeOutputs; rw [List.foldlM_cons, one]; rfl)).1
      obtain ⟨formedT, keptT, names, offered⟩ := ih formedM keptM ran
      refine ⟨formedT, keptT, ?_, offered.trans (by rw [setVariable_eq, recordWrites_eq])⟩
      rw [names, setVariable_eq, recordWrites_eq]
      simp

/-- A condition is as its variables stand, or the running unit owes it a write. -/
def Settling (ctx : Ctx) (s : State) : Prop := ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger ∨ Owed ctx s item trigger

theorem Paid.settling (paid : Paid ctx s) : Settling ctx s := fun item inside trigger condition => (paid.each item inside trigger condition).imp id fun rest => rest.resolve_right fun no => no.elim id id

/-- What stands of the state but the scope occurrence that went, its owner's entry and the draft. -/
structure Parts (x : ScopeOccurrenceId) (o : Occurrence) (m t : State) : Prop where
  scopes : ∀ y, y ≠ x → t.scopeMap[y]? = m.scopeMap[y]?
  bindings : ∀ y name, y ≠ x → (Cell.binding y name).Agree m t
  owners : ∀ id, id ≠ o.id → t.owners[id]? = m.owners[id]?
  records : ∀ id, id ≠ o.id → t.occurrenceMap[id]? = m.occurrenceMap[id]?
  items : t.openItems = m.openItems
  clock : t.logicalTimeMs = m.logicalTimeMs

theorem Dry.parts (dry : Dry v x o s m) : Parts x o m (parted ctx x o flows ref m) ∧ (parted ctx x o flows ref m).writes = m.writes ∧ (parted ctx x o flows ref m).draft.offered = m.draft.offered := by
  -- What the removal leaves as it was, read off its cells.
  have runs := parting_runs (ctx := ctx) (last := fun u => .ok (u, ())) (s := m) (writes := []) (x := x) (v := v) (fun t _ => ⟨fun t' _ agree u a ran => by cases ran; exact ⟨t', rfl, fun c => ⟨fun written _ => agree c written, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩,
    fun _ _ _ _ failed => by cases failed⟩) (m := m) { dry with seat := rfl } rfl
  obtain ⟨_, _, cells⟩ := runs.located m { dry with seat := rfl } (fun c _ => .refl c m) _ () rfl
  have still : ∀ c, ¬ Leaving v o.id (key m o) x c → c ≠ .running → c.Agree m ((m.withoutRecord o.id).leaveScope ctx.positionLe x) := fun c away own => ((cells c).2 fun written => by
    rcases written with leaving | written
    · exact away leaving
    · cases written with
      | running => exact own rfl
      | binding _ held => rcases held with all | inside <;> simp [K5bWrites.targets] at *).1
  have items : ((m.withoutRecord o.id).leaveScope ctx.positionLe x).openItems = m.openItems := Std.ExtTreeMap.ext_getElem? fun key => still (.item key) (fun leaving => by
    cases leaving with
    | brim brim => cases brim with | rim rim => cases rim
    | inner kept => cases kept) nofun
  have log : ((m.withoutRecord o.id).leaveScope ctx.positionLe x).writes = m.writes ∧ ((m.withoutRecord o.id).leaveScope ctx.positionLe x).draft.offered = m.draft.offered ∧
      ((m.withoutRecord o.id).leaveScope ctx.positionLe x).logicalTimeMs = m.logicalTimeMs := by
    rw [withoutRecord_eq]; unfold State.leaveScope State.clearInside State.recordCancelled; exact ⟨rfl, rfl, rfl⟩
  have asP : (parted ctx x o flows ref m).scopeMap = ((m.withoutRecord o.id).leaveScope ctx.positionLe x).scopeMap ∧ (parted ctx x o flows ref m).owners = ((m.withoutRecord o.id).leaveScope ctx.positionLe x).owners ∧
      (parted ctx x o flows ref m).variables = ((m.withoutRecord o.id).leaveScope ctx.positionLe x).variables ∧ (parted ctx x o flows ref m).openItems = ((m.withoutRecord o.id).leaveScope ctx.positionLe x).openItems ∧
      (parted ctx x o flows ref m).writes = ((m.withoutRecord o.id).leaveScope ctx.positionLe x).writes ∧ (parted ctx x o flows ref m).draft.offered = ((m.withoutRecord o.id).leaveScope ctx.positionLe x).draft.offered ∧
      (parted ctx x o flows ref m).logicalTimeMs = ((m.withoutRecord o.id).leaveScope ctx.positionLe x).logicalTimeMs ∧ (parted ctx x o flows ref m).occurrenceMap = ((m.withoutRecord o.id).leaveScope ctx.positionLe x).occurrenceMap := by
    unfold parted; rw [recordEnd_eq, emit_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := asP
  refine ⟨⟨fun y other => p1 ▸ still (.scope y) (fun leaving => ?_) nofun, fun y name other => ?_, fun id other => p2 ▸ still (.owners id) (fun leaving => ?_) nofun, fun id other => p8 ▸ still (.record id) (fun leaving => ?_) nofun, p4.trans items, p7.trans log.2.2⟩, p5.trans log.1, p6.trans log.2.1⟩
  · cases leaving with
    | brim brim => cases brim with | rim rim => cases rim
    | inner kept => cases kept; exact other rfl
  · have := still (.binding y name) (fun leaving => by
      cases leaving with
      | brim brim => cases brim with | rim rim => cases rim
      | inner kept => cases kept; exact other rfl) nofun
    simp only [Cell.Agree, p3] at this ⊢; exact this
  · generalize at_ : Cell.owners id = c at leaving
    cases leaving with
    | brim brim => cases brim with | rim rim => cases rim <;> cases at_ | token => cases at_
    | owners => exact other (Cell.owners.inj at_)
    | inner kept => cases kept <;> cases at_
    | _ => cases at_
  · generalize at_ : Cell.record id = c at leaving
    cases leaving with
    | brim brim => cases brim with | rim rim => cases rim <;> cases at_ | token => cases at_
    | record => exact other (Cell.record.inj at_)
    | inner kept => cases kept <;> cases at_
    | _ => cases at_

/-- An item that waits for nothing of the Sub-Process has its home where it had it. -/
theorem Parts.home (parts : Parts x o m t) (formed : WellFormed ctx.program m) (bare : Bare x (some o.id) m) (waits : ∀ (key : ItemKey) item, m.openItems[key]? = some item → key.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id)
    {item : OpenItem} (stored : m.openItems[item.id]? = some item) : homeScope t item = homeScope m item := by
  have other : Kernel.Feature.Subscriptions.homeOwner item ≠ o.id := fun same => by
    have waits := waits _ _ stored
    unfold Kernel.Feature.Subscriptions.homeOwner at same
    cases attached : item.attachedTo with
    | none => rw [attached] at same; exact waits.1 same
    | some host => rw [attached] at same waits; exact waits.2 (congrArg some same)
  refine K5bQ3.Offer.homeScope_seen fun c reads => ?_
  cases reads with
  | owners => exact parts.owners _ other
  | @scope k inside =>
    refine parts.scopes k fun same => ?_
    subst same
    obtain ⟨e, found, owns⟩ := Option.bind_eq_some_iff.mp ((formed.owners.members _ k).mp (Std.ExtTreeMap.mem_keys.mp inside))
    obtain ⟨e', found', owns', _⟩ := bare.entry
    cases found.symm.trans found'
    exact other (Option.some.inj (owns.symm.trans owns'))

/-- **What the unit's removal and its tokens change, no condition that stands reads.** -/
theorem parted_settling (wired : Wired ctx) (dry : Dry v x o s m) (formed : WellFormed ctx.program m) (settling : Settling ctx m) : Settling ctx (parted ctx x o flows ref m) := by
  obtain ⟨parts, writes, offered⟩ := dry.parts (ctx := ctx) (flows := flows) (ref := ref)
  generalize parted ctx x o flows ref m = t at *
  intro item inside trigger condition
  rw [parts.items] at inside
  have stored : m.openItems[item.id]? = some item := by
    obtain ⟨key, found⟩ := mem_itemList.mp inside
    rw [formed.distinct.items _ _ found]; exact found
  have home := parts.home formed dry.bare dry.waits stored
  have apart := fun {y} above => home_apart (y := y) formed dry.bare dry.waits stored above
  rcases settling item inside trigger condition with (plain | ⟨detail, value, kind, last, reads⟩) | ⟨write, waits, minds, to⟩
  · exact .inl (.inl plain)
  · refine .inl (.inr ⟨detail, value, kind, last, ?_⟩)
    rw [← reads, home]
    refine K5bQ3.Offer.predicateHolds_reads wired.declared fun c reads => ?_
    cases reads with
    | clock => exact parts.clock
    | seen seen =>
      cases seen with
      | scope above => exact parts.scopes _ (apart above)
      | binding above _ => exact parts.bindings _ _ (apart above)
  · refine .inr ⟨write, by rw [writes, offered]; exact waits, minds, ?_⟩
    unfold offer at to ⊢
    rw [home, inSubtree_seen (s := m) (s' := t) fun y above => parts.scopes y (apart above)]
    exact to

/-! ## The unit -/

/-- What the unit starts from: the third pilot's premises, and every open condition as its variables stand. -/
structure Tuned (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (s u : State) : Prop where
  at_ : At ctx v x entry o s u
  found : u.scopeMap[x]? = some entry
  attuned : Attuned ctx u
  sorts : Sorts ctx u

/-- **What the completion touches where conditions hear it**: the third pilot's cells, and what offering its names touches. -/
def heardCells (ctx : Ctx) (v : UnitKey) (o : Occurrence) (x : ScopeOccurrenceId) (writes : List (String × Value)) (s : State) : Foot where
  reads c := (closerCells v o x writes s).reads c ∨ (offerCells ctx (wakes ctx (writes.map (·.1))) True s).reads c
  writes c := (closerCells v o x writes s).writes c ∨ (offerCells ctx (wakes ctx (writes.map (·.1))) True s).writes c

theorem heard_covers (c : Cell) (written : (heardCells ctx v o x writes s).writes c) (keyed : ¬ c.Scan) : (heardCells ctx v o x writes s).reads c :=
  written.imp (closer_covers c · keyed) (offer_covers c · keyed)

/-- The state it journals from and the one it offers in are well-formed. -/
theorem parted_formed (wired : Wired ctx) (frame : Frame ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (found : s.scopeMap[x]? = some entry) (ran : wrote ctx o writes (key s o) (begins v s) = .ok m) :
    WellFormed ctx.program (parted ctx x o flows (key s o) m) ∧ WellFormed ctx.program (journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m)) := by
  have steps := closer_steps (v := v) wired frame closes.idles
  have run := closes.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have formedB : WellFormed ctx.program (begins v s) := enterUnit_wellFormed closes.rest.formed closes.idles.unrun fun index => by
    cases tabled : s.issued[Issue.fresh s.issuing index]? with
    | none => rfl
    | some slot => have := closes.rest.formed.issuer.below index slot tabled; omega
  have framed : Laws.Step.Framed WellFormed (begins v s) ctx.program (begins v s) := ⟨formedB, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  have framed1 := Laws.Step.completeIdleScope_keeps (Proofs.Step.registered_framing.contract _) Proofs.State.stateFacts framed (mem_scopeList.mpr ⟨x, found⟩) steps.idle
  have framed2 := Laws.Step.absorb_keeps (Proofs.Step.registered_framing.body _) (Proofs.Step.registered_framing.pipeline _) framed1 (steps.done m ran).1
  refine ⟨framed2.1, ?_⟩
  have fresh : (parted ctx x o flows (key s o) m).transitions.contains v = false := by rw [framed2.2.1.1]; exact closes.idles.unrun
  rw [journalDraft_eq]
  exact Proofs.Step.registered_framing.phases.journal _ _ v _ framed2.1 (Laws.State.getElem?_of_contains fresh) (Laws.State.transition_started ..) (Laws.State.transition_ended ..)

/-- The state its writes are offered in. -/
structure Offering (ctx : Ctx) (v : UnitKey) (writes : List (String × Value)) (j : State) : Prop where
  formed : WellFormed ctx.program j
  ready : ∀ events : List WriteEvent, events.map (·.name) = writes.map (·.1) → Readied (fun _ => false) ctx events j
  queueing : Queueing v j

/-- What the unit does until it offers. -/
abbrev before (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (writes : List (String × Value)) (flows : List FlowId) : State → Except Failure (State × List WriteEvent) :=
  andThen (fun u => .ok (u, key u o)) fun ref => andThen (fun u => .ok (begins v u, ())) fun _ => andThen (lift (wrote ctx o writes ref)) fun _ => parting ctx x o fun u => .ok (journals ctx v x entry o flows ref u)

theorem before_eq : before ctx v x entry o writes flows s = (wrote ctx o writes (key s o) (begins v s)).map fun m =>
    (journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m), (parted ctx x o flows (key s o) m).writes.drop (parted ctx x o flows (key s o) m).draft.offered) := by
  cases ran : wrote ctx o writes (key s o) (begins v s) <;> simp [before, andThen, lift, ran, Except.map, journals, parted]

/-- What stands where it offers. -/
structure Journalled (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (o : Occurrence) (writes : List (String × Value)) (s j : State) (events : List WriteEvent) : Prop where
  offering : Offering ctx v writes j
  settling : ∀ item ∈ itemList j.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx j item trigger ∨ ∃ write ∈ events, Minds trigger write ∧ offer ctx j write item = some (item, trigger)
  names : events.map (·.name) = writes.map (·.1)
  items : j.openItems = s.openItems

theorem before_journalled (wired : Wired ctx) (frame : Frame ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (found : s.scopeMap[x]? = some entry) (attuned : Attuned ctx s) (sorts : Sorts ctx s) {j : State} {events : List WriteEvent}
    (ran : before ctx v x entry o writes flows s = .ok (j, events)) : Journalled ctx v x o writes s j events := by
  rw [before_eq] at ran
  cases wrote_ : wrote ctx o writes (key s o) (begins v s) with
  | error e => rw [wrote_] at ran; cases ran
  | ok m =>
    rw [wrote_] at ran
    cases ran
    have run := closes.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    have formedB : WellFormed ctx.program (begins v s) := enterUnit_wellFormed closes.rest.formed closes.idles.unrun fun index => by
      cases tabled : s.issued[Issue.fresh s.issuing index]? with
      | none => rfl
      | some slot => have := closes.rest.formed.issuer.below index slot tabled; omega
    have paid : Paid ctx (begins v s) := ⟨by show s.draft.offered ≤ _; rw [run.2.2.2.2.2.2]; exact Nat.zero_le _, fun item inside trigger condition => .inl ((attuned item inside trigger condition).reads rfl rfl rfl rfl), sorts.same rfl rfl rfl rfl⟩
    obtain ⟨formedM, paidM, names, offered⟩ := wrote_kept wired.admits.plain formedB paid wrote_
    have dry : Dry v x o s m := Wet.dry (ctx := ctx) (entry := entry) (writes := writes) (ref := key s o) ⟨s, ⟨closes, rfl⟩, wrote_⟩
    obtain ⟨parts, log, mark⟩ := dry.parts (ctx := ctx) (flows := flows) (ref := key s o)
    have settled := parted_settling (flows := flows) (ref := key s o) wired dry formedM paidM.settling
    obtain ⟨formedP, formedJ⟩ := parted_formed (flows := flows) wired frame closes found wrote_
    have names' : ((parted ctx x o flows (key s o) m).writes.drop (parted ctx x o flows (key s o) m).draft.offered).map (·.name) = writes.map (·.1) := by
      rw [log, mark, offered, show (begins v s).draft.offered = 0 by show s.draft.offered = 0; rw [run.2.2.2.2.2.2], List.drop_zero, names, show (begins v s).writes = [] from run.2.2.2.2.2.1]; rfl
    have quieted := dry.quieted ctx.positionLe
    have settling : ∀ item ∈ itemList (journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m)).openItems, ∀ trigger, itemCondition? ctx item = some trigger →
        Accurate ctx (journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m)) item trigger ∨ ∃ write ∈ (parted ctx x o flows (key s o) m).writes.drop (parted ctx x o flows (key s o) m).draft.offered,
          Minds trigger write ∧ offer ctx (journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m)) write item = some (item, trigger) := fun item inside trigger condition => by
      rw [journalDraft_eq] at inside ⊢
      exact (settled item inside trigger condition).imp (·.reads rfl rfl rfl rfl) fun ⟨write, waits, minds, to⟩ => ⟨write, waits, minds, (K5bAccuracy.offer_congr (by rfl) (by rfl) write item).trans to⟩
    refine ⟨⟨formedJ, fun events same item trigger stands _ condition asleep => ?_, ?_⟩, settling, names', ?_⟩
    · by_cases plain : item.kind.view.conditional.isSome = true
      · refine (settling item (mem_itemList.mpr ⟨_, stands⟩) trigger condition).imp id fun ⟨write, waits, minds, _⟩ => ?_
        have : wakes ctx (events.map (·.name)) item = true := wakes_iff.mpr ⟨plain, trigger, condition, write.name, by rw [same, ← names']; exact List.mem_map_of_mem waits, minds⟩
        rw [asleep] at this; cases this
      · exact .inl (.inl (by simpa using plain))
    · rw [journalDraft_eq]; unfold parted; rw [recordEnd_eq, emit_eq]; exact ⟨quieted.intents, quieted.issuing⟩
    · rw [journalDraft_eq]
      obtain ⟨_, _, _, shape⟩ := (wrote_penned wrote_).same
      exact parts.items.trans (by rw [shape])

/-- **An offer once the Sub-Process has gone asks nothing it did not ask before**: no item that hears the writes stood in what went. -/
theorem offer_before (closes : Closes ctx v x entry o s) (items : t.openItems = s.openItems) (still : ∀ c, ¬ (closerCells v o x writes s).writes c → c.Agree s t) {W : OpenItem → Bool} :
    (∀ c, (offerCells ctx W True t).reads c → (offerCells ctx W True s).reads c) ∧ ∀ c, (offerCells ctx W True t).writes c → (offerCells ctx W True s).writes c := by
  have formed := closes.rest.formed
  have woken : ∀ {item}, Woken W t item → Woken W s item := fun ⟨stood, awake⟩ => ⟨items ▸ stood, awake⟩
  have other : ∀ {item}, Woken W s item → Kernel.Feature.Subscriptions.homeOwner item ≠ o.id := fun {item} woken same => by
    have waits := closes.waits _ _ woken.1
    unfold Kernel.Feature.Subscriptions.homeOwner at same
    cases attached : item.attachedTo with
    | none => rw [attached] at same; exact waits.1 same
    | some host => rw [attached] at same waits; exact waits.2 (congrArg some same)
  have owners : ∀ {item}, Woken W s item → t.owners[Kernel.Feature.Subscriptions.homeOwner item]? = s.owners[Kernel.Feature.Subscriptions.homeOwner item]? := fun {item} woken => still (.owners _) fun written => by
    rcases written with leaving | written
    · generalize at_ : Cell.owners _ = c at leaving
      cases leaving with
      | brim brim => cases brim with | rim rim => cases rim <;> cases at_ | token => cases at_
      | owners => exact other woken (Cell.owners.inj at_)
      | inner kept => cases kept <;> cases at_
      | _ => cases at_
    · cases written
  have back : ∀ {item c}, Woken W s item → K5bQ3.Offer.HomeReads t item c → K5bQ3.Offer.HomeReads s item c := fun {item c} woken reads => by
    cases reads with
    | owners => exact .owners
    | scope inside => rw [Std.ExtTreeMap.getD_eq_getD_getElem?, owners woken, ← Std.ExtTreeMap.getD_eq_getD_getElem?] at inside; exact .scope inside
  have home : ∀ {item}, Woken W s item → homeScope t item = homeScope s item := fun {item} woken => K5bQ3.Offer.homeScope_seen fun c reads => by
    cases reads with
    | owners => exact owners woken
    | @scope k inside =>
      refine still (.scope k) fun written => ?_
      rcases written with leaving | written
      · have same : k = x := by
          cases leaving with
          | brim brim => cases brim with | rim rim => cases rim
          | inner kept => cases kept; rfl
        subst same
        obtain ⟨e, found, owns⟩ := Option.bind_eq_some_iff.mp ((formed.owners.members _ k).mp (Std.ExtTreeMap.mem_keys.mp inside))
        obtain ⟨e', found', owns', _⟩ := closes.bare.entry
        cases found.symm.trans found'
        exact other woken (Option.some.inj (owns.symm.trans owns'))
      · cases written
  refine ⟨fun c reads => ?_, fun c written => ?_⟩
  · cases reads with
    | running => exact .running
    | clock => exact .clock
    | instanceId => exact .instanceId
    | scan yes => exact .scan yes
    | entry stood => exact .entry (woken stood)
    | home stood reads => exact .home (woken stood) (back (woken stood) reads)
    | above stood above => exact .above (woken stood) (home (woken stood) ▸ above)
    | deep stood above => exact .deep (woken stood) above
    | binding stood condition above held => exact .binding (woken stood) condition (home (woken stood) ▸ above) held
    | record stood => exact .record (woken stood)
    | @named item occurrence y stood record above =>
      refine .named (woken stood) (occurrence := occurrence) ?_ above
      have : t.occurrenceMap[item.id.occurrence]? = s.occurrenceMap[item.id.occurrence]? := still (.record _) fun written => by
        rcases written with leaving | written
        · generalize at_ : Cell.record _ = c at leaving
          cases leaving with
          | brim brim => cases brim with | rim rim => cases rim <;> cases at_ | token => cases at_
          | record => exact (closes.waits _ _ (woken stood).1).1 (Cell.record.inj at_)
          | inner kept => cases kept <;> cases at_
          | _ => cases at_
        · cases written
      exact this ▸ record
  · cases written with
    | running => exact .running
    | entry stood => exact .entry (woken stood)
    | scan stood conditional met => exact .scan (woken stood) conditional met

/-- The unit, in its three parts. -/
theorem heard_eq (wired : Wired ctx) (frame : Frame ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) :
    ∃ h : Failure → Failure, lift (tally ctx v x entry) s = (andThen (before ctx v x entry o writes flows) (fun events => andThen (lift (Registry.hooks.written ctx events)) fun _ u => .ok (queues v u, ())) s).mapError h := by
  have steps := closer_steps (v := v) wired frame closes.idles
  have made := before_eq (ctx := ctx) (v := v) (x := x) (entry := entry) (o := o) (writes := writes) (flows := flows) (s := s)
  unfold andThen
  rw [made]
  cases ran : wrote ctx o writes (key s o) (begins v s) with
  | error e => obtain ⟨e', failed⟩ := steps.fails e ran; exact ⟨fun _ => e', by unfold lift; rw [failed]; rfl⟩
  | ok m =>
    obtain ⟨-, h, same⟩ := steps.done m ran
    refine ⟨h, ?_⟩
    unfold lift
    rw [same, closes_heard (v := v) (K5bSilent.silent wired.stage.admitted) frame.unreleased (parted_quiet closes.rest.running ran)]
    simp only [Except.map]
    cases Registry.hooks.written ctx ((parted ctx x o flows (key s o) m).writes.drop (parted ctx x o flows (key s o) m).draft.offered) (journalDraft v (.idle x) entry.element x (parted ctx x o flows (key s o) m)) <;> rfl

theorem Tuned.formed (tuned : Tuned ctx v x entry o s u) : Closes ctx v x entry o u := tuned.at_.closes

/-- **The whole unit runs in its cells, whoever hears it.** -/
theorem heard_held [Std.TransCmp ctx.issuerOrder] (wired : Wired ctx) (frame : Frame ctx o header payload type_ writes flows) (tuned : Tuned ctx v x entry o s s) :
    Runs (Tuned ctx v x entry o s) (lift (tally ctx v x entry)) (heardCells ctx v o x writes s) s := by
  refine Runs.relabel ?_ tuned fun u held => heard_eq wired frame held.at_.closes
  have closes := tuned.at_.closes
  have through := closer_through (writes := writes) (last := fun ref u => .ok (journals ctx v x entry o flows ref u)) (fun _ _ => journals_runs) closes
  refine Runs.next (Then := Offering ctx v writes) heard_covers ((through.on tuned (fun _ held => held.at_) fun _ _ => rfl).widen (fun _ => .inl) (fun _ => .inl) heard_covers) tuned (fun j events ran => ?_)
    fun u j events held _ ran => (before_journalled wired frame held.at_.closes held.found held.attuned held.sorts ran).offering
  have there := before_journalled wired frame closes tuned.found tuned.attuned tuned.sorts ran
  obtain ⟨_, ran', cells⟩ := through.located s tuned.at_ (fun c _ => .refl c s) j events ran
  obtain ⟨reads, written⟩ := offer_before (W := wakes ctx (writes.map (·.1))) closes there.items fun c unwritten => ((cells c).2 unwritten).1
  have offers := written_runs wired.declared wired.edge events there.offering.formed (there.offering.ready events there.names)
  rw [there.names] at offers
  refine Runs.next (Then := Queueing v) heard_covers ((offers.on (Fewer := Offering ctx v writes) there.offering (fun _ held => ⟨held.formed, held.ready events there.names⟩) fun _ _ => rfl).widen (fun c read => .inr (reads c read)) (fun c write => .inr (written c write)) heard_covers) there.offering
    (fun t _ made => ?_) fun u t _ held _ made => ?_
  · have offered := written_offers (lift_ok.mp made)
    exact (queues_runs ⟨offered.intents.trans there.offering.queueing.intents, offered.issuing.trans there.offering.queueing.issuing⟩).widen (fun _ read => .inl (.inl (.brim read))) (fun _ write => .inl (.inl (.brim write))) heard_covers
  · have offered := written_offers (lift_ok.mp made)
    exact ⟨offered.intents.trans held.queueing.intents, offered.issuing.trans held.queueing.issuing⟩

end K5bClosers

#print axioms K5bClosers.heard_held
