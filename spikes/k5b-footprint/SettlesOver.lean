module

public import SignalledOver
import all SignalledOver
import all Unit
import all Breaks
import all Stages
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Draft
import all Kernel.Step
import all Kernel.Step.Commit

/-! # Spike (K5b, repricing): a signal's unit that absorbs its completion and queues tokens

`signal_unit` asks that the signal's work queues no token and that nothing is left to absorb. A completion queues the tokens of its outflow, and a
begin whose batch ends as one lone completion runs that completion too (`Step.absorb`). Here the unit's work is both, `settled`. -/

@[expose] public section

namespace K5bSignalledOver

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Proofs.Concurrency (QuietHooks)
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil queueReleases_eq)

variable {hooks : Hooks} {ctx : Ctx} {s t : State} {v : UnitKey} {next : Signal}

/-- What the signal does, and the lone completion it leaves. -/
def settled (hooks : Hooks) (ctx : Ctx) (next : Signal) (u : State) : Outcome := (dispatchSignal hooks ctx next u).bind (absorb hooks ctx 0)

/-- What it leaves: the signals and tokens it queued, no intent and no write. -/
structure Filled (batch : List Signal) (tokens : List Token) (t : State) : Prop where
  signals : t.batchSignals = batch
  tokens : t.batchTokens = tokens
  intents : t.batchIntents = []
  unwritten : t.writes = []

structure Settles (hooks : Hooks) (ctx : Ctx) (v : UnitKey) (next : Signal) (Body Asks : State → Prop) (batch : List Signal) (tokens : List Token) : Prop where
  leaves : ∀ u t, Body u → settled hooks ctx next u = .ok t → Filled batch tokens t ∧ t.issuing = v ∧ Asks t
  journals : Journals Asks
  ungrouped : Ungrouped hooks ctx Asks batch

/-- The cells of the unit's own that its ends touch, its tokens among them. -/
inductive Brim (v : UnitKey) : Cell → Prop where
  | rim {c} : Rim v c → Brim v c
  | token (index) : Brim v (.token (v.tokenUnit index))

theorem Brim.owns {c : Cell} (brim : Brim v c) : Owns v c := by
  cases brim with
  | rim rim => exact rim.owns
  | token => constructor

theorem filled_runs {batch : List Signal} {tokens : List Token} (left : Filled batch tokens t) (issuing : t.issuing = v) :
    Runs (fun u => Filled batch tokens u ∧ u.issuing = v) (fun u => .ok (ended v next u, ())) ⟨Brim v, Brim v⟩ t := by
  refine ⟨fun t' held' agree u a ran => ?_, fun _ _ _ _ failed => by cases failed⟩
  cases ran
  obtain ⟨left', issuing'⟩ := held'
  have run := agree _ (.rim .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.rim .idled)
  have replaced : ∀ index : Nat, t'.queuedTokens[v.tokenUnit index]? = t.queuedTokens[v.tokenUnit index]? := fun index => agree _ (.token index)
  refine ⟨_, rfl, fun c => ?_⟩
  simp only [ended, queueBatch_grouped_eq, journalDraft_eq, left.signals, left'.signals, left.tokens, left'.tokens, left.intents, left'.intents, List.isEmpty_nil, ite_true, replaced]
  cases c
  case running => exact ⟨fun _ _ => rfl, fun h => absurd (.rim .running) h⟩
  case transition key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp [Cell.Agree, r7], fun h => absurd (.rim .transition) h⟩
    · exact ⟨fun h => (by cases h with | rim h => cases h; exact absurd rfl same), fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]⟩
  case signal key =>
    refine ⟨fun h _ => (inserted_getElem? _ _ _).1 (agree _ h), fun unwritten => ?_⟩
    have apart : ∀ x ∈ batch.zipIdx, batchKey v (fun _ => none) x.2 ≠ key := fun x _ same => unwritten (same ▸ by rw [batchKey_none rfl]; exact .rim (.signal _))
    exact ⟨(inserted_getElem? (m' := t.queuedSignals) _ _ _).2 apart, (inserted_getElem? (m' := t'.queuedSignals) _ _ _).2 apart⟩
  case token key =>
    refine ⟨fun h _ => (inserted_getElem? _ _ _).1 (agree _ h), fun unwritten => ?_⟩
    have apart : ∀ x ∈ tokens.zipIdx, v.tokenUnit x.2 ≠ key := fun x _ same => unwritten (same ▸ .token _)
    exact ⟨(inserted_getElem? (m' := t.queuedTokens) _ _ _).2 apart, (inserted_getElem? (m' := t'.queuedTokens) _ _ _).2 apart⟩
  case idled key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp only [Cell.Agree, issuing, issuing']; exact idleReport_congr _ report, fun h => absurd (.rim .idled) h⟩
    · exact ⟨fun h => (by cases h with | rim h => cases h; exact absurd rfl same), fun _ => by simp only [Cell.Agree, issuing, issuing']; exact ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  all_goals exact ⟨fun h _ => agree _ h, fun _ => ⟨rfl, rfl⟩⟩

/-- The unit is its three stages, whatever it absorbs. -/
theorem settled_stages (quiet : QuietHooks hooks ctx) (unjobbed : Unmarked ctx.program) (unseeded : v ≠ .ofRoot .seed) {Body Asks : State → Prop} {batch : List Signal} {tokens : List Token} (settles : Settles hooks ctx v next Body Asks batch tokens) {u : State}
    (site : Site ctx v next u) (at_ : Body (taken v u)) : ∃ h : Failure → Failure, lift (act hooks ctx v next) u =
      (andThen (fun u => .ok (taken v u, ())) (fun _ => andThen (lift (settled hooks ctx next)) fun _ t => .ok (ended v next t, ())) u).mapError h := by
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  refine ⟨locate (none <|> v.parent?.bind fun (parent, _) => u.transitions[parent]?.bind (·.element)), ?_⟩
  have unmarked := fun a b => Laws.Step.deferred_unmarked (unjobbed) a b
  have micro : microStep hooks ctx v (.signal (signalName next)) none State.root (dispatchSignal hooks ctx next) { u with queuedSignals := u.queuedSignals.erase v } =
      ((settled hooks ctx next (taken v u)).bind fun t => conclude hooks ctx v (.signal (signalName next)) none State.root t).mapError
        (locate (none <|> v.parent?.bind fun (parent, _) => u.transitions[parent]?.bind (·.element))) := by
    unfold microStep settled
    dsimp only
    have before : u.batchSignals.length = 0 := by rw [run.2.2.2.1]; rfl
    rw [ite_eq_right (by rw [site.unrun, beq_eq_false_iff_ne.mpr unseeded]; exact Bool.false_ne_true)]
    simp only [unmarked, before]
    show Except.mapError _ ((dispatchSignal hooks ctx next (taken v u)).bind _) = _
    cases dispatchSignal hooks ctx next (taken v u) <;> rfl
  show (act hooks ctx v next u).map (·, ()) = _
  unfold act runEnabled
  dsimp only
  rw [micro]
  cases ran : settled hooks ctx next (taken v u) with
  | error e => simp [andThen, lift, ran, bind, Except.bind, Except.map, Except.mapError]
  | ok t =>
    obtain ⟨left, _, asks⟩ := settles.leaves _ t at_ ran
    have concluded := conclude_batch (v := v) (next := next) quiet settles.journals settles.ungrouped left.signals left.unwritten asks
    simp only [Except.bind, andThen, lift, ran, Except.map]
    cases ends : conclude hooks ctx v (.signal (signalName next)) none State.root t with
    | error e => rw [ends] at concluded; cases concluded
    | ok w =>
      rw [ends] at concluded
      simp only [Except.map, Except.ok.injEq] at concluded
      simp [bind, Except.bind, pure, Except.pure, Except.mapError, concluded]

/-- What the unit reads and writes: its own cells, its tokens among them, and what its work does. -/
def brimming (v : UnitKey) (F : Foot) : Foot := ⟨fun c => Brim v c ∨ F.reads c, fun c => Brim v c ∨ F.writes c⟩

/-- **A queued signal's whole unit, whatever it absorbs and however many tokens it queues.** -/
theorem settled_unit (quiet : QuietHooks hooks ctx) (unjobbed : Unmarked ctx.program) (unseeded : v ≠ .ofRoot .seed) {Start Body Asks : State → Prop} {batch : List Signal} {tokens : List Token} {F : Foot}
    (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (starts : ∀ s, Start s → Site ctx v next s ∧ Body (taken v s)) (holds : Start s)
    (body : Runs Body (lift (settled hooks ctx next)) F (taken v s)) (settles : Settles hooks ctx v next Body Asks batch tokens) :
    Runs Start (lift (act hooks ctx v next)) (brimming v F) s := by
  have covers' : ∀ c, (brimming v F).writes c → ¬ c.Scan → (brimming v F).reads c := fun c wrote keyed => wrote.imp id fun wrote => covers c wrote keyed
  refine Runs.relabel ?_ holds fun u held => settled_stages quiet unjobbed unseeded settles (starts u held).1 (starts u held).2
  obtain ⟨site, at_⟩ := starts s holds
  refine Runs.next (Then := Body) covers' (((taken_runs site.rest.running).on holds (fun u at_ => (starts u at_).1.rest.running) fun _ _ => rfl).widen (fun _ rim => .inl (.rim rim)) (fun _ rim => .inl (.rim rim)) covers') holds ?_
    fun u t a held _ ran => by cases ran; exact (starts u held).2
  intro t a ran
  cases ran
  refine Runs.next (Then := fun u => Filled batch tokens u ∧ u.issuing = v) covers' (body.widen (fun _ => .inr) (fun _ => .inr) covers') at_ ?_ fun u t _ held _ ran =>
    ⟨(settles.leaves u t held (lift_ok.mp ran)).1, (settles.leaves u t held (lift_ok.mp ran)).2.1⟩
  intro t _ ran
  obtain ⟨left, issuing, _⟩ := settles.leaves _ t at_ (lift_ok.mp ran)
  exact (filled_runs left issuing).widen (fun _ => .inl) (fun _ => .inl) covers'


end K5bSignalledOver
