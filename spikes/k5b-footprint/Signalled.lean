module

public import Unit
public import Breaks
public import Stages
public import EqualCompact
import all Kernel.State
import all Kernel.Laws.IL.Reads
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Summarized
import all Kernel.State.Draft
import all Kernel.Step
import all Kernel.Step.Stale
import all Kernel.Step.Release
import all Kernel.Step.Finish
import all Kernel.Step.Commit
import all Kernel.Step.Context
import all Kernel.Registry
import all Kernel.Feature.Subscriptions.Conditions

/-! # Spike (K5b, repricing): the whole unit of a queued signal

`Unit.lean` composed the unit of a token that queues no signal. A signal's unit takes its signal, runs what it does and queues a batch of its
own; nothing here depends on which signal it is (`signal_unit`). -/

@[expose] public section

namespace K5bSignalled

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit
open Kernel.Laws.State hiding ordered HangsOn
open K5bAccuracy (Wired)
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil queueReleases_eq)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {next : Signal}

/-- What the unit starts from: at rest, its signal queued and none of its work done. -/
structure Site (ctx : Ctx) (v : UnitKey) (next : Signal) (s : State) : Prop where
  rest : Rested ctx.program s
  queued : s.queuedSignals[v]? = some next
  unrun : s.transitions.contains v = false

/-- What it starts from once its signal is taken. -/
def taken (v : UnitKey) (s : State) : State := { s with queuedSignals := s.queuedSignals.erase v, issuing := v, issueNext := 0 }

theorem taken_agree {c : Cell} (running : c ≠ .running) (own : c ≠ .signal v) : c.Agree s (taken v s) := by
  cases c
  case running => exact absurd rfl running
  case signal unit =>
    have : v ≠ unit := fun same => own (same ▸ rfl)
    simp [Cell.Agree, taken, Std.ExtTreeMap.getElem?_erase, this]
  all_goals rfl

theorem taken_formed (site : Site ctx v next s) : WellFormed ctx.program (taken v s) := by
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  refine enterUnit_wellFormed (unqueue_wellFormed site.rest.formed v) site.unrun fun index => ?_
  cases found : s.issued[Issue.fresh s.issuing index]? with
  | none => rfl
  | some slot => have := site.rest.formed.issuer.below index slot found; omega

/-- What a body leaves that offered no write: the signals `batch` queued, and no token or intent. -/
structure Batched (batch : List Signal) (t : State) : Prop where
  signals : t.batchSignals = batch
  tokens : t.batchTokens = []
  intents : t.batchIntents = []
  unwritten : t.writes = []

/-- How it ends: its transition, and the batch under its key. -/
def ended (v : UnitKey) (next : Signal) (t : State) : State :=
  { (journalDraft v (.signal (signalName next)) none State.root t).queueBatch v (fun _ => none) with issuing := .ofRoot .seed, issueNext := 0, reporting := [] }

/-- The batch groups none of its signals and queues no change ahead of an end, wherever `Asks` holds. -/
structure Ungrouped (ctx : Ctx) (Asks : State → Prop) (batch : List Signal) : Prop where
  keys : ∀ t, Asks t → ∀ signal ∈ batch, groupKey? ctx t (signalWork Registry.hooks ctx signal) = .ok none
  ordered : ∀ t, writeAheadOfEnd t (batch.map (signalWork Registry.hooks ctx)) = false

/-- `Asks` reads nothing journalling changes. -/
def Journals (Asks : State → Prop) : Prop := ∀ v cause element owner t, Asks t → Asks (journalDraft v cause element owner t)

theorem conclude_batch (unlistened : Unlistened ctx) {Asks : State → Prop} (journals : Journals Asks) {batch : List Signal} (ungrouped : Ungrouped ctx Asks batch)
    (signals : t.batchSignals = batch) (unwritten : t.writes = []) (asks : Asks t) :
    (conclude Registry.hooks ctx v (.signal (signalName next)) none State.root t).map (fun u => { u with reporting := [] }) = .ok (ended v next t) := by
  have quiet : Registry.hooks.written ctx [] (journalDraft v (.signal (signalName next)) none State.root t) = .ok (journalDraft v (.signal (signalName next)) none State.root t) := by
    rw [Laws.Registry.hooks_written]
    unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside
    rfl
  have none_ : ∀ u, queueReleases ctx ([] : List WriteEvent) u = u := fun u => by simp [queueReleases, releases]
  have queued : (journalDraft v (.signal (signalName next)) none State.root t).batchSignals = batch := by simp [journalDraft_eq, signals]
  have grouped : batch.mapM (fun signal => groupKey? ctx (journalDraft v (.signal (signalName next)) none State.root t) (signalWork Registry.hooks ctx signal)) = .ok (batch.map fun _ => none) := by
    have keys := ungrouped.keys _ (journals v (.signal (signalName next)) none State.root t asks)
    clear quiet none_ queued signals ungrouped
    induction batch with
    | nil => rfl
    | cons first rest ih =>
      simp only [List.mapM_cons, keys first (.head _), ih fun s inside => keys s (.tail _ inside), bind, Except.bind, pure, Except.pure, List.map_cons]
  have fresh : ∀ (u : State) (l : List Signal), groupsFresh u (l.map fun _ => none) = true := fun u l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have keyless : (fun index : Nat => ((batch.map fun _ => (none : Option UnitKey))[index]?).join) = fun _ => none := by
    funext index; rw [List.getElem?_map]; cases batch[index]? <;> rfl
  have silent : ∀ (gone : List Occurrence) (u : State), ∃ frames, gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) u = .ok { u with draft := { u.draft with frames } } := fun gone => by
    clear quiet none_ queued grouped fresh keyless signals unwritten asks ungrouped
    induction gone with
    | nil => exact fun u => ⟨u.draft.frames, rfl⟩
    | cons o rest ih =>
      intro u
      obtain ⟨frames, one⟩ := unlistened.cancelled o u
      obtain ⟨frames', two⟩ := ih { u with draft := { u.draft with frames } }
      exact ⟨frames', by rw [List.foldlM_cons, one]; exact two⟩
  obtain ⟨u, silent, unframed, unwritten⟩ : ∃ u, t.draft.cancelled.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) t = .ok u ∧
      journalDraft v (.signal (signalName next)) none State.root u = journalDraft v (.signal (signalName next)) none State.root t ∧ u.writes = [] := by
    obtain ⟨frames, silent⟩ := silent t.draft.cancelled t
    exact ⟨_, silent, by simp only [journalDraft_eq, Draft.transition, State.offerCounted], unwritten⟩
  unfold conclude
  simp only [silent, unframed, pure, Except.pure, bind, Except.bind, unlistened.processEnd, unwritten, List.drop_nil, quiet, none_, queued, grouped, fresh, ungrouped.ordered, Bool.not_true, Bool.false_eq_true, ite_false, keyless]
  simp [Except.map, ended]

/-- The unit as an action on the state: its reports are emptied after it, as the closure does before the next one. -/
def act (ctx : Ctx) (v : UnitKey) (next : Signal) (s : State) : Outcome :=
  (runEnabled Registry.hooks ctx (.signal v next v) s).map fun made => { made.2 with reporting := [] }

/-- The few of the unit's own cells that taking its signal and ending touch, whatever the signal does. -/
inductive Rim (v : UnitKey) : Cell → Prop where
  | running : Rim v .running
  | taking : Rim v (.signal v)
  | transition : Rim v (.transition v)
  | idled : Rim v (.idled v)
  | signal (index) : Rim v (.signal (v.signalUnit index))

theorem Rim.owns {c : Cell} (rim : Rim v c) : Owns v c := by cases rim <;> constructor

/-- **The end runs in the unit's own cells.** -/
theorem ended_runs {batch : List Signal} (left : Batched batch t) (issuing : t.issuing = v) :
    Runs (fun u => Batched batch u ∧ u.issuing = v) (fun u => .ok (ended v next u, ())) ⟨Rim v, Rim v⟩ t := by
  refine ⟨fun t' held' agree u a ran => ?_, fun _ _ _ _ failed => by cases failed⟩
  cases ran
  obtain ⟨left', issuing'⟩ := held'
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ .idled
  refine ⟨_, rfl, fun c => ?_⟩
  simp only [ended, queueBatch_grouped_eq, journalDraft_eq, left.signals, left'.signals, left.tokens, left'.tokens, left.intents, left'.intents, List.isEmpty_nil, ite_true, List.zipIdx_nil, List.foldl_nil]
  cases c
  case running => exact ⟨fun _ _ => rfl, fun h => absurd .running h⟩
  case transition key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp [Cell.Agree, r7], fun h => absurd .transition h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]⟩
  case signal key =>
    refine ⟨fun h _ => (inserted_getElem? _ _ _).1 (agree _ h), fun unwritten => ?_⟩
    have apart : ∀ x ∈ batch.zipIdx, batchKey v (fun _ => none) x.2 ≠ key := fun x _ same => unwritten (same ▸ by rw [batchKey_none rfl]; exact .signal _)
    exact ⟨(inserted_getElem? (m' := t.queuedSignals) _ _ _).2 apart, (inserted_getElem? (m' := t'.queuedSignals) _ _ _).2 apart⟩
  case idled key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp only [Cell.Agree, issuing, issuing']; exact idleReport_congr _ report, fun h => absurd .idled h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => by simp only [Cell.Agree, issuing, issuing']; exact ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  all_goals exact ⟨fun h _ => agree _ h, fun _ => ⟨rfl, rfl⟩⟩

/-- **Taking the signal runs in the unit's own cells.** -/
theorem taken_runs (rest : AtRest s) : Runs AtRest (fun u => .ok (taken v u, ())) ⟨Rim v, Rim v⟩ s := by
  refine ⟨fun s' rest' agree t a ran => ?_, fun _ _ _ e ran => by cases ran⟩
  cases ran
  refine ⟨_, rfl, fun c => ⟨fun own _ => ?_, fun unwritten => ?_⟩⟩
  · by_cases running : c = .running
    · subst running
      simp only [AtRest, runningOf, Prod.mk.injEq] at rest rest'
      simp [Cell.Agree, runningOf, taken, rest, rest']
    by_cases signal : c = .signal v
    · subst signal; simp [Cell.Agree, taken]
    exact (taken_agree running signal).symm.trans ((agree c own).trans (taken_agree running signal))
  · have apart : c ≠ .running ∧ c ≠ .signal v := ⟨fun same => unwritten (same ▸ .running), fun same => unwritten (same ▸ .taking)⟩
    exact ⟨taken_agree apart.1 apart.2, taken_agree apart.1 apart.2⟩

/-- What a signal's unit reads and writes: its own cells, and what the signal does. -/
def around (v : UnitKey) (F : Foot) : Foot := ⟨fun c => Rim v c ∨ F.reads c, fun c => Rim v c ∨ F.writes c⟩

/-- What the signal's own work owes of its unit, for one batch: that it leaves the batch alone, and nothing to absorb. -/
structure Works (ctx : Ctx) (v : UnitKey) (next : Signal) (Body Asks : State → Prop) (batch : List Signal) : Prop where
  leaves : ∀ u t, Body u → dispatchSignal Registry.hooks ctx next u = .ok t → Batched batch t ∧ t.issuing = v ∧ Asks t
  lone : ∀ t, Batched batch t → absorb Registry.hooks ctx 0 t = .ok t
  journals : Journals Asks
  ungrouped : Ungrouped ctx Asks batch

/-- The unit is its three stages. -/
theorem stages (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) {Body Asks : State → Prop} {batch : List Signal} (works : Works ctx v next Body Asks batch) {u : State}
    (site : Site ctx v next u) (at_ : Body (taken v u)) : ∃ h : Failure → Failure, lift (act ctx v next) u =
      (andThen (fun u => .ok (taken v u, ())) (fun _ => andThen (lift (dispatchSignal Registry.hooks ctx next)) fun _ t => .ok (ended v next t, ())) u).mapError h := by
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  refine ⟨locate (none <|> v.parent?.bind fun (parent, _) => u.transitions[parent]?.bind (·.element)), ?_⟩
  have unmarked := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have micro : microStep Registry.hooks ctx v (.signal (signalName next)) none State.root (dispatchSignal Registry.hooks ctx next) { u with queuedSignals := u.queuedSignals.erase v } =
      ((dispatchSignal Registry.hooks ctx next (taken v u)).bind fun t => (absorb Registry.hooks ctx 0 t).bind fun t => conclude Registry.hooks ctx v (.signal (signalName next)) none State.root t).mapError
        (locate (none <|> v.parent?.bind fun (parent, _) => u.transitions[parent]?.bind (·.element))) := by
    unfold microStep
    dsimp only
    have before : u.batchSignals.length = 0 := by rw [run.2.2.2.1]; rfl
    rw [ite_eq_right (by rw [site.unrun, beq_eq_false_iff_ne.mpr unseeded]; exact Bool.false_ne_true)]
    simp only [unmarked, before]
    rfl
  show (act ctx v next u).map (·, ()) = _
  unfold act runEnabled
  dsimp only
  rw [micro]
  cases ran : dispatchSignal Registry.hooks ctx next (taken v u) with
  | error e => simp [andThen, lift, ran, bind, Except.bind, Except.map, Except.mapError]
  | ok t =>
    obtain ⟨left, _, asks⟩ := works.leaves _ t at_ ran
    have concluded := conclude_batch (v := v) (next := next) (K5bSilent.silent wired.stage.admitted) works.journals works.ungrouped left.signals left.unwritten asks
    simp only [Except.bind, works.lone t left, andThen, lift, ran, Except.map]
    cases ends : conclude Registry.hooks ctx v (.signal (signalName next)) none State.root t with
    | error e => rw [ends] at concluded; cases concluded
    | ok w =>
      rw [ends] at concluded
      simp only [Except.map, Except.ok.injEq] at concluded
      simp [bind, Except.bind, pure, Except.pure, Except.mapError, concluded]

/-- **A queued signal's whole unit runs in its own cells and those its signal touches.** -/
theorem signal_unit (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) {Start Body Asks : State → Prop} {batch : List Signal} {F : Foot}
    (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (starts : ∀ s, Start s → Site ctx v next s ∧ Body (taken v s)) (holds : Start s)
    (body : Runs Body (lift (dispatchSignal Registry.hooks ctx next)) F (taken v s)) (works : Works ctx v next Body Asks batch) :
    Runs Start (lift (act ctx v next)) (around v F) s := by
  have covers' : ∀ c, (around v F).writes c → ¬ c.Scan → (around v F).reads c := fun c wrote keyed => wrote.imp id fun wrote => covers c wrote keyed
  refine Runs.relabel ?_ holds fun u held => stages wired unseeded works (starts u held).1 (starts u held).2
  obtain ⟨site, at_⟩ := starts s holds
  refine Runs.next (Then := Body) covers' (((taken_runs site.rest.running).on holds (fun u at_ => (starts u at_).1.rest.running) fun _ _ => rfl).widen (fun _ => .inl) (fun _ => .inl) covers') holds ?_
    fun u t a held _ ran => by cases ran; exact (starts u held).2
  intro t a ran
  cases ran
  refine Runs.next (Then := fun u => Batched batch u ∧ u.issuing = v) covers' (body.widen (fun _ => .inr) (fun _ => .inr) covers') at_ ?_ fun u t _ held _ ran =>
    ⟨(works.leaves u t held (lift_ok.mp ran)).1, (works.leaves u t held (lift_ok.mp ran)).2.1⟩
  intro t _ ran
  obtain ⟨left, issuing, _⟩ := works.leaves _ t at_ (lift_ok.mp ran)
  exact (ended_runs left issuing).widen (fun _ => .inl) (fun _ => .inl) covers'

/-- Where it ran, it ended what its signal's work left. -/
theorem act_ended (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) {Body Asks : State → Prop} {batch : List Signal} (works : Works ctx v next Body Asks batch)
    (site : Site ctx v next s) (at_ : Body (taken v s)) (ran : act ctx v next s = .ok t) : ∃ left, dispatchSignal Registry.hooks ctx next (taken v s) = .ok left ∧ Batched batch left ∧ t = ended v next left := by
  obtain ⟨h, same⟩ := stages wired unseeded works site at_
  rw [(lift_ok (a := ())).mpr ran] at same
  cases made : dispatchSignal Registry.hooks ctx next (taken v s) with
  | error e => simp [andThen, lift, made, Except.map, Except.mapError] at same
  | ok left =>
    simp only [andThen, lift, made, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at same
    exact ⟨left, rfl, (works.leaves _ left at_ made).1, same.1⟩

/-- It is one of the relation's steps, its reports emptied after it. -/
theorem act_steps (queued : s.queuedSignals[v]? = some next) (ran : act ctx v next s = .ok t) :
    ∃ raw, Laws.Step.FireStep .free Registry.hooks ctx v s raw ∧ t = { raw with reporting := [] } := by
  unfold act runEnabled at ran
  dsimp only at ran
  cases made : microStep Registry.hooks ctx v (.signal (signalName next)) none State.root (dispatchSignal Registry.hooks ctx next) { s with queuedSignals := s.queuedSignals.erase v } with
  | error e => rw [made] at ran; cases ran
  | ok raw => rw [made] at ran; cases ran; exact ⟨raw, .signal queued made, rfl⟩

theorem ended_running : runningOf (ended v next s) = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  simp [runningOf, ended, queueBatch_grouped_eq, journalDraft_eq]

theorem ended_compact (at_ : Compact s) : Compact (ended v next s) := by
  have ends := queueBatch_compact (journalDraft_compact at_ v (.signal (signalName next)) none State.root) v fun _ => none
  exact ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩

/-- The end touches the journal, the queues and the running batch alone. -/
theorem ended_same : (ended v next s).scopeMap = s.scopeMap ∧ (ended v next s).owners = s.owners ∧ (ended v next s).instanceId = s.instanceId ∧ (ended v next s).openItems = s.openItems ∧
    (ended v next s).occurrenceMap = s.occurrenceMap ∧ (ended v next s).slots = s.slots ∧ (ended v next s).issuing = .ofRoot .seed := by
  simp [ended, queueBatch_grouped_eq, journalDraft_eq]

/-- With no token in the running batch, the queue of tokens is what it was. -/
theorem ended_tokens (none_ : s.batchTokens = []) : (ended v next s).queuedTokens = s.queuedTokens := by
  simp [ended, queueBatch_grouped_eq, journalDraft_eq, none_]

end K5bSignalled
