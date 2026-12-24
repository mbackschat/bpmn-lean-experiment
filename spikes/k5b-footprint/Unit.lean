module

public import Plain
public import Jobs
public import EqualWrite
public import EqualSettled
public import EqualTask
public import Thrown
public import Silent
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Order
import all Kernel.Step.Stale
import all Kernel.Step.Release
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Commit
import all Kernel.Step.Context
import all Kernel.State.Token
import all Kernel.State.Summarized
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Step.Begin
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Subscriptions

/-! # Spike (K5b, measurement 1 of the repricing): one real unit, from its hooks to its footprint at the start

A token arrives at an element that stands its `asyncBefore` as a job. The unit takes its token, opens, stands the job and concludes. This is
the smallest unit of the plain class; what is generic here (`Runs.relabel`, `Plain.step`, the opening and the quiet end) serves each. -/

@[expose] public section

namespace K5bUnit

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bLeaves K5bOpens K5bJobs K5bCarried K5bPlain
open Kernel.Laws.State hiding ordered HangsOn
open K5bAccuracy (Wired)
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil queueReleases_eq)

local instance : K5bAccuracy.Waits := .all

abbrev Foot := Kernel.Proofs.Concurrency.Equal.Footprint

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## Generic -/

/-- A run whose failures are relabelled, and which is another's where it holds. -/
theorem _root_.K5bOffered.Runs.relabel {α : Type} {Holds : State → Prop} {f g : State → Except Failure (State × α)} {F : Foot} (runs : Runs Holds g F s) (holds : Holds s)
    (same : ∀ s', Holds s' → ∃ h : Failure → Failure, f s' = (g s').mapError h) : Runs Holds f F s := by
  obtain ⟨h, here⟩ := same s holds
  refine ⟨fun s' at_ agree t a ran => ?_, fun s' at_ agree e ran => ?_⟩ <;> obtain ⟨h', there⟩ := same s' at_
  · obtain ⟨t', ran', cells⟩ := runs.located s' at_ agree t a (mapError_ok' (here ▸ ran))
    exact ⟨t', by rw [there, ran']; rfl, cells⟩
  · cases first : g s with
    | ok => rw [here, first] at ran; cases ran
    | error e' =>
      obtain ⟨e'', ran'⟩ := runs.fails s' at_ agree e' first
      exact ⟨h' e'', by rw [there, ran']; rfl⟩

/-- **One hook of a plain unit, carried to the unit's start.** It asks of the state before the hook that it is well formed and `Seated`. -/
theorem step {names : ElementId → String → Prop} {program : Program} {effect : Effect} {t t' : State} (plain : Plain v s effect) (formed : WellFormed program s) (untabled : Untabled v s)
    (idle : s.issuing = .ofRoot .seed) (runless : s.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅)
    (told : ∀ c, ¬ c.Agree s t → Wrote names program v s effect c) (formed' : WellFormed program t) (seated : Seated names program v s effect t) (issuing : t.issuing = v)
    {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Foot} {a : α} (holds : Holds t) (runs : Runs Holds f F t) (tells : Told names program v t effect F)
    (ran : f t = .ok (t', a)) : Told names program v s effect F ∧ ∀ c, ¬ c.Agree s t' → Wrote names program v s effect c :=
  (plain.made formed untabled told formed' runless seated).next plain formed untabled told issuing idle holds runs tells ran

/-- What a unit starts from once its token is taken. -/
def opened (v : UnitKey) (s : State) : State := { s.takeToken v with issuing := v, issueNext := 0 }

theorem opened_told {names : ElementId → String → Prop} {program : Program} {effect : Effect} (c : Cell) (changed : ¬ c.Agree s (opened v s)) : Wrote names program v s effect c := by
  cases c
  case running => exact .own .running
  case token unit =>
    by_cases same : v = unit
    · subst same; exact .own .taken
    · exact absurd (by simp [Cell.Agree, opened, takeToken_eq, Std.ExtTreeMap.getElem?_erase, same]) changed
  case idled unit =>
    by_cases same : v = unit
    · subst same; exact .own .idled
    · exact absurd (by simp only [Cell.Agree, opened, takeToken_eq]; exact idleReport_other _ _ same) changed
  all_goals exact absurd (by simp [Cell.Agree, opened, takeToken_eq, seatIn]) changed

/-- Nothing the unit issued stands as it opens. -/
theorem opened_seated {names : ElementId → String → Prop} {program : Program} {effect : Effect} (formed : WellFormed program s) (untabled : Untabled v s) :
    Seated names program v s effect (opened v s) := by
  have records : (opened v s).occurrenceMap = s.occurrenceMap := by simp [opened, takeToken_eq]
  have scopes : (opened v s).scopeMap = s.scopeMap := by simp [opened, takeToken_eq]
  have items : (opened v s).openItems = s.openItems := by simp [opened, takeToken_eq]
  have slots : (opened v s).slots = s.slots := by simp [opened, takeToken_eq]
  refine ⟨fun id o found own => ?_, fun x entry found _ entered => ?_, fun key i found => ⟨i, items ▸ found, .inl rfl⟩, fun i own wakes => ?_, fun id entry found own => ?_⟩
  · rw [records, of_new formed untabled own] at found; cases found
  · rw [scopes] at found; exact absurd entered (unentered formed untabled (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))
  · exact absurd own (item_old formed untabled (items ▸ wakes.stands))
  · rw [slots, unissued_held formed untabled own] at found; cases found

/-! ## The token that stands a job -/

section job

variable (ctx) (v) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (element : ElementId)

/-- What the unit starts from: at rest, its token queued and none of its work done. -/
structure Site (s : State) : Prop where
  rest : Rested ctx.program s
  queued : s.queuedTokens[v]? = some (.flow flow scope source)
  unrun : s.transitions.contains v = false

/-- What it runs in once it is open. -/
structure Open (t : State) : Prop where
  numbered : Numbered v none t
  stands : scope ∈ t.scopeMap
  written : Written t
  unwritten : t.writes = []

/-- The one job it stands. -/
abbrev stood : Opened := jobOne ctx scope none (element, .before (some flow))

/-- What it reads and writes: its own cells, and what standing the job does. -/
def cells (s : State) : Foot where
  reads c := Owns v c ∨ RunReads v (JobReads scope) [stood ctx flow scope element] (opened v s) c
  writes c := Owns v c ∨ RunWrites v [stood ctx flow scope element] (opened v s) c

/-- How it ends. -/
def ended (t : State) : State := { writeEnded ctx v (.arrive flow) (some element) scope t with reporting := [] }

end job

variable {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId}

theorem opened_formed (unseeded : v ≠ .ofRoot .seed) (site : Site ctx v flow scope source s) : WellFormed ctx.program (opened v s) := by
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have formed := untoken_wellFormed site.rest.formed v
  refine enterUnit_wellFormed formed (by simpa [takeToken_eq] using site.unrun) fun index => ?_
  have next : (s.takeToken v).issueNext = 0 := by simp [takeToken_eq, run]
  cases found : (s.takeToken v).issued[Issue.fresh (s.takeToken v).issuing index]? with
  | none => rfl
  | some slot => have := formed.issuer.below index slot found; omega

theorem opened_open (unseeded : v ≠ .ofRoot .seed) (site : Site ctx v flow scope source s) : Open v scope (opened v s) := by
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  refine ⟨⟨Opening.of (opened_formed unseeded site), fun _ no => by cases no⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have := queued_stands site.rest.formed site.queued
    simpa [opened, takeToken_eq] using this
  all_goals simp [opened, takeToken_eq, r4, r5, r6, r7]

theorem subscribe_kept (t : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) (released : Option FlowSource) :
    let u := (t.openSubscription kind element scope site released).1
    u.batchSignals = t.batchSignals ∧ u.batchIntents = t.batchIntents ∧ u.draft.cancelled = t.draft.cancelled ∧ u.writes = t.writes := by
  dsimp only
  rw [openSubscription_eq t kind element scope site released, putItem_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Standing the job leaves the batches, the writes and the draft's removals. -/
theorem stood_open {t t' : State} (open_ : Open v scope t) (ran : (stood ctx flow scope element).step t = .ok t') : Open v scope t' := by
  obtain ⟨opening, still⟩ := step_keeps open_.numbered.opening ran
  have parts : t'.batchSignals = t.batchSignals ∧ t'.batchIntents = t.batchIntents ∧ t'.draft.cancelled = t.draft.cancelled ∧ t'.writes = t.writes := by
    unfold Opened.step at ran
    cases picked : (stood ctx flow scope element).pick t with
    | error => rw [picked] at ran; cases ran
    | ok found =>
      rw [picked] at ran
      cases found with
      | none => cases ran; exact ⟨rfl, rfl, rfl, rfl⟩
      | some made => cases ran; exact subscribe_kept t _ _ _ _ _
  exact ⟨open_.numbered.still opening still, still.scopes ▸ open_.stands, ⟨parts.1.trans open_.written.signals, parts.2.1.trans open_.written.intents, parts.2.2.1.trans open_.written.cancelled⟩, parts.2.2.2.trans open_.unwritten⟩

/-- A unit that wrote nothing ends by its transition and the tokens it queued. -/
theorem conclude_quiet (unlistened : Unlistened ctx) {t : State} (open_ : Open v scope t) : conclude Registry.hooks ctx v (.arrive flow) (some element) scope t = .ok (writeEnded ctx v (.arrive flow) (some element) scope t) := by
  obtain ⟨signals, intents, cancelled⟩ := open_.written
  have quiet : Registry.hooks.written ctx [] (journalDraft v (.arrive flow) (some element) scope t) = .ok (journalDraft v (.arrive flow) (some element) scope t) := by
    rw [Laws.Registry.hooks_written]
    unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside
    rfl
  have none_ : ∀ u, releases ctx ([] : List WriteEvent) u = [] := fun u => by simp [releases]
  have batch : (journalDraft v (.arrive flow) (some element) scope t).batchSignals = [] := by simp [journalDraft_eq, signals]
  have fresh : ∀ u : State, groupsFresh u [] = true := groupsFresh_nil
  unfold conclude
  simp only [cancelled, List.foldlM_nil, pure, Except.pure, bind, Except.bind, unlistened.processEnd, open_.unwritten, List.drop_nil, quiet, queueReleases_eq, none_, batch, List.map_nil,
    List.append_nil, List.mapM_nil, fresh, writeAheadOfEnd, writeEnded, Bool.not_true, Bool.false_eq_true, ite_false]
  have groups : (fun index : Nat => (([] : List (Option UnitKey))[index]?).join) = fun _ => none := by funext index; rfl
  simp only [groups]

/-- **The unit is its three stages**: it opens, stands the job and ends quietly. -/
theorem unit_stages (wired : Wired ctx) (unlistened : Unlistened ctx) (unseeded : v ≠ .ofRoot .seed) (target : ctx.program.target? flow = some element) (marked : (ctx.program.element? element).any (·.jobBefore) = true)
    (s : State) (site : Site ctx v flow scope source s) : ∃ h : Failure → Failure, lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s =
      (andThen (fun s => .ok (opened v s, ())) (fun _ => andThen (lift (stood ctx flow scope element).step) fun _ t => .ok (ended ctx v flow scope element t, ())) s).mapError h := by
  have open_ := opened_open unseeded site
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have unrun : (s.takeToken v).transitions.contains v = false := by simpa [takeToken_eq] using site.unrun
  have before : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, r4]
  have here : requireScope (opened v s) scope = .ok () := by
    unfold requireScope
    have stands : (opened v s).stands scope = true := by
      unfold State.stands State.scopeOf?
      obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
      rw [found]
      simp [Option.filter, (opened_formed unseeded site).distinct.scopesKeyed _ _ found]
    rw [stands]; rfl
  have body : arrive Registry.hooks ctx flow scope source (opened v s) = (stood ctx flow scope element).step (opened v s) := by
    unfold arrive takeFlow
    simp only [target, here, unlistened.take, bind, Except.bind, pure, Except.pure]
    simp [marked, here, Laws.Registry.hooks_standBefore, Feature.Flow.standBefore, openJob_step]
  refine ⟨locate (some element <|> v.parent?.bind fun (parent, _) => (s.takeToken v).transitions[parent]?.bind (·.element)), ?_⟩
  unfold tokenUnit moveToken microStep
  simp only [target, unrun, beq_eq_false_iff_ne.mpr unseeded, Bool.or_false, Bool.false_eq_true, ite_false, Laws.Step.deferred_unmarked (K5bThrown.unmarked wired), before]
  unfold lift
  dsimp only
  rw [if_neg (by rw [unrun]; exact Bool.false_ne_true)]
  change Except.map _ (Except.map _ (Except.mapError _ ((arrive Registry.hooks ctx flow scope source (opened v s)).bind _))) = _
  rw [body, List.length_eq_zero_iff.mp before]
  cases ran : (stood ctx flow scope element).step (opened v s) with
  | error e => simp [andThen, ran, bind, Except.bind, Except.map, Except.mapError]
  | ok t =>
    have after := stood_open open_ ran
    have absorbed : absorb Registry.hooks ctx 0 t = .ok t := by unfold absorb; simp [after.written.signals]
    simp [andThen, ran, bind, Except.bind, Except.map, Except.mapError, absorbed, conclude_quiet unlistened after, ended]

/-- What opening reads and writes. -/
inductive Opens (v : UnitKey) : Cell → Prop where
  | running : Opens v .running
  | taken : Opens v (.token v)
  | idled : Opens v (.idled v)

abbrev AtRest (s : State) : Prop := runningOf s = (.ofRoot .seed, 0, [], [], [], [], {})

/-- **Opening is local to three of the unit's own cells**: it takes the unit's token and makes it the issuer. -/
theorem opened_runs (rest : AtRest s) : Runs AtRest (fun s => .ok (opened v s, ())) ⟨Opens v, Opens v⟩ s := by
  refine ⟨fun s' rest' agree t a ran => ?_, fun _ _ _ e ran => by cases ran⟩
  cases ran
  have token := agree _ .taken
  have report := agree _ .idled
  simp only [Cell.Agree] at token report
  simp only [AtRest, runningOf, Prod.mk.injEq] at rest rest'
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rest
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := rest'
  refine ⟨_, rfl, fun c => ?_⟩
  simp only [opened, takeToken_eq]
  cases c
  case running => exact ⟨fun _ _ => by simp [Cell.Agree, runningOf, *], fun h => absurd .running h⟩
  case token unit =>
    by_cases same : v = unit
    · subst same; exact ⟨fun _ _ => by simp [Cell.Agree], fun h => absurd .taken h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same], by simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]⟩⟩
  case idled unit =>
    by_cases same : v = unit
    · subst same; exact ⟨fun _ _ => by simp only [Cell.Agree]; rw [token]; exact idleReport_congr _ report, fun h => absurd .idled h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  all_goals exact ⟨fun h => (nomatch h), fun _ => ⟨rfl, rfl⟩⟩

/-- The end of a unit that wrote nothing runs in the unit's own cells. -/
theorem ended_runs {t : State} (open_ : Open v scope t) : Runs (Open v scope) (fun t => .ok (ended ctx v flow scope element t, ())) ⟨Owns v, Owns v⟩ t := by
  refine ⟨fun t' open' agree u a ran => ?_, fun _ _ _ e ran => by cases ran⟩
  cases ran
  have issuing := open_.numbered.opening.issuing
  have writes : ∀ c, EndWrites v t c → Owns v c := fun c wrote => by
    cases wrote with
    | running => exact .running
    | transition => exact .transition
    | release index => rw [Laws.State.batchKey_none rfl]; exact .signal _
    | token index => exact .token index
    | idled => rw [issuing]; exact .idled
  have none_ : ∀ id, releasableAt ctx t.writes id = false := fun id => by rw [open_.unwritten]; rfl
  obtain ⟨u', ran', cells⟩ := (writeEnded_local (ctx := ctx) (unit := v) (cause := .arrive flow) (element := some element) (owner := scope)).at open_.written t' open'.written (fun c read => by
    cases read with
    | own wrote => exact agree c (writes c wrote)
    | releases read =>
      cases read with
      | held => simp only [Cell.Agree]; ext id entry; simp [Std.ExtTreeMap.getElem?_filter, releasable, none_]
      | record _ may => rw [none_] at may; cases may
      | scope _ may => rw [none_] at may; cases may) _ _ rfl
  cases ran'
  have quiet : ∀ (c : Cell) (x y : State), c.Agree x y → c.Agree { x with reporting := [] } { y with reporting := [] } := fun c x y same => by cases c <;> exact same
  have left : ∀ (c : Cell) (x y : State), c.Agree x y → c.Agree x { y with reporting := [] } := fun c x y same => by cases c <;> exact same
  refine ⟨_, rfl, fun c => ⟨fun own scan => ?_, fun unwritten => ?_⟩⟩
  · by_cases wrote : EndWrites v t c
    · exact quiet c _ _ ((cells c).1 wrote scan)
    · have := (cells c).2 wrote
      exact quiet c _ _ (this.1.symm.trans ((agree c own).trans this.2))
  · have := (cells c).2 fun wrote => unwritten (writes c wrote)
    exact ⟨left c _ _ this.1, left c _ _ this.2⟩

theorem plain_job : Plain v s (choosingEffect ⟨scope, element⟩ {}) :=
  ⟨fun _ no => absurd no id, fun _ no => absurd no id, fun _ no => no, fun _ no => absurd no id⟩

/-- **One real unit, end to end.** The token that stands its element's `asyncBefore` runs in the cells it names, and an account that places the
element, at the state the unit starts in, tells them all. -/
theorem unit_held (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (target : ctx.program.target? flow = some element)
    (marked : (ctx.program.element? element).any (·.jobBefore) = true) (site : Site ctx v flow scope source s)
    (runless : s.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) :
    Runs (Site ctx v flow scope source) (lift (tokenUnit Registry.hooks ctx v (.flow flow scope source))) (cells ctx v flow scope element s) s ∧
      Told (conditionReads ctx) ctx.program v s (choosingEffect ⟨scope, element⟩ {}) (cells ctx v flow scope element s) := by
  have open_ := opened_open unseeded site
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have untabled := untabled_of site.rest.formed run.1 site.unrun unseeded
  have unlistened := K5bSilent.silent wired.stage.admitted
  have covers : ∀ c, (cells ctx v flow scope element s).writes c → ¬ c.Scan → (cells ctx v flow scope element s).reads c := fun c wrote keyed =>
    wrote.imp id fun wrote => run_covers c wrote keyed
  have ownR : ∀ c, Opens v c → (cells ctx v flow scope element s).reads c := fun c own => .inl (by cases own <;> constructor)
  have ownW : ∀ c, Opens v c → (cells ctx v flow scope element s).writes c := fun c own => .inl (by cases own <;> constructor)
  constructor
  · refine Runs.relabel ?_ site fun s' site' => unit_stages wired unlistened unseeded target marked s' site'
    refine Runs.next (Then := Open v scope) covers (((opened_runs site.rest.running).on site (fun _ at_ => at_.rest.running) fun _ _ => rfl).widen ownR ownW covers) site ?_ ?_
    · intro t a ran
      cases ran
      refine Runs.next (Then := Open v scope) covers (((step_runs (jobOne_seen wired scope none (element, .before (some flow))) (fun _ at_ => at_.opening) open_.numbered).on open_
        (fun _ at_ => at_.numbered) fun _ _ => rfl).widen (fun _ => .inr) (fun _ => .inr) covers) open_ ?_ ?_
      · intro t a ran
        exact (ended_runs (stood_open open_ (lift_ok.mp ran))).widen (fun _ => .inl) (fun _ => .inl) covers
      · exact fun t' _ _ held _ ran => stood_open held (lift_ok.mp ran)
    · intro s' t a site' _ ran
      cases ran
      exact opened_open unseeded site'
  · obtain ⟨-, tells, -⟩ := standBefore_held wired element (some flow) scope open_.numbered open_.stands
    have made : Made (conditionReads ctx) ctx.program v s (choosingEffect ⟨scope, element⟩ {}) (opened v s) := plain_job.made site.rest.formed untabled opened_told (opened_formed unseeded site) runless (opened_seated site.rest.formed untabled)
    have back := made.tells plain_job site.rest.formed untabled opened_told rfl run.1 tells
    exact ⟨fun c wrote => wrote.elim .own (back.writes c), fun c read => read.elim .own (back.reads c)⟩

#print axioms unit_held

end K5bUnit
