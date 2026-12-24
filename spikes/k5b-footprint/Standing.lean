module

public import Batches
public import Pair
import all Batches
import all Pair
import all Jobs
import all Opens
import all Unit
import all Mixed
import all Crosses
import all Signalled
import all EqualCompact
import all EqualSettled
import all EqualWrite
import all Kernel.State
import all Kernel.State.Items
import all Kernel.Step
import all Kernel.Laws.Step

/-! # Spike (K5b, second trial): what a token that stands a job leaves, beside signals

`Pair` proves the unit beside other tokens alone, where no signal is queued. Between two stretches signals wait, so what the unit leaves is
said here field by field. -/

@[expose] public section

namespace K5bStanding

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bLeaves K5bOpens K5bUnit K5bWaking
open Kernel.Laws.State hiding ordered HangsOn
open K5bAccuracy (Wired)

variable {ctx : Ctx} {s t : State} {v : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId}

/-- **One reservation with one item, both the unit's own**, and its token gone. -/
structure Stood (v : UnitKey) (scope : ScopeOccurrenceId) (element : ElementId) (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  slots : t.slots = s.slots
  variables : t.variables = s.variables
  tokens : t.queuedTokens = s.queuedTokens.erase v
  items : ∃ item : OpenItem, item.id.occurrence = ⟨scope, element, .fresh v 0⟩ ∧ item.attachedTo = none ∧ t.openItems = s.openItems.insert item.id item
  records : ∃ o, t.occurrenceMap = s.occurrenceMap.insertIfNew ⟨scope, element, .fresh v 0⟩ o
  compact : Compact t
  quiet : t.reporting = []
  running : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})

theorem job_stood (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (target : ctx.program.target? flow = some element)
    (marked : (ctx.program.element? element).any (·.jobBefore) = true) (site : Site ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) : Stood v scope element s t := by
  have unlistened := K5bSilent.silent wired.stage.admitted
  obtain ⟨_, stages⟩ := unit_stages wired unlistened unseeded target marked s site
  have whole : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [stages] at whole
  cases stood_ : (stood ctx flow scope element).step (opened v s) with
  | error e => simp [andThen, lift, stood_, Except.map, Except.mapError] at whole
  | ok w =>
    have open_ := stood_open (opened_open unseeded site) stood_
    simp only [andThen, lift, stood_, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole
    subst whole
    have compact : Compact (ended ctx v flow scope element w) := by
      have at_ : Compact (opened v s) := by
        have taken := takeToken_compact site.rest.compact v
        exact ⟨taken.busyCount, taken.calledIn, taken.offerRounds, taken.tokensIn, taken.reachIn, taken.registry⟩
      have ends := writeEnded_compact ((K5bPair.step_leaves stood_).1 at_) ctx v (.arrive flow) (some element) scope
      exact ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩
    have none_ : releases ctx w.writes w = [] := by rw [open_.unwritten]; simp [releases]
    have quiet : (ended ctx v flow scope element w).reporting = [] := rfl
    have running : runningOf (ended ctx v flow scope element w) = (.ofRoot .seed, 0, [], [], [], [], {}) := by
      have base := writeEnded_running (ctx := ctx) (unit := v) (cause := .arrive flow) (element := some element) (owner := scope) open_.written
      simp only [runningOf] at base ⊢
      exact base
    have made : ∃ kind released, w = ((opened v s).openSubscription kind element scope .job released).1 := by
      unfold Opened.step at stood_
      cases picked : (stood ctx flow scope element).pick (opened v s) with
      | error => rw [picked] at stood_; cases stood_
      | ok found =>
        rw [picked] at stood_
        cases found with
        | some made => cases stood_; exact ⟨made.1, made.2, rfl⟩
        | none =>
          simp only [stood, K5bJobs.jobOne] at picked
          split at picked
          · split at picked
            · cases picked
            · cases priced : jobPriority ctx ((opened v s).evalContext ctx.program scope) (ctx.program.jobPrioritySource element false) <;> rw [priced] at picked <;> cases picked
          · cases picked
    have run := site.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    have drained : (opened v s).batchTokens = [] := by simp [opened, takeToken_eq, run.2.2.1]
    obtain ⟨kind, released, rfl⟩ := made
    have shape := (openSubscription_eq (opened v s) kind element scope .job released).trans (putItem_eq _ _ _)
    have slots : ((opened v s).openSubscription kind element scope .job released).1.batchTokens = [] := by rw [shape]; exact drained
    have fields : ∀ w : State, releases ctx w.writes w = [] → w.batchTokens = [] → (ended ctx v flow scope element w).scopeMap = w.scopeMap ∧ (ended ctx v flow scope element w).slots = w.slots ∧
        (ended ctx v flow scope element w).variables = w.variables ∧ (ended ctx v flow scope element w).queuedTokens = w.queuedTokens ∧ (ended ctx v flow scope element w).openItems = w.openItems ∧
        (ended ctx v flow scope element w).occurrenceMap = w.occurrenceMap := fun w none_ drained => by
      simp [ended, writeEnded, none_, drained, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fields _ none_ slots
    refine ⟨f1.trans ?_, f2.trans ?_, f3.trans ?_, f4.trans ?_, ⟨_, ?_, ?_, f5.trans (congrArg State.openItems shape)⟩, ⟨((opened v s).reserve element scope ItemSite.job.role .flow released).2, f6.trans ((congrArg State.occurrenceMap shape).trans ?_)⟩, compact, quiet, running⟩
    · rw [shape]; simp [State.reserve, State.activate, State.issueOccurrence, State.issue, opened, takeToken_eq]
    · rw [shape]; simp [State.reserve, State.activate, State.issueOccurrence, State.issue, opened, takeToken_eq]
    · rw [shape]; simp [State.reserve, State.activate, State.issueOccurrence, State.issue, opened, takeToken_eq]
    · rw [shape]; simp [State.reserve, State.activate, State.issueOccurrence, State.issue, opened, takeToken_eq]
    · rfl
    · rfl
    · simp only [State.reserve, State.activate, State.issueOccurrence, State.issue, opened, takeToken_eq]

end K5bStanding
