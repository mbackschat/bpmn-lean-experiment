module

public import Completed
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Range
import all Kernel.State.Tree
import all Kernel.State.Removal
import all Kernel.State.Slots
import all Kernel.State.Summarized
import all Kernel.State.MultiInstanceRun
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.Laws.Admission.Profile
import all Kernel.IL.Types.Options
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Feature.Data
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Work
import all Kernel.Feature.Compensation
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Propagation.Candidates

/-! Scratch (K5b Q3, second half): `raise`, by which an Error or Escalation finds its catcher.

In stage one a raise writes no data (`K5bAccuracy.Raises`), so it is a decision read off the scope occurrences around its thrower, and one
action: it drops the held entries inside the scope occurrence an interrupting catcher will clear, and queues. -/

@[expose] public section

namespace K5bRaised

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bBegins K5bCompleted K5bContests K5bEnters
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Feature.Propagation
open K5bAccuracy (Wired Raises)
open Kernel.Laws.Flow (WorkUnit Walked Visit Acts Region)
open K5bStarted (Inside)
open K5bDisarms (completingEffect completing_sound)
open Kernel.Feature.Subscriptions (conditionOf?)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {propagation : PropagationHooks} {raised : Raised} {origin : Origin}

/-! ## The decision and the action -/

/-- What a raise decided: the scope occurrence whose held entries go, what it queues, whether the catcher takes the unoffered writes along,
and what the hook answers. -/
structure Verdict where
  base : Option ScopeOccurrenceId := none
  before : List Signal
  carries : Bool := false
  after : List Signal
  answer : Bool

def withdraw (propagation : PropagationHooks) (ctx : Ctx) (base : Option ScopeOccurrenceId) (u : State) : State :=
  match base with
  | some x => (propagation.dropRuns ctx x u).withdrawHeld x
  | none => u

def carry (carries : Bool) (u : State) : State := if carries then (u.carryUnoffered []).1 else u

def enact (propagation : PropagationHooks) (ctx : Ctx) (verdict : Verdict) (u : State) : State :=
  queue verdict.after (carry verdict.carries (queue verdict.before (withdraw propagation ctx verdict.base u)))

/-- The leave of the raising Activity, where nothing it lies in goes. -/
def leaving (ctx : Ctx) (origin : Origin) (removed : Option ScopeOccurrenceId) (u : State) : Except Failure (List Signal) :=
  match origin.host with
  | none => .ok []
  | some host => (ctx.requireFrame u origin.element host).map fun _ =>
    if removed.any (u.insideHas · origin.scope) then [] else [.complete host .raised (.values []) .outward]

def throwing (ctx : Ctx) (origin : Origin) (u : State) : List Signal :=
  match origin.thrower.bind u.occurrence?, (ctx.program.element? origin.element).bind (·.event?) with
  | some occurrence, some (_, payload) => [.complete occurrence.id (throwLeave payload) (.values []) .outward]
  | _, _ => []

def firing (boundary : Boundary) (host : Option OccurrenceId) (scope : ScopeOccurrenceId) : List Signal :=
  (match boundary.interrupting, host with
    | true, some owner => [.cancel owner]
    | true, none => []
    | false, _ => []) ++ [.occur boundary.id scope (.flows boundary.outgoing) [] .outward []]

/-- What a raise no level catches decides. -/
def spent (ctx : Ctx) (raised : Raised) (origin : Origin) (u : State) : Except Failure Verdict :=
  match raised with
  | .error code message =>
    match ctx.program.options.unhandledError with
    | .failsInstance => (leaving ctx origin (some State.root) u).map fun left =>
        { before := left, after := [.endInstance .failed (some { code, message, occurrence := throwerRef u origin })], answer := false }
    | .endsThrowingPath => (leaving ctx origin none u).bind fun left =>
        if runsAsInstance u origin.element origin.scope then .error (.unsupported "unhandled-error-leaves-multi-instance-instance")
        else .ok { before := left, after := [], answer := false }
  | .escalation _ => (leaving ctx origin none u).map fun left => { before := left, after := throwing ctx origin u, answer := false }
  | .cancel => .error (.semanticFailure .invariant "cancel-uncaught")

/-- What the Event Sub-Processes of `occurrence` and then its boundaries decide, `none` where neither catches. -/
def level (ctx : Ctx) (raised : Raised) (origin : Origin) (u : State) (occurrence : ScopeOccurrence) : Option (Except Failure Verdict) :=
  match best? ctx raised (·.2.1.trigger) (handlerCandidates ctx origin u occurrence),
      best? ctx raised (·.subscription.trigger) (match occurrence.element, occurrence.parent with
        | some element, some _ => if scopeRole u occurrence.id == .multiInstanceInstance then [] else boundariesOf ctx element
        | _, _ => []), occurrence.parent with
  | some ((element, _, interrupting), _), _, _ => some <|
    let begin : Signal := .begin { element, scope := occurrence.id, handled := handledFailure u raised origin, offers := [] }
    (leaving ctx origin (if interrupting then some occurrence.id else none) u).map fun left =>
      { base := if interrupting then some occurrence.id else none, before := left, carries := interrupting,
        after := begin :: if interrupting then [] else throwing ctx origin u, answer := true }
  | none, some (boundary, _), some parent => some <|
    (leaving ctx origin (if boundary.interrupting then some occurrence.id else none) u).map fun left =>
      { base := if boundary.interrupting then some occurrence.id else none, before := left, carries := boundary.interrupting,
        after := firing boundary occurrence.occurrence parent ++ if boundary.interrupting then [] else throwing ctx origin u, answer := true }
  | none, _, _ => none

def climb (ctx : Ctx) (raised : Raised) (origin : Origin) (u : State) : Nat → Option ScopeOccurrenceId → Except Failure Verdict
  | 0, _ => spent ctx raised origin u
  | _ + 1, none => spent ctx raised origin u
  | fuel + 1, some current =>
    match u.scopeOf? current with
    | none => .error (.semanticFailure .invariant "raise-from-missing-scope")
    | some occurrence => (level ctx raised origin u occurrence).getD (climb ctx raised origin u fuel occurrence.parent)

/-- The whole decision: a raising Activity's own boundaries first. -/
def decide (ctx : Ctx) (raised : Raised) (origin : Origin) (u : State) : Except Failure Verdict :=
  match origin.host, best? ctx raised (·.subscription.trigger) (if runsAsInstance u origin.element origin.scope then [] else boundariesOf ctx origin.element) with
  | some host, some (boundary, _) => (ctx.requireFrame u origin.element host).map fun _ =>
    { before := [], carries := true, after := .complete host .raised (.values []) .outward :: firing boundary none origin.scope, answer := true }
  | _, _ => climb ctx raised origin u (u.scopeMap.size + 1) (some origin.scope)

/-! ## The hook decides, then acts -/

/-- What stage one says of a queued raise and of the state it runs in. -/
structure Raisable (ctx : Ctx) (raised : Raised) (origin : Origin) (u : State) : Prop where
  uncancelled : raised.isCancel = false
  undecided : origin.decided = none
  bare : origin.offers = []
  /-- Only a listener raises from a Scope. -/
  unscoped : origin.host.isSome = true → (ctx.program.element? origin.element).bind (·.scope?) = none
  drained : u.draft.offered = u.writes.length
  runless : u.slots.compensation.runMap = ∅

theorem ownStart_none (at_ : Raisable ctx raised origin s) (u : State) : ownStart? ctx origin u = none := by
  unfold ownStart?
  rw [at_.undecided]
  dsimp only
  cases hosted : origin.host with
  | none => rfl
  | some host => simp only [at_.unscoped (by rw [hosted]; rfl)]; rfl

theorem mapped_frame (raises : Raises ctx propagation) {host : OccurrenceId} (hosted : origin.host = some host) (u : State) :
    propagation.mappedErrorOutputs ctx origin [] u = (ctx.requireFrame u origin.element host).map fun _ => u := by
  rw [raises.mapped]
  unfold Feature.Work.mappedErrorOutputs
  rw [raises.unmapped, hosted]
  dsimp only
  cases ctx.requireFrame u origin.element host with
  | error => rfl
  | ok => simp only [bind, Except.bind, List.filter_nil, List.isEmpty_nil, ↓reduceIte, Except.map]; rfl

theorem hostLeaves_eq (raises : Raises ctx propagation) (at_ : Raisable ctx raised origin s) (removed : Option ScopeOccurrenceId) (u : State) :
    hostLeaves propagation ctx origin removed u = (leaving ctx origin removed u).map (queue · u) := by
  unfold hostLeaves leaving
  cases hosted : origin.host with
  | none => rfl
  | some host =>
    dsimp only
    rw [ownStart_none at_, show (removed.isSome && removed == none) = false by cases removed <;> rfl, mapped_frame raises hosted]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ctx.requireFrame u origin.element host with
    | error => rfl
    | ok =>
      simp only [Except.map]
      split <;> rfl

theorem throwing_eq (u : State) : throwerLeaves ctx origin u = queue (throwing ctx origin u) u := by
  unfold throwerLeaves throwing
  dsimp only
  cases origin.thrower.bind u.occurrence? <;> cases (ctx.program.element? origin.element).bind (·.event?) <;> rfl

theorem firing_eq (boundary : Boundary) (host : Option OccurrenceId) (scope : ScopeOccurrenceId) (u : State) :
    boundary.fire host none scope [] [] u = queue (firing boundary host scope) u := by
  unfold Boundary.fire firing
  cases boundary.interrupting <;> cases host <;> rfl

theorem queue_append (one two : List Signal) (u : State) : queue (one ++ two) u = queue two (queue one u) := by
  unfold queue; rw [List.foldl_append]

/-- Queueing changes nothing a decision reads. -/
theorem queue_still : ∀ (signals : List Signal) (u : State), (queue signals u).scopeMap = u.scopeMap ∧ (queue signals u).occurrenceMap = u.occurrenceMap ∧
    (queue signals u).owners = u.owners ∧ (queue signals u).slots = u.slots ∧ (queue signals u).instanceId = u.instanceId ∧
    (queue signals u).draft.offered = u.draft.offered ∧ (queue signals u).writes = u.writes := by
  intro signals
  induction signals with
  | nil => exact fun u => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons first rest ih =>
    intro u
    have := ih (u.signal first)
    simp only [signal_eq] at this
    exact this

/-- `u'` holds what a decision reads as `u` does. -/
structure Still (u u' : State) : Prop where
  scopes : u'.scopeMap = u.scopeMap
  records : u'.occurrenceMap = u.occurrenceMap
  owners : u'.owners = u.owners
  named : u'.instanceId = u.instanceId
  offered : u'.draft.offered = u.draft.offered
  writes : u'.writes = u.writes

theorem queue_stands (signals : List Signal) (u : State) : Still u (queue signals u) :=
  let ⟨scopes, records, owners, _, named, offered, writes⟩ := queue_still signals u
  ⟨scopes, records, owners, named, offered, writes⟩

theorem signal_still (signal : Signal) (u : State) : Still u (u.signal signal) := queue_stands [signal] u

theorem Still.trans {u u' u'' : State} (one : Still u u') (two : Still u' u'') : Still u u'' :=
  ⟨two.scopes.trans one.scopes, two.records.trans one.records, two.owners.trans one.owners, two.named.trans one.named, two.offered.trans one.offered, two.writes.trans one.writes⟩

theorem withdraw_still (raises : Raises ctx propagation) (base : Option ScopeOccurrenceId) (u : State) : Still u (withdraw propagation ctx base u) := by
  unfold withdraw
  cases base with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some x =>
    dsimp only
    rw [raises.drops]
    unfold Feature.Compensation.dropWithin
    rw [withdrawHeld_def, dropHeld_eq, dropRuns_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem leaving_still {u u' : State} (still : Still u u') (removed : Option ScopeOccurrenceId) : leaving ctx origin removed u' = leaving ctx origin removed u := by
  unfold leaving Ctx.requireFrame State.localScope? State.ownedBy State.insideHas
  rw [still.scopes, still.owners]

theorem throwing_still {u u' : State} (still : Still u u') : throwing ctx origin u' = throwing ctx origin u := by
  unfold throwing State.occurrence?
  rw [still.records]

theorem named_still {u u' : State} (still : Still u u') : throwerRef u' origin = throwerRef u origin := by
  unfold throwerRef
  rw [instanceOf_congr still.scopes still.named]

theorem handled_still {u u' : State} (still : Still u u') : handledFailure u' raised origin = handledFailure u raised origin := by
  unfold handledFailure
  rw [named_still still]

theorem carried_eq {u : State} (drained : u.draft.offered = u.writes.length) : u.carryUnoffered [] = (carry true u, []) := by
  unfold carry
  rw [carryUnoffered_eq]
  simp [drained]

/-- An interrupting catch: the entries go, the raising Activity leaves, and the catcher takes no write along. -/
theorem interrupted_eq (raises : Raises ctx propagation) (at_ : Raisable ctx raised origin s) (y x : ScopeOccurrenceId) :
    catchDecided propagation ctx origin y [] (some x) ((propagation.dropRuns ctx x s).withdrawHeld x) =
      (leaving ctx origin (some x) s).map fun left => queue left (withdraw propagation ctx (some x) s) := by
  have still := withdraw_still raises (some x) s
  unfold catchDecided
  simp only [List.isEmpty_nil, ↓reduceIte, bind, Except.bind]
  rw [hostLeaves_eq raises at_, ← leaving_still still]
  rfl

theorem caught_eq (raises : Raises ctx propagation) (at_ : Raisable ctx raised origin s) (x : ScopeOccurrenceId) :
    catchDecided propagation ctx origin x [] none s = (leaving ctx origin none s).map fun left => queue left s := by
  unfold catchDecided
  simp only [List.isEmpty_nil, ↓reduceIte, bind, Except.bind]
  exact hostLeaves_eq raises at_ none s

theorem spent_eq (raises : Raises ctx propagation) (unrun : ctx.program.options.rootOutputsRerun = .none) (at_ : Raisable ctx raised origin s) :
    uncarried (exhausted propagation ctx raised origin none s) = (spent ctx raised origin s).map fun verdict => (enact propagation ctx verdict s, verdict.answer) := by
  unfold exhausted spent uncarried
  cases raised with
  | error code message =>
    dsimp only
    unfold unhandledError
    cases ctx.program.options.unhandledError with
    | failsInstance =>
      dsimp only
      rw [hostLeaves_eq raises at_]
      cases leaving ctx origin (some State.root) s with
      | error => rfl
      | ok left => simp only [Except.map, named_still (queue_stands left s)]; rfl
    | endsThrowingPath =>
      dsimp only
      rw [hostLeaves_eq raises at_]
      cases leaving ctx origin none s with
      | error => rfl
      | ok left =>
        have role : runsAsInstance (queue left s) origin.element origin.scope = runsAsInstance s origin.element origin.scope := by
          obtain ⟨scopes, records, _, slots, _⟩ := queue_still left s
          unfold runsAsInstance scopeRole State.scopeOf? State.occurrence?
          rw [scopes, records, slots]
        have never : origin.thrower.any (ctx.rerunsOutputs (queue left s) origin.element origin.scope) = false := by
          cases origin.thrower <;> simp [Ctx.rerunsOutputs, unrun]
        simp only [Except.map, bind, Except.bind, role, never, Bool.not_false, ↓reduceIte]
        cases runsAsInstance s origin.element origin.scope <;> rfl
  | escalation code =>
    dsimp only
    rw [hostLeaves_eq raises at_]
    cases leaving ctx origin none s with
    | error => rfl
    | ok left => simp only [Except.map, throwing_eq, throwing_still (queue_stands left s)]; rfl
  | cancel => rfl

theorem held_none {u : State} (runless : u.slots.compensation.runMap = ∅) (x : ScopeOccurrenceId) : u.slots.compensation.held x = false := by
  unfold Compensations.held Compensations.holder?
  rw [runless]
  cases (u.slots.compensation.holders.getD x ∅).minKey? <;> simp

/-- One level of the search. -/
theorem level_eq (raises : Raises ctx propagation) (at_ : Raisable ctx raised origin s) (fuel : Nat) {current : ScopeOccurrenceId} {occurrence : ScopeOccurrence}
    (found : s.scopeOf? current = some occurrence) :
    searchScopes propagation ctx raised origin s (fuel + 1) none (some current) =
      ((level ctx raised origin s occurrence).map fun verdict => verdict.map fun verdict => (enact propagation ctx verdict s, verdict.answer)).getD
        (searchScopes propagation ctx raised origin s fuel none occurrence.parent) := by
  have ordinary : (scopeRole s occurrence.id == .compensationHandler) = false := by
    unfold scopeRole; dsimp only; rw [held_none at_.runless]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
  have passed : ∀ catches, passCallOutputs propagation ctx origin catches occurrence s = .ok s := fun _ => by unfold passCallOutputs; rw [raises.uncalled]
  have whole : ∀ {α : Type} (decidedAt : ScopeOccurrenceId → Bool) (element : α → ElementId) (candidates : List α), decidedOnly origin decidedAt element candidates = candidates :=
    fun _ _ _ => by unfold decidedOnly; rw [at_.undecided]
  rw [searchScopes, found]
  dsimp only
  rw [ordinary]
  simp only [Bool.false_eq_true, ↓reduceIte, whole, passed, bind, Except.bind]
  unfold level levelCandidates
  dsimp only
  cases handled : best? ctx raised (·.2.1.trigger) (handlerCandidates ctx origin s occurrence) with
  | some chosen =>
    obtain ⟨⟨element, start, interrupting⟩, writes⟩ := chosen
    have silent : writes = [] := by
      obtain ⟨caught, catches, rfl⟩ := K5bAccuracy.best?_writes handled
      exact raises.starts _ _ _ (K5bAccuracy.level_starts (jumped := none) (by unfold levelCandidates; exact Laws.Propagation.best?_mem handled)) _ _ catches
    subst silent
    cases interrupting with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, caught_eq raises at_, Option.map_some, Option.getD_some]
      cases leaving ctx origin none s with
      | error => rfl
      | ok left =>
        simp only [Except.map, handled_still (queue_stands left s), at_.bare, throwing_eq]
        rw [throwing_still (u := s) ((queue_stands left s).trans (signal_still _ _))]
        rfl
    | true =>
      simp only [↓reduceIte, K5bAccuracy.undetoured_none raises, interrupted_eq raises at_, Option.map_some, Option.getD_some]
      cases leaving ctx origin (some occurrence.id) s with
      | error => rfl
      | ok left =>
        have still := (withdraw_still raises (some occurrence.id) s).trans (queue_stands left _)
        simp only [Except.map, handled_still still, at_.bare, carried_eq (still.offered.trans (at_.drained.trans (congrArg List.length still.writes).symm))]
        rfl
  | none =>
    cases around : occurrence.parent with
    | none => cases occurrence.element <;> rfl
    | some parent =>
      cases occurrence.element with
      | none => rfl
      | some element =>
        dsimp only
        have from_ : ∀ boundary ∈ (if (scopeRole s occurrence.id == ScopeRole.multiInstanceInstance) = true then [] else boundariesOf ctx element), boundary ∈ boundariesOf ctx element := by
          intro boundary inside
          split at inside
          · cases inside
          · exact inside
        cases bounded : best? ctx raised (·.subscription.trigger) (if (scopeRole s occurrence.id == ScopeRole.multiInstanceInstance) = true then [] else boundariesOf ctx element) with
        | none => rfl
        | some chosen =>
          obtain ⟨boundary, writes⟩ := chosen
          have inside := from_ _ (Laws.Propagation.best?_mem bounded)
          obtain ⟨unmarked, silent⟩ := raises.boundaries _ _ inside
          obtain rfl : writes = [] := by
            obtain ⟨caught, catches, rfl⟩ := K5bAccuracy.best?_writes bounded
            exact silent _ _ catches
          simp only [Option.map_some, Option.getD_some]
          unfold leaveOccurrence
          rw [at_.uncancelled, unmarked]
          cases boundary.interrupting with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, caught_eq raises at_, bind, Except.bind]
            cases leaving ctx origin none s with
            | error => rfl
            | ok left =>
              simp only [Except.map, at_.bare, throwing_eq, firing_eq]
              rw [throwing_still (u := s) ((queue_stands left s).trans (queue_stands (firing _ _ _) _))]
              unfold enact carry withdraw
              simp only [Bool.false_eq_true, ↓reduceIte, queue_append]
          | true =>
            have unwritten : ∀ u, interruptedOutputs ctx occurrence parent u = .ok u := fun u => by unfold interruptedOutputs; rw [raises.unmapped]
            simp only [Bool.false_eq_true, ↓reduceIte, K5bAccuracy.undetoured_none raises, interrupted_eq raises at_, unwritten, bind, Except.bind]
            cases leaving ctx origin (some occurrence.id) s with
            | error => rfl
            | ok left =>
              have still := (withdraw_still raises (some occurrence.id) s).trans (queue_stands left _)
              simp only [Except.map, at_.bare, carried_eq (still.offered.trans (at_.drained.trans (congrArg List.length still.writes).symm)), firing_eq, List.append_nil]
              rfl

theorem climb_eq (raises : Raises ctx propagation) (unrun : ctx.program.options.rootOutputsRerun = .none) (at_ : Raisable ctx raised origin s) : ∀ fuel current,
    searchScopes propagation ctx raised origin s fuel none current =
      (climb ctx raised origin s fuel current).map fun verdict => (enact propagation ctx verdict s, verdict.answer)
  | 0, _ => by rw [searchScopes, climb]; exact spent_eq raises unrun at_
  | _ + 1, none => by rw [searchScopes, climb]; exact spent_eq raises unrun at_; exact nofun
  | fuel + 1, some current => by
    cases found : s.scopeOf? current with
    | none => rw [searchScopes, climb, found]; rfl
    | some occurrence =>
      rw [level_eq raises at_ fuel found, climb, found]
      dsimp only
      cases level ctx raised origin s occurrence with
      | none => exact climb_eq raises unrun at_ fuel occurrence.parent
      | some => rfl

/-- **A raise decides, then acts.** -/
theorem raise_eq (raises : Raises ctx propagation) (unrun : ctx.program.options.rootOutputsRerun = .none) (at_ : Raisable ctx raised origin s) :
    raise propagation ctx raised origin s = (decide ctx raised origin s).map fun verdict => (enact propagation ctx verdict s, verdict.answer) := by
  unfold raise decide
  dsimp only
  rw [ownStart_none at_, show ∀ decidedAt, decidedOnly origin decidedAt (·.id) (if (runsAsInstance s origin.element origin.scope || (none : Option ScopeOccurrenceId).isSome) = true then [] else boundariesOf ctx origin.element) =
    if runsAsInstance s origin.element origin.scope = true then [] else boundariesOf ctx origin.element from fun _ => by unfold decidedOnly; rw [at_.undecided]; simp]
  cases hosted : origin.host with
  | none => exact climb_eq raises unrun at_ _ _
  | some host =>
    cases bounded : best? ctx raised (·.subscription.trigger) (if runsAsInstance s origin.element origin.scope = true then [] else boundariesOf ctx origin.element) with
    | none => exact climb_eq raises unrun at_ _ _
    | some chosen =>
      obtain ⟨boundary, writes⟩ := chosen
      have inside := Laws.Propagation.best?_mem bounded
      split at inside
      · cases inside
      · obtain ⟨unmarked, silent⟩ := raises.boundaries _ _ inside
        obtain rfl : writes = [] := by
          obtain ⟨caught, catches, rfl⟩ := K5bAccuracy.best?_writes bounded
          exact silent _ _ catches
        dsimp only
        rw [unmarked, show lastWrites ([] : List (String × Value)) = [] by simp [lastWrites, keyed], mapped_frame raises hosted]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ctx.requireFrame s origin.element host with
        | error => rfl
        | ok =>
          simp only [Except.map, at_.bare, carried_eq at_.drained, firing_eq]
          rfl

/-! ## What the decision reads -/

/-- Whether `raised` is an Error, whose thrower has left before it raises. -/
def Errs : Raised → Prop
  | .error _ _ => True
  | .escalation _ => False
  | .cancel => False

/-- Every catcher of an Error interrupts: admission refuses any other (`boundary.error.nonInterrupting`, `start.error.nonInterrupting`). -/
structure Critical (ctx : Ctx) (raised : Raised) : Prop where
  boundaries : Errs raised → ∀ element, ∀ boundary ∈ boundariesOf ctx element, (ctx.catches raised boundary.subscription.trigger).isSome = true → boundary.interrupting = true
  starts : Errs raised → ∀ state occurrence, ∀ start ∈ eventSubProcesses ctx state occurrence, (ctx.catches raised start.2.1.trigger).isSome = true → start.2.2 = true

inductive DecideReads (raised : Raised) (origin : Origin) (s : State) : Cell → Prop where
  | placed {c} : Placed s origin.scope c → DecideReads raised origin s c
  | named {x c} : Above origin.scope x → NamedReads x s c → DecideReads raised origin s c
  /-- The raising Activity's frame (`Ctx.requireFrame`). -/
  | owners {host} : origin.host = some host → DecideReads raised origin s (.owners host)
  | frame {host x} : origin.host = some host → Owning s host x → DecideReads raised origin s (.scope x)
  /-- The throw an Escalation returns to. -/
  | thrower {id} : ¬ Errs raised → origin.thrower = some id → DecideReads raised origin s (.record id)

section Seen

variable {s' : State}

theorem scope_seen (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') {x : ScopeOccurrenceId} (above : Above origin.scope x) : s'.scopeMap[x]? = s.scopeMap[x]? :=
  agree _ (.placed (.scope above))

theorem scopeOf_seen (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') {x : ScopeOccurrenceId} (above : Above origin.scope x) : s'.scopeOf? x = s.scopeOf? x := by
  simp only [State.scopeOf?, scope_seen agree above]

theorem above_parent {x parent : ScopeOccurrenceId} (above : Above origin.scope x) (around : x.parent? = some parent) : Above origin.scope parent ∧ parent.segments.length < x.segments.length := by
  obtain ⟨segment, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp around
  have up : Above x parent := ⟨[segment], by simp [same]⟩
  exact ⟨List.IsSuffix.trans up above, by rw [same]; simp⟩

theorem held_seen (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') (visited : ScopeOccurrenceId) : ∀ (fuel fuel' : Nat) (x : ScopeOccurrenceId), Above origin.scope x →
    x.segments.length < fuel → x.segments.length < fuel' → heldOnChain s' visited fuel' x = heldOnChain s visited fuel x
  | 0, _, _, _, short, _ => absurd short (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, short => absurd short (Nat.not_lt_zero _)
  | fuel + 1, fuel' + 1, x, above, short, short' => by
    unfold heldOnChain
    rw [scopeOf_seen agree above]
    cases found : s.scopeOf? x with
    | none => rfl
    | some occurrence =>
      simp only [Option.bind_some]
      split
      · rfl
      · have named := (scopeOf?_some found).2
        rw [ScopeOccurrence.parent_eq, named]
        cases around : x.parent? with
        | none => rfl
        | some parent =>
          obtain ⟨up, less⟩ := above_parent above around
          exact held_seen agree visited fuel fuel' parent up (by omega) (by omega)

theorem candidates_seen (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program s') (stands : origin.scope ∈ scopeIds s) (stands' : origin.scope ∈ scopeIds s')
    (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') {occurrence : ScopeOccurrence} (above : Above origin.scope occurrence.id) :
    handlerCandidates ctx origin s' occurrence = handlerCandidates ctx origin s occurrence := by
  have short := K5bAccuracy.key_short formed stands
  have short' := K5bAccuracy.key_short formed' stands'
  have level : eventSubProcesses ctx s' occurrence = eventSubProcesses ctx s occurrence := by
    unfold eventSubProcesses
    rw [K5bJobs.children_same (scope_seen agree above) (agree _ (.placed (.calls above)))]
  unfold handlerCandidates
  rw [held_seen agree occurrence.id (s.scopeMap.size + 1) (s'.scopeMap.size + 1) origin.scope (List.suffix_refl _) (by omega) (by omega), level]
  unfold wrapsOwnScope State.calledRoot
  rw [scopeOf_seen agree above]

theorem thrown_seen (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') : throwerRef s' origin = throwerRef s origin := by
  unfold throwerRef
  rw [instanceOf_seen (fun c chain => agree c (.named (List.suffix_refl _) (.inl chain))) (agree _ (.placed .instanceId))]

theorem handled_seen (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') : handledFailure s' raised origin = handledFailure s raised origin := by
  unfold handledFailure; rw [thrown_seen agree]

theorem frame_seen (formed : WellFormed ctx.program s) (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') {host : OccurrenceId} (hosted : origin.host = some host) (element : ElementId) :
    ctx.requireFrame s' element host = ctx.requireFrame s element host := by
  unfold Ctx.requireFrame State.localScope?
  rw [ownedBy_seen (agree _ (.owners hosted)) fun k inside => agree _ (.frame hosted (Std.ExtTreeMap.mem_keys.mp inside))]

theorem leaving_seen (formed : WellFormed ctx.program s) (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') (removed : Option ScopeOccurrenceId) :
    leaving ctx origin removed s' = leaving ctx origin removed s := by
  unfold leaving
  cases hosted : origin.host with
  | none => rfl
  | some host =>
    dsimp only
    rw [frame_seen formed agree hosted]
    unfold State.insideHas
    simp only [Std.ExtTreeMap.contains_eq_isSome_getElem?, scope_seen agree (List.suffix_refl _)]

theorem throwing_seen (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') (calm : ¬ Errs raised) : throwing ctx origin s' = throwing ctx origin s := by
  unfold throwing
  cases thrown : origin.thrower with
  | none => rfl
  | some id => simp only [Option.bind_some, occurrence?_seen (agree _ (.thrower calm thrown))]

theorem role_same (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program s') (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') {x : ScopeOccurrenceId}
    (above : Above origin.scope x) : scopeRole s' x = scopeRole s x := role_seen formed formed' fun _ read => agree _ (.named above read)

theorem instance_seen (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program s') (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') (element : ElementId) :
    runsAsInstance s' element origin.scope = runsAsInstance s element origin.scope := by
  unfold runsAsInstance; rw [scopeOf_seen agree (List.suffix_refl _), role_same formed formed' agree (List.suffix_refl _)]

theorem spent_seen (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program s') (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') :
    spent ctx raised origin s' = spent ctx raised origin s := by
  unfold spent
  simp only [leaving_seen formed agree, thrown_seen agree, instance_seen formed formed' agree]
  cases raised with
  | error => rfl
  | cancel => rfl
  | escalation => simp only [throwing_seen agree id]

theorem level_seen (critical : Critical ctx raised) (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program s') (stands : origin.scope ∈ scopeIds s) (stands' : origin.scope ∈ scopeIds s')
    (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') {occurrence : ScopeOccurrence} (above : Above origin.scope occurrence.id) :
    level ctx raised origin s' occurrence = level ctx raised origin s occurrence := by
  unfold level
  rw [candidates_seen formed formed' stands stands' agree above, role_same formed formed' agree above]
  cases handled : best? ctx raised (·.2.1.trigger) (handlerCandidates ctx origin s occurrence) with
  | some chosen =>
    obtain ⟨⟨element, start, interrupting⟩, writes⟩ := chosen
    simp only [leaving_seen formed agree, handled_seen agree]
    cases interrupting with
    | true => rfl
    | false =>
      have calm : ¬ Errs raised := fun errs => by
        obtain ⟨caught, catches, -⟩ := K5bAccuracy.best?_writes handled
        have := critical.starts errs s occurrence _ (K5bAccuracy.level_starts (jumped := none) (by unfold levelCandidates; exact Laws.Propagation.best?_mem handled)) (by rw [catches]; rfl)
        cases this
      rw [throwing_seen agree calm]
  | none =>
    cases occurrence.parent with
    | none => cases occurrence.element <;> rfl
    | some parent =>
      cases occurrence.element with
      | none => rfl
      | some element =>
        dsimp only
        cases bounded : best? ctx raised (·.subscription.trigger) (if (scopeRole s occurrence.id == ScopeRole.multiInstanceInstance) = true then [] else boundariesOf ctx element) with
        | none => rfl
        | some chosen =>
          obtain ⟨boundary, writes⟩ := chosen
          simp only [leaving_seen formed agree]
          cases interrupts : boundary.interrupting with
          | true => rfl
          | false =>
            have calm : ¬ Errs raised := fun errs => by
              obtain ⟨caught, catches, -⟩ := K5bAccuracy.best?_writes bounded
              have inside := Laws.Propagation.best?_mem bounded
              split at inside
              · cases inside
              · rw [critical.boundaries errs element _ inside (by rw [catches]; rfl)] at interrupts; cases interrupts
            simp only [throwing_seen agree calm]

theorem climb_seen (critical : Critical ctx raised) (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program s') (stands : origin.scope ∈ scopeIds s) (stands' : origin.scope ∈ scopeIds s')
    (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') : ∀ (fuel fuel' : Nat) (x : ScopeOccurrenceId), Above origin.scope x → x.segments.length < fuel → x.segments.length < fuel' →
    climb ctx raised origin s' fuel' (some x) = climb ctx raised origin s fuel (some x)
  | 0, _, _, _, short, _ => absurd short (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, short => absurd short (Nat.not_lt_zero _)
  | fuel + 1, fuel' + 1, x, above, short, short' => by
    rw [climb, climb, scopeOf_seen agree above]
    cases found : s.scopeOf? x with
    | none => rfl
    | some occurrence =>
      dsimp only
      have named := (scopeOf?_some found).2
      rw [level_seen critical formed formed' stands stands' agree (named ▸ above), ScopeOccurrence.parent_eq, named]
      cases around : x.parent? with
      | none =>
        have ends : ∀ (u : State) n, climb ctx raised origin u n none = spent ctx raised origin u := fun u n => by cases n <;> rfl
        rw [ends, ends, spent_seen formed formed' agree]
      | some parent =>
        obtain ⟨up, less⟩ := above_parent above around
        rw [climb_seen critical formed formed' stands stands' agree fuel fuel' parent up (by omega) (by omega)]

/-- **What a raise decides rests on the scope occurrences around its thrower alone.** -/
theorem decide_seen (critical : Critical ctx raised) (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program s') (stands : origin.scope ∈ scopeIds s) (stands' : origin.scope ∈ scopeIds s')
    (agree : ∀ c, DecideReads raised origin s c → c.Agree s s') : decide ctx raised origin s' = decide ctx raised origin s := by
  have short := K5bAccuracy.key_short formed stands
  have short' := K5bAccuracy.key_short formed' stands'
  unfold decide
  rw [instance_seen formed formed' agree, climb_seen critical formed formed' stands stands' agree (s.scopeMap.size + 1) (s'.scopeMap.size + 1) origin.scope (List.suffix_refl _) (by omega) (by omega)]
  cases hosted : origin.host with
  | none => rfl
  | some host =>
    cases best? ctx raised (·.subscription.trigger) (if runsAsInstance s origin.element origin.scope = true then [] else boundariesOf ctx origin.element) with
    | none => rfl
    | some chosen => obtain ⟨boundary, writes⟩ := chosen; dsimp only; rw [frame_seen formed agree hosted]

end Seen

/-! ## The action -/

/-- What dropping the held entries inside `base` writes. -/
inductive Withdrawn (base : ScopeOccurrenceId) (s : State) : Cell → Prop where
  | held {id : OccurrenceId} {entry} : State.atOrBelow base id.scope = true → s.slots.heldMap[id]? = some entry → Withdrawn base s (.held id)
  | scanned {id : OccurrenceId} {entry p} : State.atOrBelow base id.scope = true → s.slots.heldMap[id]? = some entry → p id entry = true → Withdrawn base s (.heldWhere p)
  | idled : Withdrawn base s (.idled s.issuing)

theorem Withdrawn.clears {base : ScopeOccurrenceId} {c : Cell} (written : Withdrawn base s c) : Clears base s c := by
  cases written with
  | held inside found => exact .held inside found
  | scanned inside found hit => exact .heldWhere inside found hit
  | idled => exact .idled

/-- What a verdict writes: the entries it drops and the running micro-step's own part. -/
def enactCells (base : Option ScopeOccurrenceId) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := c = .running ∨ ∃ x, base = some x ∧ Withdrawn x s c ∧ ¬ c.Scan
  writes c := c = .running ∨ ∃ x, base = some x ∧ Withdrawn x s c

/-- What a state a verdict of `s` is enacted in holds. -/
structure Enactable (ctx : Ctx) (base : Option ScopeOccurrenceId) (s u : State) : Prop where
  formed : WellFormed ctx.program u
  runless : u.slots.compensation.runMap = ∅
  /-- What is held inside the catcher's scope occurrence is what was held there. -/
  same : ∀ x, base = some x → ∀ id : OccurrenceId, State.atOrBelow x id.scope = true → u.slots.heldMap[id]? = s.slots.heldMap[id]?

theorem drop_runless {u : State} (runless : u.slots.compensation.runMap = ∅) (inside : List ScopeOccurrenceId) : u.slots.compensation.dropScopes inside = u.slots.compensation := by
  have kept : ∀ (inside : List ScopeOccurrenceId) (c : Compensations), c.runMap = ∅ → c.dropScopes inside = c := by
    intro inside
    induction inside with
    | nil => exact fun _ _ => rfl
    | cons x rest ih =>
      intro c none_
      unfold Compensations.dropScopes at ih ⊢
      rw [List.foldl_cons]
      have empty : rangeKeys c.runMap (RunKey.scopeAnchor x) (·.scope == x) = [] := by
        rw [none_]
        unfold rangeKeys
        simp [keysBelow, keysAbove]
      rw [empty]; exact ih c none_
  exact kept inside _ runless

theorem held_within {program : Program} {u : State} (formed : WellFormed program u) {x : ScopeOccurrenceId} {id : OccurrenceId} {entry : HeldEntry} (found : u.slots.heldMap[id]? = some entry) :
    (u.inside x).contains entry.scope = State.atOrBelow x id.scope := by
  obtain ⟨same, stands, _⟩ := formed.covered.held _ _ found
  rw [← insideHas_inside, insideHas_def, same, atOrBelow_def]
  have there : u.scopeMap.contains id.scope = true := by
    obtain ⟨entry', stored⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct stands))
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, stored]; rfl
  rw [there, Bool.and_true]

theorem dropping_runs {op : State → State} {base : ScopeOccurrenceId} (at_ : Enactable ctx (some base) s s)
    (made : ∀ u, Enactable ctx (some base) s u → ∃ reporting busyCount reachIn, op u = { u with
      slots := { u.slots with heldMap := u.slots.heldMap.filter fun _ entry => !(u.inside base).contains entry.scope }, reporting, busyCount, reachIn
      idled := idleReport u.idled u.issuing (((heldList u.slots.heldMap).filter fun held => (u.inside base).contains held.scope).map (·.scope)) }) :
    Runs (Enactable ctx (some base) s) (fun u => .ok (op u, ())) (enactCells (some base) s) s := by
  refine ⟨LocalAt.step (w := fun u : State => (op u, ())) (fun c written keyed => written.imp id fun ⟨x, same, written⟩ => ⟨x, same, written, keyed⟩) fun s' at' agree => ⟨rfl, fun c => ?_⟩,
    fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ (.inl rfl)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨issuing, -⟩ := run
  obtain ⟨r, b, h, one⟩ := made s at_
  obtain ⟨r', b', h', two⟩ := made s' at'
  dsimp only
  rw [one, two]
  have same : ∀ id : OccurrenceId, State.atOrBelow base id.scope = true → s'.slots.heldMap[id]? = s.slots.heldMap[id]? := at'.same _ rfl
  have cut : ∀ (u : State), Enactable ctx (some base) s u → (u.slots.heldMap.filter fun _ entry => !(u.inside base).contains entry.scope) =
      u.slots.heldMap.filter fun id _ => !State.atOrBelow base id.scope := fun u at_ => Std.ExtTreeMap.ext_getElem? fun id => by
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases found : u.slots.heldMap[id]? with
    | none => rfl
    | some entry => simp only [Option.filter_some, held_within at_.formed found]
  cases c
  case held id =>
    simp only [Cell.Agree, cut s at_, cut s' at', Std.ExtTreeMap.getElem?_filter']
    by_cases inside : State.atOrBelow base id.scope = true
    · cases found : s.slots.heldMap[id]? with
      | none => rw [same id inside, found]; exact .inr ⟨rfl, rfl⟩
      | some entry => exact .inl ⟨.inr ⟨base, rfl, .held inside found⟩, fun _ => by rw [same id inside, found]⟩
    · have out : State.atOrBelow base id.scope = false := by simpa using inside
      refine .inr ⟨?_, ?_⟩
      · rw [out]; cases s.slots.heldMap[id]? <;> rfl
      · rw [out]; cases s'.slots.heldMap[id]? <;> rfl
  case heldWhere p =>
    simp only [Cell.Agree, cut s at_, cut s' at']
    by_cases hit : ∃ (id : OccurrenceId) (entry : HeldEntry), s.slots.heldMap[id]? = some entry ∧ State.atOrBelow base id.scope = true ∧ p id entry = true
    · obtain ⟨id, entry, found, inside, picked⟩ := hit
      exact .inl ⟨.inr ⟨base, rfl, .scanned inside found picked⟩, fun scan => by rw [filter_comm s'.slots.heldMap, filter_comm s.slots.heldMap, scan trivial]⟩
    · have kept : ∀ (u : State), Enactable ctx (some base) s u → ∀ (id : OccurrenceId) (entry : HeldEntry), u.slots.heldMap[id]? = some entry → p id entry = true →
          (!State.atOrBelow base id.scope) = true := fun u at_ id entry found picked => by
        cases inside : State.atOrBelow base id.scope with
        | false => rfl
        | true => exact absurd ⟨id, entry, (at_.same _ rfl id inside).symm.trans found, inside, picked⟩ hit
      exact .inr ⟨filter_whole (kept s at_), filter_whole (kept s' at')⟩
  case idled unit =>
    by_cases own : s.issuing = unit
    · subst own
      refine .inl ⟨.inr ⟨base, rfl, .idled⟩, fun _ => ?_⟩
      simp only [Cell.Agree]
      rw [issuing]
      refine idleReport_members (agree _ (.inr ⟨base, rfl, .idled, fun h => h⟩)) fun x => ?_
      have listed : ∀ (u : State), Enactable ctx (some base) s u → (x ∈ ((heldList u.slots.heldMap).filter fun held => (u.inside base).contains held.scope).map (·.scope) ↔
          ∃ (id : OccurrenceId) (entry : HeldEntry), s.slots.heldMap[id]? = some entry ∧ State.atOrBelow base id.scope = true ∧ entry.scope = x) := fun u at_ => by
        simp only [List.mem_map, List.mem_filter, mem_heldList, Option.map_eq_some_iff]
        constructor
        · rintro ⟨held, ⟨⟨entry, found, scope⟩, inside⟩, rfl⟩
          rw [← scope, held_within at_.formed found] at inside
          exact ⟨_, _, (at_.same _ rfl _ inside).symm.trans found, inside, scope⟩
        · rintro ⟨id, entry, found, inside, rfl⟩
          have found := (at_.same _ rfl _ inside).trans found
          exact ⟨⟨id, entry.scope⟩, ⟨⟨entry, found, rfl⟩, by dsimp only; rw [held_within at_.formed found]; exact inside⟩, rfl⟩
      rw [listed s at_, listed s' at']
    · exact .inr ⟨idleReport_other _ _ own, by simp only [Cell.Agree]; rw [issuing]; exact idleReport_other _ _ own⟩
  all_goals exact .inr ⟨rfl, rfl⟩

theorem withdraw_runs (raises : Raises ctx propagation) {base : ScopeOccurrenceId} (at_ : Enactable ctx (some base) s s) :
    Runs (Enactable ctx (some base) s) (fun u => .ok (withdraw propagation ctx (some base) u, ())) (enactCells (some base) s) s :=
  dropping_runs at_ fun u at_ => by
    have dropped : propagation.dropRuns ctx base u = { u with reporting := (u.dropRuns (u.inside base)).reporting } := by
      rw [raises.drops]
      unfold Feature.Compensation.dropWithin
      rw [dropRuns_eq, drop_runless at_.runless]
    unfold withdraw
    dsimp only
    rw [dropped, withdrawHeld_eq_of (s := { u with reporting := (u.dropRuns (u.inside base)).reporting }) at_.formed.rangeKeyed.held]
    exact ⟨_, _, _, rfl⟩

theorem batched_queue (signals : List Signal) : Batched (queue signals) := ⟨fun _ other s => queue_agree other signals s, fun _ _ run => queue_running signals run⟩

theorem batched_carry (carries : Bool) : Batched (carry carries) := by
  cases carries with
  | false => exact batched_id
  | true =>
    refine ⟨fun c other s => ?_, fun s s' run => ?_⟩
    · unfold carry; rw [carryUnoffered_eq]; cases c <;> first | exact (other rfl).elim | rfl
    · unfold carry
      simp only [↓reduceIte, carryUnoffered_eq, Cell.Agree, runningOf, Prod.mk.injEq] at run ⊢
      obtain ⟨one, two, three, four, five, six, seven⟩ := run
      exact ⟨one, two, three, four, five, six, by rw [six, seven]⟩

theorem batched_runs {α : Type} {Holds : State → Prop} {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (reads : F.reads .running) (writes : F.writes .running)
    {g : State → State} (batched : Batched g) (answer : α) : Runs Holds (fun u => .ok (g u, answer)) F t := by
  refine ⟨LocalAt.step (w := fun u : State => (g u, answer)) covers fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  by_cases own : c = .running
  · subst own; exact .inl ⟨writes, fun _ => batched.running _ _ (agree _ reads)⟩
  · exact .inr ⟨batched.rest c own _, batched.rest c own _⟩

/-! ## The hook -/

/-- `x` is the scope occurrence whose held entries the raise drops from `s`. -/
def Drops (ctx : Ctx) (raised : Raised) (origin : Origin) (s : State) (x : ScopeOccurrenceId) : Prop := ∃ verdict, decide ctx raised origin s = .ok verdict ∧ verdict.base = some x

def raiseCells (ctx : Ctx) (raised : Raised) (origin : Origin) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := c = .running ∨ DecideReads raised origin s c ∨ ∃ x, Drops ctx raised origin s x ∧ Withdrawn x s c ∧ ¬ c.Scan
  writes c := c = .running ∨ ∃ x, Drops ctx raised origin s x ∧ Withdrawn x s c

theorem raise_covers (c : Cell) (written : (raiseCells ctx raised origin s).writes c) (keyed : ¬ c.Scan) : (raiseCells ctx raised origin s).reads c :=
  written.imp id fun ⟨x, drops, written⟩ => .inr ⟨x, drops, written, keyed⟩

/-- What a state a queued raise runs in holds. -/
structure Raising (ctx : Ctx) (raised : Raised) (origin : Origin) (s u : State) : Prop where
  formed : WellFormed ctx.program u
  stands : origin.scope ∈ scopeIds u
  raisable : Raisable ctx raised origin u
  /-- What is held inside the catcher's scope occurrence is what was held there: only the unit that catches works there. -/
  same : ∀ x, Drops ctx raised origin s x → ∀ id : OccurrenceId, State.atOrBelow x id.scope = true → u.slots.heldMap[id]? = s.slots.heldMap[id]?

theorem runs_congr {α : Type} {Holds : State → Prop} {f g : State → Except Failure (State × α)} {F : Kernel.Proofs.Concurrency.Equal.Footprint} (runs : Runs Holds f F s) (at_ : Holds s)
    (same : ∀ u, Holds u → g u = f u) : Runs Holds g F s := by
  refine ⟨fun s' holds agree t a ran => ?_, fun s' holds agree e failed => ?_⟩
  · rw [same s at_] at ran; rw [same s' holds]; exact runs.located s' holds agree t a ran
  · rw [same s at_] at failed; rw [same s' holds]; exact runs.fails s' holds agree e failed

theorem raise_runs (raises : Raises ctx propagation) (unrun : ctx.program.options.rootOutputsRerun = .none) (critical : Critical ctx raised) (at_ : Raising ctx raised origin s s) :
    Runs (Raising ctx raised origin s) (raise propagation ctx raised origin) (raiseCells ctx raised origin s) s := by
  refine runs_congr (Runs.next (Then := Raising ctx raised origin s) (g := fun verdict : Verdict => andThen (fun u => .ok (withdraw propagation ctx verdict.base u, ()))
      fun _ u => .ok (queue verdict.after (carry verdict.carries (queue verdict.before u)), verdict.answer)) raise_covers
    (runs_question (pick := decide ctx raised origin) raise_covers fun s' held agree =>
      decide_seen critical at_.formed held.formed at_.stands held.stands fun c read => agree c (.inr (.inl read))) at_ (fun t verdict ran => ?_) fun u t verdict held _ ran => ?_) at_ fun u held => ?_
  · obtain ⟨decided, rfl⟩ : decide ctx raised origin s = .ok verdict ∧ t = s := by
      cases found : decide ctx raised origin s with
      | error => rw [found] at ran; cases ran
      | ok => rw [found] at ran; cases ran; exact ⟨rfl, rfl⟩
    refine Runs.next (Then := Any) raise_covers ?_ at_ (fun u _ _ => batched_runs raise_covers (.inl rfl) (.inl rfl)
      (g := fun u => queue verdict.after (carry verdict.carries (queue verdict.before u))) ?_ verdict.answer) fun _ _ _ _ _ _ => trivial
    · cases based : verdict.base with
      | none => exact batched_runs raise_covers (.inl rfl) (.inl rfl) (g := id) batched_id ()
      | some x =>
        have drops : Drops ctx raised origin t x := ⟨verdict, decided, based⟩
        have enactable : ∀ u, Raising ctx raised origin t u → Enactable ctx (some x) t u := fun u held =>
          ⟨held.formed, held.raisable.runless, fun y same => by cases same; exact held.same x drops⟩
        have one := (withdraw_runs raises (enactable t at_)).widen (G := raiseCells ctx raised origin t)
          (fun c read => read.imp id fun ⟨y, same, written, keyed⟩ => .inr ⟨x, drops, by cases same; exact ⟨written, keyed⟩⟩)
          (fun c written => written.imp id fun ⟨y, same, written⟩ => ⟨x, drops, by cases same; exact written⟩) raise_covers
        exact ⟨fun s' held agree => one.located s' (enactable s' held) agree, fun s' held agree => one.fails s' (enactable s' held) agree⟩
    · have one := batched_queue verdict.before
      have two := batched_carry verdict.carries
      have three := batched_queue verdict.after
      exact ⟨fun c other s => ((one.rest c other s).trans (two.rest c other _)).trans (three.rest c other _), fun _ _ run => three.running _ _ (two.running _ _ (one.running _ _ run))⟩
  · cases found : decide ctx raised origin u with
    | error => rw [found] at ran; cases ran
    | ok => rw [found] at ran; cases ran; exact held
  · rw [raise_eq raises unrun held.raisable]
    unfold andThen
    dsimp only
    cases decide ctx raised origin u <;> rfl

/-! ## What it does, told -/

/-- What a raise asks of its unit: it works where the raise starts, ends what the raising Activity and an Escalation's throw leave, and
removes the work of the scope occurrence an interrupting catcher will clear. -/
structure Catching (ctx : Ctx) (v : UnitKey) (raised : Raised) (origin : Origin) (s : State) (effect : Effect) : Prop where
  signals : BySignal v
  placed : ∃ place, effect.places place ∧ place.scope = origin.scope
  hosted : ∀ host, origin.host = some host → Mine ctx.program v s effect host ∨ ∃ x, Owning s host x
  framed : ∀ host, origin.host = some host → ∀ x, Owning s host x → Closing (conditionReads ctx) ctx.program s effect host x
  thrown : ¬ Errs raised → ∀ id, origin.thrower = some id → Mine ctx.program v s effect id
  drops : ∀ x, Drops ctx raised origin s x → Reaches ctx.program s effect x ∧ Ends (conditionReads ctx) s effect x

theorem unheld_none {program : Program} (formed : WellFormed program s) (runless : s.slots.compensation.runMap = ∅) (x : ScopeOccurrenceId) : s.slots.compensation.holders.getD x ∅ = ∅ := by
  refine Std.ExtTreeMap.ext_mem_unit fun key => ?_
  rw [formed.holders x key, runless]
  simp

theorem raise_told (at_ : Raising ctx raised origin s s) (issuing : s.issuing = v) {effect : Effect} (does : Catching ctx v raised origin s effect) :
    Told (conditionReads ctx) ctx.program v s effect (raiseCells ctx raised origin s) := by
  obtain ⟨place, places, lies⟩ := does.placed
  have stands : place.scope ∈ s.scopeMap := lies ▸ scopeMap_of_ids at_.formed.distinct at_.stands
  have unparked : ∀ {x c}, Withdrawn x s c → c ≠ .parkedBy s.issuing := fun written same => by subst same; cases written
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · rcases written with rfl | ⟨x, drops, written⟩
    · exact .own .running
    · by_cases idled : c = .idled s.issuing
      · subst idled; rw [issuing]; exact .own .idled
      · exact .removed (does.drops x drops).1 (does.drops x drops).2 idled (unparked written) written.clears
  · rcases read with rfl | read | ⟨x, drops, written, keyed⟩
    · exact .own .running
    · cases read with
      | placed placed => exact .placed places stands (lies ▸ placed)
      | named above named => exact .named places stands (lies ▸ above) (unheld_none at_.formed at_.raisable.runless _) named
      | owners hosted =>
        rcases does.hosted _ hosted with mine | ⟨x, owns⟩
        · exact mine.read .owners
        · exact .closing (does.framed _ hosted x owns) does.signals .owners
      | frame hosted owns => exact .closing (does.framed _ hosted _ owns) does.signals .scope
      | thrower calm thrown => exact (does.thrown calm _ thrown).read .record
    · by_cases idled : c = .idled s.issuing
      · subst idled; rw [issuing]; exact .own .idled
      · exact .removing (does.drops x drops).1 (does.drops x drops).2 keyed idled (unparked written) written.clears

/-! ## Its effect -/

/-- What a raise does: it works where it starts and, where its catcher interrupts, in the scope occurrence that clears; it removes what
stands inside that, reading what the conditions there read; and it completes the Activity that raised. -/
def raisingEffect (ctx : Ctx) (raised : Raised) (origin : Origin) (host : Option (Occurrence × Element)) (element : ScopeOccurrenceId → ElementId) (s : State) : Effect where
  opens _ := False
  uses _ := False
  ends thing := ∃ o e, host = some (o, e) ∧ (completingEffect ctx e o).ends thing
  reads cell := (∃ o e, host = some (o, e) ∧ (completingEffect ctx e o).reads cell) ∨
    ∃ x, Drops ctx raised origin s x ∧ ∃ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item ∧ Above key.occurrence.scope x ∧ conditionReads ctx item.element cell.2
  writes _ := False
  removes removed := ∃ x, Drops ctx raised origin s x ∧ removed = Inside s x
  places place := place = ⟨origin.scope, origin.element⟩ ∨ ∃ x, Drops ctx raised origin s x ∧ place = ⟨x, element x⟩
  acts id := origin.host = some id ∨ origin.thrower = some id

theorem raising_drops {host : Option (Occurrence × Element)} {element : ScopeOccurrenceId → ElementId} {x : ScopeOccurrenceId} (drops : Drops ctx raised origin s x) (stands : x ∈ s.scopeMap)
    (interior : ∀ entry, s.scopeMap[x]? = some entry → Interior ctx.program entry) :
    Reaches ctx.program s (raisingEffect ctx raised origin host element s) x ∧ Ends (conditionReads ctx) s (raisingEffect ctx raised origin host element s) x := by
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  exact ⟨⟨entry, _, found, interior _ found, ⟨x, drops, rfl⟩, fun place _ above apart => ⟨above, fun entry' found' => by rw [found] at found'; cases found'; exact apart⟩⟩,
    fun key item found above name reads scope => .inr ⟨x, drops, key, item, found, above, reads⟩⟩

/-- **A raise is charged with the region its catcher clears**: some visit of its walk, the boundary that fires or the Event Sub-Process that
begins, withdraws it, and what the conditions there read is that region's `Lifetime`. -/
theorem raising_sound (edge : ctx.program.options.conditionalRetrigger = .edge) {host : Option (Occurrence × Element)} {element : ScopeOccurrenceId → ElementId}
    {bounded : Region → (Place → Prop) → Prop} {unit : WorkUnit} (completes : ∀ o e, host = some (o, e) → Acts ctx.program unit e)
    (charged : ∀ x, Drops ctx raised origin s x → ∃ visit chain region, Walked ctx.program unit visit chain ∧ Laws.Flow.VisitWithdraws ctx.program unit.walk chain visit region ∧
      bounded region (Inside s x) ∧ ∀ (key : ItemKey) item, s.openItems[key]? = some item → Above key.occurrence.scope x →
        ∃ id element subscription, Laws.Flow.MayRemove ctx.program region id ∧ ctx.program.element? id = some element ∧ Laws.Flow.Carries element subscription ∧ subscription? ctx item.element = some subscription) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (raisingEffect ctx raised origin host element s) where
  reads cell held := by
    rcases held with ⟨o, e, same, held⟩ | ⟨x, drops, key, item, found, above, trigger, condition, holds⟩
    · exact (completing_sound (bounded := bounded) edge (completes o e same)).reads cell held
    · obtain ⟨visit, chain, region, walked, withdraws, _, lies⟩ := charged x drops
      obtain ⟨id, element, subscription, removed, declared, carries, named⟩ := lies key item found above
      unfold conditionOf? at condition
      rw [named] at condition
      exact ⟨_, ⟨_, _, walked, .inr ⟨_, .inl (.removes withdraws removed declared carries condition), rfl⟩⟩, by rw [edge]; exact holds⟩
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends thing ended := by
    obtain ⟨o, e, same, ended⟩ := ended
    exact (completing_sound (bounded := bounded) edge (completes o e same)).ends thing ended
  withdraws removed same := by
    obtain ⟨x, drops, rfl⟩ := same
    obtain ⟨visit, chain, region, walked, withdraws, within, _⟩ := charged x drops
    exact ⟨region, ⟨visit, chain, walked, withdraws⟩, within⟩

/-- **The second half of Q3 for `raise`.** -/
theorem raise_held (wired : Wired ctx) (critical : Critical ctx raised) (at_ : Raising ctx raised origin s s) (issuing : s.issuing = v) :
    Runs (Raising ctx raised origin s) (Registry.hooks.raise ctx raised origin) (raiseCells ctx raised origin s) s ∧
      ∀ effect, Catching ctx v raised origin s effect → Told (conditionReads ctx) ctx.program v s effect (raiseCells ctx raised origin s) :=
  ⟨by simpa only [Registry.hooks] using raise_runs wired.raises (by rw [wired.options]; rfl) critical at_, fun _ does => raise_told at_ issuing does⟩

end K5bRaised

#print axioms K5bRaised.raise_held
#print axioms K5bRaised.raising_drops
#print axioms K5bRaised.raising_sound
