module

public import Due
public import Exchange
public import Kernel.Proofs.Concurrency.Agreement
public import Kernel.Proofs.Concurrency.MeteredRuns
public import Kernel.Laws.Step.Commit
import all Due
import all Exchange
import all Kernel.State
import all Kernel.State.Rename
import all Kernel.Step
import all Kernel.Step.Commit
import all Kernel.Step.Order
import all Kernel.Laws.Step.Commit
import all Kernel.Laws.Step.Opening
import all Kernel.Proofs.Concurrency.Metered
import all Kernel.Proofs.Concurrency.Agreement

/-! # Spike (K5b, second pilot): from the exchange of two due units to one input's agreement

`Exchange` proves its induction over any system; the public statement speaks of metered runs. `closure` is the system between them: what `due`
offers without its meter, a round of joins and the completion included, as neither ever stands beside another action. `agrees_of_square` is the
link for every program: where any two due units exchange, a commit of `due` fixes all of `Agreement.Agrees`. The meter costs nothing here, since
the reference run paid for as many actions as any other takes; the run log costs nothing, since under `orderInvariant` the commit reads it only
to order the journal and the intents. -/

@[expose] public section

namespace K5bTies

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Agreement
open K5bExchange K5bDue

/-! ## The closure as a system -/

/-- A closure between two actions, without its meter and its log. `over` once the completion ran. -/
structure Config where
  round : List SlotKey
  over : Bool
  state : State

/-- The configuration a metered state stands at. -/
def at_ (m : Metered) : Config := ⟨m.round, false, m.state⟩

/-- Nothing is enabled before the joins. -/
def Rests (s : State) : Prop := enabledUnits s none (idleChecks s) = []

variable {hooks : Hooks} {ctx : Ctx}

/-- What the closure offers. Reading the round may fail where nothing else is offered; that failure is one of the completion's. -/
def Offers (hooks : Hooks) (ctx : Ctx) (c : Config) : Action → Prop
  | .unit e => c.round = [] ∧ Due c.state e
  | .join slot => ∃ later, c.round = slot :: later ∨ c.round = [] ∧ Rests c.state ∧ readyJoins hooks ctx c.state = .ok (slot :: later)
  | .finish => c.round = [] ∧ Rests c.state ∧
      ((readyJoins hooks ctx c.state = .ok [] ∧ c.state.idle State.root = true ∧ c.state.queuedSignals.isEmpty = true) ∨ ∃ f, readyJoins hooks ctx c.state = .error f)

/-- The joins left once the next one fired. -/
def left (hooks : Hooks) (ctx : Ctx) (c : Config) : List SlotKey :=
  match c.round with
  | _ :: later => later
  | [] => match readyJoins hooks ctx c.state with
    | .ok (_ :: later) => later
    | _ => []

def ranUnit (hooks : Hooks) (ctx : Ctx) (e : Enabled) (s : State) : Option State := (runEnabled hooks ctx e s).toOption.map fun p => { p.2 with reporting := [] }

/-- **The closure relation without its meter.** -/
def closure (hooks : Hooks) (ctx : Ctx) : Sys Config Action where
  offered c a := c.over = false ∧ c.state.status = .running ∧ Offers hooks ctx c a
  run a c := match a with
    | .unit e => (ranUnit hooks ctx e c.state).map fun s => ⟨[], false, s⟩
    | .join slot => (fireJoin hooks ctx slot c.state).toOption.map fun p => ⟨left hooks ctx c, false, { p.2 with reporting := [] }⟩
    | .finish => match readyJoins hooks ctx c.state with
      | .error _ => none
      | .ok _ => (completion hooks ctx c.state).toOption.map fun s => ⟨[], true, s⟩

/-! ## Metered runs are runs of it -/

theorem moves_runs {m m' : Metered} {a : Action} (moved : Moves hooks (due ctx) m a m') :
    (closure hooks ctx).offered (at_ m) a ∧ (closure hooks ctx).run a (at_ m) = some (at_ m') := by
  cases moved with
  | unit running empty picked _ ran =>
    refine ⟨⟨rfl, running, empty, picked⟩, ?_⟩
    simp only [due] at ran
    simp [closure, ranUnit, at_, ran, Except.toOption, Metered.charge]
  | @join slot later key after running next _ ran =>
    simp only [due] at ran
    have later_ : left hooks ctx (at_ m) = later := by
      rcases next with outstanding | ⟨empty, _, ready⟩
      · simp [left, at_, outstanding]
      · simp only [due] at ready; simp [left, at_, empty, ready]
    refine ⟨⟨rfl, running, later, next.imp id fun ⟨e, r, j⟩ => ⟨e, r, j⟩⟩, ?_⟩
    simp only [closure, later_]
    simp [at_, ran, Except.toOption, Metered.charge]

theorem reaches_runs {m m' : Metered} {trace : List Action} (reach : MReaches hooks (due ctx) m trace m') : Runs (closure hooks ctx) (at_ m) trace (at_ m') := by
  induction reach with
  | refl => exact .nil
  | step moved _ ih => obtain ⟨offered, ran⟩ := moves_runs moved; exact .cons offered ran ih

theorem finishes_offered {m : Metered} (running : m.state.status = .running) (finishes : Finishes hooks (due ctx) m) : (closure hooks ctx).offered (at_ m) .finish :=
  ⟨rfl, running, finishes.1, finishes.2.1, .inl ⟨finishes.2.2.1, finishes.2.2.2⟩⟩

theorem finish_runs {m : Metered} (finishes : Finishes hooks (due ctx) m) : (closure hooks ctx).run .finish (at_ m) = (completion hooks ctx m.state).toOption.map fun s => ⟨[], true, s⟩ := by
  have ready := finishes.2.2.1
  simp only [due] at ready
  simp [closure, at_, ready]

/-- A run that settles is a completion of as many actions. -/
theorem settles_completes {m : Metered} {trace : List Action} {settled : State × RunLog} (run : MRuns hooks (due ctx) m trace (.ok settled)) :
    ∃ e, Runs (closure hooks ctx) (at_ m) trace e ∧ Terminal (closure hooks ctx) e ∧ e.state = settled.1 := by
  cases run with
  | @settled _ m' reach settled =>
    refine ⟨_, reaches_runs reach, ?_, rfl⟩
    rintro a ⟨-, running, offered⟩
    rcases settled with stopped | ⟨empty, rested, ready, busy⟩
    · exact stopped running
    · simp only [due] at rested ready
      cases a with
      | unit e => have := offered.2.1; simp only [at_] at this; rw [rested] at this; cases this
      | join slot =>
        obtain ⟨later, one | ⟨_, _, two⟩⟩ := offered
        · simp only [at_] at one; rw [empty] at one; cases one
        · simp only [at_] at two; rw [ready] at two; cases two
      | finish =>
        obtain ⟨_, _, ⟨_, idle, quiet⟩ | ⟨f, failed⟩⟩ := offered
        · simp only [at_] at idle quiet; rw [idle, quiet] at busy; cases busy
        · simp only [at_] at failed; rw [ready] at failed; cases failed
  | @finished trace m' after reach running finishes _ ran =>
    refine ⟨⟨[], true, after⟩, (reaches_runs reach).snoc (finishes_offered running finishes) ?_, fun a offered => ?_, rfl⟩
    · rw [finish_runs finishes]; simp only [due] at ran; simp [ran, Except.toOption]
    · exact nomatch offered.1

theorem Runs.completes_end {c e : Config} {trace : List Action} (runs : Runs (closure hooks ctx) c trace e) (stops : Terminal (closure hooks ctx) e) :
    Completes (closure hooks ctx) c trace.length e := by simpa using K5bExchange.Runs.completes runs (.done stops)

/-- What a metered run offers, the system offers. -/
theorem offered_of {m : Metered} (running : m.state.status = .running) {a : Action} (offered : Offered hooks (due ctx) m a) : (closure hooks ctx).offered (at_ m) a := by
  cases a with
  | unit e => exact ⟨rfl, running, offered⟩
  | join slot => obtain ⟨later, next⟩ := offered; exact ⟨rfl, running, later, next.imp id fun ⟨e, r, j⟩ => ⟨e, r, j⟩⟩
  | finish => exact finishes_offered running offered

/-- An action that fails under the meter fails in the system. -/
theorem fails_fails {m : Metered} {failure : Failure} (fails : MFails hooks (due ctx) m failure) : ∃ a, (closure hooks ctx).offered (at_ m) a ∧ (closure hooks ctx).run a (at_ m) = none := by
  cases fails with
  | ready running empty rested ready =>
    simp only [due] at ready
    exact ⟨.finish, ⟨rfl, running, empty, rested, .inr ⟨_, ready⟩⟩, by simp [closure, at_, ready]⟩
  | @unit e _ running empty picked _ ran =>
    simp only [due] at ran
    exact ⟨.unit e, ⟨rfl, running, empty, picked⟩, by simp [closure, ranUnit, at_, ran, Except.toOption]⟩
  | @join slot later _ running next _ ran =>
    simp only [due] at ran
    exact ⟨.join slot, offered_of running ⟨later, next⟩, by simp [closure, at_, ran, Except.toOption]⟩
  | finish running finishes _ ran =>
    simp only [due] at ran
    exact ⟨.finish, finishes_offered running finishes, by rw [finish_runs finishes]; simp [ran, Except.toOption]⟩

/-! ## Only two units ever stand beside each other -/

theorem square_of_units {good : Config → Prop}
    (pairs : ∀ {c e e'}, good c → c.over = false → c.state.status = .running → c.round = [] → Due c.state e → Due c.state e' → e ≠ e' →
      SquareAt (closure hooks ctx) Eq c (.unit e) (.unit e')) : Square (closure hooks ctx) good Eq := by
  intro c x y a good_ offeredX offeredY other ran
  obtain ⟨over, running, x_⟩ := offeredX
  obtain ⟨-, -, y_⟩ := offeredY
  have none_ : ∀ {e : Enabled}, Rests c.state → ¬ Due c.state e := fun rests due => by have := due.1; rw [rests] at this; cases this
  cases x with
  | unit e =>
    cases y with
    | unit e' => exact pairs good_ over running x_.1 x_.2 y_.2 (fun same => other (same ▸ rfl)) ran
    | join slot =>
      obtain ⟨later, one | ⟨_, rests, _⟩⟩ := y_
      · rw [x_.1] at one; cases one
      · exact (none_ rests x_.2).elim
    | finish => exact (none_ y_.2.1 x_.2).elim
  | join slot =>
    obtain ⟨later, one⟩ := x_
    cases y with
    | unit e' =>
      rcases one with one | ⟨_, rests, _⟩
      · rw [y_.1] at one; cases one
      · exact (none_ rests y_.2).elim
    | join slot' =>
      obtain ⟨later', two⟩ := y_
      refine (other ?_).elim
      rcases one with one | ⟨one, _, ready⟩ <;> rcases two with two | ⟨two, _, ready'⟩
      · rw [one] at two; cases two; rfl
      · rw [one] at two; cases two
      · rw [one] at two; cases two
      · rw [ready] at ready'; cases ready'; rfl
    | finish =>
      obtain ⟨empty, _, ends⟩ := y_
      rcases one with one | ⟨_, _, ready⟩
      · rw [empty] at one; cases one
      · rcases ends with ⟨ready', _⟩ | ⟨_, ready'⟩ <;> (rw [ready] at ready'; cases ready')
  | finish =>
    cases y with
    | unit e' => exact (none_ x_.2.1 y_.2).elim
    | join slot =>
      obtain ⟨empty, _, ends⟩ := x_
      obtain ⟨later, one | ⟨_, _, ready⟩⟩ := y_
      · rw [empty] at one; cases one
      · rcases ends with ⟨ready', _⟩ | ⟨_, ready'⟩ <;> (rw [ready] at ready'; cases ready')
    | finish => exact (other rfl).elim

/-! ## The commit reads the log only for the order of what it lists -/

/-- Under `orderInvariant` the commit numbers the issues whatever the log. -/
theorem compact_log (start : State) (log log' : RunLog) (s : State) : compact .orderInvariant start log s = compact .orderInvariant start log' s := by
  have rank : issueRank .orderInvariant log = issueRank .orderInvariant log' := by funext issue; cases issue <;> rfl
  have order : issueOrder .orderInvariant log s = issueOrder .orderInvariant log' s := by unfold issueOrder; rw [rank]
  unfold compact assign positionsOf
  rw [order]

/-- `s` with another journal and other intents. -/
def withRecords (journal : List Transition) (intents : List BroadcastIntent) (s : State) : State := { s with journal, intents }

theorem advance_records (r : Issue → Issue) (next : TreeMap ClaimSlot Nat compare) (journal : List Transition) (intents : List BroadcastIntent) (s : State) :
    advanceCounters r next (withRecords journal intents s) = withRecords journal intents (advanceCounters r next s) := by
  unfold advanceCounters
  simp only [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine List.foldl_hom (withRecords journal intents) ?_
  rintro state ⟨slot, ordinal⟩
  cases slot <;> first
    | rfl
    | (dsimp only; split <;> split <;> first | rfl | (rename_i one other; exact absurd one other) | (rename_i one other; exact absurd other one))

theorem keyOf_records (journal : List Transition) (intents : List BroadcastIntent) (s : State) : (withRecords journal intents s).keyOf = s.keyOf := by
  funext occurrence
  unfold State.keyOf
  rw [Laws.State.instanceOf_congr (s := s) (t := withRecords journal intents s) rfl rfl]

theorem renameIndexes_records (r : Issue → Issue) (old new : TouchedEntries) (journal journal' : List Transition) (intents intents' : List BroadcastIntent)
    (s t : State) : renameIndexes r old new (withRecords journal intents s) (withRecords journal' intents' t) =
      withRecords journal' intents' (renameIndexes r old new s t) := by
  unfold renameIndexes
  rw [keyOf_records, keyOf_records]
  rfl

theorem recountIndexes_records (journal : List Transition) (intents : List BroadcastIntent) (s : State) :
    recountIndexes (withRecords journal intents s) = withRecords journal intents (recountIndexes s) := by
  unfold recountIndexes State.refsOf
  rw [keyOf_records]
  rfl

theorem renameTouched_records (r p : Issue → Issue) (c : Continuation → Continuation) (journal : List Transition) (intents : List BroadcastIntent) (s : State) :
    renameTouched r p c (withRecords journal intents s) = withRecords (journal.map (renameTransition r))
      (intents.map fun intent => { intent with origin := renameName r intent.origin }) (renameTouched r p c s) := by
  unfold renameTouched
  rw [show bulkRename (withRecords journal intents s) = bulkRename s from rfl]
  cases bulk : bulkRename s
  · let found := touchedFoundOf s
    let moved := found.renameFound r p c
    let variables := touchedFound ScopeOccurrenceId.fresh found.counts.scopes (fun _ => touchedScopes s.issued) s.variables
    exact renameIndexes_records r found.countedEntries moved.countedEntries journal _ intents _ s { s with
      scopeMap := moveFound found.scopes moved.scopes s.scopeMap
      occurrenceMap := moveFound found.occurrences moved.occurrences s.occurrenceMap
      variables := moveFound variables (variables.map fun (scope, entries) => (renameScope r scope, entries)) s.variables
      interrupted := s.interrupted.foldl (fun renamed scope mark => renamed.insert (renameScope r scope) mark) ∅
      endRaised := s.endRaised.foldl (fun renamed id mark => renamed.insert (renameId r id) mark) ∅
      openItems := moveFound found.items moved.items s.openItems
      slots := renameSlotsAt r s.issued found moved s.slots
      offerSeed := s.offerSeed.map (renameScope r)
      journal := s.journal.map (renameTransition r)
      intents := s.intents.map fun intent => { intent with origin := renameName r intent.origin }
      failure := s.failure.map (renameFailure r), handledError := s.handledError.map (renameFailure r) }
  · simp only [ite_true, renameState, bulk, show bulkRename (withRecords journal intents s) = bulkRename s from rfl]
    exact recountIndexes_records _ _ (renamedContent r p c s)

/-- The commit renames the journal and the intents entry by entry, and reads neither. -/
theorem compact_records (schedule : BranchSchedule) (start : State) (log : RunLog) (s : State) :
    ∃ (onJournal : Transition → Transition) (onIntents : BroadcastIntent → BroadcastIntent), ∀ journal intents,
      compact schedule start log { s with journal, intents } =
        (compact schedule start log s).map fun t => { t with journal := journal.map onJournal, intents := intents.map onIntents } := by
  by_cases empty : s.issued.isEmpty = true
  · exact ⟨id, id, fun journal intents => by simp [compact, empty, Except.map]⟩
  · refine ⟨renameTransition (renameBy (assign schedule start log s).1),
      fun intent => { intent with origin := renameName (renameBy (assign schedule start log s).1) intent.origin }, fun journal intents => ?_⟩
    change compact schedule start log (withRecords journal intents s) = _
    unfold compact
    rw [show (withRecords journal intents s).issued = s.issued from rfl, ite_eq_right empty, ite_eq_right empty]
    split
    · rfl
    · split
      · rfl
      · rw [show assign schedule start log (withRecords journal intents s) = assign schedule start log s from rfl,
          show positionsOf schedule start log (withRecords journal intents s) = positionsOf schedule start log s from rfl]
        simp only [renameTouched_records, advance_records]
        rfl

/-- The names a journal enters fit or not, whatever its order. -/
theorem bound_records {bound : Nat} {t first : State} {j j' : List Transition} {i i' : List BroadcastIntent} (journals : j.Perm j') (boxes : i.Perm i')
    (fits : boundIdentities bound (withRecords j i t) = .ok first) : ∃ right, boundIdentities bound (withRecords j' i' t) = .ok right ∧ SameCommit first right := by
  unfold boundIdentities at fits ⊢
  split at fits
  · cases fits
  · cases fits
    rename_i no
    split
    · rename_i yes
      refine absurd ?_ no
      simp only [withRecords] at yes ⊢
      exact journals.any_eq.trans yes
    · exact ⟨_, rfl, rfl, journals, boxes⟩

/-- **Two runs that end in one state commit the same**, whatever order their units ran in. -/
theorem commits_same {clocked e first : State} {log : RunLog} {program : Program} (ordered : program.options.branchSchedule = .orderInvariant)
    (closed : closing program clocked (.ok (e, log)) = .ok first) (log' : RunLog) : ∃ right, closing program clocked (.ok (e, log')) = .ok right ∧ SameCommit first right := by
  have split_ : ∀ log, closing program clocked (.ok (e, log)) = (compact .orderInvariant clocked log (Laws.Step.ordered log e)).bind (boundIdentities program.options.bounds.instanceIdentityBytes) := fun log => by
    unfold closing; rw [ordered]; rfl
  rw [split_] at closed ⊢
  rw [compact_log clocked log' log]
  obtain ⟨onJournal, onIntents, records⟩ := compact_records .orderInvariant clocked log (withRecords [] [] (Laws.Step.ordered log e))
  have one : compact .orderInvariant clocked log (Laws.Step.ordered log e) = _ := records (byRun log e.transitions) (byRun log e.outboxes).flatten
  have two : compact .orderInvariant clocked log (Laws.Step.ordered log' e) = _ := records (byRun log' e.transitions) (byRun log' e.outboxes).flatten
  rw [one] at closed
  rw [two]
  cases made : compact .orderInvariant clocked log (withRecords [] [] (Laws.Step.ordered log e)) with
  | error => rw [made] at closed; cases closed
  | ok t =>
    rw [made] at closed
    exact bound_records (((byRun_perm _ _).trans (byRun_perm _ _).symm).map _) (((byRun_perm _ _).trans (byRun_perm _ _).symm).flatten.map _) closed

/-! ## One input's agreement -/

/-- **From the exchange to the statement**, for any program: where every two due units exchange from the states `good` holds of, a commit of
`due` fixes what `due` does. -/
theorem agrees_of_square {good : Config → Prop} {program : Program} {clocked start first : State} (ordered : program.options.branchSchedule = .orderInvariant)
    (square : Square (closure hooks ctx) good Eq) (keeps : ∀ {c a c'}, good c → (closure hooks ctx).offered c a → (closure hooks ctx).run a c = some c' → good c')
    (begins : good (at_ (Metered.initial ctx start))) {trace : List Action} {settled : State × RunLog}
    (run : MRuns hooks (due ctx) (Metered.initial ctx start) trace (.ok settled)) (closed : closing program clocked (.ok settled) = .ok first) :
    Agrees hooks program ctx clocked start first (due ctx) := by
  have sim : Sim (closure hooks ctx) Eq Eq := ⟨fun same => by subst same; exact ⟨.inl fun _ => id, .rfl⟩, fun same ran => by subst same; exact ⟨_, ran, rfl⟩, fun same _ => same⟩
  have eqv : Equiv (@Eq Config) := ⟨fun _ => rfl, Eq.trans⟩
  obtain ⟨e, runs, stops, ends⟩ := settles_completes run
  have whole := Runs.completes_end runs stops
  -- the reference run paid for each of its actions
  have paid : trace.length ≤ (Metered.initial ctx start).fuel := by
    cases run with
    | settled reach _ => have := (accounting reach).2.1; omega
    | finished reach _ _ spend _ => have := (accounting reach).2.1; have := spend.1; simp; omega
  refine ⟨fun trace' m failure reach fails => ?_, fun trace' m reach stops' => ?_, fun trace' settled' run' => ?_⟩
  · obtain ⟨a, offered, failed⟩ := fails_fails fails
    obtain ⟨t, ran⟩ := never_fails square sim eqv keeps begins whole (reaches_runs reach) offered
    rw [ran] at failed; cases failed
  · obtain ⟨running, ⟨a, offered⟩, _⟩ := stops'
    have := offered_shorter square sim eqv keeps begins whole (reaches_runs reach) (offered_of running offered)
    have := (accounting reach).2.1
    omega
  · obtain ⟨e', runs', stops', ends'⟩ := settles_completes run'
    have same := (terminal_length square sim eqv keeps begins whole runs' stops').2
    subst same
    obtain ⟨s, log⟩ := settled
    obtain ⟨s', log'⟩ := settled'
    simp only at ends ends'
    subst ends; subst ends'
    exact commits_same ordered closed log'

end K5bTies
