module

public import Kernel.Proofs.Concurrency.EqualConfluent
public import Kernel.Proofs.Concurrency.EqualToken
import all Kernel.State
import all Kernel.State.Rename
import all Kernel.State.Busy
import all Kernel.State.Reach
import all Kernel.State.Called
import all Kernel.State.Occurrence
import all Kernel.Step
import all Kernel.Step.Commit
import all Kernel.Step.Order
import all Kernel.Proofs.Concurrency

/-! # Spike: the closure relation as a system of units

What `Concurrency.fire` enables and runs, as a `Confluent.System` whose units carry the work they run, and what two complete runs
that end in one state commit. Under `orderInvariant` the commit reads the run log only to order the journal and the intents. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-! ## What is enabled -/

/-- `key` queues `signal`, and no signal of its batch runs before it. -/
structure Heads (s : State) (key : UnitKey) (signal : Signal) : Prop where
  queued : s.queuedSignals[key]? = some signal
  least : ∀ k other, s.queuedSignals[k]? = some other → batchOf k = batchOf key → UnitKey.breadth.val k key ≠ .lt

/-- No signal of the batch is queued. -/
def Spent (s : State) (batch : UnitKey) : Prop := ∀ k signal, s.queuedSignals[k]? = some signal → batchOf k ≠ batch

theorem mem_heads {s : State} {p : UnitKey × Signal} : p ∈ headsOf s ↔ Heads s p.1 p.2 := by
  have spec := headsOf_spec s
  constructor
  · exact fun inside => ⟨mem_of_toList (spec.within _ inside), fun k other queued same =>
      spec.least _ inside (k, other) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued) same⟩
  · intro head
    obtain ⟨q, inside, same⟩ := spec.covers p (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr head.queued)
    have queued := mem_of_toList (spec.within _ inside)
    have one := head.least _ _ queued same
    have two := spec.least _ inside p (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr head.queued) same.symm
    have named : q.1 = p.1 := Classical.byContradiction fun apart => (Laws.State.UnitKey.breadth_total apart).elim one two
    have held : s.queuedSignals[p.1]? = some q.2 := by rw [← named]; exact queued
    have whole : q = p := Prod.ext named (Option.some.inj (held.symm.trans head.queued))
    exact whole ▸ inside

/-- While a signal is queued, the heads of the batches are enabled, of the batch that drains alone while it holds one. -/
theorem mem_enabled_signal {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {k : UnitKey} {sig : Signal}
    (queued : s.queuedSignals[k]? = some sig) {e : Enabled} :
    e ∈ enabledUnits s d idle ↔ ∃ key signal, e = .signal key signal (batchOf key) ∧ Heads s key signal ∧ ∀ b, d = some b → ¬ Spent s b → batchOf key = b := by
  constructor
  · intro member
    obtain ⟨p, inside, rfl⟩ := (enabled_heads (d := d) (idle := idle) queued).1 _ member
    refine ⟨p.1, p.2, rfl, mem_heads.mp inside, fun b same unspent => ?_⟩
    simp only [Spent, Classical.not_forall, Classical.not_not] at unspent
    obtain ⟨k', sig', queued', named⟩ := unspent
    obtain ⟨q, _, same', lies⟩ := (enabled_heads (d := d) (idle := idle) queued').2.2 (by rw [same, named]) _ member
    rw [(Enabled.signal.inj same').1]
    exact lies.trans named
  · rintro ⟨key, signal, rfl, head, drained⟩
    have listed : Enabled.signal key signal (batchOf key) ∈ signalsOf (headsOf s) := mem_signalsOf.mpr ⟨(key, signal), mem_heads.mpr head, rfl⟩
    rw [enabledUnits_eq]
    unfold enabledTail
    split
    · rename_i next found
      obtain ⟨b, same, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨q, inside, rfl⟩ := mem_signalsOf.mp (List.mem_of_find?_eq_some found)
      have named : batchOf q.1 = b := by simpa [Enabled.batch?] using List.find?_some found
      have headQ := mem_heads.mp inside
      have same := drained b same fun spent => spent _ _ headQ.queued named
      have : key = q.1 := Classical.byContradiction fun apart => (Laws.State.UnitKey.breadth_total apart).elim
        (headQ.least _ _ head.queued (same.trans named.symm)) (head.least _ _ headQ.queued (named.trans same.symm))
      have : signal = q.2 := Option.some.inj (head.queued.symm.trans (this ▸ headQ.queued))
      simp_all
    · rw [ite_eq_left (by cases signals : signalsOf (headsOf s) with
        | nil => rw [signals] at listed; cases listed
        | cons => rfl)]
      exact listed

/-- Once no signal is queued, every token and every idle check is. -/
theorem mem_enabled_rest {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} (quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none) {e : Enabled} :
    e ∈ enabledUnits s d idle ↔ (∃ key token, e = .token key token ∧ s.queuedTokens[key]? = some token) ∨ ∃ scope ∈ idle, e = .idle scope := by
  have none_ : signalsOf (headsOf s) = [] := List.eq_nil_iff_forall_not_mem.mpr fun e member => by
    obtain ⟨p, inside, _⟩ := mem_signalsOf.mp member
    exact absurd ((mem_heads.mp inside).queued) (by rw [quiet]; exact nofun)
  have tail : enabledUnits s d idle = s.queuedTokens.toList.map (fun (unit, token) => Enabled.token unit token) ++ idle.map .idle := by
    rw [enabledUnits_eq, none_]
    cases d <;> rfl
  rw [tail]
  simp only [List.mem_append, List.mem_map, Prod.exists]
  exact or_congr ⟨fun ⟨k, t, inside, same⟩ => ⟨k, t, same.symm, mem_of_toList inside⟩,
    fun ⟨k, t, same, queued⟩ => ⟨k, t, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued, same.symm⟩⟩
    ⟨fun ⟨x, inside, same⟩ => ⟨x, inside, same.symm⟩, fun ⟨x, inside, same⟩ => ⟨x, inside, same.symm⟩⟩

/-- Whether anything is enabled does not depend on what drains. -/
theorem empty_whatever {s : State} {idle : List ScopeOccurrence} {d : Option UnitKey} (empty : enabledUnits s d idle = []) (d' : Option UnitKey) :
    enabledUnits s d' idle = [] := by
  have quiet := unsignalled_of_empty (d := d) (idle := idle) (by rw [empty]; rfl)
  refine List.eq_nil_iff_forall_not_mem.mpr fun e member => ?_
  have := (mem_enabled_rest quiet (d := d)).mpr ((mem_enabled_rest quiet).mp member)
  rw [empty] at this; cases this

/-- Where `enabledUnits` offers nothing, neither does `rootFirst` (`offered_isEmpty`). -/
theorem rootFirst_nil {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} (empty : enabledUnits s d idle = []) : rootFirst s = [] := by
  have := offered_isEmpty s d idle
  rw [empty] at this
  simpa using this

theorem offered_nil {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} (empty : (enabledUnits s d idle ++ rootFirst s).isEmpty = true) :
    enabledUnits s d idle = [] :=
  List.isEmpty_iff.mp ((offered_isEmpty s d idle).symm.trans empty)

/-! ## The system -/

/-- A unit of the closure relation, with the work it runs: an enabled unit, the round of the joins ready, or the completion. -/
inductive Act where
  | unit (work : Enabled)
  | round
  | finish

/-- What drains after the act: a signal's batch, none after a group root (the corrected relation, `ClosureUnit.draining`). -/
def Act.drains : Act → Option UnitKey
  | .unit (.signal key _ _) => (ClosureUnit.signal key).draining
  | _ => none

def actEnabled (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (act : Act) (s : State) : Prop :=
  s.status = .running ∧ match act with
    | .unit work => work ∈ enabledUnits s d (idleChecks s) ++ rootFirst s
    | .round => enabledUnits s d (idleChecks s) = [] ∧ readyJoins hooks ctx s ≠ .ok []
    | .finish => enabledUnits s d (idleChecks s) = [] ∧ s.idle State.root = true ∧ readyJoins hooks ctx s = .ok []

def actRun (hooks : Hooks) (ctx : Ctx) : Act → State → Option State
  | .unit work, s => (unitRun hooks ctx work s).toOption
  | .round, s => match readyJoins hooks ctx s with
    | .ok slots => (fireRound hooks ctx slots s).toOption.map (·.2)
    | .error _ => none
  | .finish, s => (microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
      (fun state => .ok (endInstance ctx.positionLe .completed none state)) s).toOption

abbrev system (hooks : Hooks) (ctx : Ctx) : Confluent.System State Act (Option UnitKey) where
  enabled := actEnabled hooks ctx
  run := actRun hooks ctx
  drains := Act.drains

open Confluent (Goes Completes after)

variable {hooks : Hooks} {ctx : Ctx}

/-- What `fire` runs, the system runs: where a unit fails, the system's unit has no outcome. -/
theorem act_of_fire {d : Option UnitKey} {unit : ClosureUnit} {s : State} (running : s.status = .running) {outcome : Except Failure (List UnitKey × State)}
    (fired : fire hooks ctx d unit s = some outcome) :
    ∃ act, actEnabled hooks ctx d act s ∧ actRun hooks ctx act s = outcome.toOption.map (·.2) ∧ act.drains = unit.draining := by
  have worked : ((enabledUnits s d (idleChecks s) ++ rootFirst s).find? unit.names).map (fun found => (runEnabled hooks ctx found s).map fun (key, after) =>
      ([key], { after with reporting := [] })) = some outcome →
      (∀ work, unit.names work = true → work ∈ enabledUnits s d (idleChecks s) ++ rootFirst s → (Act.unit work).drains = unit.draining) →
      ∃ act, actEnabled hooks ctx d act s ∧ actRun hooks ctx act s = outcome.toOption.map (·.2) ∧ act.drains = unit.draining := by
    intro fired drains
    obtain ⟨work, found, rfl⟩ := Option.map_eq_some_iff.mp fired
    have member := List.mem_of_find?_eq_some found
    refine ⟨.unit work, ⟨running, member⟩, ?_, drains _ (List.find?_some found) member⟩
    simp only [actRun, unitRun]
    cases runEnabled hooks ctx work s <;> rfl
  cases unit with
  | signal key =>
    refine worked fired fun work named member => ?_
    cases work with
    | signal other signal batch =>
      simp only [ClosureUnit.names, beq_iff_eq] at named
      simp [Act.drains, named]
    | token | idle => cases named
  | token key | idle id =>
    refine worked fired fun work named member => ?_
    cases work <;> first | rfl | cases named
  | round =>
    dsimp only [fire] at fired
    split at fired
    · rename_i empty
      refine ⟨.round, ⟨running, offered_nil empty, ?_⟩, ?_, rfl⟩
      · intro none_; rw [none_] at fired; cases fired
      · simp only [actRun]
        split at fired
        · rename_i failed; rw [failed]; cases fired; rfl
        · cases fired
        · rename_i ready; rw [ready]; cases fired; rfl
    · cases fired
  | finish =>
    dsimp only [fire] at fired
    split at fired
    · rename_i ready
      obtain ⟨empty, idle⟩ := Bool.and_eq_true _ _ ▸ ready
      split at fired
      · rename_i none_
        refine ⟨.finish, ⟨running, offered_nil empty, idle, none_⟩, ?_, rfl⟩
        cases fired
        simp only [actRun]
        cases microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
          (fun state => .ok (endInstance ctx.positionLe .completed none state)) s <;> rfl
      · cases fired
    · cases fired

/-- Where `fire` runs nothing, the system enables nothing. -/
theorem quiet_of_complete {s : State} (complete : Complete hooks ctx s) (d : Option UnitKey) (act : Act) : ¬ actEnabled hooks ctx d act s := by
  rintro ⟨running, enabled⟩
  have none_ := complete.resolve_left fun apart => apart running
  have empty : enabledUnits s none (idleChecks s) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun work member => ?_
    have fires : ∀ unit : ClosureUnit, unit.names work = true → (∀ w, fire hooks ctx none unit s = none ↔
        (((enabledUnits s none (idleChecks s) ++ rootFirst s).find? unit.names).map w = (none : Option (Except Failure (List UnitKey × State))))) → False := fun unit named same => by
      have := (same fun _ => .ok ([], s)).mp (none_ unit)
      rw [Option.map_eq_none_iff, List.find?_eq_none] at this
      exact this _ (List.mem_append_left _ member) named
    cases work with
    | signal key => exact fires (.signal key) (by simp [ClosureUnit.names]) fun w => by simp [fire]
    | token key => exact fires (.token key) (by simp [ClosureUnit.names]) fun w => by simp [fire]
    | idle scope => exact fires (.idle scope.id) (by simp [ClosureUnit.names]) fun w => by simp [fire]
  have rootless := rootFirst_nil empty
  cases act with
  | unit work => rw [empty_whatever empty, rootFirst_nil (empty_whatever empty d)] at enabled; cases enabled
  | round =>
    have := none_ .round
    simp only [fire, empty, rootless, List.append_nil, List.isEmpty_nil, ite_true] at this
    split at this
    · cases this
    · rename_i ready; exact enabled.2 ready
    · cases this
  | finish =>
    have := none_ .finish
    simp only [fire, empty, rootless, List.append_nil, List.isEmpty_nil, Bool.true_and, enabled.2.1, ite_true, enabled.2.2] at this
    cases this

theorem goes_of_reaches {d d' : Option UnitKey} {log log' : RunLog} {s t : State} (reach : Concurrency.Reaches hooks ctx d log s d' log' t) :
    ∃ acts, Goes (system hooks ctx) d s acts t ∧ after (system hooks ctx) d acts = d' := by
  suffices ∀ {d0 s0 acts}, Goes (system hooks ctx) d0 s0 acts s → after (system hooks ctx) d0 acts = d →
      ∃ acts, Goes (system hooks ctx) d0 s0 acts t ∧ after (system hooks ctx) d0 acts = d' from this .nil rfl
  induction reach with
  | refl => exact fun goes same => ⟨_, goes, same⟩
  | step running fired _ ih =>
    intro d0 s0 acts goes same
    obtain ⟨act, enabled, ran, drains⟩ := act_of_fire running fired
    exact ih (goes.snoc (u := act) (by rw [same]; exact enabled) ran) (by rw [Confluent.after_snoc]; exact drains)

/-! ## What two runs commit -/

/-- The bursts of every two units enabled together commute, wherever `good` holds. -/
def Duels (hooks : Hooks) (ctx : Ctx) (good : Option UnitKey → State → Prop) : Prop :=
  ∀ {d s x y}, good d s → actEnabled hooks ctx d x s → actEnabled hooks ctx d y s → x ≠ y →
    ∃ mixed mine theirs rested rested', Confluent.Duel (system hooks ctx) d s x y mixed mine theirs rested rested'

/-- **A run that commits decides every run**: where bursts commute, each ends in the state the one ends in, and none fails. -/
theorem runs_agree {good : Option UnitKey → State → Prop}
    (keeps : ∀ {d u s m}, good d s → actEnabled hooks ctx d u s → actRun hooks ctx u s = some m → good u.drains m)
    (duels : Duels hooks ctx good) {log : RunLog} {start e : State} {last : RunLog} (at_ : good none { start with reporting := [] })
    (run : Runs hooks ctx log start (.ok (e, last))) {outcome : Except Failure (State × RunLog)} (other : Runs hooks ctx log start outcome) :
    ∃ last', outcome = .ok (e, last') := by
  cases run with
  | done reach complete =>
    obtain ⟨acts, goes, _⟩ := goes_of_reaches reach
    have whole := goes.completes (.done fun act => quiet_of_complete complete _ act)
    cases other with
    | done reach' complete' =>
      obtain ⟨_, goes', _⟩ := goes_of_reaches reach'
      have same := (Confluent.completes_one keeps duels at_ whole goes').2 fun act => quiet_of_complete complete' _ act
      exact ⟨_, by rw [same]⟩
    | fail reach' running failed =>
      obtain ⟨_, goes', drained⟩ := goes_of_reaches reach'
      obtain ⟨act, enabled, ran, _⟩ := act_of_fire running failed
      exact absurd ran ((Confluent.completes_one keeps duels at_ whole goes').1 act (by rw [drained]; exact enabled))

/-- The families keyed by a unit commit in some order of the run. -/
theorem byRun_perm {α : Type} (log : RunLog) (entries : TreeMap UnitKey α compare) : (byRun log entries).Perm (entries.toList.map (·.2)) := by
  unfold byRun
  refine ((List.mergeSort_perm _ _).map _).trans ?_
  rw [List.map_map]
  exact .refl _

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

theorem alike_of_perm {t : State} {j j' : List Transition} {i i' : List BroadcastIntent} (journal : j.Perm j') (intents : i.Perm i') :
    Alike id id { t with journal := j, intents := i } { t with journal := j', intents := i' } where
  status := rfl
  failure := rfl
  variables := ⟨t.variables.toList, .refl _, by simp, fun pair inside => by
    have : ∀ (l : List (ScopeOccurrenceId × Variables)), ∀ pair ∈ l.zip l, pair.1 = pair.2 := by
      intro l; induction l with
      | nil => exact nofun
      | cons x l ih => intro pair inside; exact (List.mem_cons.mp inside).elim (fun same => by rw [same]) (ih _)
    have := this _ pair inside
    rw [this]; exact ⟨rfl, rfl⟩⟩
  started := by simpa using (journal.flatMap_right _).map _
  ended := by simpa using journal.flatMap_right _
  waits := by
    have same : openKeys { t with journal := j, intents := i } = openKeys { t with journal := j', intents := i' } := by
      have one := keyOf_records j i t
      have other := keyOf_records j' i' t
      unfold withRecords at one other
      unfold openKeys
      rw [one, other]
      rfl
    rw [same]; simp
  intents := intents.map _

/-- **Two runs that end in one state commit alike**, whatever order their units ran in, with no identity renamed. -/
theorem commits_alike {start e left right : State} {log log' : RunLog} (one : orderJournal .orderInvariant start (.ok (e, log)) = .ok left)
    (other : orderJournal .orderInvariant start (.ok (e, log')) = .ok right) : Alike id id left right := by
  replace one := orderJournal_compact one
  replace other := orderJournal_compact other
  rw [compact_log start log' log] at other
  obtain ⟨onJournal, onIntents, records⟩ := compact_records .orderInvariant start log { ordered log e with journal := [], intents := [] }
  have one' := (records (byRun log e.transitions) (byRun log e.outboxes).flatten).symm.trans one
  have other' := (records (byRun log' e.transitions) (byRun log' e.outboxes).flatten).symm.trans other
  cases made : compact .orderInvariant start log { ordered log e with journal := [], intents := [] } with
  | error => rw [made] at one'; cases one'
  | ok t =>
    rw [made] at one' other'
    cases one'; cases other'
    exact alike_of_perm (((byRun_perm _ _).trans (byRun_perm _ _).symm).map _) (((byRun_perm _ _).trans (byRun_perm _ _).symm).flatten.map _)

end Kernel.Proofs.Concurrency.Equal
