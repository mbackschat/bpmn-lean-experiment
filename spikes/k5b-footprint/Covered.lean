module

public import Kernel.Proofs.Compensation.Registered
public import Waits
import all Kernel.Feature.Compensation
import all Kernel.Feature.Compensation.Kept

/-! # Spike (K5b, stage two): what a compensation unit does lies in its throw's account

Sentence 2 of the checkpoint. A run in progress is `Owned`: what its throw's account says of the records it takes holds of every record it still
holds, at every depth, and of where it goes on. Then whatever a compensation unit queues or opens, in any number of nested runs begun or ended on the
way and whether or not a handler had to wait, is `Charged` to the throw of a run in progress. -/

@[expose] public section

namespace K5bCovered

open Kernel Kernel.Proofs.Compensation K5bWaits
open Kernel.Laws.State (WellFormed)
open Kernel.Laws.Compensation (BeginsEach FirstOf Keyed claimed withStarted)

/-- What the account of the throw `trigger` names: the handlers it may begin, each for a subject, the occurrence its run removes as it ends, and how
its thrower goes on. -/
structure Throw where
  begins : OccurrenceName → ElementId → ElementId → Prop
  leaves : OccurrenceName → OccurrenceId → Prop
  resumes : OccurrenceName → Resume → Prop

/-- Every handler `record`, or a record it keeps at any depth, may begin is the account's. -/
def Named (account : Throw) (trigger : OccurrenceName) (record : Compensable) : Prop :=
  (∀ handler, record.handler = some handler → account.begins trigger handler record.subject) ∧
    ∀ child ∈ record.children.values, ∀ handler, child.handler = some handler → account.begins trigger handler child.subject

/-- What a run in progress holds and where it goes on lie in its throw's account. -/
structure OwnedRun (account : Throw) (run : CompensationRun) : Prop where
  records : ∀ record ∈ claimed run, Named account run.trigger record
  leaves : ∀ occurrence, run.leave = some occurrence → account.leaves run.trigger occurrence
  resumes : ∀ resume, run.onEnd = .resume (some resume) → account.resumes run.trigger resume

def Owned (account : Throw) (s : State) : Prop := ∀ run ∈ s.slots.compensation.runs, OwnedRun account run

/-- A signal a compensation unit may queue: the begin of a handler the account names, a readiness of a run, the removal its end makes and the
thrower's continuation, each of one throw. -/
inductive Charged (account : Throw) : Signal → Prop where
  | begins {trigger subject request} : account.begins trigger request.element subject → Charged account (.begin request)
  | readies {scope trigger ordinal} : Charged account (.compensationReady scope trigger ordinal)
  | leaves {trigger occurrence} : account.leaves trigger occurrence → Charged account (.cancel occurrence)
  | completes {trigger occurrence leave} : account.resumes trigger (.complete occurrence leave) →
      Charged account (.complete occurrence leave (.values []) .outward)
  | occurs {trigger element at_ leave} : account.resumes trigger (.occur element at_ leave) →
      Charged account (.occur element at_ leave [] .outward [])
  | raises {trigger code message decided origin} : account.resumes trigger (.raise code message decided) →
      Charged account (.raise (.error code message) origin)

/-- What a unit's step from `s` to `t` did: what the runs hold stays owned, every signal it queued is charged, and so is every handler it stood a job
for. -/
structure Does (account : Throw) (s t : State) : Prop where
  owned : Owned account t
  signals : ∀ signal ∈ t.batchSignals, signal ∈ s.batchSignals ∨ Charged account signal
  jobs : ∀ (key : ItemKey) (item : OpenItem), t.openItems[key]? = some item → s.openItems[key]? = some item ∨ ∃ trigger subject, account.begins trigger item.element subject

variable {account : Throw}

theorem Does.refl {s : State} (owned : Owned account s) : Does account s s := ⟨owned, fun _ => .inl, fun _ _ => .inl⟩

theorem Does.trans {s t u : State} (first : Does account s t) (later : Does account t u) : Does account s u :=
  ⟨later.owned, fun signal inside => (later.signals signal inside).elim (first.signals signal) .inr,
    fun key item found => (later.jobs key item found).elim (first.jobs key item) .inr⟩

/-- A state operation that queues and opens nothing. -/
theorem Does.quiet {s t : State} (owned : Owned account t) (signals : t.batchSignals = s.batchSignals)
    (items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item) : Does account s t :=
  ⟨owned, fun _ inside => .inl (signals ▸ inside), fun key item found => .inl (items key item found)⟩

theorem Does.signal {s : State} (owned : Owned account s) {signal : Signal} (charged : Charged account signal) : Does account s (s.signal signal) := by
  rw [Laws.State.signal_eq]
  exact ⟨owned, fun found inside => (List.mem_append.mp inside).imp id fun last => by rw [List.mem_singleton.mp last]; exact charged, fun _ _ => .inl⟩

theorem OwnedRun.fewer {run next : CompensationRun} (held : OwnedRun account run) (records : ∀ r ∈ claimed next, r ∈ claimed run)
    (trigger : next.trigger = run.trigger) (leave : next.leave = run.leave) (onEnd : next.onEnd = run.onEnd) : OwnedRun account next :=
  ⟨fun r inside => trigger ▸ held.records r (records r inside), fun o same => trigger ▸ held.leaves o (leave ▸ same),
    fun r same => trigger ▸ held.resumes r (onEnd ▸ same)⟩

theorem Owned.sub {s t : State} (held : Owned account s) (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs) :
    Owned account t := fun run inside => held run (runs run inside)

theorem store_does {s : State} (held : Owned account s) {run : CompensationRun} (own : OwnedRun account run) : Does account s (s.storeRun run) := by
  rw [Laws.State.storeRun_eq]
  refine .quiet (fun other inside => ?_) rfl fun _ _ => id
  rcases Laws.State.mem_putRun_or inside with old | rfl
  · exact held other old
  · exact own

theorem erase_does {s : State} (held : Owned account s) (key : RunKey) : Does account s (s.eraseRun key) := by
  rw [Laws.State.eraseRun_eq]
  refine .quiet (held.sub fun run inside => ?_) rfl fun _ _ => id
  rw [Laws.State.runs_eq, Laws.State.removeRun_runMap] at inside
  exact (Laws.State.mem_runList_erase.mp inside).1

theorem unhold_does {s : State} (held : Owned account s) (owner : CompensationRun) (context : ScopeOccurrenceId) :
    Does account s (s.unholdRun owner.key context) := by
  refine .quiet ?_ (by rw [Laws.State.unholdRun_eq]) fun key item found => by rw [Laws.State.unholdRun_eq] at found; exact found
  rw [unholdRun_stored, unhold_mapped]
  intro run inside
  rw [mapped_runs s (unhold_trims owner context)] at inside
  obtain ⟨source, member, rfl⟩ := List.mem_map.mp inside
  have trims := unhold_trims owner context
  refine (held source member).fewer (fun r holds => ?_) (trims.sameTrigger source) (by split <;> rfl) (trims.sameEnd source)
  rcases List.mem_append.mp holds with waits | runs
  · exact List.mem_append_left _ (by rwa [trims.samePending source] at waits)
  · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp runs
    exact List.mem_append_right _ (Laws.State.Keyed.mem_values_iff.mpr ⟨k, trims.shrinks source k r found⟩)

theorem leave_does {s : State} (held : Owned account s) (le : Issue → Issue → Bool) (context : ScopeOccurrenceId) :
    Does account s (s.leaveScope le context) :=
  .quiet (held.sub fun _ inside => (left_runs s context).subset inside) (Laws.State.leaveScope_signals s context) fun key item found => by
    rw [(Laws.State.leaveScope_eq (le := le) s context).1] at found
    obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) s context []
    rw [made] at found
    exact Laws.State.ItemsSub.filter _ _ key item found

/-! ## What a record hands on -/

theorem releaseKept_named {trigger : OccurrenceName} (context : ScopeOccurrenceId) : ∀ (direct below : List CompensableChild),
    (∀ child ∈ direct ++ below, ∀ handler, child.handler = some handler → account.begins trigger handler child.subject) →
    ∀ record ∈ Feature.Compensation.releaseKept context direct below, Named account trigger record
  | [], _, _, _, inside => by unfold Feature.Compensation.releaseKept at inside; cases inside
  | child :: direct, below, named, record, inside => by
    simp only [Feature.Compensation.releaseKept, List.partition_eq_filter_filter] at inside
    rcases List.mem_cons.mp inside with rfl | later
    · refine ⟨fun handler same => named child (by simp) handler same, fun kept member handler same => ?_⟩
      obtain ⟨source, from_, rfl⟩ := List.mem_map.mp (Laws.Compensation.mem_childRecords member)
      exact named source (List.mem_append_right _ (List.mem_filter.mp from_).1) handler same
    · refine releaseKept_named context direct _ (fun kept member => ?_) record later
      rcases List.mem_append.mp member with old | rest
      · exact named kept (List.mem_append_left _ (List.mem_cons_of_mem _ old))
      · exact named kept (List.mem_append_right _ (List.mem_filter.mp rest).1)

theorem begunChildren_named {trigger : OccurrenceName} {record : Compensable} (named : Named account trigger record) (context : ScopeOccurrenceId) :
    ∀ begun ∈ Feature.Compensation.begunChildren record context, Named account trigger begun := by
  rw [Laws.Compensation.begunChildren_eq]
  refine releaseKept_named context _ _ fun child inside => named.2 child ?_
  rcases List.mem_append.mp inside with direct | below
  · exact (List.mem_filter.mp direct).1
  · exact (List.mem_filter.mp below).1

/-! ## The recursion -/

theorem enter_does {s entered : State} (held : Owned account s) {element : ElementId} {parent context : ScopeOccurrenceId} {locals : List (String × Value)}
    (enters : s.enterScope element parent locals none = (entered, context)) : Does account s entered := by
  rw [Laws.State.enterScope_eq] at enters
  cases enters
  exact .quiet held rfl fun _ _ => id

theorem job_does {s : State} (held : Owned account s) (dueMs : Nat) (priority : Option Int) {trigger : OccurrenceName} {handler subject : ElementId}
    (context : ScopeOccurrenceId) (named : account.begins trigger handler subject) : Does account s (s.openHandlerJob dueMs priority handler context).1 := by
  have reserves := Laws.State.reserve_reserves s handler context ItemSite.job.role
  refine ⟨fun run inside => held run ?_, fun signal inside => .inl ?_, fun key item found => ?_⟩
  · rwa [(Laws.State.openHandlerJob_shape s dueMs priority handler context).2] at inside
  · rw [Laws.State.openHandlerJob_eq, Laws.State.openSubscription_eq, Laws.State.putItem_eq] at inside
    have same : (s.reserve handler context ItemSite.job.role).1.batchSignals = s.batchSignals := reserves.batchSignals
    exact same ▸ inside
  · rw [Laws.State.openHandlerJob_eq, Laws.State.openSubscription_eq, Laws.State.putItem_eq] at found
    have same : (s.reserve handler context ItemSite.job.role).1.openItems = s.openItems := reserves.itemMap.1
    simp only [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact .inr ⟨trigger, subject, named⟩
    · exact .inl (same ▸ found)

theorem beginsEach_does {named : Compensable → Prop} {begin : State → Compensable → Except Failure (State × ScopeOccurrenceId)}
    (does : ∀ s r t c, Owned account s → named r → begin s r = .ok (t, c) → Does account s t) {s t : State}
    {started : List (ScopeOccurrenceId × Compensable)} (chain : BeginsEach begin s started t) (held : Owned account s)
    (all : ∀ r ∈ started.map (·.2), named r) : Does account s t := by
  induction chain with
  | nil => exact .refl held
  | cons ran _ later =>
    have first := does _ _ _ _ held (all _ (by simp)) ran
    exact first.trans (later first.owned fun r inside => all r (List.mem_cons_of_mem _ inside))

theorem runs_do (ctx : Ctx) : ∀ fuel,
    (∀ scope trigger s t, Owned account s → Feature.Compensation.advance ctx scope trigger s fuel = .ok t → Does account s t) ∧
    (∀ context owner s t, Owned account s → Feature.Compensation.release ctx context owner s fuel = .ok t → Does account s t) ∧
    (∀ trigger scope s record t context, Owned account s → Named account trigger record →
      Feature.Compensation.beginHandler ctx trigger scope s record fuel = .ok (t, context) → Does account s t)
  | 0 => ⟨fun _ _ _ _ _ ran => (by obtain ⟨_, _, none_, _⟩ := Laws.Compensation.advance_spec ran; cases none_),
      fun _ _ _ _ _ ran => (by obtain ⟨_, none_, _⟩ := Laws.Compensation.release_spec ran; cases none_),
      fun _ _ _ _ _ _ _ _ ran => (by obtain ⟨_, _, _, _, none_, _⟩ := Laws.Compensation.beginHandler_spec ran; cases none_)⟩
  | fuel + 1 => by
    obtain ⟨advances, releases, begins⟩ := runs_do ctx fuel
    refine ⟨fun scope trigger s t held ran => ?_, fun context owner s t held ran => ?_,
      fun trigger scope s record t context held named ran => ?_⟩
    · obtain ⟨less, run, same, first, rest⟩ := Laws.Compensation.advance_spec ran
      cases same
      have own := held run first.mem
      have triggered : run.trigger = trigger := first.1.2
      rcases rest with ⟨-, -, dropped, ended, rfl, rfl, plain, complete, occur, group, raise⟩ | ⟨started, begun, -, perm, -, -, chain, rfl⟩
      · have over : Does account s (run.leave.elim (s.eraseRun { scope, trigger }) fun occurrence => (s.eraseRun { scope, trigger }).signal (.cancel occurrence)) := by
          cases leaves : run.leave with
          | none => exact erase_does held _
          | some occurrence => exact (erase_does held _).trans (.signal (erase_does held _).owned (.leaves (own.leaves _ leaves)))
        rcases onEnd : run.onEnd with (_ | (⟨occurrence, leave⟩ | ⟨element, at_, leave⟩ | ⟨code, message, decided⟩)) | _
        · rw [plain onEnd]; exact over
        · rw [complete _ _ onEnd]; exact over.trans (.signal over.owned (.completes (own.resumes _ onEnd)))
        · rw [occur _ _ _ onEnd]; exact over.trans (.signal over.owned (.occurs (own.resumes _ onEnd)))
        · obtain ⟨_, _, rfl⟩ := raise _ _ _ onEnd; exact over.trans (.signal over.owned (.raises (own.resumes _ onEnd)))
        · obtain ⟨owner, _, released⟩ := group onEnd
          exact over.trans (releases _ _ _ _ over.owned released)
      · rw [Laws.Compensation.marked_eq] at perm ⊢
        have pending : ∀ r ∈ started.map (·.2), r ∈ run.pending.values := fun r inside => (List.mem_filter.mp (perm.mem_iff.mp inside)).1
        have open_ := beginsEach_does (named := Named account trigger) (fun _ _ _ _ held named ran => begins _ _ _ _ _ _ held named ran) chain held
          fun r inside => triggered ▸ own.records r (List.mem_append_left _ (pending r inside))
        have signals : ∀ (marks : List Issue) (f : Issue → Signal) (u : State), (∀ mark, Charged account (f mark)) → Does account s u →
            Does account s (marks.foldl (fun current completion => current.signal (f completion)) u) := by
          intro marks f
          induction marks with
          | nil => exact fun _ _ done => done
          | cons mark rest ih => exact fun u charged done => ih _ charged (done.trans (.signal done.owned (charged mark)))
        refine signals _ _ _ (fun mark => ?_) (open_.trans (store_does open_.owned (own.fewer (fun r holds => ?_) rfl rfl rfl)))
        · unfold Feature.Compensation.joinReady; exact .readies
        · rcases List.mem_append.mp holds with waits | runs
          · rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_filter_val, ← Laws.State.Keyed.values_eq, List.mem_filter] at waits
            exact List.mem_append_left _ waits.1
          · rcases withStarted_values runs with old | now
            · exact List.mem_append_right _ old
            · exact List.mem_append_left _ (pending r now)
    · obtain ⟨less, same, ⟨-, rfl⟩ | advanced⟩ := Laws.Compensation.release_spec ran
      · rw [Laws.Compensation.holdEnd_eq]; exact (leave_does held _ _).trans (.signal (leave_does held _ _).owned .readies)
      · cases same
        have left := leave_does held ctx.positionLe context
        have let_ := unhold_does left.owned owner context
        exact (left.trans let_).trans (advances _ _ _ _ let_.owned advanced)
    · obtain ⟨less, entered, began, facts, same, rfl, rest⟩ := Laws.Compensation.beginHandler_spec ran
      cases same
      have written : ∀ (u : State), Does account s u → Does account s (u.recordWrites facts) := fun u done => by
        rw [Laws.State.recordWrites_eq]; exact done.trans (.quiet done.owned rfl fun _ _ => id)
      have children := begunChildren_named named context
      refine written _ ?_
      rcases rest with ⟨-, enters, advanced⟩ | ⟨handler, element, priority, handled, -, -, enters, rfl⟩
      · have in_ := enter_does held enters
        have stored := store_does in_.owned (run := {
            trigger, scope := context, pending := Feature.Compensation.recordsOf ((Feature.Compensation.begunChildren record context).mergeSort
              (Feature.Compensation.retainedBefore ctx)), leave := none, onEnd := .group,
            joins := Feature.Compensation.joinsOf ctx ((Feature.Compensation.begunChildren record context).mergeSort
              (Feature.Compensation.retainedBefore ctx)) }) ⟨fun r holds => ?_, nofun, nofun⟩
        · exact (in_.trans stored).trans (advances _ _ _ _ stored.owned advanced)
        · rcases List.mem_append.mp holds with waits | none_
          · exact children r ((List.mergeSort_perm _ _).mem_iff.mp ((recordsOf_fewer _).subset waits))
          · rw [Laws.State.Keyed.empty_values] at none_; cases none_
      · have in_ := enter_does held enters
        have kept : Does account entered (entered.retain [] (Feature.Compensation.begunChildren record context)) := by
          rw [Laws.State.retain_eq]; exact .quiet in_.owned rfl fun _ _ => id
        have begins_ := named.1 handler handled
        split
        · exact (in_.trans kept).trans (job_does kept.owned _ _ context begins_)
        · exact (in_.trans kept).trans (.signal kept.owned (.begins (subject := record.subject) begins_))

/-! ## The units -/

/-- **The completion of a handler does what its throw's account names**: the handlers it lets begin, at once or in a readiness unit, those inside a
group it begins, the ends of the groups it finishes and the thrower's continuation. -/
theorem handlerCompleted_does {ctx : Ctx} {occurrence : Occurrence} {s t : State} (held : Owned account s)
    (ran : Feature.Compensation.handlerCompleted ctx occurrence s = .ok t) : Does account s t := by
  obtain ⟨_, _, ran⟩ := Laws.Compensation.handlerCompleted_spec ran
  exact (runs_do ctx _).2.1 _ _ _ _ held ran

/-- **So does a readiness unit**, which begins one join or ends the run. -/
theorem ready_does {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {s t : State} (held : Owned account s)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal s = .ok t) : Does account s t := by
  rcases Laws.Compensation.ready_spec ran with ⟨owner, _, _, context, _, _, advanced⟩ | ⟨owner, completion, record, join, began, context, begins, rfl⟩
  · rw [Laws.Compensation.unhold_eq] at advanced
    have let_ := unhold_does held owner context
    exact let_.trans ((runs_do ctx _).1 _ _ _ _ let_.owned advanced)
  · have own := held owner (List.mem_of_find?_eq_some join.found)
    have inside : record ∈ claimed owner := List.mem_append_left _ (Laws.State.Keyed.mem_values_iff.mpr ⟨_, join.pending⟩)
    have open_ := (runs_do ctx _).2.2 _ _ _ _ _ _ held (own.records record inside) begins
    refine open_.trans (store_does open_.owned (own.fewer (fun r holds => ?_) rfl rfl rfl))
    rcases List.mem_append.mp holds with waits | runs
    · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp waits
      rw [Std.ExtTreeMap.getElem?_erase] at found
      split at found
      · cases found
      · exact List.mem_append_left _ (Laws.State.Keyed.mem_values_iff.mpr ⟨k, found⟩)
    · rcases withStarted_values (started := [(context, record)]) (running := owner.running) runs with old | now
      · exact List.mem_append_right _ old
      · obtain rfl : r = record := by simpa using now
        exact inside

/-- **And the throw itself**, where the account names what it selects (`Selects`, sentence 1 and the visibility of its records): the records it takes,
and the handlers it begins at once because they wait for nothing. -/
theorem compensate_does {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId}
    {resume : Option Resume} {s t : State} (held : Owned account s) (indexed : Laws.State.RetainedIndexed s.slots.compensation)
    (selects : ∀ record ∈ s.slots.compensation.retained.values, record.scope ∈ Feature.Compensation.coveredScopes ctx.program s scope trigger →
      (∀ named, activity = some named → record.subject = named) → Named account trigger record)
    (leaves : ∀ occurrence, leave = some occurrence → account.leaves trigger occurrence)
    (resumes : ∀ next, resume = some next → account.resumes trigger next)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume s = .ok t) : Does account s t := by
  obtain ⟨taken, perm, advanced⟩ := Laws.Compensation.compensate_spec indexed ran
  have started : Does account s (s.startRun { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume, joins := Feature.Compensation.joinsOf ctx taken }) := by
    rw [Laws.State.startRun_eq]
    refine .quiet (fun other inside => ?_) rfl fun _ _ => id
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact held other old
    · refine ⟨fun r holds => ?_, leaves, fun next same => resumes next (by simpa using same)⟩
      rcases List.mem_append.mp holds with waits | none_
      · obtain ⟨retained, chosen⟩ := List.mem_filter.mp (perm.mem_iff.mp ((recordsOf_fewer _).subset waits))
        obtain ⟨sees, names⟩ := (Laws.Compensation.compensate_selects ctx s scope trigger activity r).mp chosen
        exact selects r retained sees names
      · rw [Laws.State.Keyed.empty_values] at none_; cases none_
  exact started.trans ((runs_do ctx _).1 _ _ _ _ started.owned advanced)

/-! ## The library's account of a throw -/

open Laws.Flow (Compensates HandlersOf SubjectOf Besides Compensated Handler)

/-- What `Laws.Flow` says of the throw `trigger` names: an element that compensates begins a handler of its own for a subject of that handler. Where
its run goes on, and what it removes, is read off the throw by the signal's own provenance and taken as it is. -/
def libraryAccount (program : Program) (leaves : OccurrenceName → OccurrenceId → Prop) (resumes : OccurrenceName → Resume → Prop) : Throw where
  begins trigger handler subject := ∃ thrower ∈ program.elements, thrower.header.id = trigger.element ∧ Compensates program thrower ∧
    ∃ element, element.header.id = handler ∧ HandlersOf program thrower element ∧ SubjectOf program element subject
  leaves := leaves
  resumes := resumes

/-- A handler the account names is one the throw's walk makes beside its completion, and its subject's records are the throw's to use. -/
theorem begins_charged {program : Program} {leaves : OccurrenceName → OccurrenceId → Prop} {resumes : OccurrenceName → Resume → Prop}
    {trigger : OccurrenceName} {handler subject : ElementId} (named : (libraryAccount program leaves resumes).begins trigger handler subject) :
    ∃ thrower ∈ program.elements, thrower.header.id = trigger.element ∧ Compensated program thrower subject ∧
      ∃ element, element.header.id = handler ∧ Besides program thrower (.enters element) := by
  obtain ⟨thrower, inside, same, compensates, element, is_, handles, subjects⟩ := named
  exact ⟨thrower, inside, same, ⟨compensates, element, handles, subjects⟩, element, is_, .compensated compensates handles⟩

/-- **And beside the completion of any other handler of the same throw**: whichever handler's completion a later begin waits for, its unit's account
holds the begin, so a schedule changes which unit begins a handler and not whether that unit is charged for it. -/
theorem begins_fellow {program : Program} {leaves : OccurrenceName → OccurrenceId → Prop} {resumes : OccurrenceName → Resume → Prop}
    (unique : ∀ e ∈ program.elements, ∀ f ∈ program.elements, e.header.id = f.header.id → e = f)
    {trigger : OccurrenceName} {own handler subject other : ElementId} (first : (libraryAccount program leaves resumes).begins trigger own other)
    (later : (libraryAccount program leaves resumes).begins trigger handler subject) :
    ∃ completing element, completing.header.id = own ∧ element.header.id = handler ∧ Besides program completing (.enters element) := by
  obtain ⟨thrower, inside, same, compensates, mine, mineIs, mineOf, -⟩ := first
  obtain ⟨thrower', inside', same', -, element, is_, handles, -⟩ := later
  obtain rfl := unique _ inside _ inside' (same.trans same'.symm)
  exact ⟨mine, element, mineIs, is_, .fellow mineOf.1 inside compensates mineOf rfl handles⟩

end K5bCovered
