module

public import Kernel.Laws.State.Invariant
import all Kernel.State.Wait

/-! # Laws of the kernel state: what each wait kind's view says

`Kernel.State.Wait`'s view (`OpenKind.view`) read per kind, the one module that opens its body: whether a kind awaits a
trigger (`Kernel.Laws.State.AwaitsTrigger`), a job's and a Timer's incident, and where an item of each kind stands
(`Kernel.Laws.State.Sited`). An opener law field stated over one kind's payload discharges a kind-indexed clause from
that kind through one lemma here, and never matches `OpenKind`, whose owners are `Kernel.State.Wait` and
`Kernel.Proofs.Step`; each lemma names one kind (KD8). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

/-! ### Where a job of each phase stands

`JobPhase.Stands`' arms, one per phase, so an importer opens or reads its own phase's without the body. -/

section Stands

variable {program : Program} {element : ElementId} {place : JobPlace}

theorem stands_before {incoming : Option FlowId} : (JobPhase.before incoming).Stands program element place ↔
    place.role = .job ∧ ∀ flow, incoming = some flow → program.target? flow = some element := by rfl

theorem stands_after {flow : FlowId} : (JobPhase.after flow).Stands program element place ↔ place.role = .job := by rfl

theorem stands_finish : JobPhase.finish.Stands program element place ↔
    place.role = .job ∧ (program.outgoing? element).any (·.isEmpty) = true := by rfl

theorem stands_staged : JobPhase.staged.Stands program element place ↔
    place.role = .element ∧ place.intoBody = true ∧ program.stagesInstances element = true ∧
      ((program.element? element).bind (·.start?)).isSome = false := by rfl

theorem stands_counted : JobPhase.counted.Stands program element place ↔
    place.role = .job ∧ place.intoBody = true := by rfl

theorem stands_handler : JobPhase.handler.Stands program element place ↔
    place.role = .job ∧ place.entered = some element := by rfl

/-- An `asyncBefore` job releases no flow, and neither does a `finish` one. -/
theorem view_flow_before {incoming : Option FlowId} : (JobPhase.before incoming).view.flow = none := by rfl
theorem view_flow_finish : JobPhase.finish.view.flow = none := by rfl

theorem stands_delivery : JobPhase.delivery.Stands program element place ↔ place.role = .job := by rfl

end Stands

/-- A reservation continuing by its flows is no staged instance. -/
theorem not_stagedInstance_flow {occurrence : Occurrence} (flows : occurrence.continuation = .flow) :
    ¬ StagedInstance occurrence := fun ⟨_, _, body, into⟩ => by
  simpa using congrArg Continuation.body? (flows.symm.trans into)

/-- A job-role reservation, an instance's `asyncAfter` anchor among them (R-04), is no staged instance. -/
theorem not_stagedInstance_job {occurrence : Occurrence} (job : occurrence.role = .job) :
    ¬ StagedInstance occurrence := fun ⟨_, element, _⟩ => by
  rw [job] at element; cases element

variable {program : Program}

open Kernel

/-- A subscription's item waits for a trigger: no effect result or incident command closes it. -/
theorem triggers_await : (∀ detail, AwaitsTrigger (.timer detail)) ∧ (∀ detail, AwaitsTrigger (.message detail)) ∧
    (∀ detail, AwaitsTrigger (.signal detail)) ∧ ∀ detail, AwaitsTrigger (.conditional detail) :=
  ⟨fun detail => by cases open_ : detail.incidentOpen <;> simp [AwaitsTrigger, OpenKind.view, open_], fun _ => ⟨rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- `JobDetail.incidentOpen` restated: a job's incident is open at no retries, or held. -/
theorem incidentOpen_eq (job : JobDetail) : job.incidentOpen = (job.retries == some 0 || job.incidentHeld) := by
  simp only [JobDetail.incidentOpen]

/-- `TimerDetail.incidentOpen` restated: a Timer's incident is open at no retries. -/
theorem timerIncidentOpen_eq (timer : TimerDetail) : timer.incidentOpen = (timer.retries == some 0) := by
  simp only [TimerDetail.incidentOpen]

/-! ### How each kind's wait ends

`Closing`'s readings per constructor, by which the laws rewrite, so no law matches it: its owners are `Kernel.State.Wait`,
`Kernel.Run` and `Kernel.Proofs.Step`. -/

theorem inputTag_caller (input : CallerInput) : (Closing.caller input).inputTag = some input.inputTag := by rfl
theorem deadlineMs_caller (input : CallerInput) : (Closing.caller input).deadlineMs = none := by rfl
theorem deadlineMs_timer (firing : Firing) : (Closing.timer firing).deadlineMs = some firing.dueMs := by rfl
theorem deadlineMs_job (firing : Firing) : (Closing.job firing).deadlineMs = none := by rfl

theorem userTask_closing (detail : UserTaskDetail) : (OpenKind.userTask detail).view.closing = .caller .command := by rfl
theorem message_closing (detail : MessageWaitDetail) : (OpenKind.message detail).view.closing = .caller .deliver := by rfl
theorem signal_closing (detail : SignalWaitDetail) : (OpenKind.signal detail).view.closing = .caller .deliver := by rfl
theorem conditional_closing (detail : ConditionalWaitDetail) : (OpenKind.conditional detail).view.closing = .write := by rfl
theorem effect_closing (detail : EffectDetail) : (OpenKind.effect detail).view.closing = .effect detail := by rfl
theorem incident_closing (detail : IncidentDetail) : (OpenKind.incident detail).view.closing = .caller .command := by rfl

theorem timer_closing (detail : TimerDetail) : (OpenKind.timer detail).view.closing =
    if detail.incidentOpen then .caller .command else .timer detail.firing := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]

theorem job_closing (detail : JobDetail) : (OpenKind.job detail).view.closing =
    if detail.incidentOpen then .caller .command else .job detail.firing := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]

/-- A Timer whose incident is open names no due time, publishes an incident command and stays a Timer, so a firing that
names it is refused as out of retries (`Feature.Subscriptions.retriesExhausted`), as CIB acquires no such job (R3). -/
theorem timer_incident_unfired {detail : TimerDetail} (open_ : detail.incidentOpen = true) :
    (OpenKind.timer detail).view.deadlineMs = none ∧ (OpenKind.timer detail).view.closing.inputTag = some .command ∧
      (OpenKind.timer detail).view.timer = some detail := by
  simp [OpenKind.view, WaitView.deadlineMs, deadlineMs_caller, inputTag_caller, CallerInput.inputTag, open_]

/-- A Timer whose incident is not open names its deadline. -/
theorem timer_dated {detail : TimerDetail} (closed : detail.incidentOpen = false) :
    (OpenKind.timer detail).view.deadlineMs = some detail.deadlineMs := by
  simp [WaitView.deadlineMs, timer_closing, deadlineMs_timer, TimerDetail.firing, closed]

/-- Only a cycle Timer follows itself up. -/
theorem followUp_recurs {timer next : TimerDetail} (follows : timer.followUp = some next) : timer.recurrence.isSome = true := by
  unfold TimerDetail.followUp at follows
  split at follows <;> simp_all

/-- A cycle Timer's next occurrence keeps its priority and suspension, as CIB copies the job it follows
(`TimerEntity.java:64-80`): the one job creation that evaluates no priority and reads no job definition's suspension
(R-43, R-31). -/
theorem followUp_keeps {timer next : TimerDetail} (follows : timer.followUp = some next) :
    next.priority = timer.priority ∧ next.suspension = timer.suspension := by
  unfold TimerDetail.followUp at follows
  split at follows
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp follows
    exact ⟨rfl, rfl⟩
  all_goals cases follows

/-- An asynchronous continuation's job awaits its job input. -/
theorem job_awaits (detail : JobDetail) : AwaitsTrigger (.job detail) := by
  cases open_ : detail.incidentOpen <;> simp [AwaitsTrigger, OpenKind.view, open_]

/-- A User Task's item stands at an Activity and is no job. -/
theorem userTask_sited {element : ElementId} (detail : UserTaskDetail)
    (activity : ((program.element? element).bind (·.activity?)).isSome = true) :
    Sited program (.userTask detail) element ∧ (OpenKind.userTask detail).view.job = none := by
  simp [Sited, OpenKind.view, activity]

/-- A Message's item stands at an Activity, a Receive Task's, or at a subscription's element, and is no job. -/
theorem message_sited {element : ElementId} (detail : MessageWaitDetail)
    (placed : ((program.element? element).bind (·.activity?)).isSome = true ∨ Laws.IL.Reservable program element) :
    Sited program (.message detail) element ∧ (OpenKind.message detail).view.job = none := by
  simp [Sited, OpenKind.view, placed]

/-- A Signal's item stands at a subscription's element and is no job. -/
theorem signal_sited {element : ElementId} (detail : SignalWaitDetail) (reservable : Laws.IL.Reservable program element) :
    Sited program (.signal detail) element ∧ (OpenKind.signal detail).view.job = none := by
  simp [Sited, OpenKind.view, reservable]

/-- A Conditional's item stands anywhere `Sited` says nothing of, and is no job. -/
theorem conditional_sited (element : ElementId) (detail : ConditionalWaitDetail) :
    Sited program (.conditional detail) element ∧ (OpenKind.conditional detail).view.job = none := by
  simp [Sited, OpenKind.view]

/-- A Timer's item stands at a subscription's element, a repeating one at a boundary or a start, and is no job. -/
theorem timer_sited {element : ElementId} (detail : TimerDetail)
    (reservable : Laws.IL.Reservable program element ∨ Laws.IL.TimesOut program element)
    (repeating : detail.recurrence.isSome = true → Repeatable program element) :
    Sited program (.timer detail) element ∧ (OpenKind.timer detail).view.job = none := by
  cases open_ : detail.incidentOpen <;> simp [Sited, OpenKind.view, open_, reservable] <;> exact repeating

/-- An effect's item stands at an Activity or an Event and is no job. -/
theorem effect_sited {element : ElementId} (detail : EffectDetail)
    (placed : ((program.element? element).bind (·.activity?)).isSome = true ∨
      ((program.element? element).bind (·.event?)).isSome = true) :
    Sited program (.effect detail) element ∧ (OpenKind.effect detail).view.job = none := by
  simp [Sited, OpenKind.view, placed]

/-- An incident's item stands at an Activity or an Event and is no job. -/
theorem incident_sited {element : ElementId} (detail : IncidentDetail)
    (placed : ((program.element? element).bind (·.activity?)).isSome = true ∨
      ((program.element? element).bind (·.event?)).isSome = true) :
    Sited program (.incident detail) element ∧ (OpenKind.incident detail).view.job = none := by
  simp [Sited, OpenKind.view, placed]

/-- `Sited` says nothing of a job, which stands where its phase says (`JobPhase.Stands`). -/
theorem job_sited (element : ElementId) (detail : JobDetail) : Sited program (.job detail) element := by
  cases open_ : detail.incidentOpen <;> simp [Sited, OpenKind.view, open_]

/-- Where a User Task's item stands: at an Activity. -/
theorem Sited.userTask {kind : OpenKind} {element : ElementId} (placed : Sited program kind element)
    (found : kind.view.userTask.isSome = true) : ((program.element? element).bind (·.activity?)).isSome = true :=
  placed.1 found

/-- Where a Timer's item stands: at a subscription's element, where a Timer may repeat if it does. -/
theorem Sited.timer {kind : OpenKind} {element : ElementId} {timer : TimerDetail} (placed : Sited program kind element)
    (found : kind.view.timer = some timer) :
    (Laws.IL.Reservable program element ∨ Laws.IL.TimesOut program element) ∧
      (timer.recurrence.isSome = true → Repeatable program element) :=
  ⟨placed.2.2.2.1 (by rw [found]; rfl), placed.2.2.2.2.2 timer found⟩

/-- Where an effect's or an incident's item stands: at an Activity or an Event. -/
theorem Sited.work {kind : OpenKind} {element : ElementId} (placed : Sited program kind element)
    (waits : kind.view.effect.isSome = true ∨ kind.view.incident.isSome = true) :
    ((program.element? element).bind (·.activity?)).isSome = true ∨
      ((program.element? element).bind (·.event?)).isSome = true :=
  placed.2.2.2.2.1 waits

/-- What a job's view reads is the job. -/
theorem job_view (detail : JobDetail) : (OpenKind.job detail).view.job = some detail := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]

/-- Where an open job stands, in its item's words: on its site's counter at its element, in its scope occurrence, for its
anchor stands there (`Owned.itemOccurrences`). -/
theorem job_stands {s : State} (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems)
    {job : JobDetail} (found : item.kind.view.job = some job) :
    ∃ continuation, job.phase.Stands program item.element (placeFor item.site.role continuation item.scope) := by
  obtain ⟨occurrence, present, named, same⟩ := formed.owned.itemOccurrences item member
  obtain ⟨-, role, stands⟩ := (formed.sited item member).2.1 job found occurrence present named
  exact ⟨occurrence.continuation, by simpa only [jobPlace, role, same.1, same.2] using stands⟩

/-- A job is no User Task, channel or effect. -/
theorem job_unworked (detail : JobDetail) : (OpenKind.job detail).view.userTask = none ∧
    (OpenKind.job detail).view.channel = none ∧ (OpenKind.job detail).view.effect = none := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]

/-- No job, Conditional, effect or incident is a Timer. -/
@[simp] theorem job_untimed (detail : JobDetail) : (OpenKind.job detail).view.timer = none := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]
@[simp] theorem job_unsignalled (detail : JobDetail) : (OpenKind.job detail).view.signal = none := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]
@[simp] theorem conditional_untimed (detail : ConditionalWaitDetail) : (OpenKind.conditional detail).view.timer = none := by
  simp [OpenKind.view]
@[simp] theorem message_untimed (detail : MessageWaitDetail) : (OpenKind.message detail).view.timer = none := by
  simp [OpenKind.view]
@[simp] theorem signal_untimed (detail : SignalWaitDetail) : (OpenKind.signal detail).view.timer = none := by
  simp [OpenKind.view]
@[simp] theorem userTask_untimed (detail : UserTaskDetail) : (OpenKind.userTask detail).view.timer = none := by
  simp [OpenKind.view]
@[simp] theorem effect_untimed (detail : EffectDetail) : (OpenKind.effect detail).view.timer = none := by
  simp [OpenKind.view]
@[simp] theorem incident_untimed (detail : IncidentDetail) : (OpenKind.incident detail).view.timer = none := by
  simp [OpenKind.view]

/-- Only a Signal's view holds a Signal: each other kind's, read through its own view (`OpenKind.view`). -/
@[simp] theorem timer_unsignalled (detail : TimerDetail) : (OpenKind.timer detail).view.signal = none := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]
@[simp] theorem message_unsignalled (detail : MessageWaitDetail) : (OpenKind.message detail).view.signal = none := by
  simp [OpenKind.view]
@[simp] theorem conditional_unsignalled (detail : ConditionalWaitDetail) : (OpenKind.conditional detail).view.signal = none := by
  simp [OpenKind.view]
@[simp] theorem effect_unsignalled (detail : EffectDetail) : (OpenKind.effect detail).view.signal = none := by
  simp [OpenKind.view]
@[simp] theorem incident_unsignalled (detail : IncidentDetail) : (OpenKind.incident detail).view.signal = none := by
  simp [OpenKind.view]
@[simp] theorem userTask_unsignalled (detail : UserTaskDetail) : (OpenKind.userTask detail).view.signal = none := by
  simp [OpenKind.view]

/-- What a Conditional's view reads is the Conditional. -/
theorem conditional_view (detail : ConditionalWaitDetail) : (OpenKind.conditional detail).view.conditional = some detail := by
  simp [OpenKind.view]

/-- What a Timer's view reads is the Timer. -/
theorem timer_view (detail : TimerDetail) : (OpenKind.timer detail).view.timer = some detail := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]

/-- Only a job's site and an instance's hold a job. -/
theorem SiteFits.unjobbed {site : ItemSite} {kind : OpenKind} {element : ElementId}
    (fits : SiteFits program site kind element) (unjob : site ≠ .job) (unstaged : site ≠ .staged)
    (undelivered : ∀ host, site ≠ .delivery host) : kind.view.job = none := by
  cases site with
  | job => exact (unjob rfl).elim
  | staged => exact (unstaged rfl).elim
  | delivery host => exact (undelivered host rfl).elim
  | wait | boundary _ | arm _ | start => exact fits.1
  | timeout _ _ =>
    obtain ⟨⟨timer, rfl⟩, -⟩ := fits
    cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_]

/-- A site's fit reads no host. -/
theorem SiteFits.mapHost {program : Program} {site : ItemSite} {kind : OpenKind} {element : ElementId}
    (f : OccurrenceId → OccurrenceId) : SiteFits program (site.mapHost f) kind element ↔ SiteFits program site kind element := by
  cases site <;> simp [SiteFits, Declares]

/-- Where a Timer stands reads no host. -/
theorem TimerStands.mapHost {site : ItemSite} {element : ElementId} (f : OccurrenceId → OccurrenceId)
    (stands : TimerStands program site element) : TimerStands program (site.mapHost f) element := by
  rcases stands with ⟨role, reservable⟩ | ⟨task, listener, rfl⟩
  · exact .inl ⟨by rw [mapHost_role, role], reservable⟩
  · exact .inr ⟨f task, listener, mapHost_timeout f task listener⟩

/-! ## Where a site's item stands, per kind

Each lemma names the one kind an opener or a rekind writes, and reads only that kind's view (`SiteFits`). -/

/-- A timeout listener's site stands at an element with one. -/
theorem SiteFits.timesOut {task : OccurrenceId} {listener : String} {kind : OpenKind} {element : ElementId}
    (fits : SiteFits program (.timeout task listener) kind element) : Laws.IL.TimesOut program element := by
  unfold Laws.IL.TimesOut
  cases listed : Laws.IL.timeoutsOf program element with
  | nil => have declared := fits.2; rw [listed] at declared; cases declared
  | cons _ _ => rfl

/-- A Timer of a listener its User Task declares fits that listener's site. -/
theorem timeout_fits {task : OccurrenceId} {listener : String} {element : ElementId} (detail : TimerDetail)
    (declared : (Laws.IL.timeoutsOf program element).any (·.id == listener) = true) :
    SiteFits program (.timeout task listener) (.timer detail) element :=
  ⟨⟨detail, rfl⟩, declared⟩

/-- A subscription's kind fits any site that declares it (`Declares`): it is no job, and a wait it stands at is a
catch Event. -/
theorem timer_fits {site : ItemSite} {element : ElementId} (detail : TimerDetail) (declared : Declares program site element) :
    SiteFits program site (.timer detail) element := by
  cases site with
  | job | staged | timeout _ _ | delivery _ => exact declared.elim
  | wait => exact ⟨by cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_], fun _ => .inr declared⟩
  | boundary _ | arm _ | start => exact ⟨by cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_], declared⟩

theorem message_fits {site : ItemSite} {element : ElementId} (detail : MessageWaitDetail)
    (declared : Declares program site element) : SiteFits program site (.message detail) element := by
  cases site with
  | job | staged | timeout _ _ | delivery _ => exact declared.elim
  | wait => exact ⟨by simp [OpenKind.view], fun _ => .inr declared⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], declared⟩

theorem signal_fits {site : ItemSite} {element : ElementId} (detail : SignalWaitDetail)
    (declared : Declares program site element) : SiteFits program site (.signal detail) element := by
  cases site with
  | job | staged | timeout _ _ | delivery _ => exact declared.elim
  | wait => exact ⟨by simp [OpenKind.view], fun _ => .inr declared⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], declared⟩

theorem conditional_fits {site : ItemSite} {element : ElementId} (detail : ConditionalWaitDetail)
    (declared : Declares program site element) : SiteFits program site (.conditional detail) element := by
  cases site with
  | job | staged | timeout _ _ | delivery _ => exact declared.elim
  | wait => exact ⟨by simp [OpenKind.view], fun _ => .inr declared⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], declared⟩

/-! ## What fires each kind (`FiredFits`)

Each lemma names one kind; `Kernel.Proofs.Step` tells the kinds apart. -/

theorem userTask_unfired (detail : UserTaskDetail) (fired : Fired) : ¬ FiredFits fired (.userTask detail) := by
  cases fired <;> simp [FiredFits, OpenKind.view]

theorem message_fired {detail : MessageWaitDetail} {fired : Fired} (fits : FiredFits fired (.message detail)) :
    ∃ delivery, fired = .message delivery := by
  cases fired <;> simp_all [FiredFits, OpenKind.view]

theorem signal_fired {detail : SignalWaitDetail} {fired : Fired} (fits : FiredFits fired (.signal detail)) :
    ∃ firing, fired = .signal firing := by
  cases fired <;> simp_all [FiredFits, OpenKind.view]

theorem conditional_fired {detail : ConditionalWaitDetail} {fired : Fired} (fits : FiredFits fired (.conditional detail)) :
    ∃ write, fired = .condition write := by
  cases fired <;> simp_all [FiredFits, OpenKind.view]

theorem timer_fired {detail : TimerDetail} {fired : Fired} (fits : FiredFits fired (.timer detail)) :
    ∃ at_, fired = .timer at_ := by
  cases fired <;> cases open_ : detail.incidentOpen <;> simp_all [FiredFits, OpenKind.view]

theorem effect_unfired (detail : EffectDetail) (fired : Fired) : ¬ FiredFits fired (.effect detail) := by
  cases fired <;> simp [FiredFits, OpenKind.view]

theorem incident_unfired (detail : IncidentDetail) (fired : Fired) : ¬ FiredFits fired (.incident detail) := by
  cases fired <;> simp [FiredFits, OpenKind.view]

theorem job_fired {detail : JobDetail} {fired : Fired} (fits : FiredFits fired (.job detail)) :
    ∃ at_, fired = .timer at_ := by
  cases fired <;> cases open_ : detail.incidentOpen <;> simp_all [FiredFits, OpenKind.view]

/-- A Timer's fire fits a Timer and a job, a Conditional's firing a Conditional. -/
theorem timer_fits_fired (detail : TimerDetail) (at_ : Nat) : FiredFits (.timer at_) (.timer detail) :=
  .inl (by rw [timer_view]; rfl)

theorem job_fits_fired (detail : JobDetail) (at_ : Nat) : FiredFits (.timer at_) (.job detail) :=
  .inr (by rw [job_view]; rfl)

theorem conditional_fits_fired (detail : ConditionalWaitDetail) (write : Option WriteEvent) :
    FiredFits (.condition write) (.conditional detail) := by
  rw [FiredFits, conditional_view]; rfl

/-- No subscription's input fires an effect or an incident. -/
theorem effect_unsubscribed (detail : EffectDetail) : ¬ Subscribed (.effect detail) := by
  simp [Subscribed, OpenKind.view]

theorem incident_unsubscribed (detail : IncidentDetail) : ¬ Subscribed (.incident detail) := by
  simp [Subscribed, OpenKind.view]

theorem userTask_unsubscribed (detail : UserTaskDetail) : ¬ Subscribed (.userTask detail) := by
  simp [Subscribed, OpenKind.view]

theorem timer_subscribed (detail : TimerDetail) : Subscribed (.timer detail) :=
  .inr (.inr (.inl (by rw [timer_view]; rfl)))

theorem conditional_subscribed (detail : ConditionalWaitDetail) : Subscribed (.conditional detail) := by
  simp [Subscribed, OpenKind.view]

/-- Only a Timer's view names a deadline. -/
theorem undated : (∀ detail, (OpenKind.userTask detail).view.deadlineMs = none) ∧
    (∀ detail, (OpenKind.message detail).view.deadlineMs = none) ∧
    (∀ detail, (OpenKind.signal detail).view.deadlineMs = none) ∧
    (∀ detail, (OpenKind.conditional detail).view.deadlineMs = none) ∧
    (∀ detail, (OpenKind.effect detail).view.deadlineMs = none) ∧
    (∀ detail, (OpenKind.incident detail).view.deadlineMs = none) ∧ ∀ detail, (OpenKind.job detail).view.deadlineMs = none :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun detail => by
    cases open_ : detail.incidentOpen <;> simp [WaitView.deadlineMs, job_closing, deadlineMs_caller, deadlineMs_job, open_]⟩

/-- A job rekinded where a job stood still fits, in its phase: only a job's site and an instance's hold one. -/
theorem SiteFits.rekindJob {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element) (was : old.view.job.isSome = true) (detail : JobDetail)
    (kept : ∀ job, old = .job job → detail.phase = job.phase) :
    SiteFits program site (.job detail) element := by
  cases site with
  | job =>
    obtain ⟨job, rfl, phase⟩ := fits
    exact ⟨detail, rfl, (kept job rfl) ▸ phase⟩
  | staged | delivery _ =>
    obtain ⟨job, rfl, phase⟩ := fits
    exact ⟨detail, rfl, (kept job rfl).trans phase⟩
  | wait | boundary _ | arm _ | start => simp [(show old.view.job = none from fits.1)] at was
  | timeout _ _ =>
    obtain ⟨⟨timer, rfl⟩, -⟩ := fits
    cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_] at was

/-- A Timer rekinded where a Timer stood still fits: a job's site holds none. -/
theorem SiteFits.rekindTimer {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element) (was : old.view.timer.isSome = true) (detail : TimerDetail) :
    SiteFits program site (.timer detail) element := by
  cases site with
  | job | staged | delivery _ =>
    first | obtain ⟨job, rfl⟩ := fits | obtain ⟨job, rfl, _⟩ := fits
    simp at was
  | wait =>
    exact ⟨by cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_], fun _ => fits.2 (.inr (.inr (.inl was)))⟩
  | boundary _ | arm _ | start => exact ⟨by cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_], fits.2⟩
  | timeout _ _ => exact ⟨⟨detail, rfl⟩, fits.2⟩

/-- A Conditional rekinded where a Conditional stood still fits: a job's site holds none. -/
theorem SiteFits.rekindConditional {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element) (was : old.view.conditional.isSome = true) (detail : ConditionalWaitDetail) :
    SiteFits program site (.conditional detail) element := by
  cases site with
  | job | staged | delivery _ =>
    first | obtain ⟨job, rfl⟩ := fits | obtain ⟨job, rfl, _⟩ := fits
    cases open_ : job.incidentOpen <;> simp [OpenKind.view, open_] at was
  | wait => exact ⟨by simp [OpenKind.view], fun _ => fits.2 (.inr (.inr (.inr was)))⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], fits.2⟩
  | timeout _ _ =>
    obtain ⟨⟨timer, rfl⟩, -⟩ := fits
    cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_] at was

/-- An effect rekinded where an effect or an incident stood still fits: a job's site holds neither, and no
subscription's input fires it. -/
theorem SiteFits.rekindEffect {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element)
    (was : old.view.effect.isSome = true ∨ old.view.incident.isSome = true) (detail : EffectDetail) :
    SiteFits program site (.effect detail) element := by
  cases site with
  | job | staged | delivery _ =>
    first | obtain ⟨job, rfl⟩ := fits | obtain ⟨job, rfl, _⟩ := fits
    have awaits := job_awaits job
    simp [AwaitsTrigger] at awaits
    simp [awaits.1, awaits.2] at was
  | wait => exact ⟨by simp [OpenKind.view], fun subscribed => absurd subscribed (effect_unsubscribed detail)⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], fits.2⟩
  | timeout _ _ =>
    obtain ⟨⟨timer, rfl⟩, -⟩ := fits
    cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_] at was

theorem SiteFits.rekindIncident {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element)
    (was : old.view.effect.isSome = true ∨ old.view.incident.isSome = true) (detail : IncidentDetail) :
    SiteFits program site (.incident detail) element := by
  cases site with
  | job | staged | delivery _ =>
    first | obtain ⟨job, rfl⟩ := fits | obtain ⟨job, rfl, _⟩ := fits
    have awaits := job_awaits job
    simp [AwaitsTrigger] at awaits
    simp [awaits.1, awaits.2] at was
  | wait => exact ⟨by simp [OpenKind.view], fun subscribed => absurd subscribed (incident_unsubscribed detail)⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], fits.2⟩
  | timeout _ _ =>
    obtain ⟨⟨timer, rfl⟩, -⟩ := fits
    cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_] at was

/-- A User Task's detail replaced where a User Task stood still fits: no job's site holds one, and no subscription's
input fires it. -/
theorem SiteFits.rekindUserTask {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element) (was : old.view.userTask.isSome = true) (detail : UserTaskDetail) :
    SiteFits program site (.userTask detail) element := by
  cases site with
  | job | staged | delivery _ =>
    first | obtain ⟨job, rfl⟩ := fits | obtain ⟨job, rfl, _⟩ := fits
    rw [(job_unworked job).1] at was
    cases was
  | wait => exact ⟨by simp [OpenKind.view], fun subscribed => absurd subscribed (userTask_unsubscribed detail)⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], fits.2⟩
  | timeout _ _ =>
    obtain ⟨⟨timer, rfl⟩, -⟩ := fits
    cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_] at was

/-- A User Task's item awaits no effect and no incident. -/
theorem userTask_awaits (detail : UserTaskDetail) : AwaitsTrigger (.userTask detail) := by
  simp [AwaitsTrigger, OpenKind.view]

/-- Only a User Task's item waits for a User Task, read off each other kind's view (a job's is `job_unworked`). -/
theorem others_untasked : (∀ detail, (OpenKind.message detail).view.userTask = none) ∧
    (∀ detail, (OpenKind.signal detail).view.userTask = none) ∧
    (∀ detail, (OpenKind.conditional detail).view.userTask = none) ∧
    (∀ detail, (OpenKind.timer detail).view.userTask = none) ∧ (∀ detail, (OpenKind.effect detail).view.userTask = none) ∧
    ∀ detail, (OpenKind.incident detail).view.userTask = none :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun detail => by cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_], fun _ => rfl, fun _ => rfl⟩

/-- A Timer suspended reads as the Timer it was, but for its suspension. -/
theorem timer_suspended_view (armed : TimerDetail) (suspension : SuspensionState) :
    (OpenKind.timer { armed with suspension }).view =
      { (OpenKind.timer armed).view with timer := some { armed with suspension } } := by
  cases open_ : armed.incidentOpen <;>
    simp [OpenKind.view, TimerDetail.firing, open_, show ({ armed with suspension } : TimerDetail).incidentOpen = armed.incidentOpen from rfl]

/-- What an opener asks of a kind whose job is `detail` holds of the kind it takes as a job created under its
definition's suspension (`OpenKind.createdJob`, R-31): at most its job's suspension changes. -/
theorem createdJob_premises {program : Program} {kind : OpenKind} {element : ElementId} {site : ItemSite} {place : JobPlace}
    {detail : JobDetail} (found : kind.view.job = some detail) (suspended : JobDefinitionRef → Bool)
    (waits : AwaitsTrigger kind) (sited : Sited program kind element)
    (timedRole : kind.view.timer.isSome = true → TimerStands program site element)
    (jobStands : ∀ job, kind.view.job = some job → job.phase.Stands program element place)
    (fits : SiteFits program site kind element) :
    let made := OpenKind.createdJob suspended element detail kind
    AwaitsTrigger made ∧ Sited program made element ∧ (made.view.timer.isSome = true → TimerStands program site element) ∧
      (∀ job, made.view.job = some job → job.phase.Stands program element place) ∧ SiteFits program site made element := by
  have kept : AwaitsTrigger kind ∧ Sited program kind element ∧ (kind.view.timer.isSome = true → TimerStands program site element) ∧
      (∀ job, kind.view.job = some job → job.phase.Stands program element place) ∧ SiteFits program site kind element :=
    ⟨waits, sited, timedRole, jobStands, fits⟩
  dsimp only
  unfold OpenKind.createdJob
  split
  · split
    · refine ⟨job_awaits _, job_sited _ _, fun timed => ?_, fun job made => ?_, ?_⟩
      · cases open_ : detail.incidentOpen <;>
          simp [OpenKind.view, open_, show ({ detail with suspension := .suspended } : JobDetail).incidentOpen =
            detail.incidentOpen from rfl] at timed
      · rw [job_view] at made
        cases made
        exact jobStands detail found
      · cases site with
        | job | staged | delivery _ =>
          obtain ⟨job, rfl, phase⟩ := fits
          rw [job_view] at found
          cases found
          exact ⟨_, rfl, phase⟩
        | wait | boundary _ | arm _ | start =>
          have none := fits.1
          rw [found] at none
          cases none
        | timeout _ _ =>
          obtain ⟨⟨timer, rfl⟩, -⟩ := fits
          cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_] at found
    · exact kept
  · exact kept

/-- What an opener asks of a kind whose Timer is `armed` holds of the kind it takes as a Timer created under its
Timer job definition's suspension (`OpenKind.createdTimer`, R-31): at most its Timer's suspension changes. -/
theorem createdTimer_premises {program : Program} {kind : OpenKind} {element : ElementId} {site : ItemSite} {place : JobPlace}
    {armed : TimerDetail} (found : kind.view.timer = some armed) (suspended : JobDefinitionRef → Bool)
    (waits : AwaitsTrigger kind) (sited : Sited program kind element)
    (timedRole : kind.view.timer.isSome = true → TimerStands program site element)
    (jobStands : ∀ job, kind.view.job = some job → job.phase.Stands program element place)
    (fits : SiteFits program site kind element) :
    let made := OpenKind.createdTimer suspended element armed kind
    AwaitsTrigger made ∧ Sited program made element ∧ (made.view.timer.isSome = true → TimerStands program site element) ∧
      (∀ job, made.view.job = some job → job.phase.Stands program element place) ∧ SiteFits program site made element := by
  dsimp only
  unfold OpenKind.createdTimer
  split
  · have isTimer : kind.view.timer.isSome = true := by rw [found]; rfl
    obtain ⟨reservable, repeating⟩ := sited.timer found
    obtain ⟨placed, unjobbed⟩ := timer_sited (program := program) { armed with suspension := .suspended } reservable repeating
    refine ⟨triggers_await.1 _, placed, fun _ => timedRole isTimer, fun job made => ?_,
      SiteFits.rekindTimer fits isTimer _⟩
    rw [unjobbed] at made
    cases made
  · exact ⟨waits, sited, timedRole, jobStands, fits⟩

/-- What an opener asks of a kind holds of the kind a job created under its definition's suspension takes
(`OpenKind.created`), which changes only a job's or a Timer's suspension, each through its own kind's function. -/
theorem created_premises {program : Program} {kind : OpenKind} {element : ElementId} {site : ItemSite} {place : JobPlace}
    (suspended : JobDefinitionRef → Bool) (waits : AwaitsTrigger kind) (sited : Sited program kind element)
    (timedRole : kind.view.timer.isSome = true → TimerStands program site element)
    (jobStands : ∀ job, kind.view.job = some job → job.phase.Stands program element place)
    (fits : SiteFits program site kind element) :
    let made := kind.created suspended element
    AwaitsTrigger made ∧ Sited program made element ∧ (made.view.timer.isSome = true → TimerStands program site element) ∧
      (∀ job, made.view.job = some job → job.phase.Stands program element place) ∧ SiteFits program site made element := by
  dsimp only
  unfold OpenKind.created
  cases found : kind.view.job with
  | some detail =>
    dsimp only
    exact createdJob_premises found suspended waits sited timedRole jobStands fits
  | none =>
    cases armedFound : kind.view.timer with
    | some armed =>
      dsimp only
      exact createdTimer_premises armedFound suspended waits sited timedRole jobStands fits
    | none => exact ⟨waits, sited, timedRole, jobStands, fits⟩

/-- A job created stays a job of the same phase. -/
theorem created_job_kind (suspended : JobDefinitionRef → Bool) (element : ElementId) (detail : JobDetail) :
    ∃ made, (OpenKind.job detail).created suspended element = .job made ∧ made.phase = detail.phase := by
  rw [OpenKind.created, job_view]
  dsimp only
  unfold OpenKind.createdJob
  split
  · split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨detail, rfl, rfl⟩
  · exact ⟨detail, rfl, rfl⟩

/-- A job created under a job definition its phase names and that is suspended is suspended (R-31,
`JobDeclaration.java:90-104`). -/
theorem created_job_suspended {suspended : JobDefinitionRef → Bool} {element : ElementId} {detail : JobDetail}
    {kind : JobDefinitionKind} {inner : Bool} (named : detail.phase.view.definition = some (kind, inner))
    (held : suspended { element, kind, inner } = true) :
    ((OpenKind.job detail).created suspended element).view.jobSuspension? = some .suspended := by
  rw [OpenKind.created, job_view]
  dsimp only
  unfold OpenKind.createdJob
  rw [named]
  dsimp only
  rw [ite_eq_left held]
  simp only [WaitView.jobSuspension?, job_view, Option.map_some]
  rfl

/-- A Timer created under its suspended Timer job definition is suspended (R-31). -/
theorem created_timer_suspended {suspended : JobDefinitionRef → Bool} {element : ElementId} {armed : TimerDetail}
    (held : suspended { element, kind := .timer, inner := false } = true) :
    ((OpenKind.timer armed).created suspended element).view.jobSuspension? = some .suspended := by
  have none : (OpenKind.timer armed).view.job = none := by
    cases open_ : armed.incidentOpen <;> simp [OpenKind.view, open_]
  rw [OpenKind.created, none, timer_view]
  dsimp only
  unfold OpenKind.createdTimer
  rw [ite_eq_left held, timer_suspended_view]
  simp [WaitView.jobSuspension?, none]

/-- A Signal delivery job names no job definition, so no suspension reaches it as it is created. -/
theorem created_delivery (suspended : JobDefinitionRef → Bool) (element : ElementId) (detail : JobDetail)
    (delivery : detail.phase = .delivery) : (OpenKind.job detail).created suspended element = .job detail := by
  rw [OpenKind.created, job_view]
  dsimp only
  unfold OpenKind.createdJob
  rw [delivery]
  rfl

/-- A kind without a Signal stays without one once created: `OpenKind.createdJob` makes only a job and
`OpenKind.createdTimer` only a Timer. -/
theorem created_unsignalled {kind : OpenKind} (suspended : JobDefinitionRef → Bool) (element : ElementId)
    (unsignalled : kind.view.signal = none) : (kind.created suspended element).view.signal = none := by
  unfold OpenKind.created
  cases kind.view.job with
  | some detail =>
    dsimp only
    unfold OpenKind.createdJob
    repeat' split
    all_goals first | exact unsignalled | exact job_unsignalled _
  | none =>
    cases kind.view.timer with
    | some armed =>
      dsimp only
      unfold OpenKind.createdTimer
      split
      · exact timer_unsignalled _
      · exact unsignalled
    | none => exact unsignalled

/-- What `State.openItem` asks of a kind with no job holds of the kind a wait created under its definition's suspension
takes (`OpenKind.created`, R-31), which changes at most a Timer's suspension. -/
theorem created_unjobbed {program : Program} {kind : OpenKind} {element : ElementId} (suspended : JobDefinitionRef → Bool)
    (sited : Sited program kind element) (unjobbed : kind.view.job = none) :
    let made := kind.created suspended element
    Sited program made element ∧ made.view.job = none ∧ (Subscribed made → Subscribed kind) ∧
      (made.view.timer.isSome = true → kind.view.timer.isSome = true) := by
  unfold OpenKind.created
  rw [unjobbed]
  cases armedFound : kind.view.timer with
  | none => exact ⟨sited, unjobbed, id, fun timed => by rw [armedFound] at timed; exact timed⟩
  | some armed =>
    dsimp only
    unfold OpenKind.createdTimer
    split
    · obtain ⟨reservable, repeating⟩ := sited.timer armedFound
      obtain ⟨placed, none⟩ := timer_sited (program := program) { armed with suspension := .suspended } reservable repeating
      exact ⟨placed, none, fun _ => .inr (.inr (.inl (by rw [armedFound]; rfl))), fun _ => rfl⟩
    · exact ⟨sited, unjobbed, id, fun _ => rfl⟩

end Kernel.Laws.State
