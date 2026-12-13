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

/-- `JobPhase.isStaged`'s values, so an importer evaluates it without its body. -/
@[simp] theorem _root_.Kernel.JobPhase.isStaged_staged : JobPhase.staged.isStaged = true := by rfl
@[simp] theorem _root_.Kernel.JobPhase.isStaged_before (incoming : FlowId) : (JobPhase.before incoming).isStaged = false := by rfl
@[simp] theorem _root_.Kernel.JobPhase.isStaged_after (flow : FlowId) : (JobPhase.after flow).isStaged = false := by rfl
@[simp] theorem _root_.Kernel.JobPhase.isStaged_finish : JobPhase.finish.isStaged = false := by rfl

@[simp] theorem _root_.Kernel.JobPhase.isStaged_handler : JobPhase.handler.isStaged = false := by rfl

/-- `JobPhase.isHandler`'s values (R-07). -/
@[simp] theorem _root_.Kernel.JobPhase.isHandler_handler : JobPhase.handler.isHandler = true := by rfl
@[simp] theorem _root_.Kernel.JobPhase.isHandler_before (incoming : FlowId) : (JobPhase.before incoming).isHandler = false := by rfl
@[simp] theorem _root_.Kernel.JobPhase.isHandler_after (flow : FlowId) : (JobPhase.after flow).isHandler = false := by rfl
@[simp] theorem _root_.Kernel.JobPhase.isHandler_finish : JobPhase.finish.isHandler = false := by rfl
@[simp] theorem _root_.Kernel.JobPhase.isHandler_staged : JobPhase.staged.isHandler = false := by rfl
@[simp] theorem _root_.Kernel.JobPhase.isHandler_counted : JobPhase.counted.isHandler = false := by rfl

/-- A Compensation Event Sub-Process's job (R-07) is no other phase's. -/
theorem _root_.Kernel.JobPhase.staged_ne_handler : JobPhase.staged ≠ .handler := fun same => by
  simpa using congrArg JobPhase.isHandler same

theorem _root_.Kernel.JobPhase.before_ne_handler (incoming : FlowId) : JobPhase.before incoming ≠ .handler :=
  fun same => by simpa using congrArg JobPhase.isHandler same

theorem _root_.Kernel.JobPhase.after_ne_handler (flow : FlowId) : JobPhase.after flow ≠ .handler := fun same => by
  simpa using congrArg JobPhase.isHandler same

theorem _root_.Kernel.JobPhase.finish_ne_handler : JobPhase.finish ≠ .handler := fun same => by
  simpa using congrArg JobPhase.isHandler same

theorem _root_.Kernel.JobPhase.counted_ne_handler : JobPhase.counted ≠ .handler := fun same => by
  simpa using congrArg JobPhase.isHandler same

/-- A reservation continuing by its flows is no staged instance. -/
theorem not_stagedInstance_flow {occurrence : Occurrence} (flows : occurrence.continuation = .flow) :
    ¬ StagedInstance occurrence := fun ⟨_, _, body, into⟩ => by
  simpa using congrArg Continuation.body? (flows.symm.trans into)

/-- A job-role reservation, an instance's `asyncAfter` anchor among them (R-04), is no staged instance. -/
theorem not_stagedInstance_job {occurrence : Occurrence} (job : occurrence.role = .job) :
    ¬ StagedInstance occurrence := fun ⟨_, element, _⟩ => by
  rw [job] at element; cases element

/-- A staged job is no flow job. -/
theorem _root_.Kernel.JobPhase.staged_ne_before (incoming : FlowId) : JobPhase.staged ≠ .before incoming := fun same => by
  simpa using congrArg JobPhase.isStaged same

theorem _root_.Kernel.JobPhase.staged_ne_after (flow : FlowId) : JobPhase.staged ≠ .after flow := fun same => by
  simpa using congrArg JobPhase.isStaged same

theorem _root_.Kernel.JobPhase.staged_ne_finish : JobPhase.staged ≠ .finish := fun same => by
  simpa using congrArg JobPhase.isStaged same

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

/-- A Timer whose incident is open names no due time, publishes an incident command and stays a Timer, so a firing that
names it is refused as out of retries (`Feature.Subscriptions.retriesExhausted`), as CIB acquires no such job (R3). -/
theorem timer_incident_unfired {detail : TimerDetail} (open_ : detail.incidentOpen = true) :
    (OpenKind.timer detail).view.deadlineMs = none ∧ (OpenKind.timer detail).view.input = some .command ∧
      (OpenKind.timer detail).view.timer = some detail := by
  simp [OpenKind.view, open_]

/-- A Timer whose incident is not open names its deadline. -/
theorem timer_dated {detail : TimerDetail} (closed : detail.incidentOpen = false) :
    (OpenKind.timer detail).view.deadlineMs = some detail.deadlineMs := by
  simp [OpenKind.view, closed]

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
theorem timer_sited {element : ElementId} (detail : TimerDetail) (reservable : Laws.IL.Reservable program element)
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

/-- A job's item stands at an element that may anchor one, where its phase fits. -/
theorem job_sited {element : ElementId} (detail : JobDetail) (anchorable : Laws.IL.JobAnchorable program element)
    (before : ∀ incoming, detail.phase = .before incoming → program.target? incoming = some element)
    (finish : detail.phase = .finish → (program.outgoing? element).any (·.isEmpty) = true)
    (held : detail.phase = .staged →
      program.stagesInstances element = true ∧
        ((program.element? element).bind (·.start?)).isSome = false) :
    Sited program (.job detail) element := by
  cases open_ : detail.incidentOpen <;> simp [Sited, OpenKind.view, open_, anchorable] <;>
    exact ⟨before, finish, fun staged => by simpa using held staged⟩

/-- An instance's job stands at its looping element, whose loop runs each instance behind a job (R-01). -/
theorem staged_sited {element : ElementId} (detail : JobDetail) (phase : detail.phase = .staged)
    (held : program.stagesInstances element = true)
    (unstarted : ((program.element? element).bind (·.start?)).isSome = false) :
    Sited program (.job detail) element := by
  have untimed : ∀ timer : TimerDetail, (none : Option TimerDetail) ≠ some timer := fun _ => nofun
  cases open_ : detail.incidentOpen <;> simp [Sited, OpenKind.view, open_, phase, held, unstarted, JobPhase.staged_ne_before,
    JobPhase.staged_ne_finish, untimed, -reduceCtorEq]

/-- Where a User Task's item stands: at an Activity. -/
theorem Sited.userTask {kind : OpenKind} {element : ElementId} (placed : Sited program kind element)
    (found : kind.view.userTask.isSome = true) : ((program.element? element).bind (·.activity?)).isSome = true :=
  placed.1 found

/-- Where a Timer's item stands: at a subscription's element, where a Timer may repeat if it does. -/
theorem Sited.timer {kind : OpenKind} {element : ElementId} {timer : TimerDetail} (placed : Sited program kind element)
    (found : kind.view.timer = some timer) :
    Laws.IL.Reservable program element ∧ (timer.recurrence.isSome = true → Repeatable program element) :=
  ⟨placed.2.2.1 (.inr (by rw [found]; rfl)), placed.2.2.2.2.1 timer found⟩

/-- Where an effect's or an incident's item stands: at an Activity or an Event. -/
theorem Sited.work {kind : OpenKind} {element : ElementId} (placed : Sited program kind element)
    (waits : kind.view.effect.isSome = true ∨ kind.view.incident.isSome = true) :
    ((program.element? element).bind (·.activity?)).isSome = true ∨
      ((program.element? element).bind (·.event?)).isSome = true :=
  placed.2.2.2.1 waits

/-- Where a job's item stands: where a job may anchor, a `before` job where its flow ends, a `finish` job where none
leaves. -/
theorem Sited.job {kind : OpenKind} {element : ElementId} {job : JobDetail} (placed : Sited program kind element)
    (found : kind.view.job = some job) : (job.phase ≠ .staged → Laws.IL.JobAnchorable program element) ∧
      (∀ incoming, job.phase = .before incoming → program.target? incoming = some element) ∧
      (job.phase = .finish → (program.outgoing? element).any (·.isEmpty) = true) ∧
      (job.phase = .staged →
        program.stagesInstances element = true ∧
          ((program.element? element).bind (·.start?)).isSome = false) :=
  placed.2.2.2.2.2 job found

/-- What a job's view reads is the job. -/
theorem job_view (detail : JobDetail) : (OpenKind.job detail).view.job = some detail := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]

/-- A job is no User Task, channel or effect. -/
theorem job_unworked (detail : JobDetail) : (OpenKind.job detail).view.userTask = none ∧
    (OpenKind.job detail).view.channel = none ∧ (OpenKind.job detail).view.effect = none := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]

/-- No job, Conditional, effect or incident is a Timer. -/
@[simp] theorem job_untimed (detail : JobDetail) : (OpenKind.job detail).view.timer = none := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]
@[simp] theorem conditional_untimed (detail : ConditionalWaitDetail) : (OpenKind.conditional detail).view.timer = none := by
  simp [OpenKind.view]
@[simp] theorem effect_untimed (detail : EffectDetail) : (OpenKind.effect detail).view.timer = none := by
  simp [OpenKind.view]
@[simp] theorem incident_untimed (detail : IncidentDetail) : (OpenKind.incident detail).view.timer = none := by
  simp [OpenKind.view]

/-- What a Conditional's view reads is the Conditional. -/
theorem conditional_view (detail : ConditionalWaitDetail) : (OpenKind.conditional detail).view.conditional = some detail := by
  simp [OpenKind.view]

/-- What a Timer's view reads is the Timer. -/
theorem timer_view (detail : TimerDetail) : (OpenKind.timer detail).view.timer = some detail := by
  cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]

/-- Only a job's site and an instance's hold a job. -/
theorem SiteFits.unjobbed {site : ItemSite} {kind : OpenKind} {element : ElementId}
    (fits : SiteFits program site kind element) (unjob : site ≠ .job) (unstaged : site ≠ .staged) :
    kind.view.job = none := by
  cases site with
  | job => exact (unjob rfl).elim
  | staged => exact (unstaged rfl).elim
  | wait | boundary _ | arm _ | start => exact fits.1

/-- A site's fit reads no host. -/
theorem SiteFits.mapHost {program : Program} {site : ItemSite} {kind : OpenKind} {element : ElementId}
    (f : OccurrenceId → OccurrenceId) : SiteFits program (site.mapHost f) kind element ↔ SiteFits program site kind element := by
  cases site <;> simp [SiteFits, Declares]

/-! ## Where a site's item stands, per kind

Each lemma names the one kind an opener or a rekind writes, and reads only that kind's view (`SiteFits`). -/

/-- A subscription's kind fits any site that declares it (`Declares`): it is no job, and a wait it stands at is a
catch Event. -/
theorem timer_fits {site : ItemSite} {element : ElementId} (detail : TimerDetail) (declared : Declares program site element) :
    SiteFits program site (.timer detail) element := by
  cases site with
  | job | staged => exact declared.elim
  | wait => exact ⟨by cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_], fun _ => .inr declared⟩
  | boundary _ | arm _ | start => exact ⟨by cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_], declared⟩

theorem message_fits {site : ItemSite} {element : ElementId} (detail : MessageWaitDetail)
    (declared : Declares program site element) : SiteFits program site (.message detail) element := by
  cases site with
  | job | staged => exact declared.elim
  | wait => exact ⟨by simp [OpenKind.view], fun _ => .inr declared⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], declared⟩

theorem signal_fits {site : ItemSite} {element : ElementId} (detail : SignalWaitDetail)
    (declared : Declares program site element) : SiteFits program site (.signal detail) element := by
  cases site with
  | job | staged => exact declared.elim
  | wait => exact ⟨by simp [OpenKind.view], fun _ => .inr declared⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], declared⟩

theorem conditional_fits {site : ItemSite} {element : ElementId} (detail : ConditionalWaitDetail)
    (declared : Declares program site element) : SiteFits program site (.conditional detail) element := by
  cases site with
  | job | staged => exact declared.elim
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
    cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_]⟩

/-- A job rekinded where a job stood still fits, in its phase: only a job's site and an instance's hold one. -/
theorem SiteFits.rekindJob {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element) (was : old.view.job.isSome = true) (detail : JobDetail)
    (kept : ∀ job, old = .job job → detail.phase = job.phase) :
    SiteFits program site (.job detail) element := by
  cases site with
  | job =>
    obtain ⟨job, rfl, phase⟩ := fits
    exact ⟨detail, rfl, (kept job rfl) ▸ phase⟩
  | staged =>
    obtain ⟨job, rfl, phase⟩ := fits
    exact ⟨detail, rfl, (kept job rfl).trans phase⟩
  | wait | boundary _ | arm _ | start => simp [(show old.view.job = none from fits.1)] at was

/-- A Timer rekinded where a Timer stood still fits: a job's site holds none. -/
theorem SiteFits.rekindTimer {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element) (was : old.view.timer.isSome = true) (detail : TimerDetail) :
    SiteFits program site (.timer detail) element := by
  cases site with
  | job | staged =>
    obtain ⟨job, rfl, _⟩ := fits
    simp at was
  | wait =>
    exact ⟨by cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_], fun _ => fits.2 (.inr (.inr (.inl was)))⟩
  | boundary _ | arm _ | start => exact ⟨by cases open_ : detail.incidentOpen <;> simp [OpenKind.view, open_], fits.2⟩

/-- A Conditional rekinded where a Conditional stood still fits: a job's site holds none. -/
theorem SiteFits.rekindConditional {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element) (was : old.view.conditional.isSome = true) (detail : ConditionalWaitDetail) :
    SiteFits program site (.conditional detail) element := by
  cases site with
  | job | staged =>
    obtain ⟨job, rfl, _⟩ := fits
    cases open_ : job.incidentOpen <;> simp [OpenKind.view, open_] at was
  | wait => exact ⟨by simp [OpenKind.view], fun _ => fits.2 (.inr (.inr (.inr was)))⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], fits.2⟩

/-- An effect rekinded where an effect or an incident stood still fits: a job's site holds neither, and no
subscription's input fires it. -/
theorem SiteFits.rekindEffect {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element)
    (was : old.view.effect.isSome = true ∨ old.view.incident.isSome = true) (detail : EffectDetail) :
    SiteFits program site (.effect detail) element := by
  cases site with
  | job | staged =>
    obtain ⟨job, rfl, _⟩ := fits
    have awaits := job_awaits job
    simp [AwaitsTrigger] at awaits
    simp [awaits.1, awaits.2] at was
  | wait => exact ⟨by simp [OpenKind.view], fun subscribed => absurd subscribed (effect_unsubscribed detail)⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], fits.2⟩

theorem SiteFits.rekindIncident {site : ItemSite} {old : OpenKind} {element : ElementId}
    (fits : SiteFits program site old element)
    (was : old.view.effect.isSome = true ∨ old.view.incident.isSome = true) (detail : IncidentDetail) :
    SiteFits program site (.incident detail) element := by
  cases site with
  | job | staged =>
    obtain ⟨job, rfl, _⟩ := fits
    have awaits := job_awaits job
    simp [AwaitsTrigger] at awaits
    simp [awaits.1, awaits.2] at was
  | wait => exact ⟨by simp [OpenKind.view], fun subscribed => absurd subscribed (incident_unsubscribed detail)⟩
  | boundary _ | arm _ | start => exact ⟨by simp [OpenKind.view], fits.2⟩

end Kernel.Laws.State
