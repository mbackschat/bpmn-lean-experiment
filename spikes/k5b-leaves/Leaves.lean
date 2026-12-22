import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Proofs.Step

/-! # Spike (K5b leaves): route L′ for `LeavesFrom`'s named-complete branch

`Laws.Flow.LeavesFrom` gives the flows a queued `Signal.complete` names without saying who lists them. Route L′ has the
completion's producer state, of the signal's own arguments, that each named flow is listed by the completing occurrence's
element (`Laws.Flow.Lists`) or by a catching Link among its siblings: the disjunct `Laws.Flow.Offered` already reads
for a Link (`Sources.lean`, `Offered`'s second case; `Laws.Flow.arriveLink_keeps`). This file proves it at two producers of
different features, Flow's `arriveLink` and Subscriptions' `fireJob`, from facts each owns, `WellFormed` and the premise
Step's dispatch already gives. -/

namespace K5bLeaves.L

open Kernel Kernel.Laws.State

/-- `flow` is listed by the element or boundary `id`, or by a catching Link on its level. -/
def LinkedOut (program : Program) (id : ElementId) (flow : FlowId) : Prop :=
  Laws.Flow.Lists program id flow ∨ ∃ element, program.element? id = some element ∧
    ∃ link ∈ program.siblings element.header, ∃ header payload, link.event? = some (header, payload) ∧ flow ∈ payload.outgoing

/-- What route L′ asks of a completion of `id` by `leave`: every named flow is `LinkedOut` of the occurrence's element,
read off its key (`WellFormed.occurrenceElements` makes it the occurrence's own). -/
def Named (program : Program) (id : OccurrenceId) (leave : Leave) : Prop :=
  ∀ selected, leave = .flows selected → ∀ flow ∈ selected, LinkedOut program id.element flow

/-! ## Flow: `arriveLink` -/

/-- **Flow's Link producer** (`Feature/Flow.lean:340`): a throwing Link completes its own occurrence by the catching
Link's flows, which a sibling lists; a catching Link by `.outgoing`. Premises: what Step's begin dispatch passes
(`arriveLink_keeps`'s `named`) and the occurrence's key (`WellFormed.occurrenceElements`). -/
theorem arriveLink_named {ctx : Ctx} {header : Header} {payload : EventPayload} {occurrence : Occurrence}
    {state after : State}
    (named : ∃ element, ctx.program.element? occurrence.element = some element ∧ element.header = header)
    (keyed : occurrence.id.element = occurrence.element)
    (ran : Feature.Flow.arriveLink ctx header payload occurrence state = .ok after) :
    ∃ leave, after = state.signal (.complete occurrence.id leave (.values []) .outward) ∧
      Named ctx.program occurrence.id leave := by
  unfold Feature.Flow.arriveLink Feature.Flow.signalComplete at ran
  split at ran
  · split at ran
    · rename_i _ caught target catches
      cases ran
      refine ⟨_, rfl, fun selected same flow inside => ?_⟩
      cases same
      obtain ⟨element, found, headed⟩ := named
      obtain ⟨link, sibling, event⟩ := Laws.Flow.linkCatches_siblings (catches ▸ List.mem_singleton_self _)
      rw [keyed]
      exact .inr ⟨element, found, link, headed ▸ sibling, _, _, event, inside⟩
    · cases ran
    · cases ran
  · cases ran
    exact ⟨_, rfl, fun _ same => by cases same⟩

/-! ## Subscriptions: `fireJob` -/

/-- A flow `Program.outgoing?` gives is one the element or boundary lists. -/
theorem outgoing_lists {program : Program} {id : ElementId} {outgoing : List FlowId} {flow : FlowId}
    (found : program.outgoing? id = some outgoing) (member : flow ∈ outgoing) : Laws.Flow.Lists program id flow := by
  unfold Program.outgoing? at found
  cases located : program.element? id with
  | some element =>
    simp only [located, Option.some.injEq] at found
    subst found
    exact .inl ⟨element, located, .inl member⟩
  | none =>
    simp only [located] at found
    obtain ⟨⟨host, boundary⟩, boundaryFound, same⟩ := Option.map_eq_some_iff.mp found
    simp only at same
    subst same
    obtain ⟨hostMember, envelope, has, declared, named⟩ := Laws.IL.boundary?_declared boundaryFound
    exact .inr ⟨host, hostMember, envelope, has, boundary, declared, named, member⟩

/-- An open item's occurrence key names the item's element (`Owned.itemOccurrences`, `occurrenceElements`). -/
theorem item_keyed {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) : item.id.occurrence.element = item.element := by
  obtain ⟨occurrence, present, id, element, _⟩ := formed.owned.itemOccurrences item member
  rw [← id, formed.owned.occurrenceElements occurrence present, element]

/-- **Subscriptions' job producer** (`Feature/Subscriptions.lean:486`): an `after` job completes its anchor by the one
flow its own check found among the element's or boundary's outgoing flows; every other phase completes by none. -/
theorem fireJob_named {ctx : Ctx} {item : OpenItem} {job : JobDetail} {state after : State}
    (formed : WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (ran : Feature.Subscriptions.fireJob ctx item job state = .ok after) (flow : FlowId) (phase : job.phase = .after flow) :
    after = (state.closeItem item.id).signal (.complete item.id.occurrence (.flows [flow]) (.values []) .outward) ∧
      Named ctx.program item.id.occurrence (.flows [flow]) := by
  unfold Feature.Subscriptions.fireJob at ran
  rw [phase] at ran
  simp only at ran
  split at ran
  · rename_i listed
    cases ran
    refine ⟨rfl, fun selected same f inside => ?_⟩
    cases same
    cases List.mem_singleton.mp inside
    rw [item_keyed formed member]
    cases found : ctx.program.outgoing? item.element with
    | none => simp [found] at listed
    | some outgoing =>
      simp only [found, Option.any_some] at listed
      exact .inl (outgoing_lists found (List.contains_iff_mem.mp listed))
  · cases ran

/-- **Subscriptions' boundary producer** (`Hooks.lean:651`, `Boundary.fire` with a reservation, called by `fireBoundary`
at `Feature/Subscriptions.lean:382,386` with the boundary `trigger` found under the item's element, `:625`): the
reservation completes by the boundary's own flows, which the boundary lists. Both reservations `fireBoundary` passes are
the fired item's occurrence (`item.id.occurrence`, `afterFiring`'s `some item.id.occurrence`). -/
theorem boundary_named {program : Program} {state : State} (formed : WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) {host : Element} {boundary : Boundary}
    (found : program.boundary? item.element = some (host, boundary)) :
    Named program item.id.occurrence (.flows boundary.outgoing) := by
  intro selected same flow inside
  cases same
  rw [item_keyed formed member]
  obtain ⟨hostMember, envelope, has, declared, named⟩ := Laws.IL.boundary?_declared found
  exact .inl (.inr ⟨host, hostMember, envelope, has, boundary, declared, named, inside⟩)

/-! ## Propagation: the resume a Compensation throw stores -/

/-- A throw Event leaves by no named flow (`Feature.Propagation.throwLeave`), the only leave a `Resume.complete` is built
with (`Propagation/Throws.lean:49`); `FrameAlongside.throwCompensate` already takes it as a premise. -/
theorem throwLeave_unnamed (payload : EventPayload) :
    ∀ selected, Feature.Propagation.throwLeave payload = .flows selected → selected = [] := by
  intro selected same
  unfold Feature.Propagation.throwLeave at same
  split at same
  · cases same; rfl
  · cases same

/-! ## Task 2: the body's continuation and R2's check -/

/-- An occurrence begun on the Multi-Instance body counter (the only one `Step.bodyLoop?`, hence `Step.bodyEntry`, runs
for) is begun from a request with no `body?`: `roleOf` gives an instance's request `.element`. -/
theorem roleOf_body {program : Program} {request : BeginRequest}
    (role : Step.roleOf program request = .multiInstanceBody) : request.continuation.body? = none := by
  unfold Step.roleOf at role
  cases h : request.continuation.body? with
  | none => rfl
  | some b => simp [h] at role

/-- An Activity entry opens no boundaries of a looping element (`Step.opensBoundaries`), so an instance, whose element
loops, never asks `openHost` to open boundaries through `activityEntry`. -/
theorem opensBoundaries_looping {envelope : Envelope} (loops : envelope.multiInstance.isSome = true) :
    Step.opensBoundaries envelope = false := by
  unfold Step.opensBoundaries
  simp [loops]

#print axioms roleOf_body
#print axioms opensBoundaries_looping
#print axioms arriveLink_named
#print axioms fireJob_named
#print axioms throwLeave_unnamed
#print axioms boundary_named

end K5bLeaves.L

/-! ## C9: `arriveLink_named` applied on a reached admitted state through the real opening

The witness `fixtures/link-direct.program.json` is `fan-in-links.bpmn` compiled (`scenarios/open-rows/
link-event-compositions`) with the split, both preparations and `BToJoin` cut out, so the start's flow reaches the
throwing Link `AToJoin` in the start input's closure and the catching Link `JoinPoint` continues to the waiting `Handle`. The start input is opened as `Step.step` opens it (`chooseStart`, `advanceClock`, `admitHead`, the first
`microStep`), the closure's first unit is picked as `settleFrom` picks it (`nextIndexed` over its token index) and its
body (`Step.arrive`, under `unitCtx`) is run up to the Link's behaviour, as `begin`, `dispatch`, `runStages` and
`afterEntry` run it. -/

namespace K5bLeaves.C9

open Kernel Kernel.Step Kernel.Laws.State K5bLeaves.L

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

def read (program stimuli : String) : Except String (Program × List Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict program)
  let inputs ← Run.stimuliFromJson (← Codec.parseStrict stimuli)
  pure (p, inputs.map (·.2.1))

def pair : Program × List Input :=
  (read (include_str "fixtures/link-direct.program.json") (include_str "fixtures/link-direct.stimuli.json")).toOption.get
    (by native_decide)
def p : Program := pair.1
def input : Input := (pair.2[0]?).get (by native_decide)
def payload : StartInput := (match input with | .start payload => some payload | _ => none).get (by native_decide)

theorem admitted : AdmissionRegistry.admit p = none := by native_decide

/-- The whole input commits (the run this witness is taken from). -/
theorem step_commits : (Step.step Registry.hooks p none input).toOption.isSome = true := by native_decide

def ctx : Ctx := Laws.Step.inputCtx Registry.hooks p none input
theorem ctx_program : ctx.program = p := Laws.Step.inputCtx_program

def startEl : ElementId :=
  ((admittedStartsFired Registry.hooks ctx payload) >>= chooseStart payload.startEvent).toOption.get (by native_decide)
def initial : State := (advanceClock payload.atMs ((State.initial payload.instanceId (startVariables p payload)
  payload.businessKey).queueBatch (.ofRoot .seed))).toOption.get (by native_decide)
theorem admitHead_ok : (admitHead Registry.hooks ctx .start payload.transients).toOption = some () := by native_decide
def unit0 : UnitKey := UnitKey.ofRoot .input
def first : State := (microStep Registry.hooks ctx unit0 (.input .start) (some startEl) State.root
  (beginRoot Registry.hooks ctx startEl payload.trigger) initial).toOption.get (by native_decide)

def log0 : RunLog := RunLog.record {} unit0
def st0 : State := { first with reporting := [] }
def body : Ctx := unitCtx ctx log0 (seededRuns ctx.program.options.branchSchedule log0 first)
/-- `settleIndexed`'s first unit: no join round, no queued signal, so the token index's next token. -/
theorem no_signal : firstBreadth st0.queuedSignals = none := by native_decide
def picked : UnitKey × Token := ((nextIndexed ctx log0 (TokenQueue.ofQueued log0 first.queuedTokens)
  (IdleRanked.seeded ctx.program.options.branchSchedule log0 first) st0).1).get (by native_decide)
def flow : FlowId := (match picked.2 with | .flow flow _ _ => some flow | _ => none).get (by native_decide)
def scope : ScopeOccurrenceId := (match picked.2 with | .flow _ scope _ => some scope | _ => none).get (by native_decide)
/-- The micro-step's state (`microStep` resets the issuer) and its body's result: the Link's completion queued. -/
def pre0 : State := { (st0.takeToken picked.1) with issuing := picked.1, issueNext := 0 }
def mid : State := (Step.arrive Registry.hooks body flow scope none pre0).toOption.get (by native_decide)

/-- The named completions a list of signals queues, with their flows. -/
def namedCompletes (signals : List Signal) : List (OccurrenceId × List FlowId) :=
  signals.filterMap fun signal => match signal with
    | .complete id (.flows selected) _ _ => if selected.isEmpty then none else some (id, selected)
    | _ => none

/-- Inside `arrive`: the flow taken, the reservation-free begin of `AToJoin` and its start listeners. -/
def taken : State := (takeFlow Registry.hooks body flow scope none pre0).toOption.get (by native_decide) |>.1
def request : BeginRequest := { element := ⟨"AToJoin"⟩, scope, incoming := some flow }
def begun : State × Occurrence := taken.beginOccurrence request (roleOf body.program request)
  ((body.program.sourceType? request.element).get (by native_decide))
def heard : State := (Registry.hooks.listen body begun.2 none [] begun.1).toOption.get (by native_decide) |>.1
def thrower : Element := (p.element? ⟨"AToJoin"⟩).get (by native_decide)
theorem thrower_found : p.element? ⟨"AToJoin"⟩ = some thrower := (Option.some_get _).symm
theorem begun_element : begun.2.element = ⟨"AToJoin"⟩ := by native_decide
def header : Header := thrower.header
def linkPayload : EventPayload := ((thrower.event?).get (by native_decide)).2
def after : State := (Feature.Flow.arriveLink body header linkPayload begun.2 heard).toOption.get (by native_decide)
theorem ran : Feature.Flow.arriveLink body header linkPayload begun.2 heard = .ok after := toOption_ok (Option.some_get _).symm
theorem body_program : body.program = p := ctx_program

/-- The hook's result queues exactly the named completion Step's own micro-step body queued. -/
theorem same_queue : namedCompletes after.batchSignals = namedCompletes mid.batchSignals ∧
    namedCompletes mid.batchSignals = [(begun.2.id, [⟨"Flow_Continue"⟩])] := by
  constructor <;> native_decide

/-- `AToJoin` lists no flow; its completion names `Flow_Continue`, which the catching Link `RootCatch` lists. -/
theorem thrower_lists_nothing : thrower.outgoing = [] ∧ thrower.header.id = ⟨"AToJoin"⟩ ∧ begun.2.id.element = ⟨"AToJoin"⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- **Application**: the premises of `arriveLink_named` discharged at the reached state, its conclusion read there. -/
theorem applied : Named p begun.2.id (.flows [⟨"Flow_Continue"⟩]) := by
  have named : ∃ element, body.program.element? begun.2.element = some element ∧ element.header = header :=
    ⟨thrower, by rw [body_program, begun_element]; exact thrower_found, rfl⟩
  have keyed : begun.2.id.element = begun.2.element := by native_decide
  obtain ⟨leave, queued, holds⟩ := arriveLink_named named keyed ran
  have leaveIs : leave = .flows [⟨"Flow_Continue"⟩] := by
    have h := same_queue
    rw [queued] at h
    have : namedCompletes ((heard.signal (.complete begun.2.id leave (.values []) .outward)).batchSignals) =
        namedCompletes heard.batchSignals ++ namedCompletes [.complete begun.2.id leave (.values []) .outward] := by
      simp [Laws.State.signal_eq, namedCompletes, List.filterMap_append]
    have quiet : namedCompletes heard.batchSignals = [] := by native_decide
    rw [this, quiet, List.nil_append] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    cases leave with
    | outgoing => simp [namedCompletes] at h1
    | raised => simp [namedCompletes] at h1
    | flows selected =>
      cases selected with
      | nil => simp [namedCompletes] at h1
      | cons f rest =>
        simp [namedCompletes] at h1
        obtain ⟨hf, hr⟩ := h1
        subst hf; subst hr; rfl
  rw [← body_program]
  exact leaveIs ▸ holds

/-! ### Injected negative control: a named completion carrying a flow neither `AToJoin` nor a sibling Link lists -/

/-- `Flow_Opened` ends at `AToJoin`; nothing on its level lists it as outgoing but the start `Opened`, which is no Link. -/
theorem injected_unlisted : ¬ Named p begun.2.id (.flows [⟨"Flow_Opened"⟩]) := by
  intro named
  have h := named _ rfl ⟨"Flow_Opened"⟩ (List.mem_singleton_self _)
  have id_el : begun.2.id.element = ⟨"AToJoin"⟩ := thrower_lists_nothing.2.2
  rw [id_el] at h
  have found := thrower_found
  rcases h with ⟨⟨element, at_, listed⟩ | ⟨host, member, envelope, has, boundary, declared, named, inside⟩⟩ |
      ⟨element, at_, link, sibling, lh, lp, event, inside⟩
  · rw [found] at at_; cases at_
    rcases listed with out | dflt | ⟨gh, gp, gw, _⟩
    · rw [thrower_lists_nothing.1] at out; cases out
    · have : thrower.envelope?.bind (·.defaultFlow) = none := by native_decide
      rw [this] at dflt; cases dflt
    · have : thrower.gateway? = none := by native_decide
      rw [this] at gw; cases gw
  · have none_ : p.elements.all (fun h => h.envelope?.all fun e => e.boundaries.all (·.id != ⟨"AToJoin"⟩)) = true := by
      native_decide
    have := List.all_eq_true.mp none_ host member
    rw [has] at this
    have := List.all_eq_true.mp this boundary declared
    simp [named] at this
  · rw [found] at at_; cases at_
    have none_ : (p.siblings thrower.header).all (fun l => l.event?.all fun (_, pl) => !pl.outgoing.contains ⟨"Flow_Opened"⟩) = true := by
      native_decide
    have := List.all_eq_true.mp none_ link sibling
    rw [event] at this
    simp at this
    exact this inside

/-- **Route L as first typed is false here**: the named flow is not one `AToJoin` lists. -/
theorem routeL_false : ¬ Laws.Flow.Lists p ⟨"AToJoin"⟩ ⟨"Flow_Continue"⟩ := by
  rintro (⟨element, at_, listed⟩ | ⟨host, member, envelope, has, boundary, declared, named, inside⟩)
  · rw [thrower_found] at at_; cases at_
    rcases listed with out | dflt | ⟨gh, gp, gw, _⟩
    · rw [thrower_lists_nothing.1] at out; cases out
    · have : thrower.envelope?.bind (·.defaultFlow) = none := by native_decide
      rw [this] at dflt; cases dflt
    · have : thrower.gateway? = none := by native_decide
      rw [this] at gw; cases gw
  · have none_ : p.elements.all (fun h => h.envelope?.all fun e => e.boundaries.all (·.id != ⟨"AToJoin"⟩)) = true := by
      native_decide
    have := List.all_eq_true.mp none_ host member
    rw [has] at this
    have := List.all_eq_true.mp this boundary declared
    simp [named] at this

#print axioms routeL_false
#print axioms applied
#print axioms injected_unlisted
#print axioms admitted

end K5bLeaves.C9
